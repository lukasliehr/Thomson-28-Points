"""Intersect the certified lists and check the remaining degree and face counts."""

from pathlib import Path
from collections import Counter, defaultdict
import lzma, sys

import numpy as np
from itertools import combinations

ROOT = Path(__file__).resolve().parent
ALL_PAIRS = tuple(combinations(range(28), 2))

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def rows(name):
    return lzma.open(ROOT / name, "rt").read().splitlines()


def profile(g):
    d = list(map(len, g.split(",")))
    assert len(d) == 28 and sum(d) == 156 and 4 <= min(d) <= max(d) <= 7
    return d.count(4), d.count(7)


def oriented(word, u, v):
    """Match complete adjacency after rooting at an ordered end pair."""
    adj = [{ord(x) - 97 for x in group} for group in word.split(",")]
    assert v in adj[u] and len(adj[u] & adj[v]) == 2

    def key(a, b, c):
        order = [a, b, c]
        seen = {a, b, c}
        pending = [(a, b, c)]
        for x, y, z in pending:
            for i, j, k in ((x, y, z), (y, z, x), (z, x, y)):
                (t,) = (adj[i] & adj[j]) - {k}
                if t not in seen:
                    order.append(t)
                    pending.append((i, j, t))
                    seen.add(t)
        if len(order) != 28:
            order.extend(sorted(set(range(28)) - seen))
        assert sorted(order) == list(range(28)) and set(order[:2]) == {u, v}
        return tuple(sum(1 << order.index(j) for j in adj[i]) for i in order)

    return min(key(a, b, c) for a, b in [(u, v), (v, u)] for c in adj[u] & adj[v])


def single_positions(words, lookup, active):
    # No pentagon, just one missing contact.
    one = [line.split()[0] for line in rows("residual/single.xz")]
    classes = defaultdict(list)
    for line in (ROOT / "single/scores.txt").read_text().splitlines():
        r, e, u, v, b = map(int, line.split())
        assert b >= -9794529
        if b < 0:
            i = lookup[one[r]]
            if i in active:
                assert ALL_PAIRS[e] == (u, v)
                classes[oriented(words[i], u, v)].append((i, e, u, v))
    groups = sorted(sorted(g) for g in classes.values())
    print(
        "One-quadrilateral marked classes", len(groups), "from", sum(map(len, groups))
    )
    pairs = "hull column u v other_equivalent_columns\n"
    for g in groups:
        h, e, u, v = g[0]
        assert all(w == h for w, *_ in g)
        pairs += (
            f"{h} {e} {u} {v} " + (" ".join(str(row[1]) for row in g[1:]) or "-") + "\n"
        )
    file = ROOT / "single/orbits.txt"
    assert file.read_text() == pairs
    with np.load(ROOT / "near/one.npz", allow_pickle=False) as data:
        done = {tuple(map(int, a[:2])) for a in data["keys"]}
    # Both narrow verifiers use exactly this last marked position.
    assert done.isdisjoint({(370, 5)})
    assert done | {(370, 5)} == {tuple(g[0][:2]) for g in groups}
    print("All single-diagonal cases covered.")


def inputs(joint=False):
    words = [s.split()[0] for s in rows("residual/hulls.xz")]
    lookup = {w: i for i, w in enumerate(words)}
    assert len(lookup) == 4702
    active = {lookup[s.split()[0]] for s in rows("high/reduced.xz")}
    if not joint:
        single_positions(words, lookup, active)
    for line in rows("matching/allowed.xz"):
        i, l, *mask = line.split()
        assert int(i) in active and 2 <= int(l) <= 9 and len(mask) == 78
    levels = {}
    previous = [
        r for r in records("matching/last.txt") if profile(words[r[0]]) == (0, 0)
    ]
    two = records("near/scores.txt")
    assert len(previous) == len(two) == 311
    for (i, a, b, size, old), row in zip(previous, two, strict=True):
        assert (
            i in active and 0 <= b < a < 78 and size > 0 and (i, a, b, size) == row[:4]
        )
        score = max(old, row[4])
        if score <= 0:
            levels[i, (b, a)] = score
    assert len(levels) == 21
    # Candidate labels are those transported in the orbit proof.
    sys.path.insert(0, str(ROOT / "matching"))
    from orbit import partition
    from masks import elist

    E = edges(words[1235])
    assert partition()[-1][2] == set(elist())
    pos = [E.index(ALL_PAIRS[e]) for e in elist()]
    families = {}
    for i, k, j, L, v in records("grouped/ledger.txt"):
        if v > 0 or k == 6:
            continue
        if k == 7:
            assert i == 1235 and 0 < j < 2**12 and j.bit_count() == L
            marks = tuple(sorted(pos[h] for h in range(12) if j >> h & 1))
            levels[i, marks] = v
        else:
            assert (i, k, j, L) not in families
            families[i, k, j, L] = v
    # Every remaining region is covered by the fixed-count calculation.
    prices = records("grouped/prices.txt")
    assert len(families) == len(prices) and set(families) == {r[:4] for r in prices}
    bounds = {r[:4]: max(families[r[:4]], r[4]) for r in prices}
    live = defaultdict(list)
    for i, k, j, L, v, *sel in records("grouped/positions.txt"):
        key = i, k, j, L
        assert key in bounds and v <= 0 and len(sel) == L and sel == sorted(set(sel))
        live[key].append(v)
        score = max(v, bounds[key])
        if score <= 0:
            marks = tuple(sel)
            levels[i, marks] = max(score, levels.get((i, marks), score))
    assert {q for q, v in bounds.items() if v <= 0} == set(live)
    print(
        "Before the final interval checks",
        len(levels),
        sorted(Counter((i, len(m)) for i, m in levels).items()),
    )
    return words, levels


def records(name):
    return [
        tuple(map(int, line.split()))
        for line in (ROOT / name).read_text().splitlines()[1:]
    ]


def neighbors(word):
    return [set(ord(x) - 97 for x in s) for s in word.split(",")]


def edges(word):
    E = sorted((u, v) for u, row in enumerate(neighbors(word)) for v in row if u < v)
    assert len(E) == 78
    return E


def verify_shape(words, levels):
    for (i, M), v in levels.items():
        assert (
            i in (370, 870, 1235)
            and profile(words[i]) == (0, 0)
            and 2 <= len(M) <= 4
            and v <= 0
        )
        assert tuple(sorted(set(M))) == M and 0 <= min(M) <= max(M) < 78
        E = edges(words[i])
        g = neighbors(words[i])
        changed = set()
        for e in M:
            a, b = E[e]
            c, d = g[a] & g[b]
            assert len(g[a]) == len(g[b]) == 6 and len(g[c]) == len(g[d]) == 5
            assert d not in g[c]
            changed.update([tuple(sorted((a, b, c))), tuple(sorted((a, b, d)))])
        assert len(changed) == 2 * len(M)
    print(
        "PASS  All retained diagonals have two degree-six ends and two degree-five opposite vertices."
    )


def report(write=False, joint=False):
    words, levels = inputs(joint)
    verify_shape(words, levels)
    before = len(levels)
    seen = set()
    for i, L, v, *sel in records("finish/scores.txt"):
        key = (i, tuple(sel))
        assert L == len(sel) and key in levels and key not in seen
        seen.add(key)
        if v > 0:
            del levels[key]
        else:
            levels[key] = max(levels[key], v)
    print("Additional positions excluded", before - len(levels))
    out = "hull L bound deletions\n"
    for (i, m), v in sorted(levels.items(), key=lambda z: (len(z[0][1]), *z[0])):
        out += " ".join(map(str, (i, len(m), v, *m))) + "\n"
    dest = ROOT / "remaining.txt"
    if write:
        dest.write_text(out)
    assert dest.read_text() == out
    for L in sorted({len(m) for i, m in levels}):
        rows0 = {k: v for k, v in levels.items() if len(k[1]) == L}
        print(
            "L",
            L,
            "count",
            len(rows0),
            "by hull",
            sorted(Counter(i for i, m in rows0).items()),
            "energy floor",
            310491543000 + min(rows0.values()),
            "billionths",
        )
    print(
        "PASS  Remaining marked positions",
        len(levels),
        "hulls",
        sorted(set(i for i, m in levels)),
        "global floor in billionths",
        310491543000 + min(levels.values()),
    )


if __name__ == "__main__":
    report("--write" in sys.argv, "--joint" in sys.argv)
