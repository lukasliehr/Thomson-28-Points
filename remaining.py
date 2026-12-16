"""Intersect the certified lists and check the remaining degree and face counts."""

from pathlib import Path
from collections import Counter, defaultdict
import lzma, sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "fan"))
from rooted import catalog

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


def report(write=False):
    words = [s.split()[0] for s in rows("residual/hulls.xz")]
    lookup = {w: i for i, w in enumerate(words)}
    assert len(lookup) == 4702
    active = {lookup[s.split()[0]] for s in rows("high/reduced.xz")}
    cases = defaultdict(set)
    raw = Counter()
    # No pentagon, just one missing contact.
    one = [line.split()[0] for line in rows("residual/single.xz")]
    classes = defaultdict(list)
    for line in (ROOT / "single/scores.txt").read_text().splitlines():
        r, e, u, v, b = map(int, line.split())
        assert b >= -9794529
        if b < 0:
            i = lookup[one[r]]
            if i in active:
                cases[1, 0].add(i)
                raw[1, 0] += 1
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
    if write:
        file.write_text(pairs)
    assert file.read_text() == pairs
    # Dual matchings with two or more edges.
    for line in rows("matching/allowed.xz"):
        i, l, *mask = line.split()
        i, l = int(i), int(l)
        assert i in active and 2 <= l <= 9 and len(mask) == 78
        assert sum(bool(int(c, 16)) for c in mask) >= l
        if l > 2:
            cases[l, 0].add(i)
    # At exactly two quadrilaterals use the pair-specific and binary split checks.
    for line in (ROOT / "matching/last.txt").read_text().splitlines()[1:]:
        i, a, b, size, margin = map(int, line.split())
        assert i in active and 0 <= b < a < 78 and size > 0 and margin >= -26640683
        if profile(words[i]) == (0, 0):
            cases[2, 0].add(i)
            raw[2, 0] += size
    # All fan positions, retaining the actual triangulation.
    coded = ["".join(chr(65 + len(r)) + r for r in w.split(",")) for w in words]
    marked = defaultdict(list)
    for line in rows("fan/remaining.xz"):
        w, k, p = line.split()
        marked[lookup[w]].append((int(k), int(p)))
    schedule = [
        list(map(int, l.split()))
        for l in (ROOT / "fan/schedule.txt").read_text().splitlines()
    ]
    for group, rec in zip(catalog(coded, marked), schedule, strict=True):
        assert group[0] == tuple(rec[:3]) and 0 <= rec[7] < 64
        for q in range(6):
            if rec[7] & (1 << q):
                for i, k, p in group:
                    if i in active:
                        cases[q + 2, 1].add(i)
                        raw[q + 2, 1] += 1
    P = set(
        tuple(map(int, s.split()))
        for s in (ROOT / "residual/counts.txt").read_text().splitlines()[1:]
    )
    out = defaultdict(lambda: [[], []])
    for (L, p), ids in sorted(cases.items()):
        for i in ids:
            f, b = profile(words[i])
            if (f, b, 0, L, p) in P:
                out[i][p].append(L)
    for (L, p), ids in sorted(cases.items()):
        K = [i for i in ids if i in out and L in out[i][p]]
        print(
            "L",
            L,
            "p",
            p,
            "hulls",
            len(K),
            "profiles",
            sorted(Counter(profile(words[i]) for i in K).items()),
        )
    print(
        "Total hulls",
        len(out),
        "degree counts",
        sorted(Counter(profile(words[i]) for i in out).items()),
    )
    tot = sum(len(q) + len(p) for q, p in out.values())
    print(
        "Hull/count triples",
        tot,
        "distinct count profiles",
        len(
            {
                (*profile(words[i]), n, p)
                for i, t in out.items()
                for p, ls in enumerate(t)
                for n in ls
            }
        ),
    )
    print(
        "One quadrilateral",
        raw[1, 0],
        sorted(cases[1, 0]),
        "one pentagon alone",
        raw[2, 1],
        sorted(cases[2, 1]),
    )
    assert all(
        0 <= f <= 1 and 0 <= b <= 2 for f, b in map(profile, (words[i] for i in out))
    )
    text = "hull n4 n7 L_without_pentagon L_with_pentagon\n"
    for i, (plain, fan) in sorted(out.items()):
        f, b = profile(words[i])
        fmt = lambda seq: "".join(map(str, seq)) or "-"
        text += f"{i} {f} {b} {fmt(plain)} {fmt(fan)}\n"
    path = ROOT / "remaining.txt"
    if write:
        path.write_text(text)
    assert path.read_text() == text
    short = cases[1, 0] | cases[2, 0] | cases[2, 1]
    print(
        "At least 76 contacts", sorted(short), "two quadrilateral positions", raw[2, 0]
    )
    assert len(short) == 11 and all(profile(words[i]) == (0, 0) for i in short)
    assert len(out) == 208 and tot == 1514
    print("PASS  All remaining branches tabulated.")


if __name__ == "__main__":
    report("--write" in sys.argv)
