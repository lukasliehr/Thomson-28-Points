"""Audit the finite joins and relabellings using the committed ledgers."""

from fractions import Fraction
from itertools import combinations
from collections import defaultdict

from graphs import (
    PAIRS, ROOT, WORDS, actions, adjacency, edges, lines, np, pair, paired, parents,
    pentagons, records, single,
)

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def profiles():
    inc, stars, links, rest = [
        set(records(f))
        for f in ("incidence/profiles.txt", "profiles87/profiles.txt",
                  "profiles87/link-profiles.txt", "residual/counts.txt")
    ]
    assert rest <= links <= stars <= inc
    for f, b, c, n, p in inc:
        assert 0 <= f <= 9 and 0 <= b <= 7 and 0 <= c <= 2
        if not n:
            assert not p and not c and f + b <= 8 and f + 2 * b <= 14
    assert all(f < 6 and (f < 5 or n >= 5) for f, b, c, n, p in stars)
    assert all(f < 2 or b < 4 or (not p and n >= 2) for f, b, c, n, p in links)
    assert all(c == 0 for f, b, c, n, p in rest)
    assert {(f, b) for f, b, c, n, p in rest if b >= 4} == {
        (2, 4), (2, 5), (3, 4), (3, 5), (4, 4), (5, 4)
    }
    for f, b, c, n, p in links:
        if c == 0 and n == 1 and f >= 2:
            assert 2 <= f <= 4 and 0 <= b <= 3
    print("Nested degree and face profiles", len(inc), len(stars), len(links), len(rest))


def compatibility():
    rows = {}
    for line in lines("matching/allowed.xz"):
        i, n, *row = line.split()
        i, n = int(i), int(n)
        assert len(row) == 78 and (i, n) not in rows
        masks = [int(x, 16) for x in row]
        assert all(0 <= m < 1 << 78 and not m >> j & 1 for j, m in enumerate(masks))
        for j, m in enumerate(masks):
            for h in range(j):
                assert m >> h & 1 == masks[h] >> j & 1
        rows[i, n] = masks
    assert len(rows) == 986
    print("Symmetric loop-free compatibility rows", len(rows))
    return rows


def possible(rows, i, n, forced, short):
    """Direct clique search on compatibility masks for a discarded branch."""
    graph = rows[i, n]
    assert not set(forced) & set(short)
    if n < len(forced) or not all(graph[a] >> b & 1 for a, b in combinations(forced, 2)):
        return False
    yes = (1 << 78) - 1
    for v in short:
        yes &= ~(1 << v)
    for v in forced:
        yes &= graph[v]

    def clique(q, available):
        if not q:
            return True
        while available.bit_count() >= q:
            b = available & -available
            available ^= b
            if clique(q - 1, available & graph[b.bit_length() - 1]):
                return True
        return False

    return clique(n - len(forced), yes)


def high_counts(rows):
    roots = records("many/roots.txt")
    assert {(i, n) for i, n in rows if n >= 3} == {(i, n) for i, n, v in roots}
    parents = {(i, n) for i, n, v in roots if v <= 0}
    left = {(i, n) for i, n, v in records("many/remaining.txt")}
    assert left <= parents
    covered = set()

    def explore(i, paths, prefix=()):
        if prefix in paths:
            assert len(paths) == 1
            return
        h = len(prefix)
        if not paths:
            forced = [a for a, t in prefix if t == 3]
            short = [a for a, t in prefix if t != 3]
            for k, n in parents:
                if i == k:
                    assert not possible(rows, i, n, forced, short)
            return
        (split,) = {p[h][0] for p in paths}
        assert split not in [a for a, t in prefix]
        seen = {p[h][1] for p in paths}
        modes = {-1, 1, 3} if seen & {-1, 1} else {0, 3}
        assert seen <= modes
        for a in modes:
            explore(i, [p for p in paths if p[h][1] == a], prefix + ((split, a),))

    for name in ("mixed", "regular"):
        groups = defaultdict(list)
        with np.load(ROOT / "many" / (name + ".npz"), allow_pickle=False) as data:
            for i, *v in data["keys"]:
                legs = zip(v[::2], v[1::2], strict=True)
                groups[int(i)].append(tuple((int(j), int(t)) for j, t in legs if j >= 0))
        for i, paths in groups.items():
            explore(i, paths)
        covered.update(groups)
    assert all(i in covered for i, n in parents - left)
    print("High-count graph and count pairs after root tests", len(parents), "to", len(left))


def order(i):
    """Recover the edge priorities from the graph and two-deletion scores."""
    g = adjacency(WORDS[i])
    damage = [0] * 78
    for k, a, b, size, price in records("matching/last.txt"):
        if k == i:
            for j in (a, b):
                damage[j] += max(1, -price // 10000)

    def key(j):
        a, b = edges(i)[j]
        x, y = len(g[a]), len(g[b])
        u, v = [len(g[w]) for w in g[a] & g[b]]
        grade = 40 * (x + y - 10) - 25 * (u + v - 10) + 10 * (x == y == 6 and u == v == 5)
        return damage[j], grade, j

    return sorted(range(78), key=key)


# Candidate coordinates of row 221 as in maps/replay.py and mixed/masks.py.
PERM = [4, 11, 27, 3, 23, 20, 14, 18, 2, 26, 10, 19, 13, 7,
        0, 16, 12, 22, 5, 15, 17, 8, 24, 9, 6, 21, 1, 25]
ORBIT = [(4, 3), (11, 2), (3, 10), (3, 13), (14, 0), (2, 12),
         (2, 5), (7, 0), (0, 9), (15, 1), (8, 1), (6, 1)]


def grouped(rows):
    many = {(k, n) for k, n, v in records("many/remaining.txt")}
    ledger = records("grouped/ledger.txt")
    seen = {(k, r, i, n) for k, r, i, n, v in ledger}
    scopes = skips = 0
    spokes = [edges(1235).index(pair(PERM.index(a), PERM.index(b))) for a, b in ORBIT]
    assert len(set(spokes)) == 12
    for k, n in many:
        if k != 1235:
            before = []
            for i in order(k):
                scopes += 1
                if (k, -1, i, n) not in seen:
                    assert not possible(rows, k, n, [i], before)
                    skips += 1
                before.append(i)
        else:
            assert len(actions(k)) == 12
            allowed = set(range(78))
            for idx, r in enumerate([53, 59, 1, 4, 3, 0]):
                i = edges(k).index(PAIRS[r])
                orbit = {q[i] for q in actions(k)}
                assert orbit <= allowed
                before = set(range(78)) - allowed
                if idx < 5:
                    scopes += 1
                    if (k, idx, 0, n) not in seen:
                        assert not possible(rows, k, n, [i], before)
                        skips += 1
                else:
                    for pos, j in enumerate(sorted(allowed - {i})):
                        scopes += 1
                        if (k, idx, pos, n) not in seen:
                            assert not possible(rows, k, n, [i, j], before)
                            skips += 1
                        before.add(j)
                allowed -= orbit
            assert allowed == set(spokes)
    print("Ordered cases", scopes, "missing and proved impossible by clique search", skips)

    complete = set()
    terminal = set()
    for k, tag, mask, n, b in ledger:
        if tag != 7:
            continue
        assert k == 1235 and mask.bit_count() == n
        marks = tuple(sorted(spokes[j] for j in range(12) if mask >> j & 1))
        images = {tuple(sorted(p[a] for a in marks)) for p in actions(k)}
        assert images.isdisjoint(complete)
        complete.update(images)
        if b <= 0:
            terminal.add((k, marks))
    assert complete == {
        v for n in range(3, 10) for v in combinations(sorted(spokes), n)
    }
    print("Last-orbit marked sets covered once", len(complete))
    need = {(k, c, i, n) for k, c, i, n, v in ledger if c < 6 and v <= 0}
    prices = records("grouped/prices.txt")
    assert {t[:4] for t in prices} == need
    pos = records("grouped/positions.txt")
    assert {t[:4] for t in pos} == {t[:4] for t in prices if t[4] <= 0}
    terminal.update((k, tuple(r)) for k, c, i, n, v, *r in pos if v <= 0)
    assert len(terminal) == 38
    ordinary = {
        (k, a, b): v for k, a, b, size, v in records("matching/last.txt")
        if all(5 <= len(s) <= 6 for s in adjacency(WORDS[k]))
    }
    duo = records("near/scores.txt")
    assert all((k, a, b) in ordinary for k, a, b, size, v in duo)
    assert len(ordinary) == len(duo) == 311
    terminal.update((k, (b, a)) for k, a, b, size, v in duo if max(v, ordinary[k, a, b]) <= 0)
    marked = {(k, tuple(ids)) for k, n, v, *ids in records("finish/scores.txt")}
    assert marked == terminal and len(marked) == 59
    print("Fixed-count regions", len(need), "terminal marked sets", len(terminal))
    return terminal


def volumes(terminal):
    """Cover each marked set by disjoint interiors with unit total volume."""
    entries = defaultdict(list)
    with np.load(ROOT / "finish/leaves.npz", allow_pickle=False) as data:
        for record in data["keys"]:
            k, n, *rest = map(int, record)
            ids = tuple(rest[:n])
            cell = {}
            for token in rest[4:]:
                if not token:
                    continue
                tag, col = divmod(abs(token) - 1, 378)
                assert PAIRS[col] in edges(k)
                cut = (1536, 1792)[tag] if tag < 2 else tag - 2
                lo, hi = cell.get(col, (0, 2048))
                assert lo < cut < hi
                cell[col] = (lo, cut) if token < 0 else (cut, hi)
            entries[k, ids].append(cell)
    assert set(entries) == terminal
    for cells in entries.values():
        volume = Fraction(0)
        for t, box in enumerate(cells):
            size = Fraction(1)
            for a, b in box.values():
                size *= Fraction(b - a, 2048)
            volume += size
            for other in cells[:t]:
                assert any(
                    box[c][1] <= other[c][0] or other[c][1] <= box[c][0]
                    for c in box.keys() & other.keys()
                )
        assert volume == 1
    print("Continuous partitions", sum(map(len, entries.values())), "boxes, unit volume per set")


def final():
    k = 1235
    e, group = edges(k), actions(k)
    rows, maps = records("remaining.txt"), lines("transport.txt")[1:]
    head, *boxes = lines("finish/boxes.txt")
    keys = tuple(tuple(map(int, x.split("-"))) for x in head.split()[2:])
    scores = records("closure/scores.txt")
    assert len(boxes) == len(scores) == 165 and len(group) == 12
    globalmarks = set()
    for r, (line, perm) in enumerate(zip(rows, maps, strict=True)):
        idx, n, v, *ranks = line
        assert idx == k
        marks = frozenset(ranks)
        globalmarks.add((k, marks))
        labels = list(map(int, perm.split()[3:]))
        selected = [e.index(pair(labels.index(i), labels.index(j))) for i, j in keys]
        assert marks <= set(selected)
        opened = set()
        for kk, ll, val, *z in records("finish/open.txt"):
            if kk != k or frozenset(z[:ll]) != marks:
                continue
            assert ll == n and len(z) == 12 and val <= 0
            cuts = [e.index(PAIRS[abs(s) - 1]) for s in z[ll:]]
            assert set(cuts) == set(selected) - marks
            opened.add(frozenset(a for a, s in zip(cuts, z[ll:], strict=True) if s > 0))
        closed = set()
        for j, text in enumerate(boxes):
            r1, val, *w = text.split()
            if int(r1) != r:
                continue
            assert scores[j][:2] == (j, r) and scores[j][2] > 0
            assert set(w) <= {"0", "1", "M"}
            assert {a for a, s in zip(selected, w, strict=True) if s == "M"} == marks
            closed.add(frozenset(a for a, s in zip(selected, w, strict=True) if s == "1"))
        stabilizer = [p for p in group if {p[a] for a in marks} == marks]
        assert closed <= opened
        for c in opened:
            images = {frozenset(p[a] for a in c) for p in stabilizer}
            assert not images <= opened or images & closed
        print("Row", r, "stabilizer", len(stabilizer), "open assignments", len(opened),
              "representatives", len(closed))
    assert globalmarks == {(i, frozenset(z[:n])) for i, n, v, *z in records("finish/open.txt")}
    assert globalmarks == {(i, frozenset(z)) for i, n, v, *z in records("finish/scores.txt") if v <= 0}


if __name__ == "__main__":
    profiles()
    parents()
    single()
    pentagons()
    rows = compatibility()
    paired(rows)
    high_counts(rows)
    volumes(grouped(rows))
    final()
    print("PASS  Finite graph, partition and relabelling audit.")
