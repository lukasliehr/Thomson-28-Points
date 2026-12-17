"""Finite graph consistency checks for the 28-point certificate."""

import lzma
import sys
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from matching.paired_keys import classes


def lines(name):
    f = ROOT / name
    if f.suffix == ".xz":
        return lzma.decompress(f.read_bytes()).decode().splitlines()
    return f.read_text().splitlines()


def records(name):
    return [tuple(map(int, s.split())) for s in lines(name)[1:]]


def pair(i, j):
    return (i, j) if i < j else (j, i)


def adjacency(word):
    rows = word.split(",")
    g = [set(ord(x) - 97 for x in s) for s in rows]
    assert len(g) == 28 and sum(map(len, g)) == 156
    for v, row in enumerate(g):
        assert len(row) == len(rows[v]) and v not in row
        assert all(0 <= j < 28 and v in g[j] for j in row)
    return g


WORDS = [s.split()[0] for s in lines("residual/hulls.xz")]
INDEX = {w: i for i, w in enumerate(WORDS)}
PAIRS = list(combinations(range(28), 2))


@lru_cache(None)
def edges(k):
    g = adjacency(WORDS[k])
    assert all(4 <= len(a) <= 7 for a in g)
    e = [(a, b) for a, b in PAIRS if b in g[a]]
    assert len(e) == 78 and all(len(g[a] & g[b]) == 2 for a, b in e)
    return e


@lru_cache(None)
def triangles(k):
    g = adjacency(WORDS[k])
    faces = [(a, b, c) for a, b in edges(k) for c in sorted(g[a] & g[b]) if b < c]
    assert len(faces) == 52
    return faces


@lru_cache(None)
def actions(k):
    """Propagate every possible image of a directed face through all 52 faces."""
    g, e, faces = adjacency(WORDS[k]), edges(k), triangles(k)
    # Choose a face containing relatively rare degrees to save work.
    freq = Counter(map(len, g))
    start = min(faces, key=lambda t: sum(freq[len(g[v])] for v in t))
    result = set()
    for f in faces:
        for target in permutations(f):
            p = dict(zip(start, target, strict=True))
            if any(len(g[i]) != len(g[j]) for i, j in p.items()):
                continue
            todo = [start]
            seen = {start}
            failed = False
            for u, v, w in todo:
                for x, y, z in ((u, v, w), (v, w, u), (w, u, v)):
                    (n,) = (g[x] & g[y]) - {z}
                    (m,) = (g[p[x]] & g[p[y]]) - {p[z]}
                    if (n in p and p[n] != m) or (n not in p and m in p.values()):
                        failed = True
                        break
                    p[n] = m
                    t = tuple(sorted((x, y, n)))
                    if t not in seen:
                        seen.add(t)
                        todo.append(t)
                if failed:
                    break
            if failed:
                continue
            assert len(seen) == 52
            assert set(p) == set(range(28)) == set(p.values())
            assert all({p[x] for x in g[u]} == g[p[u]] for u in range(len(g)))
            result.add(tuple(e.index(pair(p[x], p[y])) for x, y in e))
    assert tuple(range(78)) in result
    assert all(tuple(x[j] for j in y) in result for x in result for y in result)
    return sorted(result)


def decode(code):
    out, i = [], 0
    while i < len(code):
        d = ord(code[i]) - 65
        assert 4 <= d <= 8
        out.append(code[i + 1 : i + d + 1])
        i += d + 1
    assert len(out) == 28 and i == len(code)
    return ",".join(out)


def parents():
    assert len(WORDS) == len(INDEX) == 4702
    for k in range(len(WORDS)):
        triangles(k)
    source = lines("pending/distinct.xz")
    catalogue = {decode(s) for s in source}
    assert len(catalogue) == len(source) == 22759
    eights = 0
    for word in catalogue:
        g = adjacency(word)
        d = list(map(len, g))
        assert d.count(4) <= 1
        eights += int(8 in d)
        directed = {}
        for j, line in enumerate(word.split(",")):
            row = [ord(x) - 97 for x in line]
            for x, y in zip(row[-1:] + row[:-1], row, strict=True):
                assert (x, y) not in directed
                directed[x, y] = j
        for (a, b), c in directed.items():
            assert directed[b, c] == a and directed[c, a] == b
            assert {c, directed[b, a]} == g[a] & g[b] and len(g[a] & g[b]) == 2
    assert eights == 94
    for w in WORDS:
        if sum(len(s) == 4 for s in w.split(",")) <= 1:
            assert w in catalogue
    previous = {}
    for s in lines("diagonal/remaining.xz"):
        w, x, y, z = s.split()
        if sum(len(a) == 4 for a in w.split(",")) <= 1:
            assert w in catalogue
        assert w not in previous
        previous[w] = int(x) + (int(y) << 32) + (int(z) << 64)
    sub = set()
    for s in lines("residual/single.xz"):
        w, x, y, z = s.split()
        m = int(x) + (int(y) << 32) + (int(z) << 64)
        assert w in catalogue and w in INDEX and w not in sub and m & previous[w] == m
        sub.add(w)
    assert (len(previous), len(sub)) == (4290, 1550)
    print("Cyclic records", len(catalogue), "with an eight", eights, "hulls", len(WORDS))
    print("Single-mark graph and mask inclusions", len(previous), "to", len(sub))


def single():
    live, roots = defaultdict(set), defaultdict(set)
    sy = [x.split()[0] for x in lines("residual/single.xz")]
    active = {x.split()[0] for x in lines("high/reduced.xz")}
    for line in lines("single/scores.txt"):
        i, e, a, b, v = map(int, line.split())
        assert PAIRS[e] == (a, b)
        if v < 0 and sy[i] in active:
            k = INDEX[sy[i]]
            live[k].add(edges(k).index((a, b)))
    for line in lines("single/orbits.txt")[1:]:
        k, e, a, b = map(int, line.split()[:4])
        assert PAIRS[e] == (a, b)
        roots[k].add(edges(k).index((a, b)))
    assert set(roots) == set(live)
    for k, marks in live.items():
        covered = {p[z] for p in actions(k) for z in roots[k]}
        assert roots[k] <= marks <= covered
    with np.load(ROOT / "near/one.npz", allow_pickle=False) as data:
        got = {(int(i), edges(int(i)).index(PAIRS[int(e)])) for i, e, *_ in data["keys"]}
    required = {(k, a) for k, marks in roots.items() for a in marks}
    assert got < required and required - got == {(370, edges(370).index((0, 6)))}
    print("Single marks", sum(map(len, live.values())), "representatives", len(required),
          "before narrow", len(required - got))


def pentagons():
    orbits = defaultdict(set)
    for line in lines("fan/remaining.xz"):
        word, face, pos = line.split()
        k = INDEX[word]
        a, b = int(face), int(pos)
        f = triangles(k)[a]
        assert len(adjacency(word)[f[b]]) >= 5
        marks = [edges(k).index(pair(f[b], j)) for j in f if j != f[b]]
        key = min(tuple(sorted(p[e] for e in marks)) for p in actions(k))
        orbits[k, key].add((a, b))
    selected = defaultdict(set)
    for line in lines("fan2/plan.txt"):
        k, a, b, n, m = map(int, line.split())
        selected[k].add((a, b))
    assert sum(map(len, orbits.values())) == 1030
    assert len(orbits) == sum(map(len, selected.values())) == 838
    assert all(len(u & selected[k]) == 1 for (k, key), u in orbits.items())
    print("Pentagon positions", sum(map(len, orbits.values())), "orbits", len(orbits))


def paired(masks):
    active = {
        k: {(a, b) for a, b in combinations(range(78), 2) if row[a] >> b & 1}
        for (k, n), row in masks.items() if n == 2
    }
    sizes = [sum(map(len, active.values()))]
    for name in ("two", "end", "groups"):
        nxt = {}
        for line in lines("matching/" + name + ".xz"):
            k, *w = map(int, line.split())
            subset = {divmod(z, 78)[::-1] for z in w}
            assert len(subset) == len(w) and k not in nxt and subset <= active[k]
            nxt[k] = subset
        active = nxt
        sizes.append(sum(map(len, active.values())))
    assert sizes == [126583, 18879, 13174, 4467]
    nlive = nclasses = 0
    orbits = set()
    for k, original in active.items():
        live = set()
        # Test the original classification against independently computed orbits.
        for group in classes(WORDS[k], [(b, a) for a, b in original]):
            b, a = group[0]
            orbit = {pair(p[a], p[b]) for p in actions(k)}
            used = {(a, b) for b, a in group}
            assert used <= orbit and used <= original and not used & live
            live.update(used)
            orbits.add((k, min(orbit)))
            nclasses += 1
        for a, b in original - live:
            assert any(pair(p[a], p[b]) not in original for p in actions(k))
        nlive += len(live)
    assert (nlive, len(orbits), nclasses) == (4204, 2509, 2513)
    print("Two-mark placements", *sizes)
    print("After relabelling", nlive, "orbits", len(orbits), "checked classes", nclasses)
