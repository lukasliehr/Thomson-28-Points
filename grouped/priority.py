"""Common definitions for ordering the possible deletions."""

from pathlib import Path
import numpy as np
import sys, ctypes, subprocess, os, time, lzma
from multiprocessing import get_context
from functools import lru_cache

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "matching"))
from trial import graphs, I, J, labels

sys.path.insert(0, str(ROOT / "many"))
import domain
from orbit import partition
from masks import elist, actions
from itertools import combinations


@lru_cache(None)
def branches():
    S = []
    E = list(domain.descriptor(1235)[1])
    for k, (g, e, s) in enumerate(partition()):
        assert g == domain.rows[1235]
        a = E.index(e)
        pre = [(j, 0) for j, z in enumerate(E) if z not in s]
        p = tuple(pre + [(a, 3)])
        if k < 5:
            S.append((k, 0, p))
        if k == 5:
            # other than a, the first long chord in this list is forced
            ordered = sorted(E.index(q) for q in s - {e})
            for j, q in enumerate(ordered):
                S.append((k, j, p + tuple((h, 0) for h in ordered[:j]) + ((q, 3),)))
        if k == 6:
            assert set(elist()) == s and e == elist()[0]
            tri = set()
            for u in combinations(range(12), 3):
                tri.add(min(tuple(sorted(g[a] for a in u)) for g in actions()))
            # only force one representative of an arbitrary triple
            for j, comb in enumerate(sorted(tri)):
                assert comb[0] == 0
                S.append((k, j, p + tuple((E.index(elist()[q]), 3) for q in comb[1:])))
    return S


@lru_cache(None)
def order(i):
    t, E = domain.descriptor(i)
    g = np.zeros((28, 28), np.int64)
    g[I, J] = g[J, I] = t < 0
    deg = g.sum(1)

    def grade(e):
        u, v = I[e], J[e]
        a, b = sorted(deg[np.where(g[u] * g[v])])
        return (
            40 * (deg[u] + deg[v] - 10)
            - 25 * (a + b - 10)
            + 10 * int(deg[u] == deg[v] == 6 and a == b == 5)
        )

    rank = {int(e): grade(e) for e in E}
    # Late positions have the smallest individual bounds at L=2.
    damage = [0] * 78
    for line in (ROOT / "matching/last.txt").read_text().splitlines()[1:]:
        h, a, b, n, m = map(int, line.split())
        if h == i:
            for j in (a, b):
                damage[j] += max(1, -m // 10000)
    seq = sorted(range(78), key=lambda j: (damage[j], rank[int(E[j])], j))
    assert sorted(seq) == list(range(78))
    return seq


def prefixes(i):
    result = []
    prem = []
    for j in order(i):
        path = tuple(prem + [(j, 3)])
        if domain.cell(i, path):
            result.append((i, j, path))
        prem.append((j, 0))
    return result


def allcells():
    result = {}
    for k, j, path in branches():
        opt = domain.cell(1235, path)
        if opt is None:
            continue
        result[1235, k, j] = path
    for i in [370, 870, 365, 1352]:
        for _, j, path in prefixes(i):
            result[i, -1, j] = path
    return result


def configurations(bounds):
    perms = list(actions())
    rank = lambda w: min(tuple(sorted(g[a] for a in w)) for g in perms)
    trans = {c: rank(c) for c in combinations(range(12), 3)}
    triples = sorted(set(trans.values()))
    O = {c: triples.index(v) for c, v in trans.items()}
    for L in range(3, 10):
        for w in sorted(set(map(rank, combinations(range(12), L)))):
            best = max(bounds[1235, 6, O[c]][L] for c in combinations(w, 3))
            yield w, best


def exactcell(w):
    i = 1235
    E = domain.descriptor(i)[1]
    allowed = {elist()[j] for j in w}
    path = tuple((a, 3 if e in allowed else 0) for a, e in enumerate(E))
    return domain.cell(i, path)
