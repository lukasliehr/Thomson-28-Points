"""Admissible extensions in one triangulation."""

from pathlib import Path
import sys, os, time, subprocess, ctypes, lzma, tempfile
from multiprocessing import get_context
from collections import Counter, defaultdict
from functools import lru_cache

HERE = Path(__file__).resolve().parent
M = HERE.parent / "matching"
sys.path.insert(0, str(M))
import trial, proof, kernel
from trial import np, I, J, labels, graphs


def setup_node():
    global rows, todo
    rows = graphs()
    todo = defaultdict(dict)
    for line in lzma.open(M / "allowed.xz", "rt"):
        i, L, *b = line.split()
        i = int(i)
        L = int(L)
        if L < 3:
            continue
        t = [int(q, 16) for q in b]
        assert 0 <= i < len(rows) and 3 <= L <= 9 and L not in todo[i]
        assert len(t) == 78 and all(
            0 <= q < 2**78 and not (q >> j & 1) for j, q in enumerate(t)
        )
        assert all(
            (u >> j & 1) == (v >> h & 1)
            for h, u in enumerate(t)
            for j, v in enumerate(t)
        )
        todo[i][L] = t
    assert len(todo) == 181 and sum(map(len, todo.values())) == 881
    descriptor.cache_clear()


@lru_cache(None)
def descriptor(i):
    graph = labels(rows[i])
    E = np.flatnonzero(graph < 0)
    assert len(E) == 78
    return graph, E


def node(i, forced, short):
    use = {}
    for L, masks in todo[i].items():
        if len(forced) > L or any(
            any(a != b and not (masks[a] >> b & 1) for b in forced) for a in forced
        ):
            continue
        k = L - len(forced)
        ok = sum(1 << j for j, z in enumerate(masks) if z) & ~short
        for e in forced:
            ok &= masks[e]
        if k == 0:
            use[L] = 0
            continue
        while ok.bit_count() >= k:
            nxt = 0
            m = ok
            while m:
                b = m & -m
                m -= b
                if (masks[b.bit_length() - 1] & ok).bit_count() >= k - 1:
                    nxt |= b
            if nxt == ok:
                use[L] = ok
                break
            ok = nxt
    if not use:
        return None
    g, E = descriptor(i)
    possible = np.zeros((28, 28), np.int64)
    possible[I, J] = possible[J, I] = g < 0
    removed = E[list(forced)]
    possible[I[removed], J[removed]] = possible[J[removed], I[removed]] = 0
    active = set(forced)
    for v in use.values():
        active.update(j for j in range(78) if v >> j & 1)
    tag = np.where(g < 0, 4, np.minimum((possible @ possible)[I, J], 3)).astype(
        np.int32
    )
    tag[E[list(active)]] = 5
    tag[removed] = 6
    return tag, use


def cell(i, legs):
    assert i in todo
    forced = []
    short = 0
    windows = {}
    _, E = descriptor(i)
    used = set()
    for e, status in legs:
        assert 0 <= e < 78 and e not in used and status in (-1, 0, 1, 3)
        used.add(e)
        if status == 3:
            forced.append(e)
        else:
            short |= 1 << e
            if status:
                windows[int(E[e])] = 1536 * status
    opt = node(i, forced, short)
    if not opt:
        return None
    t, use = opt
    assert all(t[e] == 4 for e in windows)
    return t, use, windows


def cover(i, paths, prefix=()):
    region = cell(i, prefix)
    if region is None:
        assert not paths
        return
    if paths == [prefix]:
        return
    h = len(prefix)
    assert paths and all(len(p) > h and p[:h] == prefix for p in paths)
    (edge,) = {p[h][0] for p in paths}
    modes = {p[h][1] for p in paths}
    split = {-1, 1, 3} if modes & {-1, 1} else {0, 3}
    assert modes <= split
    for s in split:
        child = prefix + ((edge, s),)
        cover(i, [p for p in paths if p[h] == (edge, s)], child)
