from pathlib import Path
import numpy as np
from itertools import combinations
from functools import lru_cache
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent / "maps"))
from replay import PERMS
from fast import I, J, types, require

edges = [
    (4, 3),
    (11, 2),
    (3, 10),
    (3, 13),
    (14, 0),
    (2, 12),
    (2, 5),
    (7, 0),
    (0, 9),
    (15, 1),
    (8, 1),
    (6, 1),
]


def elist():
    pos = {
        tuple(sorted((PERMS[221][i], PERMS[221][j]))): k
        for k, (i, j) in enumerate(zip(I, J))
    }
    E = [pos[tuple(sorted(e))] for e in edges]
    require(len(set(E)) == 12 and all(types(221)[e] < 0 for e in E))
    return E


def perms():
    # Coordinate signs have product one. Each signed cycle acts by blockwise sign xor and cyclic shift.
    signs = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
    for k in range(3):
        for s in signs:
            P = []
            for i in range(28):
                b, j = divmod(i, 4)
                start = 1 if b <= 3 else 4
                block = 0 if b == 0 else start + (b - start + k) % 3
                sign = tuple(s[a] * signs[j][a - k] for a in range(3))
                P.append(4 * block + signs.index(sign))
            yield P


def actions():
    order = {tuple(sorted(e)): i for i, e in enumerate(edges)}
    return [[order[tuple(sorted((p[i], p[j])))] for i, j in edges] for p in perms()]


def canonical():
    A = np.arange(4096)
    cols = np.arange(12)
    G = (A[:, None] >> cols) & 1
    return (G @ (1 << np.array(actions())).T).min(axis=1)


def from_pat(pat):
    h = sum(1 << j for j, z in enumerate(pat) if z == "1")
    f = sum(1 << j for j, z in enumerate(pat) if z == "x")
    return h, f


def to_pat(h, f):
    return "".join(
        "x" if f & (1 << i) else "1" if h & (1 << i) else "0" for i in range(12)
    )


def subsets(f):
    v = f
    while True:
        yield v
        if not v:
            break
        v = (v - 1) & f


def pool():
    canon = canonical()
    reps = sorted(set(map(int, canon)))
    mark = {m: 1 << idx for idx, m in enumerate(reps)}
    lookup = [mark[m] for m in canon]
    sets = {}
    for m in reps:
        h = m.bit_count()
        for f in subsets(m ^ 4095):
            n = f.bit_count()
            if n > 5:
                continue
            score = 1.54 + 0.297 * n - 0.027 * h - 0.006 * h * h - 0.0028 * h * h * h
            if score > 2.22:
                continue
            cov = 0
            for b in subsets(f):
                cov |= lookup[m | b]
            key = (m, f)
            if cov not in sets or sets[cov][1] > score:
                sets[cov] = key, score
    return sets, (1 << len(reps)) - 1, reps


def greedy(sets, remain, known={}):
    out = []
    while remain:
        best = max(
            sets,
            key=lambda c: (
                (c & remain).bit_count() / (1 + max(0, sets[c][1] - 2.025) * 0.77)
            ),
        )
        if not best & remain:
            raise RuntimeError("missing")
        remain &= ~best
        out.append(to_pat(*sets[best][0]))
    return out
