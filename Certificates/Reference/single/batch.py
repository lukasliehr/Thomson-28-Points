"""Batched marked angular inequalities. Use only signed integers after rounding
the proposed harmonic matrices, angle multipliers and edge transfers."""

from pathlib import Path
import math, ctypes, os, sys, subprocess, lzma, time
from functools import lru_cache
import numpy as np
from flint import fmpq as Q, arb, ctx

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "mixed/one"))
from longproof import extended_grid, curvature as long_curvature, I, J, S
from fast import D, U, faces, leg, X, positive, require, E, curvature
from check_exclusions import interval_table, tab
from angles import labels

sys.path.insert(0, str(ROOT / "residual"))
from pair import decode

A = U
P = 378
ctx.prec = 96


def rows():
    with lzma.open(ROOT / "residual/single.xz", "rt") as f:
        return [decode(s) for s in f]


def indices(g):
    m = labels(g[0][:-2])
    ans = np.where(m < 0, 4, np.minimum(m, 3)).astype(np.int32)
    for v in g:
        i, j = map(lambda c: ord(c) - 97, v[-2:])
        (e,) = np.flatnonzero((I == i) & (J == j))
        assert ans[e] == 4
        ans[e] = 5
    return ans


def selection(g):
    return np.flatnonzero(indices(g) == 5)


def build(work):
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    assert S == 2**21 and A == U == 2**28 and D == 2048 and tab == 2**25
    target = Path(work) / "check.so"
    subprocess.run(
        [
            os.environ.get("CXX", "g++"),
            "-O3",
            "-march=native",
            "-std=c++20",
            "-fPIC",
            "-shared",
            HERE / "check.cpp",
            "-o",
            target,
        ],
        check=True,
    )
    global lib
    lib = ctypes.CDLL(str(target.resolve()))
    ptr = ctypes.c_void_p
    num = ctypes.c_int
    lib.grid.argtypes = [ptr, num, num, ptr, ptr, num, ptr, ptr]
    lib.grid.restype = None
    lib.columns.argtypes = [ptr, ptr, num, num, num, ptr]
    lib.columns.restype = None
    lib.bounds.argtypes = [ptr] * 8 + [num] * 4 + [ctypes.c_int64, ptr]
    lib.bounds.restype = ctypes.c_uint64
    curvature(900)
    long_curvature()


def pointers(*args):
    assert all(p.dtype == np.int64 and p.flags.c_contiguous for p in args)
    return [p.ctypes.data for p in args]


@lru_cache(None)
def tables(d, lo, hi):
    from math import comb

    assert 1 <= d <= 24 and ((lo, hi) == (560, 900) or 900 <= lo < hi <= 1092)
    y = X - Q(725, 1000)
    basis = [leg(l) for l in range(1, d + 1)] + [y, 6 * y * y]
    grid = [Q(lo * D + (hi - lo) * i, 1000 * D) for i in range(D + 1)]
    value = np.array(
        [
            [int((v * 2**35).floor()) for v in [1 / (2 * r)] + [f(r) for f in basis]]
            for r in grid
        ],
        np.int64,
    )
    n = 2 * d + 1

    def coeff(poly):
        return [
            sum((poly[j] * Q(comb(k, j), comb(n, j)) for j in range(k + 1)), Q(0))
            for k in range(n + 1)
        ]

    # r^3 times second derivatives, divided in Bernstein form by r^3.
    out = []
    pieces = 6
    for s in range(pieces):
        t = (
            Q(lo * pieces + (hi - lo) * s, 1000 * pieces)
            + Q(hi - lo, 1000 * pieces) * X
        )
        denom = coeff(t**3)
        assert min(denom) > 0
        rows = [coeff(leg(0))] + [
            coeff((f.derivative().derivative() * X**3)(t)) for f in basis
        ]
        out.extend(
            [
                [int((row[i] * 2**25 / denom[i]).floor()) for row in rows]
                for i in range(n + 1)
            ]
        )
    second = np.array(out, np.int64)
    assert second.shape == (pieces * (n + 1), d + 3) and value.shape == (D + 1, d + 3)
    assert int(abs(value).max()) <= 2**40 and int(abs(second).max()) <= 2**50
    return value, second


def grids(coef, lo, hi):
    count, w = coef.shape
    value, second = tables(w - 3, lo, hi)
    out = np.empty((count, D + 1), np.int64)
    upper = np.empty(count, np.int64)
    a, v, t, u, c = pointers(coef, value, second, out, upper)
    lib.grid(a, count, w, v, t, len(second), u, c)
    return out, upper


@lru_cache(None)
def angular(mark):
    # Coefficients of max|h| and range(h) in upper estimates on |S''|.
    w = Q(1092 if mark else 900, 1000)
    a, b = 1 - w * w / 2, Q(8432, 10000)
    low = Q(18 if mark else 25, 100)
    z = max((1 - a * a) ** 2 / 2, w * w * (b * b - a))
    f = max(1 - 2 * a / (1 + b), 2 * b / (1 + a) - 1)
    v = 2 * b * w**2 / (1 + a) ** 2
    delta = max(Q(1), (1 + (b - a) / (1 - b)) / 2)
    r = (b - a) / (1 - b)
    return [
        int((1000 * ((1 + z / low**2) * e + t) / low).ceil())
        for e, t in [(f, v), (delta, r)]
    ]


def nonedge(z, graph, marks, pieces):
    # Lower bounds at common contact counts computed after deleting each mark.
    edge = graph < 0
    n = len(marks)
    mask = np.zeros((n, 28, 28), np.int64)
    mask[:, I, J] = mask[:, J, I] = edge
    x = np.arange(n)
    mask[x, I[marks], J[marks]] = mask[x, J[marks], I[marks]] = 0
    counts = np.minimum((mask @ mask)[:, I[~edge], J[~edge]], 3)
    zr = z[~edge]
    result = np.empty(counts.shape, np.int64)
    a, b = 1 - Q(900, 1000) ** 2 / 2, 1 - Q(562, 1000) ** 2 / 2
    for k in range(4):
        idx = np.any(counts == k, axis=0)
        if not np.any(idx):
            continue
        start = Q(-1) if not k else 2 * k * a * a / (1 + (k - 1) * b) - 1
        end = 1 - Q((1160 if not k else 970 if k == 1 else 903), 1000) ** 2 / 2
        W = zr[idx]
        C = W // 1024
        assert max(map(int, np.abs(C).sum(1))) * (2 * tab + 1) < 2**63
        r = interval_table(start, end, pieces, z.shape[1] - 1)
        assert r.dtype == np.int64 and abs(r).max() <= 2 * tab
        v = np.empty(len(C), np.int64)
        aa, tt, out = pointers(C, r, v)
        assert r.shape[0] == C.shape[1]
        lib.columns(aa, tt, len(C), C.shape[1], r.shape[1], out)
        base = v + np.minimum(C, 0).sum(1)
        # Round down to 2^40 units. 2*tab is a bound for unscaled table entries.
        score = base // (2**17) - ((W % 1024).sum(1) + 1) // 2
        assert max(map(abs, map(int, score))) < 2**53
        full = np.zeros(len(zr), np.int64)
        full[idx] = score
        np.copyto(result, full, where=counts == k)
    return result.sum(1)


def price(
    graph,
    marks,
    F,
    h,
    B,
    low=900,
    high=1078,
    turn=1,
    tol=35,
    pieces=72,
    windows=None,
    penalty=None,
    parts=False,
):
    d, r, n = F.shape
    assert n == 28 and 1 <= d <= 24 and 1 <= r <= 27 and F.dtype == np.int32
    assert len(marks) > 0 and len(set(marks)) == len(marks) and np.all(graph[marks] < 0)
    assert h.shape == (28,) and B.shape == (4, P) and h.dtype == B.dtype == np.int64
    assert (
        max(map(abs, map(int, h))) <= A
        and 2 * int(np.ptp(h)) <= A
        and max(map(abs, map(int, B.ravel()))) <= 4 * A
    )
    assert 0 <= turn <= 8 and 900 <= low < high <= 1092
    if windows is None:
        windows = {}
    F = F.astype(np.int64)
    assert abs(F).max() <= 2 * S
    gram = F.transpose(0, 2, 1) @ F
    z = np.vstack([np.full(len(I), S * S, np.int64), -2 * gram[:, I, J]]).T.copy()
    base = -Q(int((F * F).sum()), S * S) - E
    if penalty is not None:
        mu, centers, den = penalty
        assert (
            0 < mu <= Q(1, 20)
            and len(centers) == P
            and all(abs(x) <= den for x in centers)
        )
        for e, c in enumerate(centers):
            z[e, 1] += int((2 * mu * c * S * S / den).floor())
            z[e, 2] += int((-2 * mu * S * S / 3).floor())
        base -= mu * (Q(P, 3) + Q(sum(x * x for x in centers), den**2)) + Q(
            2 * P, S * S
        )
    if not parts:
        non = nonedge(z, graph, marks, pieces)
    tri, ids, sg = map(np.array, zip(*faces(graph)))
    assert ids.shape == tri.shape == sg.shape == (52, 3)
    # Every regular triangle is used except for two replacements per mark.
    mark_index, face, axis = np.nonzero(ids[None, :, :] == marks[:, None, None])
    assert np.array_equal(mark_index, np.repeat(np.arange(len(marks)), 2))
    sel = np.r_[np.arange(52), face]
    pos = np.r_[np.full(52, -1, np.int64), axis]
    eids = ids.ravel()
    eextra = ids[face, axis]
    num = len(sel)
    signed = np.r_[sg.ravel(), sg[face, axis]]
    eall = np.r_[eids, eextra]
    trans = np.c_[B[:2, eids], B[2:, eextra]].T
    raw = np.column_stack(
        [
            np.full(len(eall), 2 * S * S, np.int64),
            z[eall, 1:],
            trans * signed[:, None] * (2 * S * S // A),
        ]
    )
    vals, c = grids(raw[:156], 560, 900)
    ext, ce = grids(raw[156:], low, high)
    tabmap = np.arange(156).reshape(52, 3)[sel]
    tabmap[np.arange(52, num), axis] = np.arange(156, 156 + len(axis))
    p = np.r_[vals, ext][tabmap]
    coeff = np.r_[c, ce][tabmap].sum(1)
    weight = -h[tri[sel]]
    M = np.max(abs(weight), axis=1)
    spread = np.ptp(weight, axis=1)
    # h>0 uses acos(-cos) minus pi.
    base = (
        arb(base)
        + arb.pi() * (2 * int(h.sum()) + int(np.minimum(weight[:52], 0).sum())) / A
    )
    sh, sd = angular(False)
    lh, ld = angular(True)
    ac = np.where(pos < 0, sh, lh) * M + np.where(pos < 0, sd, ld) * spread
    ang = (ac + 100 * A - 1) // (100 * A)
    # Absolute turn curvature <= 2 per quarter, since
    # (3*1.092-.89)/.56^2 and (1.092-.89)*1.092^2/.56^4 are < 8.
    assert (3 * 1092 - 890) * 1000 < 8 * 560**2 and (
        1092 - 890
    ) * 1092**2 * 1000 < 8 * 560**4
    cur = coeff + 3 * (ang + np.where(pos < 0, 0, 20 * turn))
    box = np.tile(np.array([0, D], np.int64), (num, 3, 1))
    for edge, bound in windows.items():
        assert graph[edge] < 0 and edge not in marks
        box[ids[sel] == edge] = bound
    out = np.empty(num, np.int64)
    grid = extended_grid(low, high)
    ptr = pointers(*grid, p, weight, box, pos, cur)
    leaves = lib.bounds(
        *ptr, num, low, high, turn, tol * U * U // 10**6, out.ctypes.data
    )
    if parts:
        return base, z, face, axis, ids, sg, out, leaves
    base += arb(Q(sum(map(int, out[:52])), U * U))
    ans = []
    for m in range(len(marks)):
        i, j = face[2 * m : 2 * m + 2]
        delta = int(out[52 + 2 * m]) + int(out[53 + 2 * m]) - int(out[i]) - int(out[j])
        ans.append(base + Q(delta, U * U) + Q(int(non[m]), 2**40))
    return ans, leaves
