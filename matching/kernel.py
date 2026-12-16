"""All four local modes, with a tighter determinant bound at each subdivision."""

from proof import batch, Q, arb, np, sys, HERE, tab, S, A, U
from batch import D, faces, pointers, grids, extended_grid, E, P, I, J
from functools import lru_cache
import ctypes, os, subprocess


def build(work):
    global kernel
    batch.build(work)
    exe = work / "fast.so"
    subprocess.run(
        [
            os.environ.get("CXX", "g++"),
            "-O3",
            "-march=native",
            "-std=c++20",
            "-fPIC",
            "-shared",
            HERE / "fast.cpp",
            "-o",
            exe,
        ],
        check=True,
    )
    kernel = ctypes.CDLL(str(exe.resolve()))
    kernel.sweep.argtypes = [ctypes.c_void_p] * 10 + [
        ctypes.c_int,
        ctypes.c_int64,
        ctypes.c_void_p,
    ]
    kernel.sweep.restype = ctypes.c_uint64
    kernel.sweep_linear.argtypes = kernel.sweep.argtypes + [ctypes.c_void_p]
    kernel.sweep_linear.restype = ctypes.c_uint64


@lru_cache(None)
def tiers():
    out = np.array([[angular(m, k) for k in range(9)] for m in (False, True)], np.int64)
    assert out.min() > 0 and out.max() < 200000
    return out


@lru_cache(None)
def angular(mark, k):
    # Coefficients of max|h| and range(h) in upper estimates on |S''|.
    w = Q(1092 if mark else 900, 1000)
    a, b = 1 - w * w / 2, Q(8432, 10000)
    low = Q((22 + 4 * k) if k else (18 if mark else 25), 100)
    z = max((1 - a * a) ** 2 / 2, w * w * (b * b - a))
    f = max(1 - 2 * a / (1 + b), 2 * b / (1 + a) - 1)
    v = 2 * b * w**2 / (1 + a) ** 2
    delta = max(Q(1), (1 + (b - a) / (1 - b)) / 2)
    r = (b - a) / (1 - b)
    return [
        int((1000 * ((1 + z / low**2) * e + t) / low).ceil())
        for e, t in [(f, v), (delta, r)]
    ]


def parts(graph, marks, F, h, B, turn, tol, windows=None, transfers=None):
    low, high = 900, 1078
    d, r, n = F.shape
    assert n == 28 and 1 <= d <= 24 and 1 <= r <= 27 and F.dtype == np.int32
    assert len(marks) > 0 and len(set(marks)) == len(marks) and np.all(graph[marks] < 0)
    assert h.shape == (28,) and B.shape == (4, P) and h.dtype == B.dtype == np.int64
    assert (
        max(map(abs, map(int, h))) <= A
        and 2 * int(np.ptp(h)) <= A
        and max(map(abs, map(int, B.ravel()))) <= 4 * A
    )
    knots = None
    if np.ndim(turn) == 2:
        assert (
            turn.shape == (P, 9)
            and turn.dtype == np.int64
            and turn.min() >= 0
            and turn.max() <= U // 4
        )
        knots = turn
        turn = 0
    if np.ndim(turn) == 0:
        assert type(turn) is int and 0 <= turn <= 8
        turn = np.full(P, turn * 4096, dtype=np.int64)
    assert (
        turn.shape == (P,)
        and turn.dtype == np.int64
        and turn.min() >= 0
        and turn.max() <= 8 * 4096
    )
    F = F.astype(np.int64)
    assert abs(F).max() <= 2 * S
    gram = F.transpose(0, 2, 1) @ F
    z = np.vstack([np.full(len(I), S * S, np.int64), -2 * gram[:, I, J]]).T.copy()
    base = -Q(int((F * F).sum()), S * S) - E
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

    if transfers is not None:
        assert knots is not None
        assert transfers.shape == (P, 9) and transfers.dtype == np.int64
        assert -U <= int(transfers.min()) <= int(transfers.max()) <= U
        j = np.arange(D + 1, dtype=np.int64)
        left = np.minimum(j // 256, 7)
        rem = j - left * 256
        knots0 = transfers[ids[sel]] * sg[sel, :, None]
        assert int(p.min()) >= -8 * U and int(p.max()) <= 8 * U
        p += ((256 - rem) * knots0[:, :, left] + rem * knots0[:, :, left + 1]) // 256
    assert num == 52 + 2 * len(marks) and num <= 208
    weight = -h[tri[sel]]
    base = (
        arb(base)
        + arb.pi() * (2 * int(h.sum()) + int(np.minimum(weight[:52], 0).sum())) / A
    )
    cur = np.r_[c, ce][tabmap]
    assert (3 * 1092 - 890) * 1000 < 8 * 560**2 and (
        1092 - 890
    ) * 1092**2 * 1000 < 8 * 560**4
    grid = extended_grid(low, high)
    out = np.empty(num, np.int64)
    turns = np.r_[np.zeros(52, np.int64), turn[eextra]]
    cuts = np.zeros((num, 3), np.int64)
    for edge, token in (windows or {}).items():
        assert 0 <= edge < P and graph[edge] < 0
        if type(token) is tuple:
            lo, hi = token
            assert type(lo) is type(hi) is int and 0 <= lo < hi <= D == 2048
            if (lo, hi) == (0, D):
                continue
            token = -hi if not lo else lo if hi == D else 4096 * lo + hi
        else:
            assert type(token) is int and 0 < abs(token) < D
        mask = ids[sel] == edge
        if edge in marks:
            mask[:52] = False
        cuts[mask] = token
    ptr = pointers(*grid, p, weight, pos, cur, tiers(), turns, cuts)
    if knots is None:
        leaves = kernel.sweep(*ptr, num, tol * U * U // 10**6, out.ctypes.data)
    else:
        kk = np.zeros((num, 9), np.int64)
        kk[52:] = knots[eextra]
        leaves = kernel.sweep_linear(
            *ptr, num, tol * U * U // 10**6, out.ctypes.data, kk.ctypes.data
        )
    return base, z, face, axis, ids, sg, out, leaves
