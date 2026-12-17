"""Rigorous angular replay using fixed point interval tables."""

from pathlib import Path
import math, ctypes, os, subprocess
from functools import lru_cache
import numpy as np
from flint import fmpz_mat, arb, ctx
from check import (
    HERE,
    Q,
    tab,
    types,
    I,
    J,
    N,
    P,
    interval_table,
    faces,
    curvature,
    leg,
    positive,
    X,
    require,
    E,
    S,
    A,
    end,
)

D = 2048
U = 2**28
M = 65536
WP = 2**48
ctx.prec = 96


@lru_cache(None)
def tables(width):
    # r_i = (560*D+(width-560)*i)/(1000*D), each cosine is t_i/H.
    H = 2 * 10**6 * D**2
    t = [H - (560 * D + (width - 560) * i) ** 2 for i in range(D + 1)]
    v = [math.isqrt(H**2 - x * x) for x in t]
    assert H < 2**44 and min(t) > 0 and max(t) < H
    C = [
        int(((arb(i - M) / M).acos() * U).lower().floor().unique_fmpz())
        for i in range(2 * M + 1)
    ]
    assert min(C) > -2 and max(C) < 4 * U
    return tuple(np.array(p, dtype=np.int64) for p in (t, v, C))


@lru_cache(None)
def angular_grid(d, width):
    t = [Q((560 * D + (width - 560) * i), 1000 * D) for i in range(D + 1)]
    H = [1 / (2 * r) for r in t]
    O = [[g(r) for r in t] for g in [leg(k) for k in range(1, d + 1)]]
    q = [r - Q(725, 1000) for r in t]
    return fmpz_mat(
        [
            [int((u * WP).floor()) for u in row]
            for row in [H, *O, q, [6 * y * y for y in q]]
        ]
    )


def setup(libdir):
    if not __debug__:
        raise SystemExit("Run without -O")
    target = Path(libdir) / "angles.so"
    subprocess.run(
        [
            os.environ.get("CXX", "g++"),
            "-O3",
            "-march=native",
            "-std=c++20",
            "-fPIC",
            "-shared",
            HERE / "angles.cpp",
            "-o",
            target,
        ],
        check=True,
    )
    lib = ctypes.CDLL(str(target))
    lib.lower.argtypes = [ctypes.c_void_p] * 6 + [
        ctypes.c_int64,
        ctypes.c_void_p,
        ctypes.c_int,
        ctypes.c_int,
    ]
    lib.lower.restype = ctypes.c_int64
    for width in (850, 870, 900, 920):
        curvature(width)
    return lib


def certify(
    lib,
    idx,
    F,
    h,
    B,
    windows,
    tol,
    pieces,
    labels=None,
    penalty=None,
    width=870,
    price=0,
    crossing=False,
):
    if labels is None:
        labels = types(idx)
    require(-2 not in labels)
    d, rank, n = F.shape
    require(n == N and d <= 24 and rank <= 27 and F.dtype == np.int32)
    F = F.astype(np.int64)
    require(int(abs(F).max()) <= 2 * S)
    Z = F.transpose(0, 2, 1) @ F
    z = np.vstack([np.full(len(I), S**2, dtype=np.int64), -2 * Z[:, I, J]]).T.copy()
    total = -Q(int((F * F).sum()), S * S)
    if penalty is not None:
        # Keep the new terms pairwise, with one rational constant.
        alpha, centers, denom = penalty
        require(
            0 < alpha <= Q(1, 20)
            and len(centers) == P
            and all(abs(x) <= denom for x in centers)
        )
        for e, numer in enumerate(centers):
            z[e, 1] += int((2 * alpha * numer * S * S / denom).floor())
            z[e, 2] += int((-2 * alpha * S * S / 3).floor())
        total -= alpha * (Q(P, 3) + Q(sum(x * x for x in centers), denom**2)) + Q(
            2 * P, S * S
        )
    step = 2**10
    charge = labels.copy()
    require(815 <= width <= 920 and 0 <= price <= 300)
    curvature(width)
    side = 1 - Q(width, 1000) ** 2 / 2
    for k in set(map(int, charge)):
        if k < 0:
            continue
        lo = Q(-1) if not k else 2 * k * side**2 / (1 + (k - 1) * end) - 1
        hi = 1 - Q(114 if not k else 90, 100) ** 2 / 2
        if crossing:
            # From the separate .903 exposure and .97/.90 crossed-pair proof.
            require(width <= 900)
            hi = 1 - Q(1140 if not k else 970 if k==1 else 903, 1000)**2 / 2
        W = z[charge == k]
        C = W // step
        require(int(np.abs(C).sum(1).max()) * 2 * tab < 2**63)
        b = C @ interval_table(lo, hi, pieces, d)
        v = step * (
            sum(map(int, b.min(1))) + int(np.minimum(C, 0).sum())
        ) - 2 * tab * int((W % step).sum())
        total += Q(v, tab * S * S)
    require(h.shape == (N,) and B.shape == (2, P) and h.dtype == B.dtype == np.int64)
    h = list(map(int, h))
    require(max(map(abs, h)) <= A and (max(h) - min(h)) * 2 <= A)
    total = arb(total) + 2 * arb.pi() * sum(h) / A
    inputs = []
    raw = []
    den = 2 * S * S * A
    for tri, ids, sg in faces(labels):
        weight = np.array(
            [(1 if h[j] <= 0 else -1) * ((abs(h[j]) * U) // A) for j in tri],
            dtype=np.int64,
        )
        total -= arb.pi() * sum(max(0, h[j]) for j in tri) / A
        bd = np.array([windows.get(e, (0, D)) for e in ids], dtype=np.int64)
        inputs.append((weight, bd))
        for e, sign in zip(ids, sg):
            R = sum(Q(int(z[e, l]), 2 * S * S) * leg(l) for l in range(1, d + 1))
            delta = X - Q(725, 1000)
            R += sign * (Q(int(B[0, e]), A) * delta + 6 * Q(int(B[1, e]), A) * delta**2)
            positive(
                (10 - R.derivative().derivative()) * X**3 - 1,
                Q(560, 1000),
                Q(width, 1000),
            )
            raw.append(
                [den]
                + [int(u) * A for u in z[e, 1:]]
                + [sign * int(u) * 2 * S * S for u in B[:, e]]
            )
    assert len(raw) == 156
    vals = fmpz_mat(raw) * angular_grid(d, width)
    denom = (WP // U) * den
    rows = []
    for a, b in zip(raw, vals.tolist()):
        err = sum(min(0, k) for k in a)
        rows.append([(int(z) + err) // denom for z in b])
    arr = np.array(rows, dtype=np.int64).reshape(52, 3, D + 1)
    leaves = 0
    for i, (w, box) in enumerate(inputs):
        n = ctypes.c_uint64()
        ptrs = [v.ctypes.data for v in (*tables(width), arr[i], w, box)]
        zmin = lib.lower(*ptrs, tol, ctypes.byref(n), width, price)
        total += Q(int(zmin), U * U)
        leaves += n.value
    print(f"{idx} margin {float(total - E)} leaves {leaves}", flush=True)
    return total - E
