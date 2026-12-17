"""Rigorous upper bound on cofacial chords at a stationary 28-point competitor."""

import json
import sys
from math import factorial, isqrt
from pathlib import Path

from flint import fmpq as Q

D = Path(__file__).parent.resolve()
sys.path.insert(0, str(D.parent / "caps"))
from check import U, prove_lp, require
from height import fourier, free, load
from height_utils import ctx, h, t, table, w

cut = Q(1078, 1000)


def incidence(row1, row2, p, loss):
    scale = 10**23
    L, R = Q(row1[0], 10**6), Q(row2[0], 10**6)
    require(0 < L < R < 1)
    H = L + (R - L) * h
    B = 1 - H * H
    values = [
        (Q(u) + h * (v - u)) / scale for u, v in zip(row1[1:], row2[1:], strict=True)
    ]
    c, m = values[:2]
    m -= Q(loss, 10**6)
    keys = [(l, k) for l in range(1, len(p)) if p[l] for k in range(l + 1)]
    A = dict(zip(keys, values[2:], strict=True))
    r = Q(562, 1000) + Q(1438, 1000) * t
    u = 1 - r * r / 2
    z = -1 + (1 + H) * w

    def poly_free(row):
        W = sum((Q(row[3 + i], scale) * fourier(l, k)) for i, (l, k) in enumerate(keys))
        return W.compose(u, H, z)

    G = B * (1 - z * z) - (u - H * z) ** 2
    F = (
        r * r
        + c * (z - H * u)
        + r**3 * ((1 - h) * poly_free(row1) + h * poly_free(row2) - m)
    )
    count, _ = free(F, G)
    return L, R, H, B, c, m, A, count


def check(row1, row2, p, loss):
    L, R, H, B, c, m, A, count = incidence(row1, row2, p, loss)
    # d, the cofacial chord, is at most the section diameter.
    dmax = Q(isqrt(int(4 * (1 - L * L) * 10**12)) + 1, 10**6)
    require(dmax > cut and dmax * dmax > 4 * (1 - L * L))
    d = cut + (dmax - cut) * t
    C = [ctx.constant(1), B - d * d / 2]
    for k in range(2, 16):
        C.append(2 * C[1] * C[-1] - B * B * C[-2])
    cost = ctx.constant(0)
    for (l, k), v in A.items():
        norm = Q(factorial(l + k), factorial(l - k) * (2 if k else 1))
        cost += v * v * norm * (B**k + C[k]) / p[l]
    V = d * (13 * (26 * p[0] - sum(p)) - U + 52 * m - cost) + 1 + c * H
    require(V.degrees()[2] == 0 and table(V).min() > 0)
    print("slab", L, R, "free leaves", count, flush=True)


if __name__ == "__main__":
    rows = json.loads((D / "pair78.json").read_text())
    require(all(type(v) is int for row in rows for v in row))
    require(rows[0][0] == 838000 and 4 * (1 - Q(rows[-1][0], 10**6) ** 2) < cut**2)
    p = load()
    prove_lp(p)
    for l, r in zip(rows, rows[1:]):
        check(l, r, p, 35)
    print("PASS. Every cofacial chord is shorter than", cut)
