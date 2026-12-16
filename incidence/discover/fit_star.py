"""Find a common certificate for whole ranges of degree and spoke counts."""

import os

for name in [
    "OPENBLAS_NUM_THREADS",
    "MKL_NUM_THREADS",
    "NUMEXPR_NUM_THREADS",
    "OMP_NUM_THREADS",
    "RAYON_NUM_THREADS",
]:
    os.environ[name] = "1"
import numpy as np
from numpy.polynomial.legendre import legvander
import cvxpy as cp
from pathlib import Path
import json, time
from math import pi, isfinite

LO, CUT, HI, H0 = 0.562, 0.90, 1.092, 0.838
U = 310.491543
S = 10**11
ij = [(i, j) for j in range(4) for i in range(j + 1)]


def geom(C):
    p, q, z = C.T
    x, y, w = 1 - p * p / 2, 1 - q * q / 2, 1 - z * z / 2
    D = 1 + 2 * x * y * w - x * x - y * y - w * w
    return (D > 0.22**2) & (
        D >= (H0**2 / (4 * (1 - H0**2))) * p * p * q * q * z * z - 1.0e-10
    )


def box(j):
    return np.array([CUT if j == 2 else LO, CUT if j else LO, LO]), np.array(
        [HI if j == 2 else CUT, HI if j else CUT, HI]
    )


def grid(j, n):
    r, s = box(j)
    C = (
        np.stack(np.meshgrid(*[np.linspace(u, v, n) for u, v in zip(r, s)]))
        .reshape(3, -1)
        .T
    )
    return C[geom(C)]


def alpha(C, j):
    p, q, z = C.T
    x, y, w = 1 - p * p / 2, 1 - q * q / 2, 1 - z * z / 2
    a = np.arccos(np.clip((w - x * y) / np.sqrt((1 - x * x) * (1 - y * y)), -1, 1))

    def poly(r):
        t = (r - CUT) / (HI - CUT)
        return np.stack([(1 - t) ** 2, 2 * t * (1 - t), t * t], axis=1)

    return a, (
        (j == 2) * poly(p) * ((p * p - q * q - z * z) / (q * z))[:, None]
        + (j >= 1) * poly(q) * ((q * q - p * p - z * z) / (p * z))[:, None]
    )


def quant(x):
    return np.rint(np.asarray(x) * S).astype("int64").tolist()


def cases(d):
    for k in range(d + 1):
        for e in sorted(set([max(0, 2 * k - d), k if k == d else max(k - 1, 0)])):
            yield d, k, e


def solve(cases, D=15, n=25, iters=24, verbose=True):
    start = time.time()
    H = cp.Variable((D, 10))
    a = cp.Variable(3)
    B = cp.Variable(6)
    g = cp.Variable(nonneg=True)
    m = cp.Variable()
    lam = cp.Variable(3, nonneg=True)
    E = cp.Variable()

    def Q(i, j):
        return H[:, ij.index(tuple(sorted((i, j))))]

    def LP(x):
        return legvander(1 - x * x / 2, D)[:, 1:]

    con = [g <= 0.8, lam <= 0.35]
    for d, k, e in cases:
        N = [d - k, k, 27 - d, 1]
        pairnums = np.array(
            [N[i] * (N[j] - (i == j)) / (1 + (i == j)) for i, j in ij[:6]]
        )
        edgecounts = np.array([d - 2 * k + e, 2 * (k - e), e])
        con.append(
            E
            <= pairnums @ B
            - 0.5 * sum(N[i] * cp.sum(Q(i, i)) for i in range(4))
            + N[2] * m
            + edgecounts @ a
            - 2 * pi * g
        )
    for i in range(D):
        con.append(cp.bmat([[Q(a1, b1)[i] for a1 in range(4)] for b1 in range(4)]) >> 0)
    for j in range(6):
        r = np.linspace(LO if j >= 3 else CUT, 2, 900)
        con.append(1 / r - LP(r) @ H[:, j] >= B[j])
    t = np.linspace(CUT, 2, 900)
    con.append(1 / t - LP(t) @ Q(2, 3) >= m)

    def form(j, C, prim=False):
        P = lambda x: x.value if prim else x
        p, q, z = C.T
        aa, beta = alpha(C, j)
        return (
            (
                1 / p
                - LP(p) @ P(Q(int(j == 2), 3))
                + 1 / q
                - LP(q) @ P(Q(int(j >= 1), 3))
            )
            * 0.5
            + 1 / z
            - LP(z) @ P(H)[:, j]
            - P(B)[j]
            + beta @ P(lam)
            + aa * P(g)
            - P(a)[j]
        )

    arrays = {j: grid(j, 7) for j in range(3)}
    best = -1e30
    for step in range(iters + 1):
        cs = con + [form(j, arrays[j]) >= 0 for j in range(3)]
        sol = cp.Problem(cp.Maximize(E), cs)
        result = sol.solve(
            solver="CLARABEL", tol_gap_abs=1e-9, tol_gap_rel=1e-9, max_threads=1
        )
        if not isfinite(result):
            raise ValueError("failed")
        coeff = np.array(H.value)
        factors = []
        for row in coeff:
            M = np.array(
                [
                    [row[ij.index(tuple(sorted((i, j))))] for j in range(4)]
                    for i in range(4)
                ]
            )
            eig, V = np.linalg.eigh(M)
            W = np.sqrt(np.clip(eig, 0, None))[:, None] * V.T
            factors.append(quant(W))
        margins = np.zeros(3)
        for j in range(3):
            vec = grid(j, n)
            r, s = box(j)
            batches = []
            for depth in range(5):
                v = form(j, vec, True)
                sel = np.argsort(v)[:16]
                batches.append(vec[sel[:7]])
                margins[j] = min(margins[j], v.min())
                dd = (
                    np.stack(np.meshgrid(*[np.linspace(-1, 1, 5)] * 3)).reshape(3, -1).T
                )
                vec = np.clip(
                    (vec[sel, None, :] + dd * (s - r) * 0.4**depth / (n - 1)).reshape(
                        -1, 3
                    ),
                    r,
                    s,
                )
                vec = vec[geom(vec)]
            arrays[j] = np.unique(np.vstack([arrays[j], *batches]), axis=0)
        lb = result - U + max(d for d, k, e in cases) * margins.min()
        if verbose:
            print(
                cases[0],
                cases[-1],
                step,
                round(result - U, 6),
                round(lb, 6),
                round(time.time() - start, 2),
                flush=True,
            )
        if lb > best:
            best = lb
            data = dict(
                F=factors,
                B=quant(B.value),
                A=quant(a.value + margins),
                params=quant([m.value, g.value]),
                lam=quant(lam.value),
            )
        if lb > 0.032 or result - U < -0.005 or result - U - lb < 0.00015:
            break
    return data


if __name__ == "__main__":
    for lo, hi, d, t in [(0, 13, 9, 13), (0, 1, 8, 8)]:
        C = [c for j in range(d, t + 1) for c in cases(j) if lo <= c[1] <= hi]
        data = solve(C, n=22)
        Path(f"star{d}.json").write_text(json.dumps(data))
