"""Numerical dual search for a separating quadrilateral. Not proof."""

import os

for v in (
    "OPENBLAS_NUM_THREADS",
    "MKL_NUM_THREADS",
    "OMP_NUM_THREADS",
    "RAYON_NUM_THREADS",
):
    os.environ[v] = "1"
import numpy as np
from scipy.optimize import linprog
from numpy.polynomial.legendre import legvander as LP
import itertools, time

U = 310.491543


def mesh(h=0.014, deg=13, base=False):
    d = np.unique(
        np.r_[0.562, np.arange(0.57, 1.092, h), 1.092, 0.72 + np.arange(10) * 0.05]
    )
    if base:
        d = np.arange(0.562, 1.093, h)
    a = np.array(list(itertools.combinations_with_replacement(d, 3)))
    x, y, z = a.T
    f = (x * x + y * y - z * z) ** 2 - 4 * x * x * y * y * (1 - z * z / (4 * 0.546**2))
    a = a[f <= 0]
    x, y, z = a.T
    fac = (
        0.546 * np.sqrt(4 * x * x * y * y - (x * x + y * y - z * z) ** 2) / (x * y * z)
    )
    b = a * fac[:, None]
    if not base:
        a = np.vstack([a, b[(fac < 1.055) & (b[:, 2] <= 1.092)]])
    A = a * a
    B = np.roll(A, 1, 1)
    C = np.roll(A, 2, 1)
    K = (B + C - A) / (2 * np.sqrt(B * C))
    S = np.arcsin((B + C - A) / np.sqrt((4 - A) * B * C))
    b = S.sum(axis=1) - np.pi / 2
    P = np.arcsin(A / (4 - A)) / 2
    F = 0.5 * (1 / a).sum(axis=1)
    G = 0.5 * LP(1 - A / 2, deg)[:, :, 1:].sum(axis=1)
    return a, S, b, K, P, F, G


def run(g, k, verbose=False):
    a, S, b, K, P, F, G = g
    d = np.linspace(0.87, 2, 1501)
    L = G.shape[1]
    knots = np.arange(0.80, 1.251, 0.08)
    w = np.maximum(0, 1 - np.abs(a[:, :, None] - knots) / 0.08)
    Z = K[:, :, None] * w
    t = len(knots)
    # types in/no boundary, out/no boundary, in/with boundary, out/with boundary
    # energy - prices >= c_type + lambda*area + mu*(P/2 - area if inside) + positive Delaunay + price transfer
    # mu positive. P = half psi
    # constants c_non,c_in,c_out,c_inb,c_outb, lambda total, mu sector, splines in,out,boundary, transfer
    n = L + 7 + 4 * t
    m = 2 * k + 2
    ref = np.r_[
        -14 * np.ones(L), 300, m - 4, 52 - m - 4, 4, 4, 2 * np.pi, 0, np.zeros(4 * t)
    ]
    V = np.zeros((len(d), n))
    V[:, :L] = LP(1 - d * d / 2, L)[:, 1:]
    V[:, L] = 1
    bounds = (
        [(0, 3)] * L
        + [(-5, 5)] * 6
        + [(0, 3)] * (1 + 3 * t)
        + [(-5, 5)] * t
    )

    def select(i, j):
        inside = i % 2 == 0
        g = i // 2
        k = L + 7
        mat = np.zeros((len(j), n))
        mat[:, :L] = G[j]
        mat[:, L + 1 + i] = 1
        mat[:, L + 5] = b[j]
        mat[:, L + 6] = -b[j] * inside
        x = k + t * (i % 2)
        mat[:, x : x + t] = Z[j].sum(axis=1)
        if g:
            mat[:, L + 6] += P[j, g - 1] / 2
            mat[:, x : x + t] -= Z[j, g - 1]
            mat[:, k + 2 * t : k + 3 * t] = Z[j, g - 1]
            mat[:, k + 3 * t :] = w[j, g - 1] * (1 if inside else -1)
        return mat

    def cuts(x):
        h = G @ x[:L] - F + b * x[L + 5]
        u = x[L + 6]
        q = x[L + 7 :].reshape(4, t)
        for i in range(2):
            z = h + x[L + 1 + i] - (1 - i) * b * u + (Z @ q[i]).sum(axis=1)
            yield (i, z)
            dd = P * u / 2 + Z @ (q[2] - q[i]) + (w @ q[3]) * (1 - 2 * i)
            for k in range(3):
                yield (2 + 2 * k + i, z - x[L + 1 + i] + x[L + 3 + i] + dd[:, k])

    def rows(i, J):
        if i < 4:
            return select(i, J)
        v = select(i % 2 + 2, J)
        k = (i - 2) // 2
        idx = L + 7 + t * (i % 2)
        v[:, L + 6] += (P[J, k] - P[J, 0]) / 2
        v[:, idx : idx + t] += Z[J, 0] - Z[J, k]
        v[:, L + 7 + 2 * t : L + 7 + 3 * t] = Z[J, k]
        v[:, L + 7 + 3 * t :] = w[J, k] * (1 - 2 * (i % 2))
        return v

    dsu = 1 / d
    A = V
    rhs = dsu
    J = np.arange(0, len(F), max(1, len(F) // 75))
    for i in range(8):
        A = np.vstack([A, rows(i, J)])
        rhs = np.r_[rhs, F[J]]
    for it in range(36):
        res = linprog(-ref, A_ub=A, b_ub=rhs, bounds=bounds, method="highs")
        if not res.success:
            print(res.message)
            return
        x = res.x
        keep = res.ineqlin.marginals <= 1e-8
        keep[: len(d) + len(J) * 8] = True
        A = A[keep]
        rhs = rhs[keep]
        err = np.zeros(4)
        for i, z in cuts(x):
            p = min(i, i % 2 + 2)
            err[p] = max(err[p], z.max())
            inds = np.flatnonzero(z > 1e-8)
            if len(inds) > 15:
                inds = inds[np.argsort(-z[inds])[:15]]
            if len(inds):
                A = np.vstack([A, rows(i, inds)])
                rhs = np.r_[rhs, F[inds]]
        loss = ref[L + 1 : L + 5] @ err
        if loss < 1e-6:
            break
    print(
        "k", k, "it", it, "dg", -res.fun - U, "loss", loss, "mu", x[L + 6], flush=True
    )
    if verbose:
        print(x.round(6))
        for i, z in cuts(x):
            if z.max() < -1e-5:
                continue
            print(i, a[z.argmax()], z.max())
    return x
