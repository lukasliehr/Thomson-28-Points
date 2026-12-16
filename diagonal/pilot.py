"""Numerical loss for two adjacent triangles sharing a long edge."""

from pathlib import Path
import numpy as np
from numpy.polynomial.legendre import legval
from itertools import product, combinations_with_replacement
from scipy.optimize import minimize_scalar, linprog
import json, time, sys


def setup(name):
    d = json.loads(Path(name).read_text())
    h = np.r_[0, np.array(d["h"]) * 1e-12]
    l = np.array(d["lam"]) * 1e-12
    C = len(l)
    W = np.zeros((C, C, 3))
    weights = np.array(d["transfer"]).reshape(-1, 3) * 1e-12
    for k, (i, j) in enumerate(combinations_with_replacement(range(C), 2)):
        if i != j:
            W[i, j] = -weights[k]
            W[j, i] = weights[k]
    price = {
        t: z * 1e-10
        for t, z in zip(combinations_with_replacement(range(C * C), 3), d["face"])
    }
    return C, h, l, W, price


def get(s, d):
    return np.stack(np.meshgrid([d], s, s), axis=-1).reshape(-1, 3)


def loss(name, N=31):
    C, h, l, W, price = setup(name)
    start = time.time()
    a = np.unique(
        np.r_[
            np.linspace(0.562, 0.90, N), 0.65, 0.67, 0.68, 0.70, 0.71, 0.72, 0.74, 0.75
        ]
    )
    keys = list(combinations_with_replacement(range(C), 2))
    results = {}
    for d in np.arange(0.90, 1.0801, 0.01):
        X = get(a, d)
        A = X * X
        B = np.roll(A, -1, 1)
        Z = np.roll(A, 1, 1)
        ok = (
            4 * A[:, 1] * A[:, 2] - (A[:, 1] + A[:, 2] - d * d) ** 2
            >= A.prod(1) / 0.546**2
        )
        X = X[ok]
        A = A[ok]
        B = B[ok]
        Z = Z[ok]
        cc = (B + Z - A) / (2 * np.sqrt(B * Z))
        S = np.arcsin(cc / np.sqrt(1 - A / 4))
        ang = S.sum(1)[:, None] - S
        G = (1 / X - legval(1 - A * 0.5, h)).sum(1) / 2
        t = X - 0.75
        H = np.stack([t, t * t, t * t * t], axis=1)
        L = np.full((C, C, C, C, len(G)), 1.0e3)
        for i, j, x, y in product(range(C), repeat=4):
            for p, q in product(range(C), repeat=2):
                k = tuple(sorted((C * i + j, C * x + p, C * y + q)))
                z = (
                    G
                    - ang @ l[[i, x, y]]
                    - W[x, p] @ H[:, :, 1].T
                    - W[y, q] @ H[:, :, 2].T
                    - price[k]
                )
                L[i, j, x, y] = np.minimum(L[i, j, x, y], z)
        rr = []
        for i, j in keys:
            for x, y in keys:
                left = L[i, j, x, y]
                right = L[j, i, x, y]
                col = cc[:, 0]

                def fun(v):
                    return -np.min(left - v * col) - np.min(right - v * col)

                res = minimize_scalar(
                    fun, bounds=(0, 1.4), method="bounded", options={"xatol": 1.0e-10}
                )
                t = res.x if res.fun < fun(0) else 0
                rr.append((fun(t), i, j, x, y, t))
        results[round(d, 2)] = sorted(rr, reverse=True)
        print(
            round(d, 2),
            np.round(np.quantile([u[0] for u in rr], [0, 0.25, 0.5, 0.75, 1]), 5),
            max(rr),
            flush=True,
        )
    print("sec", time.time() - start)


if __name__ == "__main__":
    loss(*sys.argv[1:])
