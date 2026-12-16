"""Numerical discovery for triangle.json. The proof checker needs no optimizer."""

import os

for a in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS"):
    os.environ[a] = "1"
import json
from pathlib import Path
from math import factorial
import multiprocessing as mp
import numpy as np
from scipy.special import eval_jacobi
import scipy.sparse as sp
import clarabel

HERE = Path(__file__).resolve().parent
U = 310.491543


def load():
    d = json.loads((HERE.parents[1] / "caps" / "certificate.json").read_text())
    return np.array(d["p"]) / d["scale"]


def deriv(l, m, x):
    if l < m:
        return x * 0.0
    return eval_jacobi(l - m, m, m, x) * (factorial(l + m) / factorial(l) / 2**m)


def keys(p, R):
    return [
        (l, k) for l in range(1, len(p)) if p[l] for k in range(-1, R) if l >= k + 1
    ]


def cross(t, h, l, k, j):
    b = 1 - h * h
    w = np.array([h, b])
    u = np.array([t, h * (1 - t) + 1j * np.sqrt(max(0, (1 - t) * (1 + t - 2 * h * h)))])
    A = [np.array([1.0]), w - h * u]

    def add(a, b):
        n = max(len(a), len(b))
        return np.pad(a, (0, n - len(a))) + np.pad(b, (0, n - len(b)))

    for i in range(2, k + 1):
        A.append(
            add(
                2 * np.convolve(A[1], A[i - 1]),
                b * np.convolve(add(np.convolve(u, u), np.array([-1.0])), A[i - 2]),
            )
        )
    return sum(
        factorial(j)
        / factorial(j - i)
        * A[k][i]
        * u[1] ** (j - i)
        * deriv(l, k + j - i, t)
        for i in range(min(j, k) + 1)
    ).real


def normgram(t, h, p, R):
    b = 1 - h * h

    def cost(l, k, j):
        if k < 0 and j < 0:
            return 1.0 / p[l]
        if k < 0 or j < 0:
            s = max(k, j)
            return 3 * b**s * deriv(l, s, h) / p[l]
        diag = (
            0
            if k != j
            else float(factorial(l + k) / factorial(l - k) / (2 if k else 1) * b**k)
        )
        return 3 * (diag + 2 * cross(t, h, l, k, j)) / p[l]

    K = keys(p, R)
    return np.array([[cost(l, k, j) if l == m else 0.0 for l, k in K] for m, j in K])


def normbasis(u, z, h, p, R):
    a = z - h * u
    b = 1 - h * h
    H = [np.ones(len(u)), a, 2 * a * a - b * (1 - u * u)]
    for i in range(3, R):
        H.append(2 * a * H[-1] - b * (1 - u * u) * H[-2])
    return np.stack(
        [deriv(l, 0, z) / 3 if k < 0 else H[k] * deriv(l, k, u) for l, k in keys(p, R)],
        axis=1,
    )


def run(t, h, p, R=3, n=27, iters=3, mind=0.562, verbose=False):
    L = 25
    d = np.sqrt(2 - 2 * t)
    G = normgram(t, h, p, R)
    D = len(G)
    d0 = np.sqrt(np.maximum(np.diag(G), 1.0e-6))
    vals, vecs = np.linalg.eigh(G / np.outer(d0, d0))
    C = vecs / np.sqrt(np.maximum(vals, 1.0e-8)) / d0[:, None]
    B0 = 3 / d + L * (L * p[0] - sum(p)) / 2 - U
    q = np.r_[np.zeros(D), -3 * h / d, -L * 3]
    P = sp.diags(np.r_[np.ones(D), 0, 0], format="csc")
    settings = clarabel.DefaultSettings()
    settings.verbose = False
    settings.tol_gap_abs = 1e-10
    settings.tol_gap_rel = 1e-10
    settings.tol_feas = 1e-10
    settings.max_threads = 1
    r = np.linspace(mind, 2, n)
    s = np.linspace(-1, h, n)
    X = np.stack(np.meshgrid(r, s)).reshape(2, -1).T
    for it in range(iters + 1):
        X = np.unique(X, axis=0)
        r, z = X.T
        u = 1 - r * r / 2
        V = 1 / r
        stat = (z - h * u) / r**3
        F = normbasis(u, z, h, p, R) @ C
        M = np.column_stack([-F, -stat, np.ones(len(r))])
        sol = clarabel.DefaultSolver(
            P, q, sp.csc_matrix(M), V, [clarabel.NonnegativeConeT(len(M))], settings
        ).solve()
        h0 = np.array(sol.x)
        lb = B0 - sol.obj_val
        if verbose:
            print(round(t, 6), it, len(X), lb, sol.status, h0[-2:], flush=True)
        if it == iters:
            break
        y = np.array(sol.z)
        I = np.argsort(y)[-50:]
        delta = np.stack(np.meshgrid(*[np.linspace(-1, 1, 5)] * 2)).reshape(2, -1).T
        X = np.vstack(
            [
                X[np.argsort(y)[-100:]],
                np.clip(
                    (X[I, None, :] + delta * 1.9 / n * 0.42**it).reshape(-1, 2),
                    [mind, -1],
                    [2, h],
                ),
            ]
        )
    return lb, C @ h0[:D], h0[-2:]


def gen(a):
    p = load()
    h = a / 1e4
    t = (3 * h * h - 1) / 2.0
    b, w, (c, m) = run(t, h, p, R=6, n=38, iters=7)
    print("model", h, b, c, m, np.max(abs(w)), np.linalg.norm(w), flush=True)
    return [a, *[round(float(z) * 1e16) for z in [c, m, *w]]]


if __name__ == "__main__":
    pts = list(range(8380, 8581, 20))
    with mp.Pool(1) as pool:
        rows = pool.map(gen, pts)
    Path("triangle.json").write_text(json.dumps(rows, indent=1) + "\n")
