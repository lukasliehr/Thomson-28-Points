"""Optional two-mark search for common-contact certificates."""

import os

for k in [
    "OMP_NUM_THREADS",
    "OPENBLAS_NUM_THREADS",
    "MKL_NUM_THREADS",
    "NUMEXPR_NUM_THREADS",
    "RAYON_NUM_THREADS",
]:
    os.environ[k] = "1"
import json
from math import pi
from pathlib import Path

import clarabel
import numpy as np
import scipy.sparse as sp

ROOT = Path.cwd()
U = 310.491543
data = json.loads((ROOT / "certificate.json").read_text())
p0 = np.array(data["p"]) / data["scale"]


def options():
    s = clarabel.DefaultSettings()
    s.verbose = False
    s.tol_gap_abs = 1e-10
    s.tol_gap_rel = 1e-10
    s.tol_feas = 1e-10
    s.max_threads = 1
    return s


from direct import basis, gram


def opt(d, p=p0, R=4, n=30, its=4, a=None, b=0.97):
    t = 1 - d * d / 2
    G = gram(t, p, R)
    A = np.linalg.cholesky(G)
    C = np.linalg.inv(A.T)
    D = len(G)
    B = 1 / d + 13 * (26 * p[0] - sum(p)) - U
    counts = [1, 1, 24] if a else [2, 24]
    q = np.r_[np.zeros(D), -(1 + t) / d, -np.array(counts)]
    P = sp.diags(np.r_[np.ones(D), np.zeros(1 + len(counts))], format="csc")
    settings = options()
    windows = np.array([[0.562, 2, 0.9, 2, 0], [0.562, 2, b, 2, 1]])
    if a:
        windows = np.array([[0.562, 2, v, 2, i] for i, v in enumerate([0.90, a, b])])
    elif a == 0:
        windows = np.vstack([windows, [0.95, 2, 1.05, 2, 1]])
    arr = 0.5 - 0.5 * np.cos(np.linspace(0, pi, n))
    X0 = np.vstack(
        [
            np.stack(np.meshgrid(u + (v - u) * arr, p + (q - p) * arr, [j]))
            .reshape(3, -1)
            .T
            for j, (u, v, p, q, _) in enumerate(windows)
        ]
    )
    X = X0.copy()
    for it in range(its + 1):
        X = np.unique(X, axis=0)
        rr, ss, idx = X.T
        good = rr <= ss + 1.0e-9
        r = rr[good]
        s = ss[good]
        j = idx[good].astype(int)
        u = 1 - r * r / 2
        v = 1 - s * s / 2
        F = basis(t, u, v, p, R) @ C
        stat = (v - t * u) / r**3 + (u - t * v) / s**3
        M = np.c_[-F, -stat, np.eye(len(counts))[windows[j, 4].astype(int)]]
        sol = clarabel.DefaultSolver(
            P,
            q,
            sp.csc_matrix(M),
            1 / r + 1 / s,
            [clarabel.NonnegativeConeT(len(M))],
            settings,
        ).solve()
        h = np.asarray(sol.x)
        lb = B - sol.obj_val
        if it == its:
            break
        W = np.asarray(sol.z)
        I = np.argsort(W)
        X = X[good]
        delta = (
            np.stack(np.meshgrid(*[np.linspace(-1, 1, 5)] * 2, [0])).reshape(3, -1).T
        )
        new = (X[I[-64:], None, :] + delta * 1.9 / n * 0.41**it).reshape(-1, 3)
        rows = windows[new[:, 2].astype(int)]
        new[:, 0] = np.clip(new[:, 0], rows[:, 0], rows[:, 1])
        new[:, 1] = np.clip(new[:, 1], rows[:, 2], rows[:, 3])
        X = np.vstack([X[I[-160:]], new, X0])
    return lb, h[D:], C @ h[:D]


def gen(a):
    d, b = a
    lb, cm, x = opt(
        d / 1000,
        b=b / 1000,
        n=32 if d in [876, 1140] else 22,
        its=6 if d in [876, 1140] else 4,
    )
    print(d, b, lb, cm, flush=True)
    row = [d, round(cm[0] * 1.0e14), [round(w * 1.0e14) for w in x]]
    return row


if __name__ == "__main__":
    L = [
        (876, 900, 900, 48),
        (900, 955, 900, 20),
        (955, 990, 900, 18),
        (990, 1030, 900, 18),
        (1030, 1085, 944, 16),
        (1085, 1120, 960, 20),
        (1120, 1130, 971, 24),
        (1130, 1140, 974, 32),
    ]
    rows = [[b, n, gen((lo, b)), gen((hi, b))] for lo, hi, b, n in L]
    Path("gap.json").write_text(json.dumps(rows, indent=1) + "\n")
