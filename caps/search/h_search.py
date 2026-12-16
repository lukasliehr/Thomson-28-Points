"""Numerical three-point search using the certificate in the current directory."""

import os

for name in (
    "OMP_NUM_THREADS",
    "OPENBLAS_NUM_THREADS",
    "MKL_NUM_THREADS",
    "NUMEXPR_NUM_THREADS",
    "RAYON_NUM_THREADS",
):
    os.environ[name] = "1"
import json
from math import factorial, pi, sqrt
from pathlib import Path

import clarabel
import numpy as np
import scipy.sparse as sp
from scipy.special import lpmv

U = 310.491543
D = Path.cwd()


def load():
    data = json.loads((D / "certificate.json").read_text())
    return np.array(data["p"]) / data["scale"]


def coeffs(p):
    return [(l, k) for l in range(1, len(p)) if p[l] for k in range(0, l + 1)]


def feats(X, p):
    z, t = X.T
    return np.stack(
        [
            lpmv(k, l, z)
            * np.cos(k * t)
            * np.sqrt(factorial(l - k) / factorial(l + k) * (2 if k else 1))
            for l, k in coeffs(p)
        ],
        1,
    )


def sample(h, d=0.90, b=0.562, n=60, cap=False):
    a0 = 2 * np.arcsin(d / (2 * np.sqrt(1 - h * h)))
    b0 = 2 * np.arcsin(b / (2 * np.sqrt(1 - h * h)))
    if cap:
        a0 = b0
    grid = np.array(
        [
            (a0 + (2 * pi - 2 * a0 - b0) * i / n, a0 + (2 * pi - 2 * a0 - b0) * j / n)
            for i in range(n + 1)
            for j in range(i, n + 1 - i)
        ]
    )
    c = 2 * pi - grid.sum(1)
    D = np.c_[grid, c]
    if cap:
        D = D[np.max(D, axis=1) <= pi + 1e-8]
        D = np.vstack([D, [pi / 2, pi / 2, pi], [2 * pi / 3] * 3, [b0, pi - b0, pi]])
    ds = 2 * np.sqrt(1 - h * h) * np.sin(0.5 * D)
    return D, ds


def pnew(extra=0.0):
    p = load()
    p[9] = p[10] = extra
    p[0] -= 2 * extra
    return p


def ygrid(h, p, n=38, mind=0.562):
    r = np.linspace(mind, 2, n)
    u = 1 - 0.5 * r * r
    v0 = h * (1 - u)
    w0 = np.sqrt((1 - h * h) * (1 - u * u))
    zlo = h * u - w0
    zhi = h * u + np.minimum(v0, w0)
    a = np.linspace(0, 1, n)
    z = zlo[:, None] * (1 - a) + zhi[:, None] * a
    return np.c_[np.broadcast_to(r[:, None], z.shape).ravel(), z.ravel()]


def align(h, X):
    r, z = X.T
    u = 1 - 0.5 * r * r
    w0 = np.sqrt((1 - h * h) * (1 - u * u))
    zlo = h * u - w0
    zhi = np.minimum(h, h * u + w0)
    return np.c_[r, np.clip(z, zlo, zhi)]


def mat(X, h, p):
    r, z = X.T
    u = 1 - 0.5 * r * r
    angle = np.arccos(
        np.clip(
            (u - h * z) / np.sqrt((1 - h * h) * np.maximum(1.0e-16, 1 - z * z)), -1, 1
        )
    )
    F = feats(np.c_[z, angle], p)
    return np.column_stack([-F, -(z - h * u) / r**3, np.ones(len(r))]), 1 / r


def fit(
    h,
    d=0.9,
    b=0.562,
    n=34,
    its=6,
    verbose=False,
    cap=False,
    extra=0.0,
    reg=0.00004,
    p=None,
    refine=False,
):
    if p is None:
        p = pnew(extra)
    K = coeffs(p)
    N = len(K)
    A, R = sample(h, d, b, 90, cap)
    L0 = 12.5 * (25 * p[0] - sum(p)) - U
    z = np.array([k for l, k in K])
    metric = 1 / np.array([p[l] for l, k in K])
    H = (3 + 2 * np.cos(A[:, :, None] * z).sum(1)) * metric
    sides = (1 / R).sum(1)
    M = []
    cones = []
    V = []
    P = sp.diags(np.r_[reg * metric, 0, 0, 0], format="csc")
    q = np.r_[np.zeros(N + 1), -75, -1.0]
    settings = clarabel.DefaultSettings()
    settings.verbose = False
    settings.tol_gap_abs = 1.0e-10
    settings.tol_gap_rel = 1.0e-10
    settings.tol_feas = 1.0e-10
    settings.max_threads = 1
    settings.direct_solve_method = "qdldl"
    X0 = ygrid(h, p, n)
    X = X0.copy()
    if refine:
        Xd = ygrid(h, p, 136)
        Md, Vd = mat(Xd, h, p)
    seen = []
    it = 0
    while True:
        X = np.unique(X, axis=0)
        F, G = mat(X, h, p)
        F = np.c_[F, np.zeros(len(X))]
        while True:
            w = 0 if not seen else np.argmin(vals)
            if w not in seen:
                seen.append(w)
                # (1/2)|shift|^2 <= side*(1+ch)-t
                W = np.zeros((N + 2, N + 3))
                W[0, N] = W[1, N] = -sides[w] * h
                W[0, -1] = W[1, -1] = 1.0
                W[2:, :N] = np.diag(np.sqrt(2 * np.maximum(H[w], 0)))
                M.append(W)
                V.append(np.r_[sides[w] + 1, sides[w] - 1, np.zeros(N)])
                cones.append(clarabel.SecondOrderConeT(N + 2))
            sol = clarabel.DefaultSolver(
                P,
                q,
                sp.csc_matrix(np.vstack(M + [F])),
                np.hstack(V + [G]),
                cones + [clarabel.NonnegativeConeT(len(F))],
                settings,
            ).solve()
            x = np.array(sol.x)
            vals = sides * (1 + h * x[N]) - 0.5 * H @ (x[:N] ** 2)
            lb = L0 + 75 * x[N + 1] + min(vals)
            if verbose:
                print(
                    h,
                    it,
                    len(X),
                    len(seen),
                    lb,
                    sol.status,
                    x[N:],
                    min(vals) - x[-1],
                    R[np.argmin(vals)],
                    flush=True,
                )
            if min(vals) >= x[-1] - 1e-5 or np.argmin(vals) in seen or len(seen) >= 12:
                break
        if it == its:
            break
        y = np.array(sol.z)[-len(X) :]
        I = np.argsort(y)
        delta = np.stack(np.meshgrid(*[np.linspace(-1, 1, 5)] * 2)).reshape(2, -1).T
        new = align(
            h,
            np.clip(
                (X[I[-58:], None, :] + delta * 1.9 / n * 0.41**it).reshape(-1, 2),
                [0.562, -1],
                [2, h],
            ),
        )
        if refine:
            err = Md @ x[:-1] - Vd
            J = np.argsort(err)[-140:]
            X = np.vstack([X[I[-160:]], new, Xd[J], X0[::5]])
        else:
            X = np.vstack([X[I[-140:]], new, X0[::3]])
        it += 1
    return lb, x[N : N + 2], x[:N], p


def make_row(mode, j):
    h = j / 10**6
    d, b, cap = {
        "cap": (0.90, 0.562, True),
        "two": (0.90, 0.78, False),
        "one": (0.83, 0.90, False),
    }[mode]
    refine = cap and j >= 836000
    lb, cm, x, p = fit(
        h,
        d=d,
        b=b,
        cap=cap,
        n=35 if refine else 34,
        its=7 if refine else 6,
        refine=refine,
    )
    print(mode, h, lb, flush=True)
    gs = [
        (
            (-1) ** k
            * sqrt((2 if k else 1) * factorial(l - k) / factorial(l + k))
            / (1 - h * h) ** (0.5 * k)
        )
        for (l, k) in coeffs(p)
    ]
    return [j, *[round(1e23 * u) for u in [*cm, *x * gs]]]


if __name__ == "__main__":
    knots = [826000, 829000, 832000, 834000, 836000, 837000, 838000]
    rows = []
    for j in knots:
        rows.append(make_row("cap", j))
        (D / "support.json").write_text(json.dumps(rows, indent=1) + "\n")
