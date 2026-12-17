"""Numerical design of a Delaunay vertex bound, exploratory."""

import os

for v in (
    "OPENBLAS_NUM_THREADS",
    "MKL_NUM_THREADS",
    "RAYON_NUM_THREADS",
    "OMP_NUM_THREADS",
):
    os.environ[v] = "1"
import numpy as np
from numpy.polynomial.legendre import legvander as LP, legmul, legval
import cvxpy as cp

U = 310.491543
M = 0.826 / np.sqrt(1 - 0.826**2)


def solve(r=0.605, n=1200, H=14, L=8, rest=0.87, d=3):
    R = np.sqrt(4 / r**2 - 1)
    m = R * np.cos(np.pi / d)
    h = m / np.sqrt(1 + m * m)
    a = np.arange(d) * 2 * np.pi / d
    A = np.r_[
        np.array([[0, 0, 1.0]]),
        np.c_[
            np.sqrt(1 - h * h) * np.cos(a),
            np.sqrt(1 - h * h) * np.sin(a),
            np.full(d, h),
        ],
    ]
    cap = LP(A @ A.T, L)
    Mv = cp.Variable(H + 1)
    e = cp.Variable(H)
    b = cp.Variable()
    g = np.linspace(0.562, 2, n)
    l = np.linspace(-1, 0.98, n)
    cons = [LP(1 - g**2 / 2, H) @ Mv <= 1 / g, Mv[1:] >= 0]
    pz = LP(1 - g**2 / 2, H)[:, 1:] @ e + 1 / g
    cons.append(pz[g >= rest] >= b)
    q = cp.Variable(L)
    cons.append(LP(l, L - 1) @ q >= 0)
    T = np.array(
        [np.pad(legmul([h, -1.0], u), (0, L - 1 - i)) for i, u in enumerate(np.eye(L))]
    ).T
    f = T @ q
    cost = 0
    for j in range(1, L + 1):
        Ht = np.array([[1.0, 0.0]] + [[0, 1.0]] * d)
        Q = Ht.T @ cap[:, :, j] @ Ht
        C = np.linalg.cholesky(Q + 1e-10 * np.eye(2)).T
        cost += cp.quad_over_lin(C @ cp.hstack((e[j - 1], f[j])), 2 * Mv[j])
    for j in range(L + 1, H + 1):
        cost += cp.quad_over_lin(e[j - 1], 2 * Mv[j])
    v = (
        (27 - d) * b
        + d * (1 / r + LP([1 - r * r / 2], H)[:, 1:] @ e)[0]
        - 27 * d * f[0]
    )
    obj = 351 * Mv[0] - 13.5 * cp.sum(Mv[1:]) - cost + v - U
    p = cp.Problem(cp.Maximize(obj), cons)
    result = p.solve(solver=cp.CLARABEL, max_threads=1)
    return result, (Mv.value, e.value, b.value, q.value)


def make(r=0.575, rest=0.794, H=15):
    v, (m, e, z, q) = solve(r, n=6700, H=H, L=8, rest=rest)
    print("r,L", r, v, "m", np.round(m[1:] * 1000, 3), flush=True)
    m[0] -= 2e-7
    m[m < 1e-7] = 0
    e[m[1:] == 0] = 0
    g = np.linspace(rest, 2, 50000)
    z = (1 / g + legval(1 - g * g / 2, np.r_[0, e])).min() - 2e-7
    q[0] += 2e-7 - legval(np.linspace(-1, 0.965, 50000), q).min()
    L = len(q)

    def mu(h):
        return np.expand_dims(h, -1) * np.r_[q, 0] + legmul([0, -1.0], q)

    def D(h):
        f = mu(h)
        return -27 * f[..., 0] - np.sum(
            f[..., 1:] * (e[:L] * LP(h, L)[..., 1:] + 0.5 * f[..., 1:]) / m[1 : L + 1],
            axis=-1,
        )

    l, u = 0.826, 0.96

    def W(h, k):
        t = np.linspace(0.36, 0.922, 10000)
        w = -legval(t, np.r_[0, mu(h)[1:] * mu(k)[1:] / m[1 : L + 1]])
        return w.min()

    A, B, C = W(l, l), W(u, u), W(l, u)
    δ = max(0, (A + B) / 2 - C) + 1e-6
    A -= δ
    B -= δ
    print("W", A, B, C, flush=True)
    cost0 = (
        351 * m[0]
        - 13.5 * m[1:].sum()
        - np.sum(e[m[1:] > 0] ** 2 / m[1:][m[1:] > 0]) / 2
        + 24 * z
        - U
    ) / 3
    g = np.linspace(0.562, 1.128, 10000)
    a = g / np.sqrt(4 - g * g)
    J = cost0 + 1 / g + legval(1 - g * g / 2, np.r_[0, e])
    hs = np.linspace(l, u, 10000)
    b = hs / np.sqrt(1 - hs**2)
    T = D(hs) + A + (hs - l) * (B - A) / (u - l)
    from scipy.optimize import minimize

    def test(par, verbose=False):
        p, k, c = par
        d1 = J + c * (-((p - a) ** 2) / k - 1)
        d2 = T + c * (2 * p * b - k * b * b)
        if verbose:
            print(
                "slack",
                d1.min() + d2.min(),
                "sums",
                d1.min(),
                d2.min(),
                "loc",
                g[d1.argmin()],
                hs[d2.argmin()],
                "par",
                par,
                flush=True,
            )
        return -d1.min() - d2.min()

    res = minimize(
        test,
        [0.62, 0.2, 0.4],
        method="Nelder-Mead",
        bounds=[(0.15, 1), (0.01, 0.6), (0.01, 2)],
        options={"maxiter": 600},
    )
    test(res.x, True)
    data = dict(m=m, e=np.r_[0, e], z=[z], q=q, w=[A, B], param=res.x)
    import json

    open("three.json", "w").write(
        json.dumps(
            {k: [int(round(1e12 * t)) for t in y] for k, y in data.items()}, indent=1
        )
        + "\n"
    )


if __name__ == "__main__":
    make()
