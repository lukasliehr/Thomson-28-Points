"""Optional numerical search for marked-pair inequalities. No proof depends on these solves."""

import math
from math import factorial

import clarabel
import numpy as np
import scipy.sparse as sp
from scipy.special import eval_jacobi

U = 310.491543


def deriv(l, m, x):
    """The m-th derivative of P_l at x."""
    if l < m:
        return x * 0.0
    return eval_jacobi(l - m, m, m, x) * (factorial(l + m) / factorial(l) / 2**m)


def coeffs(p, R=3):
    """Indices used to serialize the shift vector."""
    return [
        (l, k)
        for l in range(1, len(p))
        if p[l] > 0
        for k in range(min(l + 1, R))
        if l >= 2 * k
    ]


def basis(t, u, v, p, R=3):
    T = 1 - t * t

    def parts(u, v):
        w = v - t * u
        A = [1, w, 2 * w * w - T * (1 - u * u), 4 * w**3 - 3 * w * T * (1 - u * u)]
        return np.stack([A[k] * deriv(l, k, u) for l, k in coeffs(p, R)], axis=1)

    return parts(u, v) + parts(v, u)


def gram(t, p, R=3):
    """Twice the shift cost as a symmetric matrix at a fixed pair product."""
    cs = coeffs(p, R)

    def cost(l, k, j):
        T = 1 - t * t
        u = np.array(t)
        v1 = 1.0 - t * u
        A = [1.0, v1, 2 * v1 * v1 - T * T, 4 * v1**3 - 3 * v1 * T * T]
        B = [
            0.0,
            -t,
            -4 * t * v1 + 2 * T * t,
            -12 * t * v1**2 + 3 * t * T * T + 6 * T * t * v1,
        ]
        C = [0.0, 0.0, 4 * t * t + 2 * T, 24 * t * t * v1 - 12 * t * t * T + 6 * T * v1]
        D = [0.0, 0.0, 0.0, -24 * t**3 - 18 * T * t]
        X = [A, B, C, D]
        cr = (
            sum(
                math.comb(j, i) * X[i][k] * deriv(l, k + j - i, t) for i in range(j + 1)
            )
            * T**j
        )
        diag = (
            factorial(l + k) / factorial(l - k) / (2 if k else 1) * T**k
            if k == j
            else 0.0
        )
        return 2 * (diag + cr)

    return np.array(
        [[cost(l, k, j) / p[l] if l == m else 0.0 for l, k in cs] for m, j in cs]
    )


def fixed(
    d,
    p,
    R=3,
    n=35,
    iters=3,
    mind=None,
    common=None,
    rel=0.0,
    full=False,
    verbose=False,
    keep_mesh=True,
):
    """Optimize the shift and force multiplier, refining a grid of third points."""
    mind = d if mind is None else mind
    common = mind if common is None else common
    t = 1 - d * d / 2
    L = 26
    G = gram(t, p, R)
    A = np.linalg.cholesky(G)
    C = np.linalg.inv(A.T)
    D = len(G)
    B0 = 1 / d + L * (L * p[0] - sum(p)) / 2
    q = np.r_[np.zeros(D), -(1 + t) / d, -L]
    P = sp.diags(np.r_[np.ones(D), 0, 0], format="csc")
    settings = clarabel.DefaultSettings()
    settings.verbose = False
    settings.tol_gap_abs = 1e-10
    settings.tol_gap_rel = 1e-10
    settings.tol_feas = 1e-10
    settings.max_threads = 1
    r = np.linspace(mind, 2, n)
    s = np.linspace(common, 2, n)
    r, s = np.meshgrid(r, s)
    r = r.ravel()
    s = s.ravel()
    if keep_mesh:
        r = np.r_[r, s]
        s = np.r_[s, s]
        rg = r
        sg = s
    else:
        rg = sg = np.array([])
    for it in range(iters + 1):
        u = 1 - r * r / 2
        v = 1 - s * s / 2
        if full:
            I = r <= s
            r = r[I]
            s = s[I]
        else:
            I = r <= s
            r = r[I]
            s = s[I]
            u = u[I]
            vmax = t * u + np.sqrt((1 - t * t) * (1 - u * u)) + rel
            vmin = t * u - np.sqrt((1 - t * t) * (1 - u * u)) - rel
            s = np.maximum(
                np.maximum(r, common),
                np.minimum(
                    np.maximum(s, np.sqrt(np.maximum(0.0, 2 - 2 * vmax))),
                    np.sqrt(np.minimum(4.0, 2 - 2 * vmin)),
                ),
            )
            I = (1 - s * s / 2) >= vmin - 1e-12
            r = r[I]
            s = s[I]
        r, s = np.unique(np.array([r, s]), axis=1)
        u = 1 - r * r / 2
        v = 1 - s * s / 2
        V = 1 / r + 1 / s
        H = (v - t * u) / r**3 + (u - t * v) / s**3
        F = basis(t, u, v, p, R) @ C
        A = np.column_stack([-F, -H, np.ones(len(F))])
        cone = [clarabel.NonnegativeConeT(A.shape[0])]
        so = clarabel.DefaultSolver(P, q, sp.csc_matrix(A), V, cone, settings).solve()
        h = np.array(so.x)
        lb = B0 - so.obj_val
        if verbose:
            print(d, R, it, len(F), lb, lb - U, so.status, "c", h[-2], flush=True)
        if it == iters:
            break
        J = np.array(so.z) > 1e-4
        u = r[J]
        v = s[J]
        uu, aa = np.meshgrid(
            np.linspace(-1, 1, 7) * 1.6 / n * 3 ** (-it),
            np.linspace(-1, 1, 7) * 1.6 / n * 3 ** (-it),
        )
        uu = (u[:, None] + uu.ravel()).ravel()
        aa = (v[:, None] + aa.ravel()).ravel()
        aa = np.clip(aa, common, 2)
        uu = np.clip(uu, mind, 2)
        IJ = np.argsort(np.asarray(so.z))[-150:]
        r = np.r_[r[IJ], uu, rg]
        s = np.r_[s[IJ], aa, sg]
    return lb, C @ h[:-2], h[-2]
