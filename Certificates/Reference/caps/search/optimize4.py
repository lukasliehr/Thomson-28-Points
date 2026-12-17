"""Generate a candidate four-point inequality by optimization at a square."""

import json
from pathlib import Path

import clarabel
import numpy as np
import scipy.sparse as sp
from direct import U, deriv
from four import costmat, feat, ff


def load():
    data = json.loads(Path("certificate.json").read_text())
    return np.array(data["p"]) / data["scale"]


def optimize(d, p):
    dim = 3
    keys = ff(p, dim)
    N = len(keys)
    R = d / 2
    h = (1 - R * R) ** 0.5
    L = 12 * (24 * p[0] - sum(p)) - U
    f = (4 * 2**0.5 + 2) / d
    G = costmat(p, d, dim)
    D = np.sqrt(np.diag(G))
    # Tiny penalty on the nullspace of symmetric shifts.
    G = G / D[:, None] / D + np.eye(N) * 1e-8
    q = np.r_[np.zeros(N), -h * f, -96.0]
    P = sp.block_diag([G, np.zeros((2, 2))], format="csc")
    settings = clarabel.DefaultSettings()
    settings.verbose = False
    settings.max_threads = 1
    settings.tol_gap_abs = 1e-10
    settings.tol_gap_rel = 1e-10
    settings.tol_feas = 1e-10
    X = np.stack(
        np.meshgrid(np.linspace(0.562, 2, 130), np.linspace(-1, 1, 7)), 2
    ).reshape(-1, 2)
    rr = np.linspace(0.562, 2, 36001)
    tt = 1 - rr * rr / 2
    root = np.sqrt(1 - tt * tt)
    K = np.column_stack(
        [deriv(l, k, tt) * root**k / D[i] for i, (l, k) in enumerate(keys)]
    )
    for it in range(25):
        r = X[:, 0]
        t = 1 - r * r / 2
        v = np.sqrt(1 - t * t) * X[:, 1]
        A = np.c_[-feat(p, dim, t, h, R * v) / D, -R * v / r**3, np.ones(len(X))]
        so = clarabel.DefaultSolver(
            P, q, sp.csc_matrix(A), 1 / r, [clarabel.NonnegativeConeT(len(X))], settings
        ).solve()
        u = np.array(so.x)
        c = u[-2] * R
        m = u[-1]
        K0, K1, K2 = [
            K[:, j] @ u[:N][j] * R**k
            for k in range(3)
            for j in [np.array([b == k for a, b in keys])]
        ]
        A = 1 / rr + K0 - K2
        B = c * root / rr**3 + K1
        H = 2 * K2
        z = -np.sign(B)
        J = H > 0
        z[J] = np.clip(-B[J] / (2 * H[J]), -1, 1)
        V = A + B * z + H * z * z
        I = np.flatnonzero((V < np.r_[np.inf, V[:-1]]) & (V < np.r_[V[1:], np.inf]))
        print(
            "d",
            d,
            "iter",
            it,
            "bound",
            L + f - so.obj_val,
            "slack",
            V.min() - m,
            so.status,
            flush=True,
        )
        if V.min() > m - 1e-8:
            break
        X = np.unique(
            np.vstack([X[np.argsort(so.z)[-220:]], np.c_[rr[I], z[I]]]), axis=0
        )
    S = 10**14
    beta = np.zeros((16, 3), int)
    for i, (l, k) in enumerate(keys):
        beta[l, k] = int(round(S * u[i] / D[i] * R**k))
    return dict(
        beta=beta.tolist(), c=int(round(c * S)), m=int(round((V.min() - 3e-7) * S))
    )


if __name__ == "__main__":
    Path("jets.json").write_text(json.dumps(optimize(0.903, load()), indent=1) + "\n")
