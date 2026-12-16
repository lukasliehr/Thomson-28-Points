"""Optional discovery of the compressed quartic proofs. Run in a scratch directory."""

import time
from pathlib import Path

import numpy as np
import scipy.linalg as la

ROOT = Path(__file__).resolve().parent
X = np.loadtxt(ROOT / "candidate.txt")
N, M = len(X), X.size
I, J = np.triu_indices(N, k=1)
L = len(I)


def Hbuild(X=X):
    C = X @ X.T
    r = (2 - 2 * C[I, J]) ** 0.5
    axes = np.eye(M).reshape(N, 3, -1)
    rot = np.cross(X[:, :, None], axes, axis=1).sum(axis=0)
    radial = np.einsum("ij,ijk->ik", X, axes)
    ed = axes[I] - axes[J]
    q = np.einsum("ij,ijk->ik", X[I] - X[J], ed)
    S = np.zeros((N, N))
    S[I, J] = S[J, I] = r**-3
    S -= np.diag((S * C).sum(axis=1))
    H = np.kron(S, np.eye(3)) + q.T @ ((3 * r**-5)[:, None] * q)
    return locals()


def baseS(f, radius, theta, abc):
    a, b, c4 = abc[:3]
    powk = 0.5
    kappa, r, u, w, V, raw, eu, z, g, sq, alpha = [
        f[key]
        for key in ("kappa", "r", "u", "w", "V", "raw", "eu", "z", "g", "sq", "alpha")
    ]
    M = len(eu)
    v = V[:, z, g] * sq
    p = u[:, z, g] * sq
    h = w[:, z, g] * sq
    a, b, c4 = [np.broadcast_to(z0, (len(I),)) for z0 in (a, b, c4)]
    erg = eu**powk
    C = (
        raw[:, z, g]
        * sq
        / np.sqrt(eu)[:, None]
        * erg[:, None]
        / (erg[:, None] + erg[z] + erg[g])
    )
    D = np.vstack([h, p, v])
    R = np.vstack(
        [
            -h * (kappa / 8),
            ((a - 0.25 * alpha * r**5)[:, None] * p - 0.5 * b[:, None] * v)
            / r[:, None] ** 5,
            (c4[:, None] * v - 0.5 * b[:, None] * p) / r[:, None] ** 5,
        ]
    )
    B = D.T @ R
    if f["eta"]:
        au, av = abc[3:]
        extra = (h[I] + h[J]).T @ (
            (-f["gamma"] / r**3)[:, None] * (au[:, None] * p + av[:, None] * v)
        )
        B += (extra + extra.T) / 2
    S = np.block(
        [
            [(0.5 - theta) * np.eye(M), 0.5 * radius * C],
            [0.5 * radius * C.T, theta * np.eye(B.shape[0]) + radius**2 * B],
        ]
    )
    return S


def project(R, ids):
    k, ix, iy, weights, den = ids
    val = R[ix, iy]
    val -= np.bincount(k, weights=weights * val)[k] * den
    R[ix, iy] = R[iy, ix] = val
    return R


def eigmin(S, slack):
    s, v = la.eigh(
        S, subset_by_value=(-np.inf, slack), overwrite_a=True, check_finite=False
    )
    return s, v


def symbasis(X, H):
    # Decompose under the commuting half-turns.
    ops = []
    for s in [[1, -1, -1], [-1, 1, -1]]:
        p = np.argmax((X * s) @ X.T, axis=1)
        assert np.max(abs(X[p] - X * s)) < 1e-12
        ops.append(np.kron(np.eye(len(X))[p], np.diag(s)))
    columns = []
    signs = []
    eigs = []
    for c in range(4):
        b = sum((1 if (c >> k) & 1 else -1) * u for k, u in enumerate(ops))
        l, y = np.linalg.eigh(b)
        z = y[:, l > 1]
        el, Q = np.linalg.eigh(z.T @ H @ z)
        columns.append(z @ Q)
        eigs.extend(el)
        signs.extend([c ^ 3] * len(el))
    F = np.column_stack(columns)
    assert np.max(abs(F.T @ H @ F - np.diag(eigs))) < 1e-11
    return F, np.array(eigs), np.array(signs)


def symfirst(eta=0.0):
    data = Hbuild()
    kappa, ke = 24, 20
    alpha = 0.0
    tau = (1 - 3 * eta) / (1 - 2 * eta)
    gamma = eta / (4 * (1 - 2 * eta))
    H = data["H"].copy()
    ra = data["radial"]
    rt = data["rot"]
    q = data["q"]
    H += kappa * ra.T @ ra + rt.T @ rt
    F, eu, signs = symbasis(data["X"], H)
    q = q @ F
    ed = data["ed"] @ F
    axes = data["axes"] @ F
    r = data["r"]
    u = ed.transpose(0, 2, 1) @ ed
    w = axes.transpose(0, 2, 1) @ axes
    V = np.einsum("ij,ik->ijk", q, q) / r[:, None, None] ** 2
    raw = (
        q.T
        @ (
            (1.5 / r**5 - alpha)[:, None] * u.reshape(L, -1)
            - (2.5 / r**5)[:, None] * V.reshape(L, -1)
        )
    ).reshape(M, M, M)
    raw *= tau
    if eta:
        raw += (q.T @ ((gamma / r**3)[:, None] * (w[I] + w[J]).reshape(L, -1))).reshape(
            M, M, M
        )
    raw += 0.5 * ke * ((ra @ F).T @ w.reshape(N, -1)).reshape(M, M, M)
    raw = raw + raw.transpose(1, 2, 0) + raw.transpose(2, 0, 1)
    z, g = np.triu_indices(M)
    sq = np.sqrt((2 + 2 * (g != z)) / (eu[g] + eu[z]))
    return locals()


def blocks(f):
    v = f["signs"]
    signs = np.r_[v, v[f["z"]] ^ v[f["g"]]]
    return [(np.flatnonzero(signs == k), None) for k in range(4)]


def aid(f, inds):
    M = len(f["eu"])
    z = f["z"]
    g = f["g"]
    weight = np.r_[
        np.sqrt(f["eu"]),
        np.sqrt((1 + (g != z).astype(int)) * (f["eu"][z] + f["eu"][g]) * 0.5),
    ]
    i = np.r_[np.arange(M), z]
    j = np.r_[M + np.zeros(M, dtype=int), g]
    ix, iy = np.hstack([kk[np.array(np.tril_indices(len(kk)))] for kk, w in inds])
    ix = ix.astype("int32")
    iy = iy.astype("int32")
    A = np.stack([i[ix], j[ix], i[iy], j[iy]], axis=1).astype("int16")
    A.sort(axis=1)
    l, m, n, p = A.astype("int32").T
    k = (
        l
        + (m + 1) * m // 2
        + (n + 2) * (n + 1) * n // 6
        + (p + 3) * (p + 2) * (p + 1) * p // 24
    )
    _, k = np.unique(k, return_inverse=True)
    coeff = weight[ix] * weight[iy]
    weights = coeff * (1.0 + (ix != iy))
    diag = np.bincount(k, weights=coeff * weights)
    den = coeff / diag[k]
    return k, ix, iy, weights, den


def update(Y, inds, slack):
    minimum = slack
    nneg = 0
    for ids, ops in inds:
        u = Y[np.ix_(ids, ids)]
        z = np.zeros_like(u)
        s, e = eigmin(u, slack)
        if len(s):
            minimum = min(minimum, s[0])
            nneg += len(s)
            z += (e * (slack - s)) @ e.T
        Y[np.ix_(ids, ids)] = z
    return minimum, nneg


# Douglas-Rachford splitting between the desired affine polynomial
# coefficients and a positive-semidefinite cone with a strict margin.
# Keeping the sum of PSD updates B makes a compact proof possible.
def fastfit(f, radius, steps=50, slack=0.002, name="temp", theta=0.32, **kw):
    t0 = time.time()
    fp = {**f, "kappa": f["kappa"] - 2 * f["ke"]}
    S = baseS(fp, radius, theta=theta, **kw)
    n = len(S)
    Y = np.zeros_like(S)
    X = Y.copy()
    B = Y.copy()
    inds = blocks(f)
    ids = aid(f, inds)
    print("init", n, time.time() - t0, flush=True)
    for it in range(steps):
        t1 = time.time()
        Y = project(X.copy(), ids)
        M = S + 2 * Y - X
        t2 = time.time()
        s, k = update(M, inds, slack)
        t3 = time.time()
        for u, w in inds:
            Y[np.ix_(u, u)] += M[np.ix_(u, u)]
            B[np.ix_(u, u)] += M[np.ix_(u, u)]
        X = Y
        if it % 5 == 0:
            print(
                "DR",
                it,
                "negative",
                k,
                "min",
                s,
                "timings",
                *[
                    round(t, 3)
                    for t in (t2 - t1, t3 - t2, time.time() - t3, time.time() - t0)
                ],
                flush=True,
            )
        if it % 5 == 4 or k == 0 or it + 1 == steps:
            T = project(X.copy(), ids) + S
            mi, nn = update(T.copy(), inds, slack / 2.0)
            print("test", it, nn, float(mi), flush=True)
            if mi > 0:
                V = []
                for u, w in inds:
                    if not len(u):
                        continue
                    ew, ev = np.linalg.eigh(B[np.ix_(u, u)])
                    keep = ew > 1.0e-7
                    v = np.zeros((n, keep.sum()))
                    v[u, :] = ev[:, keep] * np.sqrt(ew[keep])
                    V.append(v)
                V = np.hstack(V)
                scale = abs(V).max(axis=0) / 32767
                print("Compressed columns", V.shape, flush=True)
                np.savez_compressed(
                    Path.cwd() / (name + ".npz"),
                    ell=f["eu"] - 1.0e-8,
                    F=f["F"],
                    factors=np.rint(V / scale).astype(np.int16),
                    scale=scale,
                    abc=np.rint(kw["abc"] * 1000).astype(np.int32),
                )
                return True


if __name__ == "__main__":
    # Only the small array of scalar polynomial coefficients is reused.
    # See README.md for how to fit that table with linear programming.
    for name, radius, eta, theta, slack in [
        ("certificate", 0.275, 0.0, 0.275, 0.001),
        ("equilibrium", 0.38, 0.18, 0.315, 0.0007),
    ]:
        abc = np.load(ROOT / (name + ".npz"))["abc"] / 1000.0
        f = symfirst(eta)
        if not fastfit(
            f, radius, steps=35, slack=slack, theta=theta, abc=abc, name="trial-" + name
        ):
            raise ArithmeticError("No feasible trial found")
