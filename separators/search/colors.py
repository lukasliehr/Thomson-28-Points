"""Numerical dual search with a two-class positive kernel."""

from common import LP, linprog, np, U


def run(g, m, inds=None, verbose=False):
    a, S, b, K, P, F, G = g
    d = np.linspace(float(__import__("os").environ.get("NONEDGE",".87")), 2, 1001)
    L = G.shape[1]
    t = 10
    step = 0.05
    knots = 0.72 + np.arange(t) * step
    w = np.maximum(0, 1 - np.abs(a[:, :, None] - knots) / step)
    Z = K[:, :, None] * w
    # non4, mixed, both4
    G1 = 0.5 * LP(1 - a * a / 2, L)[:, :, 1:]
    l = 3 * L
    n = l + 7 + 2 * t
    ref = np.r_[
        -(28 - m) / 2 * np.ones(L),
        np.zeros(L),
        -m / 2 * np.ones(L),
        (28 - m) * (27 - m) / 2 - (78 - 4 * m),
        m * (24 - m),
        m * (m - 1) / 2,
        52 - 4 * m,
        4 * m,
        2 * np.pi,
        m * 2 * np.pi,
        np.zeros(2 * t),
    ]
    V = np.zeros((len(d) * 3, n))
    for i in range(3):
        V[i * len(d) : (i + 1) * len(d), L * i : L * (i + 1)] = LP(1 - d * d / 2, L)[
            :, 1:
        ]
        V[i * len(d) : (i + 1) * len(d), l + i] = 1
    bounds = (
        [(0, None)] * L
        + [(None, None)] * L
        + [(0, None)] * L
        + [(None, None)] * 7
        + [(0, None)] * (2 * t)
    )
    dm = [[0, 0, 0], [0, 1, 1]]

    def rows(i, J, p):
        mat = np.zeros((len(J), n))
        mat[:, l + 3 + i] = 1
        mat[:, l + 5] = b[J]
        for j in range(3):
            q = l + 7 + t * dm[i][j]
            mat[:, q : q + t] += Z[J, p[j]]
            mat[:, dm[i][j] * L : (dm[i][j] + 1) * L] += G1[J, p[j]]
        if i:
            mat[:, l + 6] = S[J, p[1]] + S[J, p[2]]
        return mat

    def cuts(x):
        Y = x[l + 7 :].reshape(2, t)
        vals = [Z @ v + G1 @ u for v, u in zip(Y, x[: 2 * L].reshape(2, L))]
        H = -F + b * x[l + 5]
        for i, p in cases:
            X = H + x[l + 3 + i]
            if i:
                X += x[l + 6] * (S[:, p[1]] + S[:, p[2]])
            for j in range(3):
                X += vals[dm[i][j]][:, p[j]]
            yield i, p, X

    cases = [(0, (0, 1, 2)), (1, (0, 1, 2)), (1, (1, 0, 2)), (1, (2, 0, 1))]
    A = V
    rhs = np.tile(1 / d, 3)
    J = np.arange(0, len(F), max(1, len(F) // 100))
    for i, p in cases:
        A = np.vstack([A, rows(i, J, p)])
        rhs = np.r_[rhs, F[J]]

    def add(thetas):
        nonlocal A, rhs
        I = np.eye(L)
        for th in thetas:
            u = np.cos(th)
            v = np.sin(th)
            A = np.vstack(
                (A, np.c_[-u * u * I, -2 * u * v * I, -v * v * I, np.zeros((L, n - l))])
            )
            rhs = np.r_[rhs, np.zeros(L)]

    add(np.arange(16) * np.pi / 16)
    for it in range(35):
        c = -ref.copy()
        c[l + 7 :] += 1e-5
        res = linprog(
            c,
            A_ub=A,
            b_ub=rhs,
            bounds=bounds,
            method="highs",
            options={"primal_feasibility_tolerance": 1e-9},
        )
        if not res.success:
            print(res.message)
            return
        x = res.x
        aa, bb, cc = x[: 3 * L].reshape(3, L)
        eig, Q = np.linalg.eigh(np.array([[aa, bb], [bb, cc]]).transpose(2, 0, 1))
        add([np.arctan2(v[1, 0], v[0, 0]) for v, y in zip(Q, eig) if y[0] < -1e-9])
        err = np.zeros(2)
        for i, p, z in cuts(x):
            err[i] = max(err[i], z.max())
            idx = np.flatnonzero(z > 1e-8)
            if len(idx) > 12:
                idx = idx[np.argsort(-z[idx])[:12]]
            if len(idx):
                A = np.vstack([A, rows(i, idx, p)])
                rhs = np.r_[rhs, F[idx]]
        loss = ref[l + 3 : l + 5] @ err
        if loss < 1e-6 and np.min(eig) > -2e-8:
            break
    print(m, "gap", ref @ x - U, "loss", loss, "eigs", eig.min(), flush=True)
    if verbose:
        print(x.round(6))
        for i, p, z in cuts(x):
            if z.max() < -1e-6:
                continue
            print(i, a[z.argmax(), p], S[z.argmax(), p], z.max())
    return x
