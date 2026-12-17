from common import np, LP, linprog, U


def run(g, k, m0=5, p1=0.6, p2=1.255, verbose=False):
    a, S, b, K, P, F, G = g
    theta = 2 * np.arcsin(a / 2)
    f = lambda y: (
        np.arcsin(np.cos(np.pi / m0) / np.cos(y / 2)) - (np.pi / 2 - np.pi / m0)
    )
    sl = (f(p2) - f(p1)) / (p2 - p1)
    P = (theta - p1) * sl + f(p1)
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
    n = L + 7 + 4 * t + 2
    m = 2 * k + m0 - 2
    ref = np.r_[
        -14 * np.ones(L),
        300,
        m - m0,
        52 - m - m0,
        m0,
        m0,
        2 * np.pi,
        0,
        np.zeros(4 * t),
        0,
        0,
    ]
    V = np.zeros((len(d), n))
    V[:, :L] = LP(1 - d * d / 2, L)[:, 1:]
    V[:, L] = 1
    bounds = (
        [(0, 3)] * L
        + [(-5, 5)] * 6
        + [(0, 3)] * (1 + 3 * t)
        + [(-5, 5)] * t
        + [(0, 3)] * 2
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
            mat[:, k + 3 * t : -2] = w[j, g - 1] * (1 if inside else -1)
            mat[:, -2] = (theta[j, g - 1] - p1) / 2
            mat[:, -1] = (p2 - theta[j, g - 1]) / 2
        return mat

    def cuts(x):
        h = G @ x[:L] - F + b * x[L + 5]
        u = x[L + 6]
        q = x[L + 7 : -2].reshape(4, t)
        for i in range(2):
            z = h + x[L + 1 + i] - (1 - i) * b * u + (Z @ q[i]).sum(axis=1)
            yield (i, z)
            dd = (
                P * u / 2
                + ((theta - p1) * x[-2] + (p2 - theta) * x[-1]) / 2
                + Z @ (q[2] - q[i])
                + (w @ q[3]) * (1 - 2 * i)
            )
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
        v[:, L + 7 + 3 * t : -2] = w[J, k] * (1 - 2 * (i % 2))
        v[:, -2] = (theta[J, k] - p1) / 2
        v[:, -1] = (p2 - theta[J, k]) / 2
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
            return 100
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
    return -res.fun - U - loss, x
