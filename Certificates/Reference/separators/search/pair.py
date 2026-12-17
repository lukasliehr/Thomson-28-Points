from common import np, itertools, U, LP, linprog


def sd(g, step=0.05):
    a, S, b, K, P, F, G = g
    d = np.linspace(0.87, 2, 2001)
    L = G.shape[1]
    t = 10
    knots = 0.72 + np.arange(t) * step
    w = np.maximum(0, 1 - np.abs(a[:, :, None] - knots) / step)
    Z = K[:, :, None] * w
    # table for inside: 0 shared triangles xyA, 1 boundary triangles, ext 2 ordinary,3 ext touching
    # edge categories 0 xy 1 inner-3 2 inner-2 3 boundary 4 exterior
    # add message on edge inner-3
    # orientation:0 opp xy last = A, first two radial edges
    # 1 opp A = (x v), opp v = (x A), opp x boundary, v has 2
    # 3 boundary outside
    n = L + 8 + t * 7
    ref = np.r_[
        -14 * np.ones(L), 300, 2, 4, 42, 4, 2 * np.pi, 0, 4 * np.pi, np.zeros(7 * t)
    ]
    V = np.zeros((len(d), n))
    V[:, :L] = LP(1 - d * d / 2, L)[:, 1:]
    V[:, L] = 1
    bounds = (
        [(0, 3)] * L
        + [(-5, 5)] * 6
        + [(0, 3), (-5, 5)]
        + [(0, 3)] * (5 * t)
        + [(-0.5, 0.5)] * (2 * t)
    )
    dm = [[1, 1, 0], [2, 1, 3], [4, 4, 4], [4, 4, 3]]

    def rows(i, J, p):
        mat = np.zeros((len(J), n))
        mat[:, :L] = G[J]
        mat[:, L + 1 + i] = 1
        mat[:, L + 5] = b[J]
        mat[:, L + 6] = -b[J] * (i <= 1)
        if i % 2:
            mat[:, L + 6] += P[J, p[2]] / 2
        for j in range(3):
            m = dm[i][j]
            l = L + 8 + t * m
            mat[:, l : l + t] += Z[J, p[j]]
            if m in (1, 3):
                off = L + 8 + t * (5 + (m == 3))
                mat[:, off : off + t] += w[J, p[j]] * (
                    1 if i in (0, 1) and m == i * 2 + 1 else -1
                )
        if i == 0:
            mat[:, L + 7] = S[J].sum(axis=1) + S[J, p[2]]
        if i == 1:
            mat[:, L + 7] = S[J, p[0]] + S[J, p[1]]
        return mat

    def cuts(x):
        Y = x[L + 8 :].reshape(7, t)
        vals = [Z @ v for v in Y[:5]]
        m1 = w @ Y[5]
        m3 = w @ Y[6]
        for i, p in cases:
            X = G @ x[:L] - F + b * x[L + 5] + x[L + 1 + i]
            if i <= 1:
                X -= b * x[L + 6]
            if i % 2:
                X += P[:, p[2]] * x[L + 6] / 2
            if i == 0:
                X += x[L + 7] * (S.sum(axis=1) + S[:, p[2]]) + m1[:, p[0]] + m1[:, p[1]]
            if i == 1:
                X += x[L + 7] * (S[:, p[0]] + S[:, p[1]]) - m1[:, p[1]] + m3[:, p[2]]
            if i == 3:
                X -= m3[:, p[2]]
            for j in range(3):
                X += vals[dm[i][j]][:, p[j]]
            yield i, p, X

    cases = [
        (i, p)
        for i in range(4)
        for p in itertools.permutations(range(3))
        if i == 1 or (i != 2 and p[0] < p[1]) or (i == 2 and p == (0, 1, 2))
    ]
    A = V
    rhs = 1 / d
    J = np.arange(0, len(F), max(1, len(F) // 100))
    for i, p in cases:
        A = np.vstack([A, rows(i, J, p)])
        rhs = np.r_[rhs, F[J]]
    for it in range(95):
        c = -ref.copy()
        c[L + 8 : L + 8 + 5 * t] += 1e-5
        res = linprog(c, A_ub=A, b_ub=rhs, bounds=bounds, method="highs")
        if not res.success:
            print(res.message)
            return
        x = res.x
        err = np.zeros(4)
        for i, p, z in cuts(x):
            err[i] = max(err[i], z.max())
            inds = np.flatnonzero(z > 1e-8)
            if len(inds) > 8:
                inds = inds[np.argsort(-z[inds])[:8]]
            if len(inds):
                A = np.vstack([A, rows(i, inds, p)])
                rhs = np.r_[rhs, F[inds]]
        loss = ref[L + 1 : L + 5] @ err
        print(it, -res.fun - U, loss, flush=True)
        if loss < 1e-6:
            break
    print(x.round(6))
    for i, p, z in cuts(x):
        if z.max() < -1e-6:
            continue
        print(i, a[z.argmax(), p], S[z.argmax(), p], z.max())
    return x
