"""Numerical dual search for bounds without graph enumeration."""

from model import *
from numpy.polynomial.legendre import legvander as LP
import math


def proposal(f, s, limit=870, step=12, L=16, subproblem=False, verbose=True):
    n = np.array(profile(f, s))
    m = Model(n if subproblem else None)
    pairs = list(it.combinations(range(4), 2))
    P = len(pairs)
    types = np.array(m.faces, dtype=int)
    sig = np.zeros((4, 4, P))
    for k, (i, j) in enumerate(pairs):
        sig[i, j, k] = 1
        sig[j, i, k] = -1
    cp = types // 4
    op = types % 4
    W = 2
    nb = L + 1 + 4 + P * W
    c = np.r_[
        -14 * np.ones(L), 300, 2 * np.pi * n, np.zeros(P * W), n, np.zeros(len(m.win))
    ]
    count = len(c)
    bounds = (
        [(0, 1.1)] * L
        + [(0.6, 1)]
        + [(-1.5, 0.1)] * 4
        + [(-0.5, 0.5)] * (W * P)
        + [(-20, 25)] * 4
        + [(-2, 2)] * len(m.win)
    )
    d = np.linspace(0.903, 2, 1701)
    A = csr_matrix((m.N, len(c)))
    B = np.zeros((len(d), count))
    B[:, :L] = LP(1 - d * d / 2, L)[:, 1:]
    B[:, L] = 1
    A = vstack([hstack([csr_matrix((m.N, nb)), m.A[:, : m.N].T]), csr_matrix(B)])
    b = np.r_[np.zeros(m.N), 1 / d]
    face = m.A[:, m.N :].T.tocsr()
    t0 = time.time()

    def grid(kk):
        r = np.linspace(0.562, limit / 1000, kk)
        idx = np.array(list(it.product(range(len(r)), repeat=3)))
        a = r[idx]
        A = a * a
        B = np.roll(A, -1, 1)
        C = np.roll(A, 1, 1)
        S = np.arcsin((B + C - A) / np.sqrt((4 - A) * B * C))
        ang = S.sum(1)[:, None] - S
        H = LP(1 - r * r / 2, L)[:, 1:] * 0.5
        F = (0.5 / a).sum(1)
        pm = np.stack([(a - 0.71) ** (j + 1) for j in range(W)], axis=-1).reshape(
            len(a), -1
        )
        return ang, pm, H[idx].sum(1), F

    def cost(x):
        for i in range(0, m.M, 100):
            sl = slice(i, i + 100)
            q = np.einsum(
                "fjp,pk->fjk", sig[cp[sl], op[sl]], x[L + 5 : nb].reshape(P, W)
            ).reshape(len(cp[sl]), -1)
            k = np.c_[x[L + 1 : L + 5][cp[sl]], q]
            y = k @ np.c_[ang, pm].T + common[None, :] + (face[sl] @ x[nb:])[:, None]
            yield y.argmax(1), y.max(1)

    def rows(I, J):
        R = np.zeros((len(I), nb))
        R[:, :L] = G[J]
        Y = np.arange(len(I))
        for j in range(3):
            R[Y, L + 1 + cp[I, j]] += ang[J, j]
        R[:, L + 5 : nb] = np.einsum(
            "ijk,ijw->ikw", sig[cp[I], op[I]], pm[J].reshape(len(J), 3, W)
        ).reshape(len(I), -1)
        return hstack([csr_matrix(R), face[I]]), F[J]

    for num in (7, step):
        ang, pm, G, F = grid(num)
        for itn in range(26):
            res = linprog(
                -c,
                A_ub=A,
                b_ub=b,
                bounds=bounds,
                method="highs",
                options={
                    "primal_feasibility_tolerance": 1e-8,
                    "dual_feasibility_tolerance": 1e-9,
                    "threads": 1,
                },
            )
            assert res.success, res.message
            x = res.x
            common = G @ x[:L] - F
            J, v = map(np.concatenate, zip(*cost(x)))
            loss = v.max()
            if verbose:
                print(
                    "step",
                    num,
                    itn,
                    len(b),
                    round(c @ x - 310.491543, 6),
                    loss,
                    round(time.time() - t0, 2),
                    flush=True,
                )
            if loss < 1.0e-7:
                break
            I = np.flatnonzero(v > 1.0e-8)
            A1, b1 = rows(I, J[I])
            A = vstack([A, A1])
            b = np.r_[b, b1]
    print(
        "end",
        f,
        s,
        limit,
        "heuristic",
        c @ x - 310.491543,
        "loss",
        loss,
        "time",
        time.time() - t0,
        flush=True,
    )
    np.save("tmp/disk/lp%d%d_%d" % (f, s, limit), x)


if __name__ == "__main__":
    proposal(*map(int, sys.argv[1:]))
