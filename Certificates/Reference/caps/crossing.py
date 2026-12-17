"""Crossed quadrilaterals via the same four-mark certificate as exposure.py."""

from check import Q, arb, prove_lp, require
from exposure import constant, costs, dot, p, terms, terms1
from flint import fmpq_mat


def product(d):
    return 1 - Q(d, 10000) ** 2 / 2


def impossible(lo, hi):
    # Scaled point ordering X,Y,Z,W. Diagonals XY, ZW cross.
    D, E = 1 - product(hi[0]), 1 - product(hi[1])
    R, S, U, V = [product(t) for t in lo[2:]]
    M = fmpq_mat([[D, U - R, 1 - D], [-D, V - S, 1], [S - R, E, -S]])
    # Nonnegative combination of the first three inequalities to price the fourth.
    y = fmpq_mat([[U - V, E, V]]) * M.inv()
    weights = y.tolist()[0]
    rhs = [U, V, E - 1]
    return min(weights) >= 0 and sum(a * b for a, b in zip(weights, rhs)) < 1


# e_i is the unit tangent toward the linear combination in row i.
n = ((0, 0, 2, 1), (0, 0, 1, 0), (2, 1, 0, 0), (1, 0, 0, 0))
keys = [(0, 1), (2, 3), (0, 2), (1, 2), (0, 3), (1, 3)]


def score(args, grad=False):
    G = [[1 if i == j else 0 for j in range(4)] for i in range(4)]
    for (i, j), val in zip(keys, args, strict=True):
        G[i][j] = G[j][i] = val
    h = [[dot(row, w) for row in G] for w in n]
    A = [h[i][i] for i in range(4)]
    rad = [dot(w, q) - x * x for w, q, x in zip(h, n, A)]
    require(all(t > 0 for t in rad))
    R = [t.sqrt() for t in rad]
    # Reverse differentiation with respect to the six products.
    S = arb(constant())
    if grad:
        dG = [[0 for j in range(4)] for i in range(4)]
        dA = [0] * 4
        dR = [0] * 4
        dh = [[0 for j in range(4)] for i in range(4)]
    for i, j in keys:
        t = G[i][j]
        a, b = A[i], A[j]
        u = (h[i][j] - a * t) / R[i]
        v = (h[j][i] - b * t) / R[j]
        s = (dot(h[i], n[j]) - a * h[j][i] - b * h[i][j] + a * b * t) / (R[i] * R[j])
        g = costs(t, 1 if grad else 0)
        T = terms(u, v, s)
        S += dot(g[0], T)
        if grad:
            du = dot(g[0], terms1(u, v, s, 1, 0, 0))
            dv = dot(g[0], terms1(u, v, s, 0, 1, 0))
            ds = dot(g[0], terms1(u, v, s, 0, 0, 1))
            dR[i] -= (u * du + s * ds) / R[i]
            dR[j] -= (v * dv + s * ds) / R[j]
            dU = du / R[i]
            dV = dv / R[j]
            dS = ds / (R[i] * R[j])
            dG[i][j] += dot(g[1], T) - a * dU - b * dV + a * b * dS
            dA[i] += -t * dU + (-h[j][i] + b * t) * dS
            dA[j] += -t * dV + (-h[i][j] + a * t) * dS
            dh[i][j] += dU - b * dS
            dh[j][i] += dV - a * dS
            for k in range(4):
                dh[i][k] += n[j][k] * dS
    if not grad:
        return S
    for i in range(4):
        k = dR[i] / (2 * R[i])
        dh[i][i] += dA[i] - 2 * A[i] * k
        for j in range(4):
            dh[i][j] += n[i][j] * k
            for a in range(4):
                dG[j][a] += n[i][a] * dh[i][j]
    return [dG[i][j] + dG[j][i] for i, j in keys]


def prove(lo, hi, depth=0):
    if impossible(lo, hi):
        return 1
    mid = [(product(a) + product(b)) / 2 for a, b in zip(lo, hi, strict=True)]
    rad = [(product(a) - product(b)) / 2 for a, b in zip(lo, hi, strict=True)]
    grad = score([arb(a, b) for a, b in zip(mid, rad)], True)
    P = score([arb(x) for x in mid])
    D = [abs(g) * r for g, r in zip(grad, rad, strict=True)]
    if P > sum(D):
        return 1
    require(depth < 40)
    i = max(range(6), key=lambda j: float(D[j].upper()) if hi[j] - lo[j] >= 2 else -1)
    require(hi[i] - lo[i] >= 2)
    m = (lo[i] + hi[i]) // 2
    return prove(lo, hi[:i] + [m] + hi[i + 1 :], depth + 1) + prove(
        lo[:i] + [m] + lo[i + 1 :], hi, depth + 1
    )


def run(lo, hi):
    # Separation applies to the three sides other than YW.
    # Check every restriction imposed before subdivision.
    require(lo[2:5] == [5620] * 3)
    require(all(0 < a < b < 20000 for a, b in zip(lo, hi, strict=True)))
    for i in range(6):
        l, h = lo.copy(), hi.copy()
        if i < 2:
            h[i] = lo[i]
        else:
            l[i] = hi[i]
        require(impossible(l, h))
    count = prove(lo, hi)
    print(
        "Crossed chords through",
        hi[0] / 10000,
        hi[1] / 10000,
        "imply sides below",
        lo[5] / 10000,
        "leaves",
        count,
        flush=True,
    )


if __name__ == "__main__":
    prove_lp(p)
    run([8943, 8602, 5620, 5620, 5620, 9030], [9500, 9200, 6189, 6522, 6578, 9946])
    run([9128, 8323, 5620, 5620, 5620, 9000], [9700, 9000, 6230, 6553, 6694, 9990])
