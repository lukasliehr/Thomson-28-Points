"""Small exact checks for the 28-point Thomson problem, run with python check.py."""

import json
from functools import lru_cache
from math import comb, factorial
from pathlib import Path

import numpy as np
from flint import arb, ctx, fmpq_mat
from flint import fmpq as Q
from flint import fmpq_poly as Poly


def require(condition):
    if not condition:
        raise ArithmeticError("certificate failed")


U = Q(310491543, 10**6)
x = Poly([0, 1])
P = [Poly.legendre_p(k) for k in range(16)]


def derivative(H, k):
    for _ in range(k):
        H = H.derivative()
    return H


def bern(H, a, b, n=None):
    """Exact Bernstein coefficients of H on [a,b]."""
    n = H.degree() if n is None else n
    require(H.degree() <= n)
    g = H(a + (b - a) * x)
    u = [g[j] / comb(n, j) for j in range(n + 1)]
    return [sum(comb(i, j) * u[j] for j in range(i + 1)) for i in range(n + 1)]


def positive(H, a, b, depth=25):
    if min(bern(H, a, b)) >= 0:
        return
    require(depth > 0)
    m = (a + b) / 2
    positive(H, a, m, depth - 1)
    positive(H, m, b, depth - 1)


def upper():
    """Evaluate one trial configuration at rigorous ball precision."""
    ctx.prec = 120
    pts = []
    for row in Path(__file__).with_name("trial.txt").read_text().splitlines():
        y = [int(x) for x in row.split()]
        require(len(y) == 3)
        norm = arb(sum(x * x for x in y)).sqrt()
        pts.append([arb(x) / norm for x in y])
    require(len(pts) == 28)
    E = sum(
        1 / (2 - 2 * sum(a * b for a, b in zip(u, v))).sqrt()
        for k, u in enumerate(pts)
        for v in pts[:k]
    )
    require(E < U)
    print("Trial configuration", E)


def prove_lp(p):
    require(len(p) == 16 and min(p[1:]) >= 0)
    h = sum(y * g for y, g in zip(p, P))
    G = 1 - x * h(1 - x**2 / 2)
    B = Q(28, 2) * (28 * p[0] - h(1))
    require(B > Q(31034158, 100000))
    positive(G, Q(0), Q(2))
    positive(G - (U - B + Q(1, 100000)) * x, Q(0), Q(459, 1000))
    print("Lower bound", B, "=", float(arb(B)), "    budget", float(arb(U - B)))


def get_h(p, values, rank=3):
    require(rank in (3, 4))
    keys = [(l, k) for l in range(1, len(p)) if p[l] for k in range(rank) if l >= 2 * k]
    require(len(keys) == len(values))
    return dict(zip(keys, values))


def cost(p, h):
    """Compute sum_l ||shift_l||^2/(2 p_l) as a polynomial of t."""
    t = x
    T = 1 - t * t
    # Row k tabulates the u derivatives of the order-k angular factor
    # at u=t, v=1, starting with derivative order zero.
    W = [
        [1, 0, 0, 0],
        [T, -t, 0, 0],
        [T * T, -2 * t * T, 4 * t * t + 2 * T, 0],
        [T**3, -3 * t * T * T, 12 * t * t * T + 6 * T * T, -24 * t**3 - 18 * t * T],
    ]
    C = Poly([])
    for (l, k), z in h.items():
        diag = Q(factorial(l + k), factorial(l - k) * (2 if k else 1)) * T**k
        C += z * z / p[l] * diag
        for j in range(4):
            if (l, j) in h:
                cr = sum(
                    comb(j, i) * W[k][i] * derivative(P[l], k + j - i)
                    for i in range(j + 1)
                )
                C += z * h[l, j] / p[l] * T**j * cr
    return C


def make_forms(p, h, c, d0, d1):
    """Three lower Bernstein layers in t. Each represents a bivariate form."""
    require(0 < d0 < d1 < 1 and c >= 0 and max(k for l, k in h) == 2)
    a = 1 - d1 * d1 / 2
    b = 1 - d0 * d0 / 2
    M = (
        (1 + c * (1 + x)) * (1 / d1 + (x - a) / d1**3)
        + Q(26, 2) * (26 * p[0] - sum(p))
        - U
        - cost(p, h)
    )
    n = M.degree()
    e = bern(M, a, b, n)
    # A quadratic Bernstein minorant via degree elevation.
    mid = min(
        (n * (n - 1) * e[j] - (n - j) * (n - j - 1) * e[0] - j * (j - 1) * e[n])
        / (2 * j * (n - j))
        for j in range(1, n)
    )
    terms = layer_terms(h, c)
    A = terms(a)
    F = terms(b)
    G = [2 * z - (v + w) / 2 for v, w, z in zip(A, F, terms((a + b) / 2))]
    return [(e[0] / 26, A), (mid / 26, G), (e[-1] / 26, F)]


def layer_terms(h, c):
    r = x
    u = 1 - r * r / 2
    rank = 1 + max(k for l, k in h)
    D = [
        sum(z * derivative(P[l], j)(u) for (l, j), z in h.items() if j == k)
        for k in range(rank)
    ]

    def evaluate(t):
        w = 1 - t * u
        y = (1 - t * t) * (1 - u * u)
        A = [
            r * r + c * w + r**3 * (D[0] + D[1] * w + D[2] * (2 * w * w - y)),
            -c / 2 + r**3 * (-D[1] / 2 - 2 * w * D[2]),
            r**3 * D[2] / 2,
        ]
        if rank == 4:
            z = r**3 * D[3]
            A[0] += z * (4 * w**3 - 3 * w * y)
            A[1] += z * (3 * y / 2 - 6 * w * w)
            A[2] += z * 3 * w
            A.append(-z / 2)
        return A

    return evaluate


S = 2**24


@lru_cache(maxsize=32)
def bern_matrix(d0, N, n):
    """Rows evaluate degree-n Bernstein coefficients on N segments of [d0,2]."""
    trans = fmpq_mat(
        [[Q(comb(i, j), comb(n, j)) for j in range(n + 1)] for i in range(n + 1)]
    )
    points = [d0 + (2 - d0) * i**2 * (3 * N - 2 * i) / N**3 for i in range(N + 1)]
    tables = []
    for i in range(N):
        a = points[i]
        step = points[i + 1] - a
        shift = fmpq_mat(
            [
                [
                    comb(k, j) * a ** (k - j) * step**j if k >= j else 0
                    for k in range(n + 1)
                ]
                for j in range(n + 1)
            ]
        )
        tables += (trans * shift).tolist()
    return fmpq_mat(tables)


def table(A, d0, N):
    n = 33
    m = len(A)
    W = [x ** (3 + 2 * j) for j in range(m)]
    require(m in (3, 4) and max(z.degree() for z in A) <= n)
    coeff = fmpq_mat([[H[k] for H in A + W] for k in range(n + 1)])
    rows = (bern_matrix(d0, N, n) * coeff).tolist()
    L = []
    R = []
    for row in rows:
        require(row[m] > 0)
        q = [int((z * S / row[m]).floor()) for z in row]
        require(
            max(map(abs, q[:m])) <= (32 if m == 4 else 64) * S
            and min(q[m:]) >= 0
            and max(q[m:]) <= (64 if m == 4 else 16) * S
        )
        L.append(q[:m])
        R.append(q[m:])
    L = np.asarray(L, dtype=np.int64)
    R = np.asarray(R, dtype=np.int64)
    return L, R, np.minimum(L, 0).sum(axis=1)


def bound(c, A, d0, N, s0=None):
    """Return a certified lower bound after positive row and column scaling."""
    L, R, I = table(A, d0, N)
    B, D, J = (L, R, I) if s0 is None else table(A, s0, N)
    # Round up the second factor when the first is negative.
    M = L @ D.T + I[:, None]
    T = M if s0 is None else B @ R.T + J[:, None]
    return c + Q(int(np.min(M + T.T)), S * S)


def main():
    upper()
    data = json.loads(Path(__file__).with_name("certificate.json").read_text())
    scale = data["scale"]
    p = [Q(z, scale) for z in data["p"]]
    prove_lp(p)
    d0 = Q(459, 1000)
    for endpoint, c0, values in data["pairs"]:
        d1 = Q(endpoint, 1000)
        h = get_h(p, [Q(z, scale) for z in values])
        forms = make_forms(p, h, Q(c0, scale), d0, d1)
        for N in [16, 32, 64]:
            gap = 26 * min(bound(C, A, d0, N) for C, A in forms)
            if gap > 0:
                break
        print("Excluded", d0, d1, "margin", float(arb(gap)), "grid", N, flush=True)
        require(gap > 0)
        d0 = d1
    require(d0 >= Q(562, 1000))


if __name__ == "__main__":
    main()
