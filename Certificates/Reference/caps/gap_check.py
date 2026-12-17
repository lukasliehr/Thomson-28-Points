"""Common-contact exclusion. Bernstein layers interpolated across the marked interval."""

from check import (
    Q,
    U,
    bern,
    comb,
    cost,
    layer_terms,
    require,
    x,
)


def cubic_lower(M, a, b):
    e = bern(M, a, b)
    n = len(e) - 1
    B = [e[0], e[0] + n * (e[1] - e[0]) / 3, e[n] + n * (e[n - 1] - e[n]) / 3, e[n]]

    def coeff(i, j):
        return Q(comb(j, i) * comb(n - j, 3 - i), comb(n, 3))

    def diff(j):
        return (sum(coeff(i, j) * B[i] for i in range(4)) - e[j]) / (
            coeff(1, j) + coeff(2, j)
        )

    sub = max(diff(j) for j in range(1, n))
    B[1] -= sub
    B[2] -= sub
    return B


def forms(p, L, R, d0, d1):
    a = 1 - d1 * d1 / 2
    b = 1 - d0 * d0 / 2
    c0, h0 = L
    c1, h1 = R
    require(0 < d0 < d1 < 2 and min(c0, c1) >= Q(-1, 2))
    t = (x - a) / (b - a)
    h = {k: h1[k] * (1 - t) + h0[k] * t for k in h0}
    c = c1 * (1 - t) + c0 * t
    m = (d0 + d1) / 2
    M = (
        (1 + c * (1 + x)) * (1 / m + (x - 1 + m * m / 2) / m**3)
        + Q(26, 2) * (26 * p[0] - sum(p))
        - U
        - cost(p, h)
    )
    B = cubic_lower(M, a, b)

    def controls(h, c):
        Z = layer_terms(h, c)
        A = Z(a)
        D = Z(b)
        F = [27 * y - 8 * z - w for y, z, w in zip(Z((2 * a + b) / 3), A, D)]
        G = [27 * y - z - 8 * w for y, z, w in zip(Z((a + 2 * b) / 3), A, D)]
        return [
            A,
            [(2 * f - g) / 18 for f, g in zip(F, G)],
            [(2 * g - f) / 18 for f, g in zip(F, G)],
            D,
        ]

    left = controls(h1, c1)
    right = controls(h0, c0)
    F = []
    for j in range(5):
        S = ((4 - j) * B[j % 4] + j * B[j - 1]) / 4
        A = [((4 - j) * v + j * w) / 4 for v, w in zip(left[j % 4], right[j - 1])]
        F.append((S / 26, A))
    return F
