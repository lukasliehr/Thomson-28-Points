"""Dyadic interpolation on hull triangles. All inputs are rational."""

from flint import fmpq as Q, fmpq_poly as Poly, arb, ctx
from math import comb
from itertools import product
from functools import lru_cache
from pathlib import Path

if not __debug__:
    raise SystemExit("Run the checks without -O.")
ctx.prec = 88
HERE = Path(__file__).parent
U = Q(310491543, 10**6)
u, v, z = Q(562, 1000), Q(900, 1000), Q(1092, 1000)
H0 = Q(838, 1000)
assert 4 * (1 - H0**2) < z**2
X = Poly([0, 1])
T = 1 - X**2 / 2
S = 10**13
N = 2048
G = 1000 * N
P = 2 * G**2
assert T(z) > Q(4, 10) and T(u) < Q(843, 1000)


def legs(row):
    return sum(c * Poly.legendre_p(l)(T) for l, c in enumerate(row))


def positive(poly, a, b):
    f = poly(Poly([a, b - a]))
    d = f.degree()
    row = [
        int(
            (
                sum(f[k] * Q(comb(j, k), comb(d, k)) for k in range(j + 1)) * 2**70
            ).floor()
        )
        for j in range(d + 1)
    ]

    def test(r, depth):
        if min(r) > 0:
            return
        assert depth > 0 and min(r[0], r[-1]) > 0, ("univariate", r[0], r[-1])
        l = [r[0]]
        h = [r[-1]]
        while len(r) > 1:
            r = [(i + j) // 2 for i, j in zip(r, r[1:])]
            l.append(r[0])
            h.append(r[-1])
        test(l, depth - 1)
        test(h[::-1], depth - 1)

    test(row, 30)


def chord(i):
    return 562 * N + 338 * i if i <= N else 900 * N + 192 * (i - N)


assert [Q(chord(i), G) for i in [0, N, 2 * N]] == [u, v, z]


def t(i):
    return P - chord(i) ** 2


@lru_cache(maxsize=300000)
def det(i, j, k):
    x, y, z = t(i), t(j), t(k)
    return P**3 + 2 * x * y * z - P * (x * x + y * y + z * z)


@lru_cache(maxsize=300000)
def alpha(i, j, k):
    a, b, c = t(i), t(j), t(k)
    co = arb(P * a - b * c) / arb((P**2 - b**2) * (P**2 - c**2)).sqrt()
    return int((co.acos() * S).lower().floor().unique_fmpz())


def lag(row):
    x = (X - v) / (z - v)
    return row[0] * (1 - x) ** 2 + 2 * row[1] * x * (1 - x) + row[2] * x**2


def mu_bound(row):
    assert len(row) == 3 and min(row) >= 0
    m = max(row)
    p = lag(row).derivative()
    first = max(abs(p(v)), abs(p(z)))
    second = abs(p.derivative()[0])
    axis = (second * (2 * z * z - v * v) + 4 * z * first + 2 * m) / u**2
    other = 2 * m * (z * z - u * u) / u**4
    return axis, other


def mu_table(row):
    F = lag(row)

    @lru_cache(None)
    def val(i):
        return int((F(Q(chord(i), G)) * S).floor())

    def charge(i, j, k):
        x, y, w = chord(i), chord(j), chord(k)
        a = x * x - y * y - w * w
        return (val(i) + (a < 0)) * a // (y * w)

    return charge


@lru_cache(maxsize=100000)
def geometry(i, j, k, n):
    # Necessary by projection onto the plane perpendicular to the normal.
    q = 4 * (1000**2 - 838**2) * N * N
    for a, b, c in [(i, j, k), (j, k, i), (k, i, j)]:
        m = q - chord(b + n) ** 2 - chord(c + n) ** 2
        if q < chord(a) ** 2 or m > 0 and m * m > q * (q - chord(a) ** 2):
            return 0
    corners = list(product(*[(a, a + n) for a in [i, j, k]]))
    C = 838**2
    R = 1000**2 - C
    hi = max(
        det(*p) * R - 2 * C * (chord(p[0]) * chord(p[1]) * chord(p[2])) ** 2
        for p in corners
    )
    if hi + R * 18 * (338 * n) ** 2 * G**4 < 0:
        return 0
    low = 10000 * min(det(*p) for p in corners)
    return next((d for d in (50, 40, 30, 25, 20, 16) if low >= d * d * P**3), -1)


def boxes(mode, floor, bound, sym):
    @lru_cache(None)
    def loss(n, h):
        m = sum((192 if b else 338) ** 2 for b in mode)
        return int((bound(Q(h, 100)) * m * n * n * S / (8 * G * G)).ceil())

    stack = [tuple(int(b) * N for b in mode) + (N,)]
    leaves = 0
    while stack:
        i, j, k, n = stack.pop()
        if not sym(i, j, k):
            continue
        h = geometry(i, j, k, n)
        if h == 0:
            continue
        if h > 0:
            corners = list(product(*[(a, a + n) for a in [i, j, k]]))
            m = min(floor(*p) for p in corners)
            if m > loss(n, h):
                leaves += 1
                continue
            assert n > 1, (mode, i, j, k, n, m, loss(n, h))
        assert n > 1, (mode, i, j, k, n, h)
        n //= 2
        stack.extend((*p, n) for p in product(*[(a, a + n) for a in [i, j, k]]))
    return leaves
