"""Exact 28-point exclusion of a trivalent hull vertex via three empty caps."""

from pathlib import Path
import sys, json
from fractions import Fraction as Q
from math import comb
from itertools import combinations_with_replacement

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "caps"))
from check_cap import add, mul, legendre_sum as legendre


def require(ok):
    if not ok:
        raise ValueError("trivalent hull vertex test failed")


data = json.loads(Path(__file__).with_suffix(".json").read_text())
require(all(type(v) is int for row in data.values() for v in row))
m, e, q, (z,), (w1, w2), (p, k, c) = (
    [Q(v, 10**12) for v in data[key]] for key in ["m", "e", "q", "z", "w", "param"]
)
U = Q("310.491543")
lo, hi = Q(".826"), Q(".96")
a, b = Q(".562"), Q("1.128")
X = [Q(0), Q(1)]
chord = [Q(1), Q(0), -Q(1, 2)]


def plus(*polys):
    t = [Q(0)]
    for f in polys:
        t = add(t, f)
    return t


def scale(d, f):
    return [d * u for u in f]


def square(f):
    return mul(f, f)


def evaluate(f, t):
    return sum(u * t**i for i, u in enumerate(f))


def bernstein(poly, lower, upper):
    n = len(poly) - 1
    shifted = [
        sum(poly[i] * comb(i, j) * lower ** (i - j) for i in range(j, n + 1))
        * (upper - lower) ** j
        for j in range(n + 1)
    ]
    return [
        sum(shifted[j] * Q(comb(i, j), comb(n, j)) for j in range(i + 1))
        for i in range(n + 1)
    ]


def split(line):
    left, right = [line[0]], [line[-1]]
    while len(line) > 1:
        line = [(a + b) / 2 for a, b in zip(line, line[1:])]
        left.append(line[0])
        right.append(line[-1])
    return left, right[::-1]


def certify(lower, upper, *alternatives):
    """Prove that at each point at least one polynomial is nonnegative."""

    def test(rows, d):
        if any(min(r) >= 0 for r in rows):
            return 1
        require(d < 32)
        kids = list(zip(*(split(r) for r in rows)))
        return sum(test(child, d + 1) for child in kids)

    return test([bernstein(f, lower, upper) for f in alternatives], 0)


def verify():
    require(min(p, k, c) > 0)
    require(len(m) == len(e) > len(q) and e[0] == 0)
    require(min(m[1 : len(q) + 1]) > 0)
    require(all(v > 0 or v == u == 0 for v, u in zip(m[1:], e[1:])))
    require(2 * a * a >= Q(".794") ** 2 and 4 * (1 - lo * lo) < b * b)
    require(
        1 - a * a / 4 < hi * hi and 2 * lo * lo - 1 > Q(".36") and hi * hi < Q(".922")
    )
    ratio = (lo * lo / (1 - lo * lo)) / (4 / a**2 - 1)
    require(ratio > Q(".15"))  # > cos^2(3 pi/8)
    leaves = [
        certify(a, 2, add([1], scale(-1, mul(X, legendre(m, chord))))),
        certify(Q(".794"), 2, add([1], mul(X, add([-z], legendre(e, chord))))),
        certify(-1, hi, legendre(q, X)),
    ]
    # u[l](h) = Legendre coefficient l of (h-t) q(t)
    u = [[Q(0), j] for j in q + [Q(0)]]
    for j, w in enumerate(q):
        if j:
            u[j - 1][0] -= w * Q(j, 2 * j + 1)
        u[j + 1][0] -= w * Q(j + 1, 2 * j + 1)
    slope = (w2 - w1) / (hi - lo)
    W0 = [w1 - lo * slope, slope]
    for h, v in combinations_with_replacement((lo, hi), 2):
        wt = [Q(0)] + [
            -evaluate(u[i], h) * evaluate(u[i], v) / m[i] for i in range(1, len(u))
        ]
        lower = (evaluate(W0, h) + evaluate(W0, v)) / 2
        leaves.append(certify(Q(".36"), Q(".922"), add([-lower], legendre(wt, X))))
    loss = sum(x * x / (2 * y) for x, y in zip(e[1:], m[1:]) if y)
    base = (351 * m[0] - Q(27, 2) * sum(m[1:]) - loss + 24 * z - U) / 3
    D = scale(-27, u[0])
    for i in range(1, len(u)):
        J = legendre([0] * i + [1], X)
        D = plus(
            D, scale(-1 / m[i], mul(u[i], add(scale(e[i], J), scale(Q(1, 2), u[i]))))
        )
    # Check A(r)+c*((2p a_r-a_r^2-p^2)/k-1) >= -0.679,
    # after multiplication by r*(4-r^2). The radical has positive sign.
    V = [4, 0, -1]
    P = mul(
        V,
        add(
            [1],
            mul(X, add([base + Q(".679") - c * (1 + p * p / k)], legendre(e, chord))),
        ),
    )
    P = add(P, [0, 0, 0, -c / k])
    S = [0, 0, 2 * c * p / k]
    leaves.append(certify(a, b, P, add(mul(square(S), V), scale(-1, square(P)))))
    # Check D(h)+W0(h)+c*(2p b_h-k b_h^2) >= 0.689.
    V = [1, 0, -1]
    P = add(mul(V, plus(D, W0, [-Q(".689")])), [0, 0, -c * k])
    S = [0, 2 * c * p]
    leaves.append(certify(lo, hi, P, add(mul(square(S), V), scale(-1, square(P)))))
    print(
        "Trivalent hull vertex excluded. Bernstein intervals",
        leaves,
        "total",
        sum(leaves),
    )
    print("Lower bound under this hypothesis", U + 3 * Q(".010"))


def area():
    # Euclidean circumradius <= b/2. Every spherical face has area > .112.
    # Twice the sine and complementary sine of arcsin(a/b) multiplied.
    q = a * a / (b * b)
    require(min(4 * q * (1 - q), Q(3, 4)) * (lo * a * a / 2) ** 2 > Q(".112") ** 2)
    # A three-cycle has all products >= t. Bound its smaller area.
    t = Q(".363")
    require(1 - b * b / 2 > t)
    z = Q(".401")
    require((1 - t) ** 2 * (1 + 2 * t) < (1 + 3 * t) ** 2 * z * z)
    require(2 * (z - z**3 / 3 + z**5 / 5) < Q(".77") < 7 * Q(".112"))
    print("All 3-cycles are facial. Every hull triangulation is 4-connected.")


if __name__ == "__main__":
    verify()
    area()
