"""No empty contact semicircle. Rational one-dimensional Bernstein certificate."""

import sys, json
from flint import arb
from pathlib import Path
from math import factorial

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "caps"))
from check import P, Q, require, derivative, bern, x, U, prove_lp


def subdivide(rows, short, d=24):
    a, b, end, f, g, h, q = rows
    if min(a) > 0 and (
        short
        and min(b) > 0
        and (min(end) > 0 or max(f) < 0)
        or min(end) > 0
        and (min(f) > 0 and (min(g) > 0 or min(h) > 0 or min(q) >= 0))
    ):
        return 1
    require(d > 0)

    def split(row):
        L = []
        R = []
        while row:
            L.append(row[0])
            R.append(row[-1])
            row = [(p + q) / 2 for p, q in zip(row, row[1:])]
        return L, R[::-1]

    return sum(subdivide(s, short, d - 1) for s in zip(*(split(row) for row in rows)))


def main():
    data = json.loads((HERE.parent / "caps" / "certificate.json").read_text())
    p = [Q(z, data["scale"]) for z in data["p"]]
    prove_lp(p)
    m, c, *w = [Q(v, 10**14) for v in json.loads((HERE / "sector.json").read_text())]
    keys = [(l, k) for l in range(1, len(p)) if p[l] for k in range(min(l + 1, 3))]
    cost = sum(
        v * v * Q(factorial(l + k), (2 if k else 1) * factorial(l - k)) / (2 * p[l])
        for (l, k), v in zip(keys, w, strict=True)
    )
    lower = Q(27, 2) * (27 * p[0] - sum(p)) + 27 * m - cost
    require(lower > U)
    r = x
    t = 1 - r * r / 2
    T = 1 - t * t
    z = [
        sum(v * derivative(P[l], j)(t) for (l, k), v in zip(keys, w) if j == k)
        for j in range(3)
    ]
    # For -sqrt(T) <= v <= 0 or sqrt(T) we need a-b*v+d*v^2 > 0.
    a = r * r - r**3 * (m + z[0] - T * z[2])
    b = c + r**3 * z[1]
    d = -2 * r**3 * z[2]
    end = a + d * T
    polys = [a, b, end, end**2 - b**2 * T, 4 * a * d - b * b, b * b - 4 * d * d * T, -d]
    n = sum(
        subdivide([bern(g, L, R) for g in polys], short)
        for L, R, short in [(Q(562, 1000), Q(9, 10), True), (Q(9, 10), Q(2), False)]
    )
    print(
        f"No empty contact semicircle. E > 310.491543 for an empty sector, {n} leaves, margin {float(arb(lower - U)):.8f}."
    )


if __name__ == "__main__":
    main()
