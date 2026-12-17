"""Small-cycle tests for triangulations whose sides are at most .85."""

from itertools import product
from flint import fmpq as Q, arb as A, ctx

ctx.prec = 120
b = 1 - Q(562, 1000) ** 2 / 2
a = 1 - Q(85, 100) ** 2 / 2


def require(p):
    if not p:
        raise ArithmeticError("geometric test failed")


def tri(cut, maxdot):
    for x, y, z in product((a, maxdot), (a, b), (a, b)):
        require(
            1 + 2 * x * y * z - x * x - y * y - z * z
            > A(cut / 2).tan() ** 2 * (1 + x + y + z) ** 2
        )


def polygon(k, r):
    p = A.pi()
    return 2 * k * ((p / k).cos() / (1 - r * r / 4).sqrt()).asin() - (k - 2) * p


if __name__ == "__main__":
    require((a - b * b) / (1 - b * b) > -Q(1, 2))
    require((1 + 2 * a) / 3 > b * b)
    for y, z in product((a, b), repeat=2):
        for x in (a, b):
            c = A(x - y * z) / A((1 - y * y) * (1 - z * z)).sqrt()
            require(c < (2 * A.pi() / 9).cos() and c > A("-0.5"))
    lo, large = Q(14645, 100000), Q(1694, 10000)
    tri(lo, b)
    tri(large, 1 - Q(78, 100) ** 2 / 2)
    for k, j in [(4, 2), (5, 4)]:
        n = 2 * j + k - 2
        for r, S in [(A(".78"), n * lo), (A(".85"), (n - 1) * lo + large)]:
            require(2 * k * (r / 2).asin() < 2 * A.pi())
            require(polygon(k, r) < S)
            print(
                "cycle",
                k,
                "chord cap",
                float(r),
                "area upper",
                polygon(k, r),
                "area required",
                float(A(S)),
            )
    print(
        "PASS  Degrees 4 to 8, empty small triangles and the two small-cycle inequalities"
    )
