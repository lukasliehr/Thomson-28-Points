"""Rational and Arb replay for high degrees in a short hull triangulation."""

import json, sys, time
from pathlib import Path
from itertools import product
from functools import lru_cache
from flint import fmpq as Q, arb, ctx

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "incidence"))
from boxes import X, legs, positive, U
from count import angular

if not __debug__:
    raise SystemExit("Assertions required.")
S = 10**12
ctx.prec = 96


def classes(m, wide=False):
    yield [4, 0, 0]
    for d in range(5, 9 if wide else 8):
        for k in range(min(m, d // 2) + 1):
            for j in range(max(0, 3 * k - d), 1 + min(k, k * (k - 1) // 2)):
                yield [d, k, j]
    yield [4, 0, 0]


class Grid:
    def __init__(self, top):
        self.lo = Q(562, 1000)
        self.hi = Q(top, 1000)
        self.N = 4096
        self.G = 1000 * self.N
        self.P = 2 * self.G**2
        self.r = [562 * self.N + (top - 562) * i for i in range(self.N + 1)]
        self.t = [self.P - i * i for i in self.r]
        d2 = min(
            self.P**3 + 2 * a * b * c - self.P * (a * a + b * b + c * c)
            for a, b, c in product([self.t[0], self.t[-1]], repeat=3)
        )
        self.D = Q(25, 100)
        assert d2 >= self.D**2 * self.P**3

    @lru_cache(maxsize=400000)
    def angle(self, i, j, k):
        a, b, c = self.t[i], self.t[j], self.t[k]
        co = (
            arb(self.P * a - b * c)
            / arb((self.P**2 - b**2) * (self.P**2 - c**2)).sqrt()
        )
        return int((co.acos() * S).lower().floor().unique_fmpz())


@lru_cache(None)
def grid(top):
    return Grid(top)


class Certificate:
    def __init__(self, name, wide=False):
        self.name = name
        data = json.loads((HERE / (name + ".json")).read_text())
        self.top, self.m, self.s, self.r, self.R, D, _ = data["options"]
        self.H = data["H"]
        self.c = data["c"]
        self.L = data["L"]
        self.J = data["J"]
        self.C = data["coeff"]
        self.dual = data["dual"]
        self.classes = list(classes(self.m, wide))
        assert self.classes == data["labels"]
        assert all(
            type(v) is int
            for v in sum(self.H, [])
            + self.c
            + [self.L]
            + self.J
            + sum(self.C, [])
            + self.dual
            + data["options"]
        )
        assert self.m >= 2 and 0 <= self.r <= self.R <= self.m * (self.m - 1) // 2
        assert (
            (self.top == 1092 if wide else 562 < self.top <= 900)
            and len(self.H) == 3
            and all(len(row) == D for row in self.H)
        )
        assert len(self.C) == len(self.classes) and all(
            len(row) == 4 and row[-1] <= 0 for row in self.C
        )
        assert self.L >= 0 and len(self.J) == 6 and min(self.J) >= 0
        assert len(self.dual) == 6 and self.dual[-1] >= 0 and len(self.c) == 5
        for a, b, c in zip(*self.H):
            assert min(a, c) >= 0 and a * c >= b * b
        self.g = None if wide else grid(self.top)
        self.polys = [legs([0] + r) / S for r in self.H]

    def lower(self, s, q, epsilon):
        m = self.m
        assert self.s <= s <= 9 and self.r <= q <= self.R
        c = self.c
        value = (
            ((28 - m) * (27 - m) // 2 - 78 + 4 * m) * c[0]
            + (m * (20 - m) + 2 * q) * c[1]
            + (m * (m - 1) // 2 - q) * c[2]
            + (4 * m - 2 * q) * c[3]
            + q * c[4]
        )
        value -= ((28 - m) * sum(self.H[0]) + m * sum(self.H[2]) + 1) // 2
        value += sum(
            i * j
            for i, j in zip(
                [12 - 2 * m + s, 16 + m - 2 * s, s, 4 * m, 2 * q, 2 * m], self.dual
            )
        )
        value += (
            (4 * m - 2 * q) * self.C[-1][1]
            + 2 * q * self.C[-1][2]
            + int((2 * m * arb.pi() * self.C[-1][3]).lower().floor().unique_fmpz())
        )
        shortfall = 0
        for (d, k, h), row in zip(self.classes[:-1], self.C[:-1]):
            price = (
                (d - 2 * k) * row[0]
                + 2 * (k - h) * row[1]
                + 2 * h * row[2]
                + int((2 * arb.pi() * row[3]).lower().floor().unique_fmpz())
            )
            expect = sum(
                i * j
                for i, j in zip(
                    [
                        2 * (d == 4) + (d == 5),
                        (d == 6) - (d == 4) - (d == 8),
                        int(d == 7) + 2 * (d == 8),
                        k,
                        h,
                        k * (d >= 6),
                    ],
                    self.dual,
                )
            )
            shortfall = max(shortfall, expect - price)
        value -= (28 - m) * shortfall
        value -= sum(
            t * n for t, n in zip(epsilon, [52 - 4 * m, 4 * m - 2 * q, 2 * q])
        ) * (S // 10**6)
        return Q(value, S)

    def verify(self, eps):
        start = time.monotonic()
        g = self.g
        for tag, i in enumerate([0, 1, 2, 1, 2]):
            f = self.polys[i] + Q(self.c[tag], S)
            if tag == 4:
                f -= Q(self.L, S) * X**2
            positive(1 - X * f, Q(970 if tag in (1, 2) else 903, 1000), Q(2))
        for f in self.polys[:2]:
            positive(X**3 * (40 + f.derivative().derivative()) - 2, g.lo, g.hi)

        @lru_cache(None)
        def side(i, k):
            r = Q(g.r[i], g.G)
            return int(((1 / r - self.polys[k](r)) * S / 2).floor())

        @lru_cache(None)
        def fee(i):
            return sum(
                Q(max(0, 10 * (g.r[i] - k * g.G // 100)) ** 2 * self.J[ix], g.G**2)
                for ix, k in enumerate([70, 74, 78, 80, 82, 84])
            )

        leaves = 0
        for role in [0, 1, 2]:
            if (role == 2 and self.R == 0) or (role == 1 and 2 * self.r == 4 * self.m):
                continue
            allowed = [
                row
                for row, (d, k, j) in zip(self.C[:-1], self.classes[:-1])
                if [d - 2 * k, 2 * k - 2 * j, 2 * j][role]
            ]
            beta = [Q(row[3], S) for row in allowed + ([self.C[-1]] if role else [])]
            ceiling = 20 + angular(beta, 1 - g.hi * g.hi / 2, g.D)
            if role == 1:
                ceiling += 200 * Q(sum(self.J), S)
            if role == 2:
                ceiling += Q(self.L, S)

            @lru_cache(None)
            def threshold(n):
                return int(
                    (ceiling * 3 * ((g.hi - g.lo) * n / g.N) ** 2 * S / 8).ceil()
                )

            @lru_cache(None)
            def floor(i, j, k):
                value = eps[role] * (S // 10**6)
                value += side(i, int(role > 0)) + side(j, int(role > 0)) + side(k, 0)
                if role == 0:
                    value -= sum(int(fee(a).ceil()) for a in [i, j, k])
                if role == 1:
                    value += int(fee(k).floor())
                if role == 2:
                    value += (
                        self.L * (g.r[k] ** 2 - 2 * (g.r[i] ** 2 + g.r[j] ** 2))
                    ) // (2 * g.G**2)
                for idx, (a, b, c) in enumerate([(i, j, k), (j, k, i), (k, i, j)]):
                    pool = [self.C[-1]] if role and idx == 2 else allowed
                    ang = g.angle(a, min(b, c), max(b, c))
                    value -= max(
                        row[role] + (row[3] * ang + S - 1) // S for row in pool
                    )
                return value

            stack = [(0, 0, 0, g.N)]
            while stack:
                i, j, k, n = stack.pop()
                if i > j or (not role and j > k):
                    continue
                corners = product(*[(a, a + n) for a in (i, j, k)])
                raw = min(floor(*p) for p in corners)
                if raw > threshold(n):
                    leaves += 1
                    continue
                assert raw > 0 and n > 1, (role, i, j, k, n, raw, threshold(n))
                n //= 2
                stack.extend((*p, n) for p in product(*[(a, a + n) for a in (i, j, k)]))
            floor.cache_clear()
        lb = min(self.lower(s, q, eps) for s in [self.s, 9] for q in [self.r, self.R])
        print(
            self.name,
            "leaves",
            leaves,
            "lower",
            float(arb(lb)),
            "margin",
            float(arb(lb - U)),
            round(time.monotonic() - start, 2),
            "s",
            flush=True,
        )
        return lb


def run(top, entries):
    for (m, s, r, R), tol in entries:
        c = Certificate(f"r{top}_{m}{s}{r}{R}")
        assert [c.top, c.m, c.s, c.r, c.R] == [top, m, s, r, R]
        lower = c.verify([tol] * 3 if type(tol) is int else tol)
        assert lower > U


def main():
    run(
        870,
        [
            ((4, 0, 0, 6), 170),
            ((3, 3, 0, 3), 76),
            ((2, 4, 0, 1), 130),
            ((3, 2, 0, 1), 60),
        ],
    )
    print("PASS at .870. n4<=3. With n4=3, n7<=2. With n4=2, n7<=3.")
    print("The 3-four 2-seven case requires at least two shared rims.")
    run(875, [((2, 4, 0, 1), 33)])
    run(890, [((4, 0, 0, 6), 35), ((3, 4, 0, 3), 25), ((2, 5, 0, 1), 120)])
    print(
        "PASS at .890. n4<=3. With n4=3, n7<=3. With n4=2, n7<=4, or <=3 through .875."
    )


if __name__ == "__main__":
    main()
