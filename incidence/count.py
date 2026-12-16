"""Incidence bounds from hull triangle angles and spokes of the same length."""

from boxes import (
    G,
    HERE,
    Q,
    S,
    U,
    X,
    alpha,
    arb,
    boxes,
    chord,
    lag,
    legs,
    lru_cache,
    mu_bound,
    mu_table,
    positive,
    T,
    u,
    v,
    z,
)
from time import monotonic
import json
import sys


def stars():
    for d in range(4, 9):
        for k in range(d - 2):
            if d == 8 and k < 2:
                continue
            for e in range(max(0, 2 * k - d), 1 + k // 2):
                for a in range(1 + d - 2 * k + e):
                    for b in range(1 + k - 2 * e):
                        K = (d - 2 * k + e - a, a, 2 * k - 2 * e - b, e, b)
                        yield d, k, e, d - k - K[0], K


def angular(betas, a, D):
    # Upper bound on any pure second derivative of -sum beta_i alpha_i.
    M = -min(betas)
    w = max(betas) - min(betas)
    b = T(u)
    V = w * (b - a) / (1 - b)
    dev = max(w, (V + w) / 2)
    F = dev + M * (1 - 2 * a / (1 + b))
    Z = max(
        (1 - a * a) ** 2 * (dev + M * (2 * b / (1 + a) - 1)) / 2,
        2 * (1 - a) * (b * b - a) * (dev + M * (1 - a) ** 2 / (1 + a)),
    )
    return (F + V + Z / D**2) / D


class Row:
    def __init__(self, name, epsilon):
        self.name = name
        t = json.loads((HERE / "fees" / (name + ".json")).read_text())
        self.h = t["H"]
        self.opp = t["opp"]
        self.mu = t["mu"]
        self.transfer = t["transfer"]
        self.labels = t["labels"]
        self.dual = t["dual"]
        self.eps = [q * (S // 10**6) for q in epsilon]
        assert len(self.eps) == 3
        assert all(
            type(x) is int
            for x in [*self.h, self.opp, *self.mu, *self.transfer, *self.dual]
            + sum(self.labels, [])
        )
        assert min(self.h[1:]) >= 0 and self.opp >= 0 and min(self.transfer) >= 0
        assert all(len(q) == 7 and q[5] <= 0 and q[6] >= 0 for q in self.labels)
        assert len(self.mu) == len(self.transfer) == 3 and len(self.dual) == 3
        assert self.dual[-1] >= 0

    def check(self):
        start = monotonic()
        H = legs(self.h) / S
        price = Q(self.opp, S)
        tau = Q(11, 10)
        positive(1 - X * (H - Q(1, 10**7)), v, Q(2))
        positive(1 - X * (H + price * (tau - X**2) - Q(1, 10**7)), v, Q(2))
        positive(X**3 * (18 + H.derivative().derivative()) - 2, u, z)
        mu = [Q(x, S) for x in self.mu]
        charge = mu_table(mu)
        axis, other = mu_bound(mu)
        tr = lag([Q(x, S) for x in self.transfer])
        opp2 = price * (
            20 * (4 * z * z - tau - v * v) / (z - v) ** 2 + 20 * z / (z - v) + 2
        )
        beta = [Q(row[5], S) for row in self.labels]
        spoke = 4 * max(Q(row[6], S) for row in self.labels)

        @lru_cache(None)
        def res(i):
            r = Q(chord(i), G)
            return int(((1 / r - H(r)) * S).floor())

        @lru_cache(None)
        def hinge(i):
            r = Q(chord(i), G)
            return int((max(Q(0), Q(7, 10) - r) ** 2 * S).floor())

        @lru_cache(None)
        def opp(i, w):
            r = Q(chord(i), G)
            y = price * (1 - ((z - r) / (z - v)) ** 5)
            b = y * (tau + r * r) + (2 * w - 3) * tr(r)
            return int((b * S).floor()), int((2 * y * S).ceil())

        leaves = 0
        for w, roles in enumerate([(0, 0, 0), (1, 2, 2), (4, 4, 3)]):

            @lru_cache(None)
            def floor(i, j, k):
                value = res(i) + res(j) + res(k) + self.eps[w]
                for r, (a, b, c) in enumerate([(i, j, k), (j, k, i), (k, i, j)]):
                    if r < w:
                        add, f = opp(a, w)
                        value += (
                            add
                            + charge(a, b, c)
                            - (
                                (f * (chord(b) ** 2 + chord(c) ** 2) + G**2 - 1)
                                // (G**2)
                            )
                        )
                    angle = alpha(a, min(b, c), max(b, c))
                    h = hinge(b) + hinge(c)
                    h = -h if w else h + 2
                    value -= max(
                        row[roles[r]] + (row[5] * angle + row[6] * h + S - 1) // S
                        for row in self.labels
                    )
                return value

            def bound(D):
                m = 18 + angular(beta, T(z) if w else T(v), D) + spoke
                if w:
                    m += axis + w * other + abs(tr.derivative().derivative()[0]) + opp2
                return m

            n = boxes(
                [a < w for a in range(3)],
                floor,
                bound,
                lambda i, j, k: (w == 1 or i >= j) and (w == 2 or j >= k),
            )
            floor.cache_clear()
            leaves += n
        print(
            self.name, "leaves", leaves, round(monotonic() - start, 2), "s", flush=True
        )

    @lru_cache(None)
    def terms(self):
        b = [
            int((2 * arb.pi() * row[5]).lower().floor().unique_fmpz())
            for row in self.labels
        ]
        out = []
        for d, k, e, g, K in stars():
            score = max(
                sum(x * y for x, y in zip(row, K)) + off
                for row, off in zip(self.labels, b)
                if g <= 1 or not row[6]
            )
            out.append((d, k, e, g, K[1], K[4], score))
        return out

    def supports(self, rates, limit=False):
        # Deduct rates for k,e,a,b in order. Units 1/S.
        assert len(rates) == 4 and all(type(x) is int for x in rates)
        l, p, x, y = rates
        M = [10**25] * 9
        for d, k, e, g, a, b, score in self.terms():
            if limit and b + e > 1:
                continue
            score -= l * k + p * e + x * a + y * b
            M[d] = min(M[d], score)
        assert max(M[4:]) < 10**25
        # 2*S*(lower-U), coefficients of n4, n7, n8, long count and pentagons
        i, j, q = self.eps
        base = 756 * self.h[0] - 28 * sum(self.h[1:]) - 2 * 300 * (S // 10**7) - 52 * i
        base += 12 * M[5] + 16 * M[6] - 2 * int(U * S)
        return (
            base,
            M[4] - 2 * M[5] + M[6],
            M[7] + M[5] - 2 * M[6],
            M[8] + 2 * M[5] - 3 * M[6],
            2 * (l + x) - 2 * (j - i),
            p - 2 * x + 2 * y - (i - 2 * j + q),
        )


def profiles():
    for a in range(29):
        for b in range(29 - a):
            for c in range(29 - a - b):
                if min(12 - 2 * a + b + 2 * c, 16 + a - 2 * b - 3 * c) < 0:
                    continue
                yield a, b, c


def evaluate(cut, a, b, c, L, p):
    x, y, z, t, u, v = cut
    return x + a * y + b * z + c * t + L * u + p * v


FEES = {
    "pent2": [170] * 3,
    "widelong10": [70] * 3,
    "widedefect10": [80] * 3,
    "widedetail14": [100] * 3,
    "eight2": [115] * 3,
    "widemix10": [60] * 3,
    "opall0": [70, 175, 500],
    "widejoint14": [180, 350, 800],
    "widerare10": [150, 300, 800],
}


def basic(rows):
    pent = rows["pent2"]
    q = pent.supports([0, pent.dual[2], 0, 0])
    assert min(evaluate(q, *n, 4, 2) for n in profiles()) > 0 and min(q[-2:]) >= 0
    long = rows["widelong10"]
    q = long.supports([long.dual[2] // 2, 0, 0, 0])
    assert (
        min(evaluate(q, *n, 10, p) for n in profiles() for p in (0, 1)) > 0
        and q[-2] > 0
    )
    cuts = []
    for r in rows.values():
        w = r.dual[2]
        for l, p in [
            (0, 0),
            (w // 2, 0),
            (0, w),
            (w // 2, 2 * w),
            (-w, 0),
            (0, 4 * w),
            (w, 4 * w),
        ]:
            cuts.append(r.supports([l, p, 0, 0], True))
    return cuts


def survivors(cuts):
    out = []
    lower = 10**30
    for a, b, c in profiles():
        for p in (0, 1):
            for L in range(max(2 * p, c), 10):
                best = max(evaluate(q, a, b, c, L, p) for q in cuts)
                if best > 0:
                    continue
                out.append((a, b, c, L, p))
                lower = min(lower, best)
    assert out
    return out, lower


def describe(out, lower):
    print(
        "Profiles",
        len(out),
        len(set(j[:3] for j in out)),
        "lower",
        float(arb(U + Q(lower, 2 * S))),
        flush=True,
    )
    for p in (0, 1):
        for L in range(2 * p, 10):
            R = [(a, b, c) for a, b, c, m, r in out if m == L and p == r]
            if not R:
                continue
            print(
                "L,p",
                L,
                p,
                "count",
                len(R),
                "maxima",
                *(max(x) for x in zip(*R)),
                "defect",
                max(a + b + 3 * c for a, b, c in R),
                flush=True,
            )


def main():
    rows = {key: Row(key, eps) for key, eps in FEES.items()}
    for r in rows.values():
        r.check()
    cuts = basic(rows)
    for key, rates in json.loads((HERE / "planes.json").read_text()):
        cuts.append(rows[key].supports(rates, True))
    out, lower = survivors(cuts)
    describe(out, lower)
    assert len(out) == 927 and len(set(j[:3] for j in out)) == 75
    assert U + Q(lower, 2 * S) > Q(31040156, 100000)
    text = "n4 n7 n8 L p\n" + "".join(" ".join(map(str, row)) + "\n" for row in out)
    path = HERE / "profiles.txt"
    if "--write" in sys.argv:
        path.write_text(text)
    assert path.read_text() == text
    assert all(not p or (a + b + 3 * c <= 7 and L <= 8) for a, b, c, L, p in out)
    assert all(L or a + b + 3 * c <= 8 for a, b, c, L, p in out)
    assert sum(a <= 6 for a, b, c, L, p in out) == 919
    assert len(set((a, b, c) for a, b, c, L, p in out if a <= 6)) == 74
    assert all(
        c <= 2 and a + b + 3 * c <= 9 and a + 2 * b + 5 * c <= 14
        for a, b, c, L, p in out
    )


if __name__ == "__main__":
    main()
