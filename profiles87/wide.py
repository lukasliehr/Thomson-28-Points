"""Marked incidence prices over all admissible Delaunay triangles."""

import sys
from check import (
    HERE,
    Q,
    S,
    U,
    X,
    Certificate,
    json,
    arb,
    angular,
    positive,
    lru_cache,
    time,
)
from boxes import boxes, alpha, mu_bound, mu_table, T, u, v, z, G, chord, S as PREC


class Wide(Certificate):
    def __init__(self, name):
        super().__init__(name, True)
        data = json.loads((HERE / (name + ".json")).read_text())
        self.mu = data["mu"]
        self.ell = data["ell"]
        assert all(type(a) is int and a >= 0 for a in [self.ell] + sum(self.mu, []))
        assert len(self.mu) == 2 and PREC == 10 * S

    def verify(self, eps, extra):
        start = time.monotonic()
        for tag, i in enumerate([0, 1, 2, 1, 2]):
            f = self.polys[i] + Q(self.c[tag], S)
            if tag == 4:
                f -= Q(self.L, S) * X**2
            positive(1 - X * f, Q(903, 1000), Q(2))
        for f in self.polys[:2]:
            positive(X**3 * (40 + f.derivative().derivative()) - 2, u, z)
        mu = [[Q(a, S) for a in row] for row in self.mu]
        charge = [mu_table(row) for row in mu]
        limits = [mu_bound(row) for row in mu]

        @lru_cache(None)
        def side(i, k):
            r = Q(chord(i), G)
            return int(((1 / r - self.polys[k](r)) * PREC / 2).floor())

        @lru_cache(None)
        def fee(i):
            return sum(
                Q(max(0, 10 * (chord(i) - k * G // 100)) ** 2 * self.J[ix] * 10, G**2)
                for ix, k in enumerate([70, 74, 78, 80, 82, 84])
            )

        leaves = 0
        for role in [0, 1, 2]:
            allowed = [
                row
                for row, (d, k, j) in zip(self.C[:-1], self.classes[:-1])
                if [d - 2 * k, 2 * k - 2 * j, 2 * j][role]
            ]
            beta = [Q(row[3], S) for row in allowed + ([self.C[-1]] if role else [])]
            modes = [(0, 0, 0), (1, 0, 0), (1, 1, 0)]
            if role:
                modes += [(0, 0, 1), (1, 0, 1)]
            for mode in modes:
                w = sum(mode)
                kinds = (int(role > 0), int(role > 0), 0)

                def bound(d):
                    ceiling = 20 + angular(beta, T(z) if w else T(v), d)
                    if role == 1:
                        ceiling += 200 * Q(sum(self.J), S)
                    if role == 2:
                        ceiling += Q(self.L, S)
                    ceiling += sum(max(limits[j]) for j, k in zip(kinds, mode) if k)
                    return ceiling

                @lru_cache(None)
                def floor(i, j, k):
                    value = 10 * self.ell * w + (eps[role] + w * extra) * (
                        PREC // 10**6
                    )
                    value += side(i, kinds[0]) + side(j, kinds[1]) + side(k, 0)
                    if role == 0:
                        value -= sum(int(fee(a).ceil()) for a in [i, j, k])
                    if role == 1:
                        value += int(fee(k).floor())
                    if role == 2:
                        value += (
                            10
                            * self.L
                            * (chord(k) ** 2 - 2 * (chord(i) ** 2 + chord(j) ** 2))
                        ) // (2 * G**2)
                    for idx, (a, b, c) in enumerate([(i, j, k), (j, k, i), (k, i, j)]):
                        if mode[idx]:
                            value += charge[kinds[idx]](a, b, c)
                        pool = [self.C[-1]] if role and idx == 2 else allowed
                        ang = alpha(a, min(b, c), max(b, c))
                        value -= max(
                            10 * row[role] + (row[3] * ang + S - 1) // S for row in pool
                        )
                    return value

                leaves += boxes(
                    mode, floor, bound, lambda i, j, k: i >= j and (role or j >= k)
                )
                floor.cache_clear()

        def lower(s, L):
            return min(self.lower(s, q, eps) for q in (self.r, self.R)) - 2 * L * (
                Q(self.ell, S) + Q(extra, 10**6)
            )

        print(
            self.name,
            "leaves",
            leaves,
            round(time.monotonic() - start, 2),
            "s",
            flush=True,
        )
        return lower


CASES = [
    ((6, 0, 9), [210] * 3, 0),
    ((5, 0, 4), [45] * 3, 0),
    ((4, 4, 1), [22] * 3, 0),
    ((3, 5, 3), [33] * 3, 0),
    ((2, 6, 5), [34, 36, 36], 13),
]


def main():
    allowed = [
        tuple(map(int, line.split()))
        for line in (HERE.parent / "incidence/profiles.txt")
        .read_text()
        .splitlines()[1:]
    ]
    assert len(allowed) == 927 and all(
        c + d * 2 <= 9 and L <= 9 for _, c, d, L, _ in allowed
    )
    allowed = [row for row in allowed if row[0] <= 6]
    for (m, ss, Lmax), eps, extra in CASES:
        C = Wide(f"g{m}_{ss}_{9 if m == 6 else 2 if m == 4 else Lmax}")
        assert [C.m, C.s, C.r, C.R] == [m, ss, 0, m * (m - 1) // 2]
        lower = C.verify(eps, extra)
        val = min(lower(s, Lmax) for s in range(ss, 10))
        assert val > U
        print("n4>=", m, "s>=", ss, "L<=", Lmax, "gives", float(arb(val)), flush=True)
        allowed = [
            row
            for row in allowed
            if row[0] < m
            or row[1] + 2 * row[2] < ss
            or lower(row[1] + 2 * row[2], row[3]) <= U
        ]
    assert all(a <= 5 and (a < 5 or L >= 5) for a, b, c, L, p in allowed)
    assert all(a < 4 or b + 2 * c < 5 or L >= 7 for a, b, c, L, p in allowed)
    assert len(allowed) == 818 and len(set(row[:3] for row in allowed)) == 69
    table = "n4 n7 n8 L p\n" + "".join(
        " ".join(map(str, row)) + "\n" for row in allowed
    )
    path = HERE / "profiles.txt"
    if "--write" in sys.argv:
        path.write_text(table)
    assert path.read_text() == table
    print(
        "Final hull/face profiles",
        len(allowed),
        "hull profiles",
        len(set(row[:3] for row in allowed)),
        flush=True,
    )
    for m in range(2, 6):
        for s in range(8):
            K = [L for a, b, c, L, p in allowed if a == m and b + 2 * c == s]
            if K:
                print(m, s, min(K), max(K))


if __name__ == "__main__":
    main()
