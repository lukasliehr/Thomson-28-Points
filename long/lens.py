"""Common-contact strengthening via one nested lens."""

import json
import sys
from itertools import product
from pathlib import Path

D = Path(__file__).parent.resolve()
sys.path.insert(0, str(D.parent / "caps"))
from check import Q, arb, bound, prove_lp, require
from gap_check import forms
from pack import p, row


def geo(lo, hi, a, b, c):
    require(900 < a < b < c < 1100)
    T = 1 - Q(562, 1000) ** 2 / 2
    W = 1 - Q(900, 1000) ** 2 / 2

    def corners(k):
        V = 1 - Q(k, 1000) ** 2 / 2
        return [(x + y, abs(x - y)) for x, y in product([V, T], [V, W])]

    raw = [corners(k) for k in [a, b, c]]
    for i in range(10 * lo, 10 * hi):
        l, r = Q(i, 10000), Q(i + 1, 10000)
        P = [
            [(x, y, 1 - x * x / (4 - r * r) - y * y / (l * l)) for x, y in rows]
            for rows in raw
        ]
        for j, k in [(1, 1), (0, 2)]:
            for x, y, z in P[j]:
                for u, v, w in P[k]:
                    require(min(z, w) > 0)
                    q = T - x * u / (4 - l * l) + y * v / (l * l)
                    require(q < 0 or z * w > q * q)


def verify(rows):
    prove_lp(p)
    start = 1140
    for lo, hi, a, b, c, n, j, k, l, r in rows:
        require(all(type(v) is int for v in [lo, hi, a, b, c, n]))
        require(
            start == lo == j[0] == l[0] and lo < hi == k[0] == r[0] and 1 <= n <= 64
        )
        geo(lo, hi, a, b, c)
        for u, v, q, s in [(j, k, a, b), (l, r, 900, c)]:
            F = forms(p, row(u), row(v), Q(lo, 1000), Q(hi, 1000))

            def estimate(C, A):
                def g(i):
                    return bound(C, A, Q(562, 1000), n, Q(i, 1000))

                return g(900) + g(q) + 24 * g(s)

            gap = min(estimate(C, A) for C, A in F)
            print(lo, hi, q, s, float(arb(gap)), flush=True)
            require(gap > 0)
        start = hi
    require(start == 1160)
    print("PASS. Common .90 neighbor through 1.160.")


if __name__ == "__main__":
    verify(json.loads((D / "lens.json").read_text()))
