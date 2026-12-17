"""Strengthen the 0.90 common-contact exclusion using the packing of a larger lens."""

import json
from itertools import product
from pathlib import Path

from check import Q, bound, get_h, prove_lp, require
from flint import arb
from gap_check import forms

D = Path(__file__).parent.resolve()

data = json.loads((D / "certificate.json").read_text())
p = [Q(v, data["scale"]) for v in data["p"]]


def geometry(lo, hi, cut):
    T = 1 - Q(562, 1000) ** 2 / 2
    A = 1 - Q(9, 10) ** 2 / 2
    B = 1 - Q(cut, 1000) ** 2 / 2
    corners = [(a + b, abs(a - b)) for a, b in product([B, T], [B, A])]
    for k in range(lo, hi):
        a, b = Q(k, 1000), Q(k + 1, 1000)
        V = [(u, v, 1 - u * u / (4 - b * b) - v * v / (a * a)) for u, v in corners]
        for x, y, z in V:
            require(z > 0)
            for X, Y, Z in V:
                M = T - x * X / (4 - a * a) + y * Y / (a * a)
                require(M < 0 or z * Z > M * M)


def row(record):
    d, c, v = record
    require(all(type(z) is int for z in [d, c, *v]))
    return Q(c, 10**14), get_h(p, [Q(z, 10**14) for z in v], 4)


def run(rows):
    prove_lp(p)
    end = 876
    for b, n, left, right in rows:
        lo, hi = left[0], right[0]
        require(900 <= b < 1200 and lo == end and lo < hi <= 1175 and 1 <= n <= 64)
        if b > 900:
            geometry(lo, hi, b)
        rr = forms(p, row(left), row(right), Q(lo, 1000), Q(hi, 1000))
        res = min(
            2 * bound(C, A, Q(562, 1000), n, Q(9, 10))
            + 24 * bound(C, A, Q(562, 1000), n, Q(b, 1000))
            for C, A in rr
        )
        print(lo, hi, b, n, "margin", float(arb(res)), flush=True)
        require(res > 0)
        end = hi
    require(end == 1140)
    print("PASS. Common 0.90 contact for all chords from 0.876 to 1.140.")


if __name__ == "__main__":
    run(json.loads((D / "gap.json").read_text()))
