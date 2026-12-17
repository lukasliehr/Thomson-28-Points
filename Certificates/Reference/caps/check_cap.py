"""Exact covering certificate. Usage: python3 check_cap.py (no dependencies)."""

import json
from fractions import Fraction as F
from math import comb
from pathlib import Path


def add(a, b):
    v = [0] * max(len(a), len(b))
    for p in (a, b):
        for i, x in enumerate(p):
            v[i] += x
    return v


def mul(a, b):
    v = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            v[i + j] += x * y
    return v


def legendre_sum(c, t):
    # Evaluate sum c_l P_l(t) for a polynomial t.
    a, b = [F(1)], t
    p = mul(a, c[:1])
    for l in range(1, len(c)):
        p = add(p, mul(b, [c[l]]))
        a, b = b, mul(add(mul(b, mul(t, [2 * l + 1])), mul(a, [-l])), [F(1, l + 1)])
    return p


def certify(p):
    # Strictly positive on [0,1] via Bernstein subdivisions.
    n = len(p) - 1
    v = [
        sum(F(p[k]) * comb(j, k) / comb(n, k) for k in range(j + 1))
        for j in range(n + 1)
    ]

    def test(b, d):
        if min(b) > 0:
            return 1
        if d == 0 or min(b[0], b[-1]) <= 0:
            raise ValueError("failed positivity")
        a = [b[0]]
        c = [b[-1]]
        while len(b) > 1:
            b = [(u + v) / 2 for u, v in zip(b, b[1:])]
            a.append(b[0])
            c.append(b[-1])
        return test(a, d - 1) + test(c[::-1], d - 1)

    return test(v, 30)


def main():
    data = json.loads(Path(__file__).with_name("cap.json").read_text())
    h, q, m = (data[k] for k in ("H", "Q", "M"))
    S = 10**12
    if (
        len(h) != 16
        or len(q) != 15
        or any(x < 0 or (x == 0 and y != 0) for x, y in zip(h[1:], q))
    ):
        raise ValueError("invalid coefficient list")
    a = certify(add([S], mul([0, -2], legendre_sum(h, [1, 0, -2]))))
    b = certify(legendre_sum([-m] + q, [-1, F(1826, 1000)]))
    L = (
        378 * h[0]
        - F(28, 2) * sum(h[1:])
        + 28 * m
        - sum(F(y * y, 2 * x) for x, y in zip(h[1:], q) if x)
    ) / S
    if L <= F("310.494"):
        raise ValueError("insufficient bound")
    print(
        f"Cap OK: {a}+{b} Bernstein leaves. Empty cap at 826/1000 implies E > 310.494."
    )


if __name__ == "__main__":
    main()
