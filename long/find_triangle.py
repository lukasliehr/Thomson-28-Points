"""Generate candidate inequalities for supporting triangles."""

import json
from math import factorial, sqrt
from pathlib import Path

from search import coeffs, fit


def row(i):
    h = i / 10**6
    d = min(0.85, sqrt(3 * (1 - h * h)) - 1e-10)
    lb, cm, x, p = fit(h, d=d, b=d, n=28, its=5, refine=True)
    print(i, lb, flush=True)
    gs = [
        (-1) ** k
        * sqrt((2 if k else 1) * factorial(l - k) / factorial(l + k))
        / (1 - h * h) ** (0.5 * k)
        for l, k in coeffs(p)
    ]
    return [i, *[round(1e23 * v) for v in [*cm, *x * gs]]]


if __name__ == "__main__":
    knots = [
        838000,
        841000,
        844000,
        847000,
        850000,
        853000,
        856000,
        859000,
        862000,
        865000,
        867500,
        869500,
        870500,
        871350,
    ]
    rows = []
    for i in knots:
        rows.append(row(i))
        Path("triangle.json").write_text(json.dumps(rows, indent=1) + "\n")
