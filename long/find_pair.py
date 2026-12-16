"""Generate candidate inequalities for cofacial pairs."""

import json
from math import factorial, sqrt
from pathlib import Path

from search import coeffs, fit


def row(hi, d=1.078):
    h = hi / 1e6
    lb, cm, x, p = fit(h, d=d, cap=True, n=34, its=7, refine=True)
    print("generating", hi, d, lb, cm, flush=True)
    gs = [
        (-1) ** k
        * sqrt((2 if k else 1) * factorial(l - k) / factorial(l + k))
        / (1 - h * h) ** (0.5 * k)
        for l, k in coeffs(p)
    ]
    return [hi, *[round(1e23 * v) for v in [*cm, *x * gs]]]


if __name__ == "__main__":
    knots = [838000, 838600, 839200, 839800, 840400, 841000, 841600, 842000, 842400]
    rows = []
    for h in knots:
        rows.append(row(h))
        Path("pair78.json").write_text(json.dumps(rows, indent=1) + "\n")
