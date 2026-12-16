"""Integer-only interval verification of graph cells. Python 3 + NumPy."""

from math import comb, lcm, isqrt
from fractions import Fraction as Q
import numpy as np
from pathlib import Path
from functools import lru_cache

N = 28
tab = 2**25
I, J = np.triu_indices(N, 1)
home = Path(__file__).parent
graphs = (home / "h6.txt").read_text().splitlines()


def types(idx):
    a = np.zeros((N, N), np.int64)
    size, rows = graphs[idx].split(" ")
    assert int(size) == N and len(rows.split(",")) == N
    for i, adj in enumerate(rows.split(",")):
        assert len(adj) == len(set(adj)) and len(adj) in (5, 6)
        for v in adj:
            assert 0 <= ord(v) - 97 < N
            a[i, ord(v) - 97] = 1
    assert np.array_equal(a, a.T) and not a.diagonal().any()
    k = (a @ a)[I, J]
    return np.where(a[I, J], -1, k)


@lru_cache(None)
def interval_table(lo, hi, pieces, d):
    grid = 10**10
    u = isqrt(int((2 - 2 * hi) * grid**2))
    v = isqrt(int((2 - 2 * lo) * grid**2)) + 1
    denom = grid * pieces
    n = 2 * d + 1
    L = lcm(*(comb(n, j) for j in range(1, n + 1, 2)))
    base = L * 4**d * denom**n
    coeff = []
    for m in range(d + 1):
        p = 2 * m + 1
        z = (L // comb(n, p)) * 4 ** (d - m) * denom ** (n - p)
        coeff.append(
            [
                z * comb(n - i, p - q) * comb(i, q)
                for i in range(n + 1)
                for q in range(p + 1)
            ]
        )
    out = []
    for h in range(pieces):
        a = u * (pieces - h) + v * h
        b = a + v - u
        assert 0 < a <= b
        vals = []
        for m in range(d + 1):
            p = 2 * m + 1
            r = [a ** (p - q) * b**q for q in range(p + 1)]
            row = coeff[m]
            vals.append(
                [
                    sum(row[i * (p + 1) + q] * r[q] for q in range(p + 1))
                    for i in range(n + 1)
                ]
            )
        for i in range(n + 1):
            # Bernstein coefficients of r P_j(1-r^2/2), normalized by that of r.
            outrow = [tab * base // vals[0][i]]
            for j in range(1, d + 1):
                y = sum(
                    (-1) ** m * comb(j, m) * comb(j + m, m) * vals[m][i]
                    for m in range(j + 1)
                )
                outrow.append((tab * y) // vals[0][i])
            out.append(outrow)
    assert max(abs(j) for c in out for j in c) <= 2 * tab
    return np.array(out, dtype=np.int64).T.copy()
