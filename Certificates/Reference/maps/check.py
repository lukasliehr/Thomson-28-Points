"""Angular energy bounds used by replay.py and fast.py."""

from pathlib import Path
from functools import lru_cache
from itertools import product, combinations
import numpy as np
from flint import fmpq as Q, fmpq_poly as Poly, arb, ctx

HERE = Path(__file__).resolve().parent
from check_exclusions import types, N, I, J, graphs, tab, interval_table

ctx.prec = 96
X = Poly([0, 1])
S = 2**21
A = 10**10
P = 378
LO = Q(560, 1000)
CUT = Q(87, 100)
end = Q(8432, 10**4)
E = Q(310491543000, 10**9)


def require(c):
    if not c:
        raise ArithmeticError("certificate failed")


@lru_cache(None)
def leg(l):
    if not l:
        return Poly([1])
    if l == 1:
        return 1 - X * X / 2
    return ((2 * l - 1) * leg(1) * leg(l - 1) - (l - 1) * leg(l - 2)) / l


def positive(p, lo=LO, hi=CUT):
    from math import comb

    v = p(lo + (hi - lo) * X)
    d = v.degree()
    b = [
        int(
            (
                sum(v[j] * Q(comb(k, j), comb(d, j)) for j in range(k + 1)) * 2**60
            ).floor()
        )
        for k in range(d + 1)
    ]
    stack = [(b, 0)]
    while stack:
        z, n = stack.pop()
        if min(z) > 0:
            continue
        require(n < 24 and z[0] > 0 and z[-1] > 0)
        L = []
        R = []
        while z:
            L.append(z[0])
            R.append(z[-1])
            z = [(a + b) // 2 for a, b in zip(z, z[1:])]
        stack.extend([(L, n + 1), (R[::-1], n + 1)])


def curvature(width=870):
    # Bound one pure second derivative by C. See README.md.
    require(815 <= width <= 920)
    bound = Q(width, 1000)
    a, b = 1 - bound**2 / 2, end
    low = Q(1, 4)
    for x, y, z in product((a, b), repeat=3):
        require(1 + 2 * x * y * z - x * x - y * y - z * z > low**2)
    H, delta = Q(1), Q(1, 2)
    f = delta * max(1, (1 + (b - a) / (1 - b)) / 2) + H * max(
        1 - 2 * a / (1 + b), 2 * b / (1 + a) - 1
    )
    v = H * 2 * b * bound**2 / (1 + a) ** 2 + delta * (b - a) / (1 - b)
    w = max((1 - a * a) ** 2 / 2, bound**2 * (b * b - a))
    require(10 + (f + v + w * f / low**2) / low < (30 if width <= 870 else 36))


def faces(labels):
    M = np.zeros((N, N), np.int64)
    M[I, J] = M[J, I] = labels < 0
    D = {(int(i), int(j)): e for e, (i, j) in enumerate(zip(I, J))}
    occ = [0] * P
    for a, b, c in combinations(range(N), 3):
        if M[a, b] and M[b, c] and M[c, a]:
            idx = [D[b, c], D[a, c], D[a, b]]
            signs = [1 - 2 * occ[x] for x in idx]
            for x in idx:
                occ[x] += 1
            yield (a, b, c), idx, signs
    require(all(v == 2 * int(k < 0) for v, k in zip(occ, labels)) and sum(occ) == 156)
