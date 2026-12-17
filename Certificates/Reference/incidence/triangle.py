"""Rigorous exclusion of Delaunay triangles with all three chords at least .90."""

from pathlib import Path
import sys, json, time
from math import comb, factorial
from functools import lru_cache
import numpy as np
from flint import fmpq as Q, fmpq_mpoly_ctx, fmpq_mat

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "caps"))
from check import prove_lp, require, U, P, derivative

ctx = fmpq_mpoly_ctx.get(["t", "h", "w"])
t, h, w = ctx.gens()


def horner(poly, x):
    val = ctx.constant(0)
    for a in poly.coeffs()[::-1]:
        val = val * x + a
    return val


def legendre(l, k, x):
    return horner(derivative(P[l], k), x)


@lru_cache(None)
def feature(l, k):
    # For one marked endpoint with u=t and z=w.
    if k < 0:
        return legendre(l, 0, w)
    a = w - h * t
    B = [ctx.constant(1), a]
    for _ in range(2, k + 1):
        B.append(2 * a * B[-1] - (1 - h * h) * (1 - t * t) * B[-2])
    return B[k] * legendre(l, k, t)


@lru_cache(None)
def cross(l, k, j):
    # Inner product of order k at one endpoint and order j at a different endpoint.
    a = h * (1 - t)
    b = 1 - h * h
    d = (1 - t) * (1 + t - 2 * h * h)
    z = ctx.constant(0)
    for i in range(j + 1):
        pr = sum(
            comb(i, 2 * m) * a ** (i - 2 * m) * (-d) ** m for m in range(1 + i // 2)
        )
        f = feature(l, k)
        for _ in range(i):
            f = f.derivative(0)
        for _ in range(j - i):
            f = f.derivative(2)
        z += comb(j, i) * pr * b ** (j - i) * f.compose(t, h, h)
    return z


def cost(A, p):
    b = 1 - h * h
    Z = ctx.constant(0)
    for l in range(1, len(p)):
        if not p[l]:
            continue
        row = [(k, A[l, k]) for k in range(min(l, 6))]
        q = A[l, -1]
        z = q * q
        for k, r in row:
            diag = Q(factorial(l + k), factorial(l - k) * (2 if k else 1)) * b**k
            z += 3 * r * r * diag + 6 * q * r * b**k * legendre(l, k, h)
            for j, s in row:
                if k <= j:
                    z += (6 if k == j else 12) * r * s * cross(l, k, j)
        Z += z / (2 * p[l])
    return Z


@lru_cache(None)
def bern(n):
    return fmpq_mat(
        [
            [Q(comb(i, k), comb(n, k)) if k <= i else 0 for k in range(n + 1)]
            for i in range(n + 1)
        ]
    )


def table(f):
    shape = tuple(int(n) + 1 for n in f.degrees())
    A = np.full(shape, Q(0), dtype=object)
    for ix, v in f.to_dict().items():
        A[ix] = v
    for i, n in enumerate(shape):
        B = np.moveaxis(A, i, 0)
        R = bern(n - 1) * fmpq_mat(B.reshape(n, -1).tolist())
        A = np.moveaxis(np.asarray(R.tolist(), dtype=object).reshape(B.shape), 0, i)
    return A


def check_box(f, depth=25):
    # Keep every height layer. Subdivide only the first two axes.
    a = table(f)
    b = np.moveaxis(a, 1, 2)
    # Directed rounding before integral de Casteljau subdivision.
    scale = 2**44
    vals = [int((z * scale).floor()) for z in b.ravel()]
    require(max(map(abs, vals)) < 2**61)
    grid = np.array(vals, dtype=np.int64).reshape(b.shape)
    leaves = 0
    stack = [(grid, 0)]
    while stack:
        g, d = stack.pop()
        if np.min(g) > 0:
            leaves += 1
            continue
        require(d < depth)
        require(min(g[i, j, k] for i in [0, -1] for j in [0, -1] for k in [0, -1]) > 0)
        if d % 2 == 1:
            g = np.swapaxes(g, 0, 1)
        a = np.empty_like(g)
        b = np.empty_like(g)
        for i in range(len(g)):
            a[i] = g[0]
            b[-1 - i] = g[-1]
            g = (g[1:] + g[:-1]) // 2
        if d % 2 == 1:
            a = np.swapaxes(a, 0, 1)
            b = np.swapaxes(b, 0, 1)
        stack.extend([(a, d + 1), (b, d + 1)])
    return leaves


def slab(data, p):
    slope = Q(13, 10)
    i, j = data
    lo = Q(i[0], 10000)
    hi = Q(j[0], 10000)
    require(Q(838, 1000) <= lo < hi <= Q(858, 1000))
    keys = [(l, k) for l in range(1, len(p)) if p[l] for k in range(-1, min(l, 6))]
    B = [
        (Q(u) + (h - lo) * (v - u) / (hi - lo)) / 10**16
        for u, v in zip(i[1:], j[1:], strict=True)
    ]
    c, m = B[:2]
    m -= Q(20 if i[0] < 8500 else 15 if i[0] < 8550 else 11, 10**5)
    require(-1 < min(Q(i[1], 10**16), Q(j[1], 10**16)))
    A = dict(zip(keys, B[2:], strict=True))
    H = lo + (hi - lo) * h
    # Free vertex inequalities in chord r and cap coordinate z.
    r = Q(562, 1000) + Q(1438, 1000) * t
    z = -1 + (1 + H) * w
    u = 1 - r * r / 2
    F = sum(rho * feature(l, k) / (3 if k < 0 else 1) for (l, k), rho in A.items()) - m
    F = r * r + c.compose(t, H, w) * (z - H * u) + r**3 * F.compose(u, H, z)

    a = check_box(F)
    # The contribution from each pair of marked vertices.
    end = 1 - Q(89, 100) ** 2 / 2
    low = 1 - 4 * (1 - end) + 2 * (1 - end) ** 2 / (1 - lo**2)
    require(low < end)
    f = sum(
        Q(comb(2 * k, k), 4**k) * ((t - end) / (1 - end)) ** k for k in range(8)
    ) * Q(100, 89)
    L = (
        Q(25, 2) * (25 * p[0] - sum(p))
        - U
        + 75 * m
        + 3 * (1 + c * h) * f
        - cost(A, p)
        - slope * (t - (3 * h * h - 1) / 2)
    )
    b = check_box(L.compose(low + (end - low) * t, H, w))
    print("slab", str(lo), str(hi), "leaves", a, b, flush=True)
    return a, b


def main():
    data = json.loads((HERE.parent / "caps" / "certificate.json").read_text())
    p = [Q(z, data["scale"]) for z in data["p"]]
    prove_lp(p)
    rows = json.loads((HERE / "triangle.json").read_text())
    require(all(type(v) is int for row in rows for v in row))
    require(rows[0][0] == 8380 and rows[-1][0] == 8580)
    require(Q(8580, 10000) ** 2 > 1 - Q(89, 100) ** 2 / 3)
    start = time.time()
    total = 0
    for i, j in zip(rows, rows[1:]):
        a, b = slab([i, j], p)
        require(min(a, b) > 0)
        total += a + b
    print("No such triangle.", total, "Bernstein leaves.", time.time() - start, "s")


if __name__ == "__main__":
    main()
