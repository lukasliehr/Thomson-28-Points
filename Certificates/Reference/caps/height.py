"""Bound on the support of a stationary 28-point configuration."""

import json
from functools import lru_cache
from math import comb, factorial
from pathlib import Path

import numpy as np
from check import U, prove_lp, require
from flint import fmpq as Q
from height_utils import ctx, h, legendre, t, table, w

D = Path(__file__).parent.resolve()

S = 2**26


def down(a):
    v = [int((z * S).floor()) for z in a.ravel()]
    require(max(map(abs, v)) < 2**60)
    return np.array(v, dtype=np.int64).reshape(a.shape)


def split(a, axis):
    a = np.moveaxis(a, axis, 0)
    b = np.empty_like(a)
    c = np.empty_like(a)
    for i in range(len(a)):
        b[i] = a[0]
        c[-1 - i] = a[-1]
        a = (a[:-1] + a[1:]) // 2
    return np.moveaxis(b, 0, axis), np.moveaxis(c, 0, axis)


def reduce_h(A):
    # Degree-reduce in h by uniform lower interpolation against the elevation matrix.
    n = A.shape[1] - 1
    require(n >= 2)
    v, w = A[:, 0], A[:, -1]
    if int(np.max(abs(A))) >= 2**51:
        R = A.astype(object)
        v1 = R[:, 0]
        w1 = R[:, -1]
    else:
        R = A
        v1 = v
        w1 = w
    require(n <= 32)
    ix = np.arange(1, n, dtype=np.int64)[None, :, None]
    m = (
        (
            n * (n - 1) * R[:, 1:-1]
            - (n - ix) * (n - 1 - ix) * v1[:, None, :]
            - ix * (ix - 1) * w1[:, None, :]
        )
        // (2 * ix * (n - ix))
    ).min(1)
    require(max(map(abs, m.ravel().tolist())) < 2**60)
    return np.stack((v, m.astype(np.int64), w), 1)


def free(F, G, depth=40):
    from flint import fmpq_mat
    from height_utils import bern

    b = down(table(F))
    a = np.full(b.shape, Q(0), dtype=object)
    for ix, v in (-G).to_dict().items():
        a[ix] = v
    for axis in (0, 1, 2):
        B = np.moveaxis(a, axis, 0)
        n = B.shape[0]
        r = bern(n - 1) * fmpq_mat(B.reshape(n, -1).tolist())
        a = np.moveaxis(np.asarray(r.tolist(), dtype=object).reshape(B.shape), 0, axis)
    g = down(a)
    # Coefficientwise testing after a common degree elevation.
    require(np.max(np.abs(g)) < 2**40)
    count = 0
    worst = 0
    stack = [(np.stack((b, g), 3), [0] * 3)]
    while stack:
        pair, d = stack.pop()
        b, g = pair[..., 0], pair[..., 1]
        if b.min() > 0 or g.min() > 0:
            count += 1
            continue
        if sum(d) == 6:
            b = reduce_h(b)
            g = reduce_h(g)
            pair = np.stack((b, g), 3)
            require(np.max(np.abs(g)) < 2**40)
        ib = np.unravel_index(b.argmin(), b.shape)
        if g[ib] > 0:
            # a nonnegative multiplier lets this leaf use the physical disk constraint
            idx = min(
                16,
                max(-16, (1 - int(b[ib])).bit_length() - int(g[ib]).bit_length() + 1),
            )
            while idx > -16 and (int(g[ib]) << max(0, idx - 1)) > (
                -int(b[ib]) << max(0, 1 - idx)
            ):
                idx -= 1
            QG = g * (2**idx) if idx >= 0 else g // (2 ** (-idx))
            if (b + QG).min() > 0:
                count += 1
                continue
        lo = b[:: b.shape[0] - 1, :: b.shape[1] - 1, :: b.shape[2] - 1]
        hi = g[:: g.shape[0] - 1, :: g.shape[1] - 1, :: g.shape[2] - 1]
        if np.any((lo < 0) & (hi < 0)) or sum(d) >= depth:
            raise ArithmeticError("free point check failed")
        k = min([0, 2, 1], key=lambda k: d[k] + (7 if k == 1 else 0))
        B = split(pair, k)
        ds = d.copy()
        ds[k] += 1
        stack.extend([(B[0], ds), (B[1], ds)])
        worst = max(worst, sum(ds))
    return count, worst


@lru_cache(None)
def cosgrid(N):
    def cs(i, low):
        if i == N:
            return Q(-1)
        x = Q(i * (31415927 if low else 31415926), N * 10**7)
        return sum(
            (-1) ** j * x ** (2 * j) / factorial(2 * j)
            for j in range(10 if low else 11)
        )

    return [cs(i, True) for i in range(N + 1)], [cs(i, False) for i in range(N + 1)]


def pairs(F, lo, hi, n, pdepth, hdepth):
    require(F.degrees()[2] == 0)
    a = down(table(F))[:, :, 0][None, :, :]
    for i in range(hdepth):
        left, right = split(a, 2)
        a = np.stack((left, right), axis=1).reshape(2 * len(a), *a.shape[1:])
    # shape height groups by x coefficient by height coefficient
    a = np.expand_dims(a, 0)
    for i in range(pdepth):
        left, right = split(a, 2)
        a = np.stack([left, right], axis=1).reshape(2 * len(a), *a.shape[1:])
    # cell minima over common h layer and x
    vg = a.min((2, 3))
    N = 2**n
    M = 2**pdepth
    xlo, xhi = cosgrid(N)
    # Sort by decreasing gap angle, so the first index refers to a longest side.
    # Each index i denotes a bin for N*(1-angle/pi) between i and i+1.
    for idx in range(2**hdepth):
        h0 = lo + (hi - lo) * idx / (2**hdepth)
        r2 = 1 - h0 * h0
        cmax = 1 - Q(562, 1000) ** 2 / (2 * r2)
        require(cmax < Q(51, 100))
        score = []
        for i in range(N - 1, -1, -1):
            a = xlo[i + 1]
            b = min(xhi[i], cmax)
            if a > b:
                continue
            require(len(score) == N - 1 - i)
            j = max(0, int(((a + 1) * M * 100 / 151).floor()))
            k = min(M - 1, int(((b + 1) * M * 100 / 151).floor()))
            require(0 <= j <= k < M)
            score.append(vg[j : k + 1, idx].min())
        v = np.asarray(score, dtype=np.int64)
        for i in range(len(v)):
            for total in range(N - 3, N + 1):
                j0 = max(i, total - i - len(v) + 1)
                j1 = min(len(v), (total - i) // 2 + 1)
                if j0 >= j1:
                    continue
                q = total - i - j1 + 1
                # i <= j <= k, i+j+k = total
                g = v[i] + v[j0:j1] + v[q : q + j1 - j0][::-1]
                require(np.all(g > 0))


@lru_cache(None)
def fourier(l, k):
    a = t - h * w
    f = [ctx.constant(1), a]
    for i in range(2, k + 1):
        f.append(2 * a * f[-1] - (1 - h * h) * (1 - w * w) * f[-2])
    return f[k] * legendre(l, k, w)


def chebs(n):
    u = [ctx.constant(1), t]
    for i in range(2, n + 1):
        u.append(2 * t * u[-1] - u[-2])
    return u


def test(row1, row2, p, loss, n=10, pdepth=12, hdepth=1):
    lo = Q(row1[0], 10**6)
    hi = Q(row2[0], 10**6)
    require(Q(826, 1000) <= lo < hi < Q(9, 10))
    keys = [(l, k) for l in range(1, len(p)) if p[l] for k in range(l + 1)]
    scale = 10**23
    H = lo + (hi - lo) * h
    coeff = [
        (Q(u) + h * (v - u)) / scale for u, v in zip(row1[1:], row2[1:], strict=True)
    ]
    c, m = coeff[:2]
    m -= Q(loss, 10**5)
    require(min(row1[1], row2[1]) > -scale)
    A = dict(zip(keys, coeff[2:], strict=True))
    r = Q(562, 1000) + Q(1438, 1000) * t
    u = 1 - r * r / 2
    z = -1 + (1 + H) * w

    # Linear in endpoint weights. Compose h separately.
    def poly_free(row):
        F = sum((Q(row[3 + i], scale) * fourier(l, k)) for i, (l, k) in enumerate(keys))
        return F.compose(u, H, z)

    G = (1 - H * H) * (1 - z * z) - (u - H * z) ** 2
    F = (
        r * r
        + c * (z - H * u)
        + r**3 * ((1 - h) * poly_free(row1) + h * poly_free(row2) - m)
    )
    leaf = free(F, G)
    # t here denotes the cosine of a planar angle. p has 16 coefficients.
    T = H * H + (1 - H * H) * t
    Uc = chebs(15)
    A2 = [ctx.constant(0) for i in range(16)]
    for (l, k), v in A.items():
        norm = Q(factorial(l + k), factorial(l - k) * (2 if k else 1))
        A2[k] += v * v * norm / (2 * p[l])
    C = sum(A2[k] * (1 - H * H) ** k * (3 + 6 * Uc[k]) for k in range(16))
    d = Q(88, 100)
    y = 1 - (2 - 2 * t) / d**2
    P0 = sum(Q(comb(2 * k, k), 4**k) * y**k for k in range(18)) / d
    rate = P0.compose(T, H, w)
    L = Q(25, 2) * (25 * p[0] - sum(p)) - U + 75 * m + 3 * (1 + c * H) * rate - C
    pairs(L.compose(-1 + Q(151, 100) * t, h, w), lo, hi, n, pdepth, hdepth)
    print("Height slab", lo, hi, "free leaves", leaf[0], "max depth", leaf[1])


def load():
    data = json.loads((D / "certificate.json").read_text())
    return [Q(z, data["scale"]) for z in data["p"]]


def main():
    rows = json.loads((D / "support.json").read_text())
    require(rows[0][0] == 826000 and rows[-1][0] == 838000)
    require(all(type(v) is int for row in rows for v in row))
    p = load()
    prove_lp(p)
    losses = [40, 35, 20, 12, 6, 3]
    for l, r, loss in zip(rows[:-1], rows[1:], losses, strict=True):
        test(l, r, p, loss)
    require(4 * (1 - Q(838, 1000) ** 2) < Q(1091345, 10**6) ** 2)
    print("PASS. Support height >0.838, cofacial chords <1.091345.")


if __name__ == "__main__":
    main()
