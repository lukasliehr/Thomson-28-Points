"""Exact Bernstein calculations on the cube for the height test."""

from functools import lru_cache
from math import comb

import numpy as np
from check import P, derivative
from flint import fmpq as Q
from flint import fmpq_mat, fmpq_mpoly_ctx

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
