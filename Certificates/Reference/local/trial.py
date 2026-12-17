"""Reconstruct trial integer corrections. check.py verifies every coefficient."""

import numpy as np


def monomials(M):
    j, k = np.triu_indices(M)
    return np.r_[np.arange(M), j], np.r_[np.full(M, M), k]


def keys(i, j, u, v):
    # Dense index of a multiset of four symbols.
    cols = np.column_stack([i[u], j[u], i[v], j[v]]).astype(np.int32)
    cols.sort(axis=1)
    a, b, c, d = cols.T
    return (
        a
        + (b + 1) * b // 2
        + (c + 2) * (c + 1) * c // 6
        + (d + 3) * (d + 2) * (d + 1) * d // 24
    )


def corrections(data, Z, R, radius, scale):
    # The numerical search works in a weighted monomial basis.
    V = data["factors"].astype(float) * data["scale"][None, :]
    ell = data["ell"] + 1.0e-8
    M = len(ell)
    i, j = monomials(M)
    n = len(i)
    p, q = i[M:], j[M:]
    weights = np.r_[
        np.sqrt(ell),
        np.sqrt((1 + (p != q).astype(float)) * (ell[p] + ell[q]) / 2) / float(radius),
    ]
    V *= weights[:, None]
    gram = V @ V.T

    # Distribute each cubic monomial among its possible linear factors.
    raw = 0.5 * (R[:M].astype(float) / scale) @ (Z[M:].astype(float).T / scale)
    u, v = np.indices(raw.shape).reshape(2, -1)
    key = keys(i, j, u, M + v)
    sums = np.bincount(key, weights=raw.ravel())
    mult = 1 + (u == p[v]).astype(float) + (u == q[v])
    ratio = weights[u] / (weights[u] + weights[p[v]] + weights[q[v]])
    diff = (mult * ratio * sums[key]).reshape(raw.shape) - raw

    # Remove the polynomial of the weighted positive matrix, and add
    # the cubic redistribution. The result should represent zero.
    support = np.tril(np.abs(gram) > 1.0e-15)
    support[M:, :M] |= np.abs(diff.T) > 1.0e-15
    u, v = np.nonzero(support)
    key = keys(i, j, u, v)
    w = weights[u] ** 2 * weights[v] ** 2
    y = gram[u, v]
    factor = 1 + (u != v).astype(float)
    numerator = np.bincount(key, weights=factor * y)
    denominator = np.bincount(key, weights=factor * w)
    y -= w * numerator[key] / denominator[key]
    mask = (v < M) & (u >= M)
    y[mask] += diff[v[mask], u[mask] - M]

    # Integer rounding. Use even diagonal entries so every adjustment
    # can be made in a single entry of the symmetric lower triangle.
    z = np.rint(y * factor * 2**25).astype(np.int64)
    error = np.zeros(len(numerator), np.int64)
    np.add.at(error, key, z)
    adjust = np.zeros(len(error), dtype=np.int32)
    adjust[key] = np.arange(len(key), dtype=np.int32)
    changed = np.flatnonzero(error)
    z[adjust[changed]] -= error[changed]
    z[u == v] *= 2
    nonzero = z != 0
    return (u[nonzero] * n + v[nonzero]).astype(np.int32), z[nonzero].astype(np.int32)
