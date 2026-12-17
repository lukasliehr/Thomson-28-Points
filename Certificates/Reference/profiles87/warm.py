"""Estimate joint angle charges for each possible arrangement of the marked neighbors."""

import os

for q in [
    "OPENBLAS_NUM_THREADS",
    "MKL_NUM_THREADS",
    "OMP_NUM_THREADS",
    "RAYON_NUM_THREADS",
]:
    os.environ[q] = "1"
import numpy as np
from itertools import combinations_with_replacement
from numpy.polynomial.legendre import legvander as LP
from scipy.optimize import linprog
import sys, time
from math import pi
import scipy.sparse as sp

U = 310.491543


def classes(m):
    yield 4, 0, 0
    for d in [5, 6, 7, 8]:
        for k in range(min(m, d // 2) + 1):
            for j in range(max(0, 3 * k - d), 1 + min(k, k * (k - 1) // 2)):
                yield d, k, j


def fit(
    file0,
    m,
    ss=0,
    rr=0,
    R=None,
    D=21,
    N=26,
    top=1092,
    maxlong=1,
    verbose=False,
    save=True,
):
    if R == None:
        R = m * (m - 1) // 2
    start = time.time()
    r = np.r_[
        np.linspace(0.562, 0.90, N), np.linspace(0.90, top / 1000, max(8, N // 2))
    ]
    I = np.asarray(list(combinations_with_replacement(range(len(r)), 3)))
    I = I[(I[:, 0] < N) & ((maxlong > 0) | (I[:, -1] < N))]
    a = r[I]
    A = a * a
    prod = 1 - 0.5 * A
    good = 1 + 2 * prod.prod(1) - (prod**2).sum(1) >= 0.82**2 / (
        4 * (1 - 0.82**2)
    ) * A.prod(1)
    I = I[good]
    a = r[I]
    A = a * a
    long = I >= N
    d = (a - 0.90) / (top / 1000 - 0.90)
    C0 = (A.sum(1, keepdims=True) - 2 * A) * a / np.prod(a, 1, keepdims=True)
    correction = (
        np.stack([(1 - d) ** 2, 2 * d * (1 - d), d**2], axis=2)
        * long[:, :, None]
        * C0[:, :, None]
    )
    B = np.roll(A, -1, 1)
    C = np.roll(A, 1, 1)
    S = np.arcsin((B + C - A) / np.sqrt((4 - A) * B * C))
    ang = S.sum(1)[:, None] - S
    G = LP(1 - r * r / 2, D)[:, 1:][I] * 0.5
    F = (0.5 / a).sum(1)
    V = (
        np.maximum(
            0, (a[:, :, None] - np.array([0.70, 0.74, 0.78, 0.80, 0.82, 0.84])) / 0.1
        )
        ** 2
    )
    K = V.shape[2]
    labels = list(classes(m)) + [(4, 0, 0)]
    M = len(labels)
    # 3 harmonic classes + nonedge constants, pair-specific marked events, transfer, corner charges
    hidx = np.arange(3 * D).reshape(3, D)
    c = 3 * D + np.arange(5)  # 00,01_far,11_far,01_close,11_close
    L = c[-1] + 1
    J = L + 1 + np.arange(K)
    coeff = J[-1] + 1 + np.arange(4 * M).reshape(M, 4)
    dual = coeff[-1, -1] + 1 + np.arange(6)
    t = dual[-1] + 1
    mu = t + 1 + np.arange(6).reshape(2, 3)
    ell = t + 7
    n = t + 8
    obj = np.zeros(n)
    obj[hidx[0]] = -(28 - m) / 2
    obj[hidx[2]] = -m / 2
    obj[c[0]] = (28 - m) * (27 - m) / 2 - (78 - 4 * m)
    obj[t] = 1
    obj[ell] = -2 * maxlong
    bounds = (
        [(0, 1.1)] * D
        + [(-1, 1)] * D
        + [(0, 1.1)] * D
        + [(0, 1.5)] * 5
        + [(0, 0.3)]
        + [(0, 0.25)] * K
    )
    for z0 in range(M):
        bounds += [(0.86, 1.26)] * 3 + [(-0.68, -0.435)]
    bounds += (
        [(1.55, 2.1), (2.7, 3.35), (3.8, 4.6)]
        + [(-0.18, 0.18)] * 2
        + [(0, 0.04)]
        + [(-300, 300)]
    )
    bounds += [(0, 0.16)] * 6 + [(0, 0.04)]
    # local incidence targets by type
    fixed = []
    for i, (d, k, j) in enumerate(labels[:-1]):
        row = np.zeros(n)
        row[coeff[i]] = [2 * k - d, 2 * (j - k), -2 * j, -2 * pi]
        row[dual] = [
            2 * (d == 4) + (d == 5),
            (d == 6) - (d == 4) - (d == 8),
            int(d == 7) + 2 * (d == 8),
            k,
            j,
            k * (d >= 6),
        ]
        fixed.append(row)
    # global choices of s, number of sevens, and q pairs of marks sharing a rim
    for s in [ss, 9]:
        for q in sorted(set([rr, R])):
            row = np.zeros(n)
            row[t] = 1
            row[coeff[-1]] = [0, 2 * q - 4 * m, -2 * q, -2 * pi * m]
            row[dual] = -np.array(
                [12 - 2 * m + s, 16 + m - 2 * s, s, 4 * m, 2 * q, 2 * m]
            )
            row[c[1:]] = -np.array(
                [m * (20 - m) + 2 * q, m * (m - 1) // 2 - q, 4 * m - 2 * q, q]
            )
            fixed.append(row)
    A = sp.csr_matrix(fixed)
    b = np.zeros(len(fixed))

    def psd(E):
        H = np.zeros((len(E), n))
        w, q = E[:, 1], E[:, 2]
        H[np.arange(len(E))[:, None], hidx[:, E[:, 0].astype(int)].T] = -np.c_[
            w * w, 2 * w * q, q * q
        ]
        return H

    E = np.array(
        [(i, np.cos(x), np.sin(x)) for i in range(D) for x in np.arange(10) * pi / 10]
    )
    A = sp.vstack([A, psd(E)])
    b = np.r_[b, np.zeros(len(E))]
    offset = len(b)
    intervals = []
    for tag, pair in enumerate([0, 1, 2, 1, 2]):
        z = np.linspace(0.903, 2, 4100)
        W = np.zeros((len(z), n))
        W[:, hidx[pair]] = LP(1 - z * z / 2, D)[:, 1:]
        W[:, c[tag]] = 1
        if tag == 4:
            W[:, L] = -z * z
        intervals.append((W, 1 / z))
        A = sp.vstack([A, W[::28], W[-1:]])
        b = np.r_[b, 1 / z[::28], 1 / z[-1]]
    masks = np.zeros((M - 1, 3), bool)
    for ix, (d, k, j) in enumerate(labels[:-1]):
        masks[ix] = np.array([d - 2 * k, 2 * (k - j), 2 * j]) > 0
    maxloss = 0
    # Start within a local trust region about an earlier sample fit.
    init = np.load(file0)
    x0 = np.zeros(n)
    width = np.full(n, 0.0004)
    for key, id1, wid in [
        ("H", hidx, 0.0003),
        ("c", c, 0.0008),
        ("J", J, 0.002),
        ("L", L, 0.002),
        ("dual", dual, 0.008),
        ("coeff", coeff, 0.004),
        ("mu", mu, 0.01),
        ("ell", ell, 0.003),
    ]:
        x0[id1] = init[key]
        width[id1] = wid
    width[t] = 300
    bounds = [
        (max(-500 if lo is None else lo, v - w), min(500 if hi is None else hi, v + w))
        for (lo, hi), v, w in zip(bounds, x0, width)
    ]
    for it in range(75):
        res = linprog(
            -obj,
            A_ub=A,
            b_ub=b,
            bounds=bounds,
            method="highs",
            options={
                "threads": 1,
                "primal_feasibility_tolerance": 1e-9,
                "dual_feasibility_tolerance": 1e-9,
            },
        )
        if not res.success:
            raise RuntimeError(res.message)
        x = res.x
        h, hh, jj = x[hidx]
        eig, Q = np.linalg.eigh(np.array([[h, hh], [hh, jj]]).transpose(2, 0, 1))
        cut = [(i, Q[i, 0, 0], Q[i, 1, 0]) for i in range(D) if eig[i, 0] < -1e-9]
        MA = [psd(np.array(cut))] if cut else []
        mb = [np.zeros(len(cut))] if cut else []
        maxnon = 0
        for W, y in intervals:
            val = W @ x - y
            maxnon = max(maxnon, val.max())
            ix = np.argsort(-val)[:7]
            ix = ix[val[ix] > 1e-10]
            if len(ix):
                MA.append(W[ix])
                mb.append(y[ix])
        H0 = G @ h
        H1 = G @ hh
        Jv = V @ x[J]
        maxloss = 0
        for role in [0, 1, 2]:
            if role == 2 and R == 0:
                continue
            cand = np.flatnonzero(masks[:, role])
            cost = x[coeff[cand, role]] + ang[:, :, None] * x[coeff[cand, 3]]
            best = cand[cost.argmax(2)]
            vals = cost.max(2)
            for i in [-1] if role == 0 else [0, 1, 2]:
                lab = best.copy()
                if i < 0:
                    loss = H0.sum(1) - F + vals.sum(1) + Jv.sum(1)
                else:
                    lab[:, i] = M - 1
                    loss = (
                        H1.sum(1)
                        - H1[:, i]
                        + H0[:, i]
                        - F
                        + vals.sum(1)
                        - vals[:, i]
                        + x[coeff[-1, role]]
                        + x[coeff[-1, 3]] * ang[:, i]
                    )
                    if role == 1:
                        loss -= Jv[:, i]
                    else:
                        loss += x[L] * (a**2).sum(1) - x[L] * 1.5 * a[:, i] ** 2
                for j in range(3):
                    o = 0 if j == i or i < 0 else 1
                    loss += correction[:, j] @ x[mu[o]] - x[ell] * long[:, j]
                maxloss = max(maxloss, loss.max())
                ix = np.argsort(-loss)[:12]
                ix = ix[loss[ix] > 2e-8]
                if not len(ix):
                    continue
                W = np.zeros((len(ix), n))
                for j in range(3):
                    o = 0 if j == i or i < 0 else 1
                    W[:, hidx[o]] += G[ix, j]
                    W[:, mu[o]] += correction[ix, j]
                    W[:, ell] -= long[ix, j]
                    W[np.arange(len(ix)), coeff[lab[ix, j], role]] += 1
                    W[np.arange(len(ix)), coeff[lab[ix, j], 3]] += ang[ix, j]
                if i < 0:
                    W[:, J] = V[ix].sum(1)
                elif role == 1:
                    W[:, J] = -V[ix, i]
                else:
                    W[:, L] = (a[ix] ** 2).sum(1) - 1.5 * a[ix, i] ** 2
                MA.append(W)
                mb.append(F[ix])
        if verbose and it % 7 == 0:
            print(
                it,
                len(b),
                obj @ x - U,
                maxloss,
                maxnon,
                eig.min(),
                round(time.time() - start, 1),
                flush=True,
            )
        if maxloss < 1e-7 and maxnon < 1e-8 and eig.min() > -1e-9:
            break
        if False:
            mask = res.ineqlin.marginals < -1e-10
            mask[:offset] = True
            A = A.tocsr()[mask]
            b = b[mask]
        if not MA:
            break
        A = sp.vstack([A, np.vstack(MA)])
        b = np.r_[b, np.concatenate(mb)]
    print(
        "RESULT",
        maxlong,
        x[ell],
        top,
        m,
        ss,
        rr,
        R,
        D,
        N,
        round(obj @ x - U, 7),
        round(maxloss, 7),
        round(maxnon, 8),
        eig.min(),
        it,
        round(time.time() - start, 2),
        "c",
        np.round(x[c], 5),
        "L",
        x[L],
        "J",
        np.round(x[J], 6),
        "dual",
        np.round(x[dual], 6),
        flush=True,
    )
    if save:
        file = f"warm{maxlong}_fit{top}_{m}{ss}{rr}{R}_D{D}N{N}"
        np.savez(
            file,
            mu=x[mu],
            ell=x[ell],
            longmax=maxlong,
            H=x[hidx],
            c=x[c],
            L=x[L],
            J=x[J],
            coeff=x[coeff],
            dual=x[dual],
            labels=labels,
            options=[top, m, ss, rr, R, D, N],
        )
    return obj @ x - U


if __name__ == "__main__":
    for pair in sys.argv[1:]:
        file0, q, n = pair.split(":")
        m, s, l = map(int, q)
        fit(file0, m, s, maxlong=l, D=21, N=int(n), verbose=True)
