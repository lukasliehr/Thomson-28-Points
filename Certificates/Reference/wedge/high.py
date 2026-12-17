"""Find vertex charges, two types of harmonic coefficients and a rim surcharge."""

import os

for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[v] = "1"
import numpy as np
from itertools import combinations_with_replacement
from numpy.polynomial.legendre import legvander as LP
from scipy.optimize import linprog
import sys, time, json
from math import pi
from pathlib import Path
import scipy.sparse as sp


def price(top=850, m=2, hx=2, L=16, N=31, dom=0.903, cross=None, verbose=False):
    start = time.time()
    r = np.linspace(0.562, top / 1000, N)
    I = np.array(list(combinations_with_replacement(range(len(r)), 3)))
    a = r[I]
    A = a * a
    B = np.roll(A, -1, 1)
    C = np.roll(A, 1, 1)
    S = np.arcsin((B + C - A) / np.sqrt((4 - A) * B * C))
    ang = S.sum(1)[:, None] - S
    H = LP(1 - r * r / 2, L)[:, 1:] * 0.5
    V = np.maximum(0, (a[:, :, None] - np.arange(0.7, 0.82, 0.02)) / 0.1)
    V = np.concatenate([V, V**2], axis=2)
    K = V.shape[2]
    G = H[I]
    F = (0.5 / a).sum(1)
    # h00 h01 h11, c_non, u[corner class 5,6,other mark], slopes b, p q, J**, loss
    f = 3 * L
    u = f + 3
    t = u + 4
    p = t + 4
    k = p + 2
    l = k + K
    n = l + 1
    obj = np.zeros(n)
    obj[:L] = -(28 - m) / 2
    obj[2 * L : f] = -m / 2
    obj[f:u] = [(28 - m) * (27 - m) / 2 - (78 - 4 * m), m * (24 - m), m * (m - 1) / 2]
    obj[p : p + 2] = [28 - m - hx, 156 - 4 * m - 7 * hx]
    obj[u + 3] = 4 * m
    obj[t + 3] = 2 * pi * m
    obj[u + 2] = 7 * hx
    obj[t + 2] = 2 * pi * hx
    obj[l] = -m * (m - 1) if cross == None else -cross
    # independent other vertices include all remaining d=4,5,6,7,8
    deg = np.arange(4, 9)
    J = (deg >= 6).astype(int)
    ii = np.arange(5)
    R = np.zeros((5, n))
    R[ii, u + J] = -deg
    R[ii, t + J] = -2 * pi
    R[:, p] = 1
    R[:, p + 1] = deg
    z = np.linspace(dom, 2, 1301)
    T = LP(1 - z * z / 2, L)[:, 1:]
    MA = [R]
    mb = [np.zeros(5)]
    for i in range(3):
        B = np.zeros((len(z), n))
        B[:, L * i : L * (i + 1)] = T
        B[:, f + i] = 1
        MA.append(B)
        mb.append(1 / z)

    def psd(E):
        H = np.zeros((len(E), n))
        r = np.arange(len(E))
        j = E[:, 0].astype(int)
        w = E[:, 1]
        v = E[:, 2]
        H[r, j] = -w * w
        H[r, j + L] = -2 * w * v
        H[r, j + 2 * L] = -v * v
        return H

    E = np.array(
        [(i, np.cos(x), np.sin(x)) for i in range(L) for x in np.arange(10) * pi / 10]
    )
    MA.append(psd(E))
    mb.append(np.zeros(len(E)))
    A = sp.csr_matrix(np.vstack(MA))
    b = np.concatenate(mb)
    bounds = (
        [(0, 1.1)] * L
        + [(-1, 1)] * L
        + [(0, 1.1)] * L
        + [(0, 1.5)] * 3
        + [(-2, 4)] * 4
        + [(-2, 0.3)] * 4
        + [(-6, 6)] * 2
        + [(0, 0.4)] * K
        + [(0, 0.3)]
    )
    offset = len(b)
    for it in range(90):
        res = linprog(
            -obj,
            A_ub=A,
            b_ub=b,
            bounds=bounds,
            method="highs",
            options={
                "primal_feasibility_tolerance": 1e-9,
                "dual_feasibility_tolerance": 1e-10,
            },
        )
        assert res.success, res.message
        x = res.x
        h, hh, jj = x[:f].reshape(3, L)
        eig, Q = np.linalg.eigh(np.array([[h, hh], [hh, jj]]).transpose(2, 0, 1))
        cut = [(i, Q[i, 0, 0], Q[i, 1, 0]) for i in range(L) if eig[i, 0] < -1e-9]
        MA = [psd(np.array(cut))] if cut else []
        mb = [np.zeros(len(cut))] if cut else []
        charges = x[u:t] + ang[:, :, None] * x[t:p]
        best = charges[:, :, :3].argmax(2)
        H0 = G @ h
        H1 = G @ hh
        Jv = V @ x[k:l]
        maxloss = 0
        for i in [-1, 0, 1, 2]:
            if i >= 0:
                label = best.copy()
                label[:, i] = 3
                P = H1.sum(1) - H1[:, i] + H0[:, i] - F
                P += (
                    charges[:, :, 3][:, i]
                    + np.sum(charges[:, :, :3].max(2), axis=1)
                    - charges[:, :, :3].max(2)[:, i]
                )
            else:
                label = best
                P = H0.sum(1) - F + charges[:, :, :3].max(2).sum(1)
            for miss in [0, 1] if i >= 0 else [0]:
                loss = (
                    P - (Jv[:, i] if miss == 0 else x[l]) if i >= 0 else P + Jv.sum(1)
                )
                maxloss = max(maxloss, max(loss))
                ix = np.argsort(-loss)[:14]
                ix = ix[loss[ix] > 2e-9]
                if not len(ix):
                    continue
                M = np.zeros((len(ix), n))
                for j in range(3):
                    o = 0 if j == i or i < 0 else L
                    M[:, o : o + L] += G[ix, j]
                    M[np.arange(len(ix)), u + label[ix, j]] += 1
                    M[np.arange(len(ix)), t + label[ix, j]] += ang[ix, j]
                if i < 0:
                    M[:, k:l] = V[ix].sum(1)
                elif miss == 1:
                    M[:, l] = -1
                else:
                    M[:, k:l] = -V[ix, i]
                MA.append(M)
                mb.append(F[ix])
        if verbose:
            print(it, obj @ x - 310.491543, maxloss, eig.min(), flush=True)
        if maxloss < 1e-8 and eig.min() > -2e-9:
            break
        if it % 31 == 30:
            mask = res.ineqlin.marginals < -1e-10
            mask[:offset] = True
            A = A.tocsr()[mask]
            b = b[mask]
        if not MA:
            break
        A = sp.vstack([A, np.vstack(MA)])
        b = np.r_[b, np.concatenate(mb)]
    print(
        "r",
        top,
        "marks",
        m,
        "obj",
        obj @ x - 310.491543,
        "iter",
        it,
        "worst",
        maxloss,
        eig.min(),
        "coeff",
        x[u:],
        "time",
        time.time() - start,
        flush=True,
    )
    np.save("tmp/high%d-%d-%d" % (top, hx, L), x)
    return x


if __name__ == "__main__":
    for r in [2, 3, 4]:
        price(850, 2, r, L=19, N=50)
