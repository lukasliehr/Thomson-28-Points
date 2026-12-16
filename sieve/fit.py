"""Numerical LP for a cost table on oriented faces. No proof consequences."""

import os

for v in (
    "OPENBLAS_NUM_THREADS",
    "MKL_NUM_THREADS",
    "OMP_NUM_THREADS",
    "RAYON_NUM_THREADS",
):
    os.environ[v] = "1"
import numpy as np
from pathlib import Path
import sys
from numpy.polynomial.legendre import legvander as LP
from scipy.optimize import linprog, minimize_scalar
import itertools, ctypes as ct, subprocess, lzma, json, tempfile

U = 310.491543
HERE = Path(__file__).resolve().parent

import scipy.sparse as sp

import time


def unpack(word):
    adj = [[ord(v) - 97 for v in ns] for ns in word.split(",")]
    D = np.array(list(map(len, adj)))
    tri = np.array(
        [
            (i, j, k)
            for i, a in enumerate(adj)
            for j, k in zip(a, a[1:] + a[:1])
            if i < min(j, k)
        ]
    )
    idx = np.zeros((28, 28), int)
    a, b = tri[:, [1, 2, 0]], tri[:, [2, 0, 1]]
    idx[a, b] = tri
    opp = idx[b, a]
    return D, tri, opp


def get_grid(step=0.05, L=16, t=8):
    d = np.unique(
        np.r_[0.562, np.arange(0.57, 1.092, step), 1.092, 0.73 + 0.07 * np.arange(6)]
    )
    a = np.stack(np.meshgrid(d, d, d), -1).reshape(-1, 3)
    x, y, z = a.T
    f = (x * x + y * y - z * z) ** 2 - 4 * x * x * y * y * (1 - z * z / (4 * 0.546**2))
    a = a[f <= 0]
    x, y, z = a.T
    fac = (
        0.546 * np.sqrt(4 * x * x * y * y - (x * x + y * y - z * z) ** 2) / (x * y * z)
    )
    b = a * fac[:, None]
    a = np.vstack([a, b[(fac < 1 + step * 4) & (b.max(axis=1) <= 1.092)]])
    A = a * a
    B = np.roll(A, 1, 1)
    C = np.roll(A, 2, 1)
    K = (B + C - A) / (2 * np.sqrt(B * C))
    S = np.arcsin((B + C - A) / np.sqrt((4 - A) * B * C))
    theta = S.sum(axis=1)[:, None] - S
    b = S.sum(axis=1) - np.pi / 2

    F = 0.5 * (1 / a).sum(axis=1)
    G = 0.5 * LP(1 - A / 2, L)[:, :, 1:].sum(axis=1)
    return a, S, b, K, theta, F, G


def parts(nc=3):
    allstates = np.array(
        list(itertools.combinations_with_replacement(range(nc * nc), 3))
    )
    cs = allstates // nc
    d = allstates % nc
    e1 = cs[:, [1, 2, 0]]
    e2 = cs[:, [2, 0, 1]]
    ix = np.zeros((nc, nc), int)
    for k, (i, j) in enumerate(itertools.combinations_with_replacement(range(nc), 2)):
        ix[i, j] = ix[j, i] = k
    return allstates, cs, d, ix[e1, e2], ix[cs, d], np.sign(cs - d)


def prepare(g, C=3, L=16, k=6, ssize=3):
    a, S, b, K, ang, F, G = g
    types, c, opp, e, o, sg = parts(C)
    ne = C * (C + 1) // 2
    nt = len(types)
    V = np.maximum(0, 1 - abs(a[:, :, None] - (0.73 + np.arange(k) * 0.07)) / 0.07)
    B = V * K[:, :, None]
    W = (
        np.stack([a - 0.75, (a - 0.75) ** 2, (a - 0.75) ** 3], axis=2)[:, :, :ssize]
        if ssize <= 3
        else V
    )
    ss = ne * k
    ns = ne * ssize
    p = L + 1 + C + ss + ns

    def rows(I, J):
        R = np.zeros((len(I), p))
        R[:, :L] = G[J]
        Y = np.arange(len(I))
        for i in range(3):
            R[Y, L + 1 + c[I, i]] += ang[J, i]
            R[Y[:, None], L + 1 + C + e[I, i, None] * k + np.arange(k)] += B[J, i]
            R[
                Y[:, None], L + 1 + C + ss + o[I, i, None] * ssize + np.arange(ssize)
            ] += sg[I, i, None] * W[J, i]
        return sp.hstack(
            [
                sp.csr_matrix(R),
                sp.csr_matrix((np.ones(len(I)), (Y, I)), shape=(len(I), nt)),
            ]
        ), F[J]

    def cuts(x):
        base = G @ x[:L] - F
        l = x[L + 1 : L + 1 + C]
        mult = x[L + 1 + C : L + 1 + C + ss].reshape(ne, k)
        sh = x[L + 1 + C + ss : p].reshape(ne, ssize)
        Y = l[c]
        Zb = mult[e].reshape(nt, -1)
        Qb = (sh[o] * sg[:, :, None]).reshape(nt, -1)
        states = np.c_[Y, Zb, Qb]
        top = np.full(nt, -np.inf)
        idx = np.zeros(nt, dtype=int)
        for jj in range(0, len(F), 8192):
            sl = slice(jj, jj + 8192)
            price = np.c_[
                ang[sl],
                B[sl].reshape(len(B[sl]), 3 * k),
                W[sl].reshape(len(W[sl]), 3 * ssize),
            ]
            diff = states @ price.T + base[sl][None, :] + x[None, p:].T
            val = diff.max(axis=1)
            m = val > top
            top[m] = val[m]
            idx[m] = diff[m].argmax(axis=1) + jj
        return idx, top

    return nt, ne, ss, ns, p, rows, cuts


def fit(g, nodes, occ, C=3, k=6, ssize=3, cap=0.07, x0=None):
    a, S, b, K, ang, F, G = g
    L = G.shape[1]
    nt, ne, ss, ns, p, rows, cuts = prepare(g, C, L, k, ssize)
    cost = np.r_[
        -14 * np.ones(L),
        300,
        nodes * 2 * np.pi,
        np.full(ss, -2e-6),
        np.zeros(ns),
        occ,
    ]
    bounds = (
        [(0, 1)] * L
        + [(0.6, 0.98)]
        + [(-1, 0)] * C
        + [(0, 0.3)] * ss
        + [(-cap, cap)] * ns
        + [(0, 5)] * nt
    )
    d = np.linspace(0.90, 2, 1601)
    A = sp.lil_matrix((len(d), p + nt))
    A[:, :L] = LP(1 - d * d / 2, L)[:, 1:]
    A[:, L] = 1
    A = A.tocsr()
    rhs = 1 / d
    J = np.unique([np.argmin(np.max(abs(a - r), axis=1)) for r in [0.74, 0.67, 0.95]])
    I = np.tile(np.arange(nt), len(J))
    C1, cc = rows(I, np.repeat(J, nt))
    A = sp.vstack([A, C1])
    rhs = np.r_[rhs, cc]
    t0 = time.time()
    for it in range(70):
        res = linprog(
            -cost,
            A_ub=A,
            b_ub=rhs,
            bounds=bounds,
            method="highs",
            options={
                "primal_feasibility_tolerance": 1e-8,
                "dual_feasibility_tolerance": 1e-9,
            },
        )
        if not res.success:
            raise RuntimeError(res.message)
        x = res.x
        jmax, loss = cuts(x)
        top = cost @ x - U
        gap = occ @ loss
        if it % 10 == 0 or gap < 1e-6:
            print(
                "step",
                it,
                "top",
                top,
                "gap",
                gap,
                "active",
                len(rhs),
                "sec",
                round(time.time() - t0, 2),
                flush=True,
            )
        if gap < 2e-7:
            break
        I = np.flatnonzero(loss > 1e-8)
        C1, cc = rows(I, jmax[I])
        A = sp.vstack([A, C1])
        rhs = np.r_[rhs, cc]
        if it % 7 == 6:
            keep = res.ineqlin.marginals < -1e-8
            keep[: len(d) + len(J) * nt] = True
            keep = np.r_[keep, np.ones(len(I), bool)]
            A = A.tocsr()[keep]
            rhs = rhs[keep]
    x[p:] -= loss
    print(
        "lam",
        x[L + 1 : L + 1 + C],
        "mult",
        x[L + 1 + C : L + 1 + C + ss].round(4),
        "sg",
        x[L + 1 + C + ss : p].round(4),
        flush=True,
    )
    return x


def codes(words, cls, C):
    D, T, O = map(np.array, zip(*map(unpack, words)))
    I = np.arange(len(D))[:, None, None]
    lab = cls(D) if callable(cls) else cls
    idx = np.sort(lab[I, T] * C + lab[I, O], axis=-1)
    ix = np.zeros((C * C,) * 3, dtype=int)
    types = parts(C)[0]
    ix[tuple(types.T)] = np.arange(len(types))
    mx = ix[tuple(np.moveaxis(idx, -1, 0))]
    counts = np.bincount(mx.ravel(), minlength=len(types)) / len(D)
    nodes = np.bincount(lab.ravel(), minlength=C) / len(D)
    return nodes, counts, lab, mx


def table(x, g, C=3, L=16, ssize=3):
    nt, ne, ss, ns, p, _, cuts = prepare(g, C, L, 6, ssize)
    _, loss = cuts(x)
    print("err", loss.min(), loss.max(), flush=True)
    base = 300 * x[L] - 14 * x[:L].sum() - U
    return base, 2 * np.pi * x[L + 1 : L + 1 + C], x[p:] - loss


def evaluation(lib, words, C, b, lv, t, init=None):
    if init is None:
        if C == 3:
            init = [
                [0, 0, 1, 2, 2],
                [0, 1, 1, 2, 2],
                [1, 1, 1, 1, 1],
                [0, 0, 1, 1, 2],
                [1, 1, 2, 2, 2],
            ]
        else:
            init = [
                [0, 1, 2, 3, 3],
                [0, 0, 1, 2, 3],
                [1, 1, 2, 2, 3],
                [1, 2, 2, 3, 3],
                [0, 1, 1, 2, 3],
            ]
    init = np.array(init, dtype=np.int32)
    raw = np.rint(np.r_[b, lv, t] * 1e10).astype(np.int64)
    nw = len(words)
    block = (ct.c_char_p * nw)(*(s.encode() for s in words))
    out = np.zeros(nw, np.int64)
    lab = np.zeros((nw, 28), np.int32)

    q = lib.batch(
        block,
        nw,
        C,
        ct.c_void_p(raw.ctypes.data),
        ct.c_void_p(init.ctypes.data),
        len(init),
        ct.c_void_p(out.ctypes.data),
        ct.c_void_p(lab.ctypes.data),
    )
    if q != 0:
        raise ValueError(q)
    return out * 1e-10, lab


def pack(x, C, path):
    L = 16
    base, lv, f = table(x, get_grid(0.009), C, ssize=3)
    raw = lambda a: np.rint(a * 1e12).astype(np.int64)
    h = raw(x[:L])
    mu = raw(x[L + 1 : L + 1 + C])

    def fun(r):
        return 1 / r - (LP(1 - r**2 / 2, L)[:, 1:] @ (h * 1e-12))

    d = np.linspace(0.90, 2, 5001)
    B = fun(d)
    zz = np.flatnonzero((B[1:-1] < B[:-2]) & (B[1:-1] < B[2:])) + 1
    val = min(
        [B.min()]
        + [
            minimize_scalar(
                lambda r: fun(r).item(),
                bounds=(d[i - 1], d[i + 1]),
                method="bounded",
                options={"xatol": 1e-12},
            ).fun
            for i in zz
        ]
    )
    cn = int(np.floor((val - 1e-9) * 1e12))
    bm = (300 * cn * 2 - 28 * int(h.sum())) // 200
    V = np.floor(2 * np.pi * mu / 100 - 1).astype(np.int64)
    t = C * (C + 1) // 2 * 6
    Uc = L + 1 + C
    A = dict(
        h=h.tolist(),
        lam=mu.tolist(),
        spline=raw(x[Uc : Uc + t]).tolist(),
        transfer=raw(x[Uc + t : Uc + t + t // 2]).tolist(),
        vertex=V.tolist(),
        nonedge=[cn],
        base=[bm],
        face=np.floor((f - 0.000065) * 1e10).astype(np.int64).tolist(),
    )
    Path(path).write_text(json.dumps(A, separators=(",", ":")) + "\n")


def train():
    C = 3
    lib = ct.CDLL("tmp/liblabels.so")
    words = [l.split()[1] for l in open("tmp/h5.txt")][::165]
    words = words[:5200]
    D = np.array([list(map(len, x.split(","))) for x in words])
    y = np.array([0, 0, 1, 2, 2])[D - 4]
    g = get_grid(0.020)
    for it in range(4):
        nodes, counts, _, _ = codes(words, y, C)
        nodes += 0.001
        nodes *= 28 / nodes.sum()
        counts += 0.001
        counts *= 52 / counts.sum()
        x = fit(g, nodes, counts, C, ssize=3, cap=0.14)
        print("nodes", nodes)
        b, V, F = table(x, get_grid(0.010), C)
        val, y = evaluation(lib, words, C, b, V, F)
        print(
            "results",
            len(words),
            np.quantile(val, [0, 0.1, 0.25, 0.5, 0.75, 0.9, 1]),
            (val < 0).mean(),
            flush=True,
        )
        np.save("tmp/train" + str(it), x)
        if it in (1, 2, 3):
            I = val < 0.01
            if I.sum() > 100:
                words = [w for w, q in zip(words, I) if q]
                y = y[I]


if __name__ == "__main__":
    train()
