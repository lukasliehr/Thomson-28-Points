"""Numerical fitting for the marked-edge window bound."""

import os

for q in [
    "OPENBLAS_NUM_THREADS",
    "MKL_NUM_THREADS",
    "OMP_NUM_THREADS",
    "RAYON_NUM_THREADS",
]:
    os.environ[q] = "1"
from pathlib import Path
import sys, time, json

sys.path.insert(0, str(Path(__file__).parent.parent / "link"))
from model import Model, profile, np, it, csr_matrix, hstack
from numpy.polynomial.legendre import legvander as LP
import highspy

U = 310.491543


def fit(f=2, s=4, L=19, limit=1, deg=3, common=False):
    n = np.array(profile(f, s))
    m = Model()
    t0 = time.time()
    # faces in order of long edge first. Short faces retain original order.
    keys = []
    tags = []
    for j, t in enumerate(m.faces):
        keys.append((*t, 0))
        tags.append(j)
    for j, t in enumerate(m.faces):
        for i in sorted(set(t)):
            b = list(t)
            b.remove(i)
            keys.append((i, *b, 1))
            tags.append(j)
            keys.append((*b, i, 2))
            tags.append(j)
    keys = np.asarray(keys)
    perm = np.argsort(keys[:, 3], kind="stable")
    keys = keys[perm]
    tags = np.array(tags)[perm]
    labels = keys[:, :3] // 4
    oop = keys[:, :3] % 4
    tr = np.zeros((4, 4, 6))
    for i, (a, b) in enumerate(it.combinations(range(4), 2)):
        tr[a, b, i] = 1
        tr[b, a, i] = -1
    pairs = list(it.combinations_with_replacement(range(4), 2))
    em = np.zeros((4, 4), int)
    for j, (a, b) in enumerate(pairs):
        em[a, b] = em[b, a] = j
    em = np.stack(
        [em[labels[:, 1], labels[:, 2]], em[labels[:, 0], labels[:, 2]]], axis=1
    )
    if common:
        em *= 0
    E = 10 if not common else 1
    c = L
    lam = L + 1 + np.arange(4)
    tridx = L + 5 + np.arange(6 * deg).reshape(6, deg)
    mu = tridx[-1, -1] + 1 + np.arange(E * 3).reshape(E, 3)
    ell = mu[-1, -1] + 1
    phi = ell + 1
    nb = ell + 2
    vsize = nb + 4 + len(m.win)
    obj = np.zeros(vsize)
    obj[:L] = -14
    obj[c] = 300
    obj[lam] = 2 * np.pi * n
    obj[ell] = -2 * (limit - 1)
    obj[phi] = -1
    obj[nb : nb + 4] = n
    bounds = (
        [(0, 1.1)] * L
        + [(0.6, 1)]
        + [(-1.5, 0.1)] * 4
        + [(-1, 1)] * (6 * deg)
        + [(0, 0.2)] * (E * 3)
        + [(0, 0.12), (-0.08, 0.2)]
        + [(-20, 25)] * 4
        + [(-3, 3)] * len(m.win)
    )
    ref = json.loads((Path(__file__).parent.parent / "link/f24.json").read_text())
    dualref = (
        np.asarray(
            json.loads((Path(__file__).parent.parent / "link/f24.dual").read_text())[0]
        )
        / 1e10
    )
    vref = np.asarray(
        [
            min(
                -(m.A[4:, : m.N].T @ dualref)[j]
                for j, (dd, s) in enumerate(m.stars)
                if d == dd
            )
            for d in range(4)
        ]
    )
    original = np.zeros(vsize)
    W = np.ones(vsize)
    original[:16] = np.array(ref["h"]) / 1e12
    W[:L] = 0.0004
    original[c] = ref["nonedge"][0] / 1e12
    W[c] = 0.0004
    original[lam] = np.array(ref["lam"]) / 1e12
    W[lam] = 0.006
    for i, pair in enumerate(it.combinations(range(4), 2)):
        e = pairs.index(pair)
        original[tridx[i, :2]] = -np.array(ref["transfer"][3 * e : 3 * e + 2]) / 1e12
        W[tridx[i]] = np.array([0.012, 0.045, 0.18])[:deg]
    original[nb : nb + 4] = vref
    W[nb : nb + 4] = 0.03
    original[nb + 4 :] = dualref
    W[nb + 4 :] = 0.012
    bounds[ell] = (0, 0.03)
    bounds[nb + 4 :] = [(-10, 10)] * len(m.win)
    bounds = [
        (max(u, y - d), min(v, y + d)) for (u, v), y, d in zip(bounds, original, W)
    ]
    face = m.A[:, m.N :].T.tocsr()[tags]
    direct = highspy.Highs()
    direct.setOptionValue("threads", 1)
    direct.setOptionValue("output_flag", False)
    direct.setOptionValue("primal_feasibility_tolerance", 1.0e-9)
    direct.setOptionValue("dual_feasibility_tolerance", 1.0e-9)
    direct.setOptionValue("solver", "simplex")
    direct.addVars(vsize, *np.asarray(bounds).T.copy())
    direct.changeColsCost(vsize, np.arange(vsize, dtype=np.int32), -obj)

    def push(A, b):
        A = csr_matrix(A)
        direct.addRows(
            len(b), np.full(len(b), -1.0e30), b, A.nnz, A.indptr, A.indices, A.data
        )

    push(hstack([csr_matrix((m.N, nb)), m.A[:, : m.N].T]), np.zeros(m.N))
    z = np.linspace(0.903, 2, 5201)
    H = np.zeros((len(z), vsize))
    H[:, :L] = LP(1 - z * z / 2, L)[:, 1:]
    H[:, c] = 1
    push(H[::13], 1 / z[::13])

    def shape(P):
        A = P * P
        B = np.roll(A, -1, 1)
        C = np.roll(A, 1, 1)
        X = (B + C - A) / np.sqrt(B * C)
        Z = np.arcsin(np.clip(X / np.sqrt(4 - A), -1.0, 1.0))
        angle = Z.sum(1, keepdims=True) - Z
        poly = np.stack([(P - 0.75) ** (1 + j) for j in range(deg)], axis=-1)
        t = (P[:, :2] - 0.9) / 0.192
        pressure = (
            np.stack([(1 - t) ** 2, 2 * t * (1 - t), t * t], axis=2) * X[:, :2, None]
        ).reshape(len(P), -1)
        G = 0.5 * LP(1 - A / 2, L)[:, :, 1:].sum(1)
        return np.c_[angle, poly.reshape(len(P), -1), pressure], G, (0.5 / P).sum(1)

    def valid(P):
        A = P * P
        X = 1 - A / 2
        mask = 1 + 2 * X.prod(1) - (X * X).sum(1) >= 0.82**2 / (
            4 * (1 - 0.82**2)
        ) * A.prod(1)
        return mask

    def grids(k):
        r = np.linspace(0.562, 0.90, k)
        l = np.linspace(0.90, 1.092, k)
        for tag in [0, 1, 2]:
            P = np.array(list(it.product(l if tag else r, l if tag == 2 else r, r)))
            if tag:
                P = P[valid(P)]
            yield P, shape(P)

    def facets(x):
        sign = np.einsum("ijk,kl->ijl", tr[labels, oop], x[tridx])
        mult = x[mu][em] * (keys[:, 3, None, None] > np.arange(2)[None, :, None])
        return np.c_[
            x[lam][labels], sign.reshape(len(keys), -1), mult.reshape(len(keys), -1)
        ], face @ x[nb:] - x[ell] * (keys[:, 3] == 1) - x[phi] * (keys[:, 3] == 2)

    def rows(I, P):
        geom, G, rhs = shape(P)
        B = np.zeros((len(I), nb))
        N = np.arange(len(I))
        B[:, :L] = G
        for i in range(3):
            B[N, lam[labels[I, i]]] += geom[:, i]
        B[:, tridx.flat] = np.einsum(
            "ijk,ijw->ikw", tr[labels[I], oop[I]], geom[:, 3:-6].reshape(-1, 3, deg)
        ).reshape(len(I), -1)
        for j in range(2):
            B[N[:, None], mu[em[I, j]]] += geom[:, -6:].reshape(-1, 2, 3)[:, j] * (
                keys[I, 3, None] > j
            )
        B[:, ell] = -(keys[I, 3] == 1).astype(float)
        B[:, phi] = -(keys[I, 3] == 2).astype(float)
        push(hstack([csr_matrix(B), face[I]]), rhs)

    def assess(x, tables, refine=False):
        weights, ff = facets(x)
        worst = []
        pts = []
        for tag, (P, (geom, G, rhs)) in enumerate(tables):
            js = np.flatnonzero(keys[:, 3] == tag)
            common = G @ x[:L] - rhs
            for i in range(0, len(js), 240):
                I = js[i : i + 240]
                a = weights[I] @ geom.T + common[None, :] + ff[I, None]
                J = a.argmax(1)
                worst.append(a[np.arange(len(I)), J])
                pts.append(P[J])
        worst = np.hstack(worst)
        pts = np.vstack(pts)
        if refine:
            delta = np.array(list(it.product([-1, 0, 1], repeat=3)))
            for step in [
                0.009,
                0.0045,
                0.00225,
                0.00112,
                0.00056,
                0.00028,
                0.00014,
                0.00007,
            ]:
                ix = np.flatnonzero(worst >= -0.001)
                Q = pts[ix, None, :] + step * delta[None, :, :]
                mask = keys[ix, 3, None] > np.arange(3)[None, :]
                Q = np.clip(
                    Q,
                    np.where(mask, 0.9, 0.562)[:, None, :],
                    np.where(mask, 1.092, 0.9)[:, None, :],
                )
                a = Q.reshape(-1, 3)
                valids = valid(a)
                F0, G0, bb = shape(a)
                vv = (
                    (G0 @ x[:L] - bb).reshape(len(ix), -1)
                    + ff[ix, None]
                    + np.einsum(
                        "ijk,ik->ij", F0.reshape(len(ix), len(delta), -1), weights[ix]
                    )
                )
                vv[~valids.reshape(len(ix), -1)] = -1e8
                J = vv.argmax(1)
                idx = np.arange(len(ix))
                pts[ix] = Q[idx, J]
                worst[ix] = vv[idx, J]
        return worst, pts

    original[mu] = [0, 0.01, 0.095]
    worst, pts = assess(original, list(grids(13)), True)
    rows(np.arange(len(keys)), pts)
    rows(
        np.flatnonzero(keys[:, 3] == 1),
        np.tile([0.96, 0.68, 0.68], (int((keys[:, 3] == 1).sum()), 1)),
    )
    best = -1e30
    for grid, count in [(10, 5), (18, 30)]:
        tables = list(grids(grid))
        for step in range(count):
            direct.run()
            if direct.getModelStatus() != highspy.HighsModelStatus.kOptimal:
                raise ValueError(direct.getModelStatus())
            x = np.array(direct.getSolution().col_value)
            y = H @ x - 1 / z
            J = np.flatnonzero(y > 1.0e-9)
            if len(J):
                push(H[J], 1 / z[J])
            worst, P = assess(x, tables, grid == 18)
            I = np.flatnonzero(worst > 1.0e-8)
            neg = [max(0, worst[keys[:, 3] == tag].max()) for tag in [0, 1, 2]]
            gap = obj @ x - U
            bound = (
                gap
                - 52 * neg[0]
                - 2 * (limit - 1) * neg[1]
                - neg[2]
                - 300 * max(0, y.max())
            )
            if grid == 18 and bound > best:
                best = bound
                np.savez(
                    f"pentlink{f}{s}_{limit}",
                    h=x[:L],
                    c=x[c],
                    lam=x[lam],
                    tr=x[tridx],
                    mu=x[mu],
                    ell=x[ell],
                    phi=x[phi],
                    dual=x[nb + 4 :],
                    vv=x[nb : nb + 4],
                    margin=gap,
                    loss=neg,
                )
            print(
                grid,
                step,
                round(time.time() - t0, 2),
                round(gap, 7),
                round(bound, 7),
                len(I),
                np.round(neg, 8),
                round(x[ell], 7),
                flush=True,
            )
            if len(I):
                rows(I, P[I])
            if not len(I) and not len(J):
                break
    print("FINAL", f, s, limit, best, flush=True)


if __name__ == "__main__":
    fit(*map(int, sys.argv[1:]))
