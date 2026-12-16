"""Fit hull incidence bounds by linear programming with adaptively added faces."""

import os

for q in [
    "OPENBLAS_NUM_THREADS",
    "MKL_NUM_THREADS",
    "OMP_NUM_THREADS",
    "RAYON_NUM_THREADS",
]:
    os.environ[q] = "1"
import numpy as np
from numpy.polynomial.legendre import legvander
from scipy.optimize import linprog
from pathlib import Path
import sys, time, json

u, v, z = 0.562, 0.90, 1.092
U = 310.491543
S = 10**13
MIN_HEIGHT = 0.818


def stars():
    for d in range(4, 9):
        for k in range(d - 2):
            if d == 8 and k < 2:
                continue
            for e in range(max(0, 2 * k - d), 1 + k // 2):
                for j in range(1 + d - 2 * k + e):
                    for b in range(1 + k - 2 * e):
                        K = d - 2 * k + e - j, j, 2 * k - 2 * e - b, e, b
                        g = d - k - K[0]
                        yield d, k, e, g, *K


def price(name, star):
    d, k, e, g = star[:4]
    delta = max(5 - d, 0) + max(d - 6, 0) + (d == 8)
    return dict(
        defect=delta,
        joint=delta + k / 2 + 2 * e,
        wings=delta + k + 4 * e,
        bare=delta - k,
        rare=delta + 4 * e,
        seven=d >= 7,
        eight=d == 8,
        four=d == 4,
        long=k / 2,
        pent=e,
        high=(d == 7) + 3 * (d == 8),
        detail=(d == 4) + 2 * (d == 7) + 5 * (d == 8),
        mix=k / 2 + 2 * e,
        tri=0,
        all=0,
        d3=d - k == 3,
        d4=d - k <= 4,
    )[name]


def grid(n):
    L = np.linspace(u, v, n)
    H = np.linspace(v, z, n)
    Z = []
    for w in range(3):
        C = np.stack(np.meshgrid(*([H] * w + [L] * (3 - w)))).reshape(3, -1).T
        C = C[(C[:, 0] >= C[:, 1]) & (C[:, 1] >= C[:, 2])]
        Z.append(np.c_[C, np.full(len(C), w)])
    return np.vstack(Z)


def angles(C):
    t = 1 - C * C / 2
    h = np.sqrt(1 - t * t)
    return np.arccos(
        np.clip(
            (t - np.roll(t, 1, 1) * np.roll(t, -1, 1))
            / (np.roll(h, 1, 1) * np.roll(h, -1, 1)),
            -1.0,
            1.0,
        )
    )


def valid(M):
    R = M[:, :3]
    X = 1 - R * R / 2
    D = 1 + 2 * np.prod(X, axis=1) - np.sum(X * X, axis=1)
    mask = (
        D
        >= MIN_HEIGHT**2 / (4 * (1 - MIN_HEIGHT**2)) * np.prod(R * R, axis=1) - 1.0e-10
    )
    return M[mask]


def lag(x):
    t = (x - v) / (z - v)
    return np.c_[(1 - t) ** 2, 2 * t * (1 - t), t * t]


class Fit:
    def __init__(self, name, target, D=26, spread=0.46, jmax=3):
        self.name, self.target, self.D = name, target, D
        self.stars = np.asarray(list(stars()), dtype=float)
        K = self.stars[:, 4:]
        R = np.array([1.13, 1.58, 0.89, 0.815, 1.30])
        y = 2 * np.pi - K @ R
        classes = list(
            zip(
                np.clip(np.rint(y / spread).astype(int), -jmax, jmax),
                self.stars[:, 3] == 1,
            )
        )
        self.keys = sorted(set(classes))
        J = len(self.keys)
        self.ids = np.array([self.keys.index(c) for c in classes])
        self.H = slice(0, D + 1)
        self.mu = slice(D + 1, D + 4)
        self.tr = slice(D + 4, D + 7)
        self.var = D + 7 + np.arange(J * 7).reshape(J, 7)
        self.dual = D + 7 + 7 * J + np.arange(3)
        self.offset = self.dual[-1] + 1 + np.arange(6)
        self.opp = self.offset[-1] + 1
        self.size = self.opp + 1
        self.bounds = [(0, 2)] * (D + 1) + [(0, 0.3)] * 3 + [(0, 0.15)] * 3
        for i, single in self.keys:
            self.bounds += [(-0.09, 0.09)] * 5 + [
                (-0.05, 0.05),
                (0, 1.2 if single else 0),
            ]
        self.bounds += [(-20, 20), (-20, 20), (0, 0.5)]
        self.bounds += [(-6, 6)] * 5 + [(-3, -0.08), (0, 0.045)]
        mid = self.keys.index((0, False))
        for k in range(6):
            self.bounds[self.var[mid, k]] = (0, 0)

    def fixed(self):
        n = len(self.stars)
        M = np.zeros((n, self.size))
        M[:, self.dual] = np.column_stack(
            [
                np.ones(n),
                6 - self.stars[:, 0],
                [price(self.name, r) for r in self.stars],
            ]
        )
        M[np.arange(n)[:, None], self.var[self.ids, :6]] = -np.column_stack(
            [self.stars[:, 4:], np.full(n, 2 * np.pi)]
        )
        M[:, self.offset] = -np.column_stack([self.stars[:, 4:], np.full(n, 2 * np.pi)])
        obj = np.zeros(self.size)
        obj[self.dual] = [14, 6, self.target * 0.5]
        obj[self.H] = np.r_[378, -14 * np.ones(self.D)]
        return obj, M

    def free(self, n):
        r = np.linspace(v, 2, n)
        W = np.zeros((n, self.size))
        W[:, self.H] = legvander(1 - r * r / 2, self.D)
        I = r * r < 1.10
        Y = W[I].copy()
        Y[:, self.opp] = 1.10 - r[I] ** 2
        return np.vstack([W, Y]), np.r_[1 / r, 1 / r[I]]

    def common(self, T):
        w = T[:, 3].astype(int)
        r = T[:, :3]
        W = np.zeros((len(T), self.size))
        W[:, self.H] = legvander(1 - r * r / 2, self.D).sum(1)
        for i in [0, 1]:
            a, b, c = r[:, i], r[:, i + 1], r[:, (i + 2) % 3]
            P = lag(a) * (w[:, None] > i)
            W[:, self.mu] += P * ((b * b + c * c - a * a) / (b * c))[:, None]
            W[:, self.tr] += P * (3 - 2 * w[:, None])
        roles = np.asarray([[0, 0, 0], [1, 2, 2], [4, 4, 3]])[w]
        a = angles(r)
        h = np.maximum(0.70 - r, 0) ** 2
        h = (h.sum(1, keepdims=True) - h) * np.where(w[:, None] == 0, 1, -1)
        for k in range(3):
            W[np.arange(len(r)), self.offset[roles[:, k]]] += 1
        W[:, self.offset[5]] = a.sum(1)
        L = np.arange(3)[None, :] < w[:, None]
        q = np.where(L, 1 - ((z - r) / (z - v)) ** 5, 0)
        adj = 0
        if self.name == "all":
            # An extra search term. The retained universal witness has opp=0.
            q = np.where(L, q, 100 * np.maximum(r - 0.80, 0) ** 2)
            adj = (
                2
                * np.maximum(0, 1.10 + r * r - v * v - 3 * u * u)
                * (w[:, None] > L.astype(int))
            )
        charge = (1.10 + 3 * r * r - 2 * (r * r).sum(1, keepdims=True) - adj) * q
        W[:, self.opp] = -np.sum(charge, 1)
        return W, (1 / r).sum(1), roles, a, h

    def rows(self, M):
        W, b, R, a, h = self.common(M)
        I = np.arange(len(M))
        for k in range(3):
            J = M[:, 4 + k].astype(int)
            W[I, self.var[J, R[:, k]]] += 1
            W[I, self.var[J, 5]] += a[:, k]
            W[I, self.var[J, 6]] += h[:, k]
        return W, b

    def score(self, T, vv):
        W, b, R, a, h = self.common(T)
        y = W @ vv - b
        labels = np.zeros_like(R)
        for k in range(3):
            vals = (
                vv[self.var[:, R[:, k]]]
                + vv[self.var[:, 5], None] * a[:, k]
                + vv[self.var[:, 6], None] * h[:, k]
            )
            labels[:, k] = np.argmax(vals, axis=0)
            y += np.max(vals, axis=0)
        return y, np.c_[T, labels]

    def cuts(self, T, vv, n):
        y, M = self.score(T, vv)
        extra = []
        worst = np.full(3, -1.0)
        for w in range(3):
            I = np.flatnonzero(T[:, 3] == w)
            if not len(I):
                continue
            worst[w] = y[I].max()
            J = I[np.argsort(y[I])[-n:]]
            extra.append(M[J[y[J] > 2e-8]])
        return np.vstack(extra), worst

    def solve(self, iters=46, n=18, verbose=True):
        obj, M = self.fixed()
        T = valid(grid(n))
        A = valid(grid(4))
        X = np.vstack(
            [
                np.column_stack([A, np.full((len(A), 3), k)])
                for k in range(len(self.keys))
            ]
        )
        F, f = self.free(350)
        H, t = self.free(16000)
        dense = valid(grid(34))
        best = -1e30
        step = np.stack(np.meshgrid(*[np.linspace(-1, 1, 3)] * 3)).reshape(3, -1).T
        t0 = time.time()
        for it in range(iters):
            W, b = self.rows(X)
            res = linprog(
                -obj,
                np.vstack([M, F, W]),
                np.r_[np.zeros(len(M)), f, b],
                bounds=self.bounds,
                method="highs",
                options={
                    "threads": 1,
                    "dual_feasibility_tolerance": 1e-8,
                    "primal_feasibility_tolerance": 1e-9,
                },
            )
            if not res.success:
                raise RuntimeError(res.message)
            vv = res.x
            gap = -res.fun - U
            extra, worst = self.cuts(T, vv, 23)
            y = H @ vv - t
            a = -res.ineqlin.marginals[-len(X) :]
            active = np.argsort(a)[-55:]
            if it >= 3:
                L = X[active, :4]
                delta = 0.025 * 0.72 ** max(0, it - 14) * step
                r = L[:, None, :3] + delta
                J = L[:, None, 3:] > np.arange(3)[None, None, :]
                r = np.clip(r, np.where(J, v, u), np.where(J, z, v))
                r = valid(np.c_[r.reshape(-1, 3), np.repeat(L[:, 3], len(delta))])
                extra1, worst1 = self.cuts(r, vv, 21)
                extra = np.vstack([extra, extra1])
                worst = np.maximum(worst, worst1)
            if it >= 15:
                more, w = self.cuts(dense, vv, 7)
                worst = np.maximum(worst, w)
                extra = np.vstack([extra, more])
                A = np.vstack([X[active, :4], extra[:, :4]])
                for d in [
                    0.008,
                    0.004,
                    0.002,
                    0.001,
                    0.0005,
                    0.00025,
                    0.00012,
                    0.00006,
                ]:
                    R = A[:, None, :3] + d * step
                    J = A[:, None, 3:] > np.arange(3)[None, None, :]
                    R = np.clip(R, np.where(J, v, u), np.where(J, z, v))
                    ar = valid(np.c_[R.reshape(-1, 3), np.repeat(A[:, 3], len(step))])
                    q, x = self.score(ar, vv)
                    ix = np.argsort(q)[-35:]
                    w = np.array([max(q[ar[:, 3] == j], default=-1) for j in range(3)])
                    worst = np.maximum(worst, w)
                    extra = np.vstack([extra, x[ix[-6:]]])
                    A = np.vstack([ar[ix], X[active, :4]])
            lb = gap - 26 * max(0, worst.max()) - 300 * max(0, y.max())
            if verbose and it % 5 == 0:
                print(
                    it,
                    len(X),
                    round(gap, 7),
                    round(lb, 7),
                    np.round(worst, 6),
                    vv[self.dual],
                    round(time.time() - t0, 2),
                    flush=True,
                )
            if it >= 15 and lb > best:
                best = lb
                bestx = vv.copy()
                bestw = worst
            I = np.argsort(y)[-22:]
            F = np.vstack([F, H[I]])
            f = np.r_[f, t[I]]
            XOLD = X
            X = np.unique(np.vstack([X, extra]), axis=0)
        print(
            "RESULT",
            self.name,
            self.target,
            best,
            bestx[self.dual],
            bestw,
            "H",
            bestx[self.H][0],
            round(time.time() - t0, 2),
            flush=True,
        )
        if os.environ.get("ACTIVE"):
            active = -res.ineqlin.marginals[: len(M)]
            i = active > 1e-4
            print(
                "STARS",
                np.round(np.c_[self.stars[i], self.ids[i], 2 * active[i]], 5),
                flush=True,
            )
            i = a > 1e-5
            print("FACES", np.round(np.c_[XOLD[i], 2 * a[i]], 5), flush=True)
        val = np.rint(bestx * S).astype("int64")
        val[self.var[:, :6]] += val[self.offset]
        out = dict(
            opp=int(val[self.opp]),
            H=val[self.H].tolist(),
            mu=val[self.mu].tolist(),
            transfer=val[self.tr].tolist(),
            labels=val[self.var].tolist(),
            dual=val[self.dual].tolist(),
            target=self.target,
            kind=self.name,
        )
        prefix = "" if self.name in ("pent", "eight") else "wide"
        if self.name == "all":
            assert out["opp"] == 0
            prefix = "op"
        Path(prefix + self.name + str(self.target) + ".json").write_text(
            json.dumps(out, indent=1) + "\n"
        )


if __name__ == "__main__":
    for pair in sys.argv[1:]:
        key, value = pair.split("=")
        MIN_HEIGHT = 0.838 if key in ("pent", "eight") else 0.818
        iters = (
            37 if key in ("pent", "eight") else 46 if key in ("joint", "rare") else 53
        )
        Fit(key, int(value)).solve(iters=iters)
