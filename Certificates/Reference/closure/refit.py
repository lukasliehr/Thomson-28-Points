"""Optional, untrusted numerical illustration of the spline inequality.

Evaluate or improve the fit for one terminal assignment. Only the integer replay
of a proposed witness can certify an assignment. The main proof does not import
this module.
"""

from pathlib import Path
import argparse, sys, tempfile
import numpy as np
from scipy.optimize import minimize

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from closure import check
from proof import I, J, S, U
from batch import faces
from isolated_check import rounded_price


def basis(r):
    return np.polynomial.legendre.legvander(1 - r * r / 2, 24)[:, 1:]


def softmin(x, tau):
    low = x.min(axis=1)
    w = np.exp((low[:, None] - x) / tau)
    s = w.sum(1)
    return (low - tau * np.log(s)).sum(), w / s[:, None]


class Model:
    def __init__(self, j, n, tau):
        self.j = j
        _, M, self.windows = list(check.domains())[j]
        self.M = M
        self.tau = tau
        self.G = g = check.G
        self.edges = E = np.flatnonzero(g < 0)
        self.islong = np.isin(E, M)
        self.long = np.flatnonzero(self.islong)
        self.node = nodes = np.linspace(0, 1, n)
        sides = [0.56 + 0.34 * nodes, 0.90 + 0.178 * nodes]
        knots = np.maximum(0, 1 - np.abs(8 * nodes[:, None] - np.arange(9)))
        self.knots = knots
        self.transfer = np.array(
            [np.column_stack([r - 0.725, 6 * (r - 0.725) ** 2, knots]) for r in sides]
        )[self.islong.astype(int)]
        a = np.zeros((28, 28), np.int64)
        a[I[E], J[E]] = a[J[E], I[E]] = 1
        a[I[M], J[M]] = a[J[M], I[M]] = 0
        count = np.minimum(3, (a @ a)[I, J])
        self.outside = []
        for k, r0 in enumerate([1.16, 0.97, 0.903, 0.903]):
            ids = np.flatnonzero((g >= 0) & (count == k))
            if not len(ids):
                continue
            t = 2 * k * 0.595**2 / (1 + (k - 1) * 0.842078) - 1
            r = np.linspace(r0, np.sqrt(2 - 2 * t), 16 * n)
            self.outside.append((ids, 1 / r, basis(r)))
        self.legs = np.array([basis(r) for r in sides])[self.islong.astype(int)]
        self.half = np.array([0.5 / r for r in sides])[self.islong.astype(int)]
        for idx, c in self.windows.items():
            disallow = nodes < 0.75 if c > 0 else nodes > 0.75
            self.half[E == idx] += np.where(disallow, np.inf, 0)
        self.groups = []
        index = np.zeros(378, int)
        index[E] = np.arange(78)
        for tag in [0, 1]:
            chosen = []
            for vertices, edges, signs in faces(g):
                e = index[edges]
                if self.islong[e].sum() != tag:
                    continue
                k = int(np.argmax(self.islong[e]))
                chosen.append(tuple(np.roll(z, -k) for z in [vertices, e, signs]))
            v, e, sg = map(np.array, zip(*chosen))
            x = np.indices((n, n, n)).reshape(3, -1)
            r = np.array([sides[tag][x[0]], sides[0][x[1]], sides[0][x[2]]])
            t = 1 - r * r / 2
            if tag:
                keep = (1 - 0.838**2) * (
                    1 + 2 * t.prod(0) - (t * t).sum(0)
                ) >= 2 * 0.838**2 * (1 - t).prod(0)
                x, t, r = x[:, keep], t[:, keep], r[:, keep]
            a, b, c = t, np.roll(t, -1, axis=0), np.roll(t, 1, axis=0)
            angles = np.arccos(
                np.clip((a - b * c) / np.sqrt((1 - b * b) * (1 - c * c)), -1, 1)
            )
            L, u, w = r
            cs = (u * u + w * w - L * L) / (2 * u * w)
            self.groups.append((v, e, sg, x, angles, cs))
        assert sum(len(g[0]) for g in self.groups) == 52
        self.scale = np.ones((24, 26, 28))
        self.scale[:, 0, :] = 0.11
        self.bs = np.array([0.7, 0.7] + [0.06] * 9)

    def start(self):
        with np.load(HERE / "spline.npz", allow_pickle=False) as data:
            F, h, B, A, w = [data[k][self.j] for k in ("F", "h", "B", "extra", "turn")]
        e = self.edges
        transfers = np.c_[np.where(self.islong[:, None], B[2:, e].T, B[:2, e].T), A[e]]
        return np.concatenate(
            [
                (F / S / self.scale).ravel(),
                h / U / 0.32,
                (transfers / U / self.bs).ravel(),
                (w[self.M] / U / 0.05).ravel(),
            ]
        )

    def unpack(self, y):
        a, b, c = 24 * 26 * 28, 28, 78 * 11
        F, h, Q, W = np.split(y, [a, a + b, a + b + c])
        return (
            F.reshape(self.scale.shape) * self.scale,
            0.32 * h,
            Q.reshape(78, 11) * self.bs,
            0.05 * W.reshape(-1, 9),
        )

    def cost(self, y):
        F, h, B, w = self.unpack(y)
        z = (F.transpose(0, 2, 1) @ F)[:, I, J].T
        cost = 310.491543 + (F * F).sum() - 2 * np.pi * h.sum()
        dz = np.zeros_like(z)
        for idx, u, A in self.outside:
            v, prob = softmin(u - 2 * z[idx] @ A.T, self.tau)
            cost -= v
            dz[idx] = 2 * prob @ A
        E = self.edges
        half = self.half - np.einsum("ijl,il->ij", self.legs, z[E])
        transfer = np.einsum("ijl,il->ij", self.transfer, B)
        G = np.zeros_like(half)
        D = np.zeros_like(half)
        dh = np.full(28, -2 * np.pi)
        dw = np.zeros_like(w)
        for tag, (v, e, sg, x, angles, cs) in enumerate(self.groups):
            val = -h[v] @ angles
            for i in range(3):
                j = e[:, i]
                val += (half[j] + sg[:, i, None] * transfer[j])[:, x[i]]
            if tag:
                k = np.searchsorted(self.long, e[:, 0])
                val -= (w[k] @ self.knots.T)[:, x[0]] * cs
            s, prob = softmin(val, self.tau)
            cost -= s
            np.add.at(dh, v, prob @ angles.T)
            for i in range(3):
                scale = prob if i != 0 or not tag else prob * cs
                for a, p in enumerate(e[:, i]):
                    hist = np.bincount(x[i], weights=prob[a], minlength=len(self.node))
                    G[p] += hist
                    D[p] -= sg[a, i] * hist
                    if tag and i == 0:
                        dw[k[a]] += (
                            np.bincount(
                                x[i], weights=scale[a], minlength=len(self.node)
                            )
                            @ self.knots
                        )
        dz[E] = np.einsum("ij,ijl->il", G, self.legs)
        dB = np.einsum("ij,ijl->il", D, self.transfer)
        mat = np.zeros((24, 28, 28))
        mat[:, I, J] = mat[:, J, I] = dz.T
        dF = 2 * F + F @ mat
        grad = np.concatenate(
            [
                (dF * self.scale).ravel(),
                0.32 * dh,
                (dB * self.bs).ravel(),
                0.05 * dw.ravel(),
            ]
        )
        return cost, grad

    def integers(self, y):
        f, h, B, w = self.unpack(y)
        t = np.zeros((378, 9), np.int64)
        t[self.M] = np.rint(w * U)
        p = np.zeros((4, 378), np.int64)
        extra = np.zeros_like(t)
        for j, e in enumerate(self.edges):
            a = 2 * int(self.islong[j])
            p[a : a + 2, e] = np.rint(B[j, :2] * U)
            extra[e] = np.rint(B[j, 2:] * U)
        return (
            np.rint(f * S).astype(np.int32),
            np.rint(h * U).astype(np.int64),
            p,
            t,
            extra,
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("index", type=int, choices=range(165), metavar="ROW")
    parser.add_argument(
        "--nodes", type=int, default=17, choices=(9, 17, 25, 33, 49, 65)
    )
    parser.add_argument("--steps", type=int, default=15)
    parser.add_argument("--tau", type=float, default=5e-7)
    parser.add_argument("--replay", action="store_true")
    a = parser.parse_args()
    assert a.tau > 0 and a.steps >= 0
    m = Model(a.index, a.nodes, a.tau)
    x = m.start()
    value, g = m.cost(x)
    print("Initial sampled objective", value)
    rng = np.random.default_rng(42)
    for _ in range(4):
        direction = rng.normal(size=len(x))
        direction /= np.linalg.norm(direction)
        step = 1e-8
        diff = (m.cost(x + step * direction)[0] - m.cost(x - step * direction)[0]) / (
            2 * step
        )
        assert abs(diff - g @ direction) < 2e-5
    k = len(m.M) * 9
    res = minimize(
        m.cost,
        x,
        jac=True,
        method="L-BFGS-B",
        bounds=[(None, None)] * (len(x) - k) + [(0.0, 5.0)] * k,
        options={"maxiter": a.steps, "ftol": 1e-15},
    )
    print("Final sampled objective", res.fun, "steps", res.nit)
    if a.replay:
        with tempfile.TemporaryDirectory() as d:
            check.kernel.build(Path(d))
            for name, y in [("original", x), ("refit", res.x)]:
                F, h, B, t, A = m.integers(y)
                v = rounded_price(m.G, m.M, F, h, B, t, 1, 230, m.windows, A)
                print(name, "verified lower bound in billionths", v)


if __name__ == "__main__":
    main()
