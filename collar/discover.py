"""Optional numerical discovery of the regular comparison. Run in scratch space."""

import sys
import time
import warnings
from functools import cache
from pathlib import Path

import numpy as np
from scipy.optimize import linprog

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "local"))
from bound import chord
from search import Hbuild, I, J, X, aid, baseS, blocks, project, symfirst, update

warnings.filterwarnings("ignore", message="Unrecognized options detected:")
D = Hbuild()
RR = D["r"]
GR, OR = np.unique(RR.round(12), return_inverse=True)
G = np.array([np.flatnonzero(OR == i)[0] for i in range(len(GR))])
k = ((X @ X.T > 0.6).astype(int) @ (X @ X.T > 0.6).astype(int))[I, J]


ORBIT = "--orbit" in sys.argv
MARKED = "--marked" in sys.argv or ORBIT
LONG = (
    np.flatnonzero((OR == 6) & (I < 4) & (J >= 8) & (J <= 11))
    if MARKED
    else np.array([], dtype=int)
)

if ORBIT:
    LONG = np.flatnonzero(OR == 6)


def selected(orders):
    return np.setdiff1d(np.flatnonzero(np.isin(OR, np.array(orders))), LONG)


def interval(R, maxedge=0.90, ordinary=0.83):
    t = np.ceil(100 * np.sqrt(2) * R / RR)
    low = np.floor(
        100
        * np.where(RR < 1, 0.562, np.where(k == 0, 1.14, np.where(k == 1, 0.97, 0.903)))
        / RR
    )
    hi = np.ceil(100 * np.where(RR < 0.8, ordinary, np.where(RR < 1, maxedge, 2)) / RR)
    if ordinary == 0.90:
        hi[LONG] = np.ceil((144.7 if ORBIT else 109.2) / RR[LONG])
        if ORBIT:
            sel = (RR > 1) & (k >= 2)
            low[sel] = np.floor(90 / RR[sel])
    return np.c_[t, low, hi].astype(int).T


@cache
def grid(t, lo, hi, eta):
    T = t / 100
    a, b = 1 - lo / 100, hi / 100 - 1
    t0 = np.r_[np.linspace(0.003, T, 41), min(a, T), min(b, T), 1.0e-4]
    p0 = np.linspace(0, 1, 111)
    sgn = np.array([-1.0, 1.0])
    t, p, l = np.meshgrid(t0, p0, sgn)
    t = t.ravel()
    p = (p * l).ravel()
    h = p * np.minimum(1, np.where(p > 0, b, a) / t)
    x = h + t * (h * h - 1) / 2
    s = 1 + t * h
    w = (1 / s + 0.5) * h * h - 0.5
    v = x * x
    val = (
        w
        - eta * (x * h * (s * s + s + 1) - 1) / s**3
        - (1 - 2 * eta) * (3 * v - 1) / 2
        - (1 - 3 * eta) * x * t * (3 - 5 * v) / 2
    ) / (t * t * (1 - 2 * eta))
    return v, w, val


def lp(v, f, b, c=None):
    if c is None:
        obj = np.array([1.0, b])
        A = -np.c_[np.ones_like(v), v]
        f = -f
    else:
        obj = -np.array([1.0, -b, c])
        A = np.c_[np.ones_like(v), -v, v * v]
    res = linprog(obj, A_ub=A, b_ub=f, bounds=(None, None), options=dict(threads=1))
    if not res.success:
        raise ValueError(res.message)
    return res.x


mom = np.array(
    [
        [0.008, 0.00015],
        [0.056, 0.004],
        [0.08, 0.008],
        [0.16, 0.028],
        [0.05, 0.018],
        [0.03, 0.003],
        [0.75, 0.65],
        [0.31, 0.225],
        [0.15, 0.026],
        [0.20, 0.06],
        [0.01, 0.0002],
        [0.17, 0.032],
    ]
)


def coeffs(radius, eta, blend=0.55, ordinary=0.90):
    out = []
    cap = interval(radius, 0.90, ordinary)
    for i, g in enumerate(G):
        v, w, f = grid(*map(int, cap[:, g]), eta)
        b, c = mom[i] if i < len(mom) else (0.15, 0.065)
        a = lp(v, f, b, c) * blend + lp(v, f, 0.13, 0.064) * (1 - blend)
        y = lp(v, w, 0.18)
        out.append(np.r_[a, y])
    result = np.array(out)[OR].T
    if len(LONG) and ordinary == 0.90:
        v, w, f = grid(*map(int, cap[:, LONG[0]]), eta)
        a = lp(v, f, *mom[6]) * blend + lp(v, f, 0.13, 0.064) * (1 - blend)
        y = lp(v, w, 0.18)
        result[:, LONG] = np.r_[a, y][:, None]
    return result


def weighted(f, R, theta, abc):
    S = baseS(f, R, 0.0, abc)
    l = f["eu"]
    z, g = f["z"], f["g"]
    S[np.arange(84), np.arange(84)] -= theta
    h = (theta[z] * l[z] + theta[g] * l[g]) / (l[z] + l[g])
    i = np.arange(84, len(S))
    S[i, i] += h
    return S


def local_data(f, R, orders, width=0.90):
    l = f["eu"]
    z, g = f["z"], f["g"]
    sq = f["sq"]
    p = np.sqrt(1 / l)
    v = R * sq
    r = f["r"]
    e = selected(orders)
    sign = np.where(r[e] < 1, 1, -1)
    target = np.where(r[e] < 0.8, width, np.where(r[e] < 1, 0.90, 0.903))
    c = sign * (r[e] ** 2 - target**2) / 2
    Lin = f["q"][e] * sign[:, None]
    Quad = f["u"][e] * sign[:, None, None] / 2
    nedge = len(e)
    if -1 in orders:
        c = np.r_[c, np.zeros(28)]
        Lin = np.vstack([Lin, f["ra"] @ f["F"]])
        Quad = np.vstack([Quad, f["w"] / 2])
    if -2 in orders:
        c = np.r_[c, np.zeros(3)]
        Lin = np.vstack([Lin, f["rt"] @ f["F"]])
        Quad = np.vstack([Quad, np.zeros((3, 84, 84))])
    root = np.sqrt(l)
    er = root[:, None] * root[None, :]
    Z = np.hstack([Lin * p, Quad[:, z, g] * v])

    def gradient(B):
        u = (Z @ B[:, 84:]) * v
        h = np.zeros((len(Z), 84, 84))
        h[:, z, g] = h[:, g, z] = u / (1 + (z != g).astype(float))
        return c[:, None, None] * B[:84, :84] + h * er

    def add(S, M):
        S[:84, :84] += np.einsum("ijk,i->jk", M, c)
        G = M * er
        raw = (Lin.T @ G.reshape(len(c), -1)).reshape(84, 84, 84)
        raw = raw + raw.transpose(1, 2, 0) + raw.transpose(2, 0, 1)
        C = 0.5 * R * raw[:, z, g] * sq / (root[:, None] + root[z] + root[g])
        S[:84, 84:] += C
        S[84:, :84] += C.T
        B = (G[:, z, g] * v).T @ (Quad[:, z, g] * v)
        S[84:, 84:] += (B + B.T) / 2

    return locals()


def gain(f, loc, B, orders, coeff):
    gradient = loc["gradient"]
    W = gradient(B)
    n = loc["nedge"]
    w, V = np.linalg.eigh(W[:n])
    ew = np.maximum(w, 0)
    print(
        "gain",
        np.round(
            np.r_[
                np.linalg.norm(W[n:]),
                np.linalg.norm(ew),
                np.max(w),
                np.linalg.norm(W[n:], axis=(1, 2))[:6],
            ],
            5,
        ),
    )
    G = (V * ew[:, None, :]) @ V.transpose(0, 2, 1)
    M = np.zeros_like(W)
    M[:n] = G * coeff[0]
    M[n : n + 28] = W[n : n + 28] * coeff[1]
    if -2 in orders:
        M[n + 28 :] = W[n + 28 :] * coeff[2]
    return M


def adjust(eta, cap, ar):
    ar = ar.astype(np.int32).copy()
    loss = 0
    for g in range(len(OR)):
        t, lo, hi = map(int, cap[:, g])
        coef = ar[:, g].tolist()
        for k in (0, 3):
            for _ in range(50):
                try:
                    chord(eta, t, lo, hi, tuple(coef[k : k + 3]), k == 3)
                    break
                except ArithmeticError:
                    coef[k] += 1 if k else -1
                    loss += 1
            else:
                raise ArithmeticError(str((g, t, lo, hi, coef)))
        ar[:, g] = coef
    print("scalar checks completed. Increment adjustments", loss)
    return ar


def compress(f, B):
    columns = []
    for u, _ in blocks(f):
        ew, ev = np.linalg.eigh(B[np.ix_(u, u)])
        keep = ew > 1e-7
        v = np.zeros((len(B), keep.sum()))
        v[u, :] = ev[:, keep] * np.sqrt(ew[keep])
        columns.append(v)
    V = np.hstack(columns)
    scale = np.max(np.abs(V), axis=0) / 32767.0
    return np.rint(V / scale).astype(np.int16), scale


def save(d, target):
    eta = float(d["eta"])
    R = float(d["R"])
    angles = d["theta"]
    f = symfirst(eta)
    orders = d["orders"]
    e = selected(orders)
    sign = np.where(RR[e] < 1, 1, -1)
    mult = d["M"] * np.sqrt(f["eu"][:, None] * f["eu"][None, :])
    p = mult[: len(e)]
    a, b = np.linalg.eigh(p)
    mat = (b * np.sqrt(np.maximum(a, 0))[:, None, :]).transpose(0, 2, 1)
    sparse = np.rint(mat * 2**24).astype(np.int32)
    extra = np.rint(mult[len(e) :] * 2**24).astype(np.int32)
    assert extra.shape == (28, 84, 84)
    abc = adjust(
        int(round(eta * 1000)),
        interval(R, 0.90, 0.90),
        np.rint(d["abc"] * 1000).astype(np.int32),
    )
    factors, scale = compress(f, d["B"])
    keep = ((factors * scale) ** 2).sum(axis=0) >= (0.0001 if MARKED else 0.0002)
    factors, scale = factors[:, keep], scale[keep]
    np.savez_compressed(
        target,
        abc=abc,
        caps=interval(R, 0.90, 0.90),
        ell=f["eu"] - 1.0e-8,
        F=f["F"],
        factors=factors,
        scale=scale,
        indices=e,
        sign=sign,
        M=sparse,
        X=extra,
        theta=np.rint(angles * 1000).astype(np.int32),
    )
    print("packed", target, "eta", eta, "R", R, "rank", len(scale), "extra", len(e))


def seed():
    # Projected residual from a separate trial at a shorter ordinary-edge bound.
    R = 0.485
    f = symfirst(0.185)
    theta = np.where(f["eu"] < 0.5, 0.12, 0.34)
    abc = coeffs(R, 0.185, 0.4, 0.83)
    S = weighted({**f, "kappa": f["kappa"] - 2 * f["ke"]}, R, theta, abc)
    inds = blocks(f)
    ids = aid(f, inds)
    X = np.zeros_like(S)
    for it in range(34):
        Y = project(X.copy(), ids)
        Z = S + 2 * Y - X
        update(Z, inds, 0.0005)
        X = Y + Z
    return X - project(X.copy(), ids)


def lift(t):
    w, v = np.linalg.eigh(t)
    return (v * np.maximum(w[:, None, :], 0.0)) @ v.transpose(0, 2, 1)


def solve(
    R=0.52,
    eta=0.194,
    t1=0.12,
    t2=0.33,
    b=0.42,
    orders=[2, 3, 4, 6, 7, -1],
    steps=65,
    slack=0.0005,
    alpha=0.7,
    init=4.0,
    name="trial.npz",
):
    f = symfirst(eta)
    theta = np.where(f["eu"] < 0.5, t1, t2)
    abc = coeffs(R, eta, b)
    abc = abc.round(3) + np.array([-0.002, 0, 0, 0.002, 0])[:, None]
    S = weighted({**f, "kappa": f["kappa"] - 2 * f["ke"]}, R, theta, abc)
    loc = local_data(f, R, orders)
    n = loc["nedge"]
    old = seed()
    M = gain(f, loc, old, orders, [init, init * 0.3, 0.0])
    loc["add"](S, M)
    X = np.zeros_like(S)
    B = X.copy()
    inds = blocks(f)
    ids = aid(f, inds)
    t0 = time.time()
    print("case", R, eta, t1, t2, b, alpha, init)
    for it in range(steps):
        Y = project(X.copy(), ids)
        Z = S + 2 * Y - X
        mi, nn = update(Z, inds, slack)
        B += Z
        X = Y + Z
        if it % 3 == 2:
            BB = X - project(X.copy(), ids)
            gm = loc["gradient"](BB)
            m = M + alpha * gm
            m[:n] = lift(m[:n])
            m[n:] = M[n:] + gm[n:] * alpha * 0.5
            E = np.zeros_like(S)
            loc["add"](E, m - M)
            M = m
            S += E
        if it % 10 == 9 or it == steps - 1:
            T = project(X.copy(), ids) + S
            current, neg = update(T, inds, slack * 0.5)
            print(
                "trial",
                it,
                "min",
                round(mi, 6),
                "negative",
                nn,
                "cur",
                round(current, 7),
                neg,
                "norm",
                round(np.linalg.norm(M), 3),
                "time",
                round(time.time() - t0, 1),
            )
            if it == steps - 1:
                save(
                    dict(B=B, M=M, theta=theta, abc=abc, R=R, eta=eta, orders=orders),
                    name,
                )
                return True


if __name__ == "__main__":
    if ORBIT:
        solve(
            R=0.466, eta=0.2, t1=0.11, b=0.37, steps=110, alpha=0.75, name="orbit.npz"
        )
    elif MARKED:
        solve(
            R=0.502, eta=0.2, t1=0.11, b=0.37, steps=110, alpha=0.75, name="marked.npz"
        )
    else:
        solve()
