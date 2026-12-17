"""One long edge in the candidate triangulation. Extend exactly its two incident face domains."""

from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))

from replay_mixed import (
    ROOT,
    I,
    J,
    A,
    S,
    U,
    regular,
    certify,
    setup,
    require,
    sys,
    tempfile,
    np,
)
from fast import D, tables, faces, Q, X, leg, positive
from replay import PERMS
from functools import lru_cache
import ctypes, math, os, subprocess
from masks import perms, elist

REP = [53, 59, 1, 4, 3, 0, 2]


def build(work):
    target = work + "/marked.so"
    subprocess.run(
        [
            os.environ.get("CXX", "g++"),
            "-O3",
            "-march=native",
            "-std=c++20",
            "-fPIC",
            "-shared",
            HERE / "longface.cpp",
            "-o",
            target,
        ],
        check=True,
    )
    lib = ctypes.CDLL(target)
    lib.marked.argtypes = (
        [ctypes.c_void_p] * 7 + [ctypes.c_int] * 4 + [ctypes.c_int64, ctypes.c_void_p]
    )
    lib.marked.restype = ctypes.c_int64
    return setup(work), lib


def labels(e, graph=None):
    g = regular(221) if graph is None else graph
    require(g[e] == -1)
    H = np.zeros((28, 28), np.int64)
    H[I, J] = H[J, I] = g < 0
    H[I[e], J[e]] = H[J[e], I[e]] = 0
    return np.where(g < 0, -1, (H @ H)[I, J])


@lru_cache(None)
def extended_grid(low=900, high=1092):
    require(900 <= low < high <= 1092 and high - low <= 340)
    T, V, Y = tables(900)
    den = 2 * 10**6 * D**2
    t = [den - (low * D + (high - low) * k) ** 2 for k in range(D + 1)]
    v = [math.isqrt(den**2 - u**2) for u in t]
    require(min(t) > 0 and max(t) < den and den * 2**18 < 2**63)
    return np.r_[T, t], np.r_[V, v], Y


def curvature():
    low = Q(18, 100)
    w = Q(1092, 1000)
    a, b = 1 - w * w / 2, Q(8432, 10000)
    delta = Q(1, 2)
    f = delta * max(1, (1 + (b - a) / (1 - b)) / 2) + max(
        1 - 2 * a / (1 + b), 2 * b / (1 + a) - 1
    )
    v = 2 * b * w**2 / (1 + a) ** 2 + delta * (b - a) / (1 - b)
    z = max((1 - a * a) ** 2 / 2, w * w * (b * b - a))
    require(40 + (f + v + z * f / low**2) / low < 200)
    require(2 * (3 * w - Q(89, 100)) / Q(56, 100) ** 2 < 20)
    require(2 * (w - Q(89, 100)) * w**2 / Q(56, 100) ** 4 < 20)
    require(Q(838, 1000) * Q(9, 10) * Q(56, 100) ** 2 / (2 * Q(546, 1000)) > Q(21, 100))


def special_value(e, sign, F, B, low, high, penalty):
    i, j = I[e], J[e]
    Z = -2 * (F[:, :, i].astype(np.int64) * F[:, :, j]).sum(1)
    if penalty is not None:
        alpha, ref, den = penalty
        Z[0] += int((2 * alpha * ref[e] * S * S / den).floor())
        Z[1] += int((-2 * alpha * S * S / 3).floor())
    R = sum(Q(int(q), 2 * S * S) * leg(k + 1) for k, q in enumerate(Z))
    delta = X - Q(725, 1000)
    R += sign * (Q(int(B[0, e]), A) * delta + 6 * Q(int(B[1, e]), A) * delta**2)
    positive((20 - R.derivative().derivative()) * X**3 - 1, Q(low, 1000), Q(high, 1000))

    def entry(k):
        x = Q(low * D + (high - low) * k, 1000 * D)
        return int(((R(x) + 1 / (2 * x)) * U).floor())

    return np.array([entry(k) for k in range(D + 1)], dtype=np.int64)


class Marked:
    def __init__(self, libs, e, F, B, low, high, penalty, turn, graph=None):
        self.args = low, high, turn
        self.ordinary, self.special = libs
        self.queue = []
        self.handled = 0
        self.grid = extended_grid(low, high)
        for tri, ids, sg in faces(labels(e, graph)):
            if e not in ids:
                self.queue.append(None)
            else:
                pos = ids.index(e)
                self.queue.append(
                    (pos, special_value(e, sg[pos], F, B, low, high, penalty))
                )

    def lower(self, T, V, Y, p, h, box, tol, count, width, price):
        require(width == 900 and price == 0)
        item = self.queue.pop(0)
        if item is None:
            return self.ordinary.lower(T, V, Y, p, h, box, tol, count, width, price)
        self.handled += 1
        pos, vals = item
        return self.special.marked(
            *(z.ctypes.data for z in self.grid),
            p,
            h,
            box,
            vals.ctypes.data,
            pos,
            *self.args,
            tol,
            count,
        )


def price(
    libs,
    o,
    triplet,
    win=None,
    low=900,
    high=1092,
    penalty=None,
    turn=0,
    marker=None,
    graph=None,
    name=221,
    tolerance=3,
):
    e = REP[o] if marker is None else marker
    require((regular(221) if graph is None else graph)[e] < 0 and e not in (win or {}))
    require(turn in (0, 1, 2, Q(1, 4)))
    F, h, B = triplet
    curvature()
    obj = Marked(libs, e, F, B, low, high, penalty, int(4 * turn), graph)
    v = certify(
        obj,
        name,
        F,
        h,
        B,
        win or {},
        tolerance * U * U // 10**6,
        136,
        width=900,
        labels=labels(e, graph),
        crossing=True,
        penalty=penalty,
    )
    require(not obj.queue and obj.handled == 2)
    return v


def coverage():
    pairs = [
        tuple(sorted((PERMS[221][i], PERMS[221][j]))) for i, j in zip(I, J, strict=True)
    ]
    T = {pairs[i] for i, v in enumerate(regular(221)) if v < 0}
    seen = set()
    for e in REP:
        endpoints = pairs[e]
        orbit = set()
        for p in perms():
            require(sorted(p) == list(range(28)))
            require(T == {tuple(sorted((p[i], p[j]))) for i, j in T})
            orbit.add(tuple(sorted((p[endpoints[0]], p[endpoints[1]]))))
        require(not (seen & orbit))
        seen.update(orbit)
        print("Representative", endpoints, "size", len(orbit))
    require(seen == T and len(T) == 78)
    require(len(set(elist()[:2]) | {REP[5]}) == 3 and 560 * D + 340 * 1536 == 815 * D)


def main():
    if not __debug__:
        raise SystemExit("Run without -O")
    coverage()
    with (
        tempfile.TemporaryDirectory() as work,
        np.load(HERE / "long.npz", allow_pickle=False) as data,
    ):
        libs = build(work)

        def triplet(key):
            return tuple(data[p + key] for p in "FhB")

        for o in range(5):
            require(price(libs, o, triplet(str(o))) > 0)
        for k in ("00", "10", "01", "11"):
            win = {
                e: ((0, 1536) if c == "0" else (1536, D))
                for e, c in zip(elist()[:2], k, strict=True)
            }
            require(price(libs, 5, triplet("5" + k), win) > 0)
        require(price(libs, 6, triplet("6"), low=1000, turn=1) > 0)
    print(
        "PASS  One edge above .90 in row 221 must lie in orbit 6 and have length below 1.000"
    )


if __name__ == "__main__":
    main()
