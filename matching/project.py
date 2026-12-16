"""Combine vertex angle prices and graph-specific matching costs by exact discharging."""

from pathlib import Path
import sys, time, lzma, json
from collections import Counter
import numpy as np
from trial import HERE, ROOT, graphs, labels, I, J
from fast import faces

sys.path.insert(0, str(ROOT / "incidence"))
from count import FEES, Row, S, U

if not __debug__:
    raise SystemExit("Run with assertions enabled.")
DEN = 10**9
WEIGHT = 10**6
TRIAL = HERE / "duals.xz"


def countrows():
    return [
        (int(i), int(n))
        for line in (HERE / "quads.txt").read_text().splitlines()[1:]
        for i, f, b, L in [line.split()]
        for n in L
    ]


def graph(g):
    t = labels(g)
    E = np.flatnonzero(t < 0)
    assert len(E) == 78
    D = np.bincount(np.r_[I[E], J[E]], minlength=28).tolist()
    assert len(D) == 28 and min(D) >= 4 and max(D) <= 7
    side = {u: [] for u in E}
    for r, (tri, es, sg) in enumerate(faces(t)):
        for v, e in zip(tri, es, strict=True):
            side[e].append((r, int(v)))
    assert all(len(s) == 2 for s in side.values()) and r == 51
    return D, [(int(I[e]), int(J[e]), *side[e][0], *side[e][1]) for e in E]


def incidence():
    assert 2 * S == 20000 * DEN
    out = []
    for name, e in FEES.items():
        R = Row(name, e)
        V = {
            (d, k, a): int(t)
            for d, k, j, g, a, b, t in R.terms()
            if j == b == 0 and d < 8
        }
        c = 756 * R.h[0] - 28 * sum(R.h[1:]) - 2 * 300 * (S // 10**7) - int(2 * S * U)
        out.append((c - 52 * R.eps[0], 2 * (R.eps[0] - R.eps[1]), V))
    keys = sorted(out[0][2])
    return out, keys


def model(data, g, ineq, L):
    D, E = graph(g)
    A, keys = data
    assert len(ineq) == 8 and all(len(r) == 79 for r in ineq)
    b0 = [(c + L * delta + sum(V[d, 0, 0] for d in D)) // 20000 for c, delta, V in A]
    rows = {d: [] for d in range(4, 8)}
    for d, k, a in keys:
        if k + a <= L:
            rows[d].append(
                (k, a, [(V[d, k, a] - V[d, 0, 0]) // 20000 for _, _, V in A])
            )
    return D, E, ineq, b0, rows


def propose(model, L):
    from scipy.optimize import linprog

    D, E, C, other, R = model
    r = len(C)
    s = len(other)
    a = r + s
    mu0 = a + 84
    zeta = mu0 + 52
    obj = np.zeros(zeta + 1 + 78)
    obj[:a] = np.array([t[0] for t in C] + other) / DEN
    obj[a : a + 28] = 1
    obj[mu0:zeta] = -1
    obj[zeta] = L
    obj[zeta + 1 :] = -1
    A = []
    for v, d in enumerate(D):
        for k, t, p in R[d]:
            h = np.zeros_like(obj)
            h[r:a] = -np.asarray(p) / DEN
            h[a + v] = 1
            h[a + 28 + v] = k
            h[a + 56 + v] = t
            A.append(h)
    for j, (u, v, f, x, h, y) in enumerate(E):
        p = np.zeros_like(obj)
        p[:r] = -np.array([t[j + 1] for t in C]) / DEN
        p[zeta] = 1
        p[zeta + 1 + j] = -1
        for ix in [a + 28 + u, a + 28 + v, a + 56 + x, a + 56 + y, mu0 + f, mu0 + h]:
            p[ix] -= 1
        A.append(p)
    q = np.zeros_like(obj)
    q[:a] = 1
    res = linprog(
        -obj,
        A_ub=np.asarray(A),
        b_ub=np.zeros(len(A)),
        A_eq=q[None, :],
        b_eq=[1],
        bounds=[(0, 1)] * a
        + [(-1, 1)] * 84
        + [(0, 1)] * 52
        + [(-1, 1)]
        + [(0, 1)] * 78,
        method="highs",
        options={"threads": 1, "primal_feasibility_tolerance": 1e-9},
    )
    if not res.success:
        raise ValueError(res.message)
    w = res.x
    return (
        [max(0, int(round(float(t) * WEIGHT))) for t in w[:a]]
        + [int(round(float(t) * WEIGHT * DEN)) for t in w[a + 28 : mu0]]
        + [max(0, int(round(float(t) * WEIGHT * DEN))) for t in w[mu0:zeta]]
    )


def certify(model, z, L):
    D, E, C, other, R = model
    r = len(C)
    a = r + len(other)
    assert len(z) == a + 108 and all(type(x) is int for x in z)
    w, y, p, q, mu = z[:r], z[r:a], z[a : a + 28], z[a + 28 : a + 56], z[a + 56 :]
    assert min(w + y + mu) >= 0 and sum(w + y) > 0
    dot = lambda a, b: sum(i * j for i, j in zip(a, b, strict=True))
    c = dot(w, [t[0] for t in C]) + dot(y, other) - sum(mu)
    for v, d in enumerate(D):
        c += min(dot(y, m) - k * p[v] - t * q[v] for k, t, m in R[d])
    costs = [
        dot(w, [t[j + 1] for t in C]) + p[u] + p[v] + q[x] + q[b] + mu[f] + mu[h]
        for j, (u, v, f, x, h, b) in enumerate(E)
    ]
    scale = sum(w + y)
    return [c // scale] + [t // scale for t in costs]


def build(work):
    import os, ctypes, subprocess

    global lib
    so = work / "compat.so"
    subprocess.run(
        [
            os.environ.get("CXX", "g++"),
            "-O3",
            "-march=native",
            "-std=c++20",
            "-fPIC",
            "-shared",
            HERE / "compat.cpp",
            "-o",
            so,
        ],
        check=True,
    )
    lib = ctypes.CDLL(str(so.resolve()))
    lib.check_pairs.argtypes = [ctypes.c_int] + [ctypes.c_void_p] * 4


def apply(spec, z, L):
    d, E, C, b0, rows = spec
    m = certify(spec, z, L)
    assert all(type(u) is int and abs(u) <= 10**15 for h in [m] + C for u in h)
    arrays = [np.array(row, dtype=np.int64, order="C") for row in (d, E, [m] + C)]
    assert [a.shape for a in arrays] == [(28,), (78, 6), (9, 79)] and min(d) >= 4
    B = np.empty((78, 78), np.int64)
    p = lib.check_pairs(L, *(v.ctypes.data for v in arrays), B.ctypes.data)
    assert p > 0 and (B == B.T).all() and not B.diagonal().any()
    return [sum(int(v) << j for j, v in enumerate(row)) for row in B.tolist()]


def do(A, make=False, write=False):
    data = incidence()
    words = graphs()
    start = time.monotonic()
    keys = countrows()
    if make:
        trials = []
    else:
        trials = json.loads(lzma.decompress(TRIAL.read_bytes()))
        assert len(trials) == len(keys)
    passed = Counter()
    stats = Counter()
    by = Counter()
    residual = {}
    pairs = Counter()
    for j, (i, L) in enumerate(keys):
        spec = model(data, words[i], A[i], L)
        if make:
            trials.append(propose(spec, L))
        mask = apply(spec, trials[j], L)
        allowed = [j for j, row in enumerate(mask) if row]
        if len(allowed) < L:
            passed[L] += 1
        else:
            residual[i, L] = mask
            pairs[L] += sum(v.bit_count() for v in mask) // 2
            stats[L] += len(allowed)
            by[L] += 1
        if j % 200 == 199:
            print(
                j + 1,
                "tested, eliminated",
                sum(passed.values()),
                "sec",
                round(time.monotonic() - start, 1),
                flush=True,
            )
    if make:
        TRIAL.write_bytes(
            lzma.compress(json.dumps(trials, separators=(",", ":")).encode())
        )
    print("Eliminated counts", sorted(passed.items()), flush=True)
    print(
        "Remaining hulls",
        len(set(i for i, L in residual)),
        "cases",
        len(residual),
        sorted(by.items()),
        "edges",
        sorted(stats.items()),
        flush=True,
    )
    print("Pair counts", sorted(pairs.items()), flush=True)
    path = HERE / "allowed.xz"
    data = "".join(
        f"{i} {L} " + " ".join(format(v, "x") for v in vec) + "\n"
        for (i, L), vec in residual.items()
    ).encode()
    if write:
        path.write_bytes(lzma.compress(data))
    assert data == lzma.decompress(path.read_bytes())
    print("PASS  All possible pairs covered.", flush=True)
    return residual


def verify(data):
    import tempfile

    with tempfile.TemporaryDirectory() as d:
        build(Path(d))
        return do(data)


if __name__ == "__main__":
    with np.load(sys.argv[1], allow_pickle=False) as data:
        A = {int(i): p.tolist() for i, p in zip(data["idx"], data["m"], strict=True)}
    import tempfile

    with tempfile.TemporaryDirectory() as d:
        build(Path(d))
        do(A, "--make" in sys.argv, "--write" in sys.argv)
