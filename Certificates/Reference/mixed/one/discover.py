"""Numerical discovery for angular bounds. Run separately from verification."""

import os

for a in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS"):
    os.environ[a] = "1"
import numpy as np
from pathlib import Path
import sys, time, ctypes
from scipy.optimize import minimize

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT.parent / "sieve"))
from angles import labels, N, I, J, A, S, U
from check_exclusions import types as regular
from replay import PERMS
from multiprocessing import Pool

base = ROOT / "one" / "tmp"


def types(i):
    assert i == 221
    return regular(i)


P = len(I)


def run(
    i,
    d=20,
    r=22,
    sc=0.11,
    sc2=0.35,
    sc3=0.69,
    tag="new",
    warm=None,
    mu=0.0,
    edge=0.92,
    contact=0.90,
    gap=1.14,
    num=1.0,
    deep=True,
    schedule=None,
    slope=0.0,
    cutoff=0.815,
    marked=None,
    longcase=None,
):
    assert longcase is not None
    lib = ctypes.CDLL(str(base / "long.so"))
    lib.prepare.argtypes = [ctypes.c_void_p] + [ctypes.c_int] * 4
    lib.fit.argtypes = [ctypes.c_void_p] * 2 + [ctypes.c_double] * 5
    lib.fit.restype = ctypes.c_double
    lib.set_mu.argtypes = [ctypes.c_double, ctypes.c_void_p]
    lib.set_limits.argtypes = [ctypes.c_double] * 3
    lib.set_split.argtypes = [ctypes.c_double]
    lib.set_limits(edge, contact, gap)
    lib.set_count.argtypes = [ctypes.c_double] * 2
    lib.set_count(slope, cutoff)
    lib.set_split(cutoff if slope or marked is not None else -1.0)
    labels = types(i)
    T = np.where(labels < 0, 4, np.minimum(labels, 3)).astype(np.int32)
    assert np.count_nonzero(T == 4) == 78
    if longcase:
        pos, lmin, lmax, kturn = longcase
        g = np.zeros((N, N), np.int64)
        g[I, J] = g[J, I] = labels < 0
        g[I[pos], J[pos]] = g[J[pos], I[pos]] = 0
        T = np.where(labels < 0, 4, np.minimum((g @ g)[I, J], 3)).astype(np.int32)
        T[pos] = 5
        lib.set_long.argtypes = [ctypes.c_double] * 3
        lib.set_long(lmin, lmax, kturn)
    if isinstance(marked, dict):
        for ind, tagid in marked.items():
            assert T[ind] == 4
            T[ind] = tagid
    elif marked is not None:
        assert T[marked] == 4
        T[marked] = 6
    center = np.zeros(P)
    if mu:
        x = np.loadtxt(ROOT.parent / "local" / "candidate.txt")[PERMS[i]]
        center = np.ascontiguousarray((x @ x.T)[I, J])
    lib.set_mu(mu, center.ctypes.data)
    rng = np.random.default_rng(42)
    F = rng.normal(size=(N, d, r)) * 0.0005
    h = np.full(N, -0.02)
    B = np.zeros((2, P))
    if warm is None:
        p = np.array(
            [
                0.58828,
                0.50365,
                0.41792,
                0.33368,
                0.2533,
                0.17895,
                0.11264,
                0.05614,
                0.001,
                0.001,
                0.02823,
                0.03501,
                0.03251,
                0.02413,
                0.01333,
            ]
        )
        F[:, : len(p), 0] = p
        F[:, :, 1:] *= 15
    else:
        F0, h0, B0 = warm
        F[:, : F0.shape[0], : F0.shape[1]] = F0.transpose(2, 0, 1) / S
        h, B = h0 / A, B0 / A
    F[:, :, 0] /= sc
    z = np.r_[F.ravel(), h / sc2, B.ravel() / sc3]
    start = time.time()
    sched = [
        (5, 48, 0.00012, 240),
        (7, 64, 0.00003, 380),
        (9, 84, 0.000008, 550),
        (12, 128, 0.000002, 490),
        (15, 192, 0.0000007, 450),
        (20, 280, 0.00000018, 300),
        (52, 1200, 1e-8, 0),
    ]
    if deep:
        sched = [
            (18, 180, 4.0e-6, 500),
            (24, 260, 5.0e-7, 560),
            (30, 530, 7.0e-8, 530),
            (42, 840, 1.5e-8, 310),
            (60, 1100, 2.0e-9, 0),
        ]
    if schedule:
        sched = schedule
    for n, nn, t, steps in sched:
        assert lib.prepare(T.ctypes.data, d, r, n, nn) == 52

        def fn(q):
            g = np.zeros_like(q)
            return lib.fit(q.ctypes.data, g.ctypes.data, t, t, sc, sc2, sc3), g

        if steps:
            res = minimize(
                fn,
                z,
                method="L-BFGS-B",
                jac=True,
                options=dict(ftol=1e-14, gtol=1e-8, maxiter=int(num * steps)),
            )
            z = res.x
        y, g = fn(z)
        F = z[: N * d * r].reshape(N, d, r).copy()
        F[:, :, 0] *= sc
        h = z[N * d * r : N * d * r + N] * sc2
        B = z[-P * 2 :].reshape(2, P) * sc3
        print(
            tag,
            i,
            n,
            -y,
            round(time.time() - start, 3),
            float(np.min(h)),
            float(np.max(h)),
            np.linalg.norm(g),
            flush=True,
        )
        if n >= 7:
            np.savez(base / (tag + str(i) + ".npz"), F=F.transpose(1, 2, 0), h=h, B=B)
        if n >= 7 and -y > 0.006 and not deep:
            assert lib.prepare(T.ctypes.data, d, r, 46, 810) == 52
            y, g = fn(z)
            if -y < 0.003:
                continue
            break
    return -y


def run_example(index):
    from longproof import elist

    w = np.load(base.parent / "rest.npz", allow_pickle=False)
    assert 0 <= index < len(w["patterns"])
    pat = str(w["patterns"][index])
    rules = {
        e: 6 + int(c)
        for e, c in zip([j for j in elist() if j != 295], pat, strict=True)
        if c != "x"
    }
    init = tuple(w[k][index] for k in "FhB")
    schedule = [
        (12, 116, 1e-5, 320),
        (17, 202, 1.6e-6, 330),
        (24, 310, 2e-7, 270),
        (58, 1024, 5e-9, 0),
    ]
    y = run(
        221,
        24,
        27,
        sc2=0.23,
        sc3=0.69,
        warm=init,
        tag=f"trial{index}-",
        edge=0.90,
        contact=0.903,
        schedule=schedule,
        longcase=(295, 0.90, 1.0, 0.25),
        mu=0.01,
        marked=rules,
        cutoff=0.815,
    )
    print("New numerical G bound estimate for", pat, -100 * y)


if __name__ == "__main__":
    import subprocess

    base.mkdir(exist_ok=True)
    subprocess.run(
        [
            os.environ.get("CXX", "g++"),
            "-std=c++20",
            "-Ofast",
            "-march=native",
            "-shared",
            "-fPIC",
            base.parent / "long.cpp",
            "-o",
            base / "long.so",
        ],
        check=True,
    )
    run_example(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
