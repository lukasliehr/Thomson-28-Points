"""Numerical discovery for angular bounds. Run separately from verification."""

import os

for a in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS"):
    os.environ[a] = "1"
import numpy as np
from pathlib import Path
import sys, time, ctypes
from scipy.optimize import minimize

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from check_exclusions import types, N, I, J
from replay import PERMS, S, A

base = ROOT / "tmp"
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
    slope=0.0,
    cutoff=0.815,
    marked=None,
):
    lib = ctypes.CDLL(str(base / "fit.so"))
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


if __name__ == "__main__":
    import argparse, subprocess

    parser = argparse.ArgumentParser(
        description="Optional numerical proposal for one graph"
    )
    parser.add_argument("index", type=int)
    parser.add_argument("--width", type=int, default=920)
    parser.add_argument("--mu", type=float, default=0.0)
    parser.add_argument("--price", type=float, default=0.0)
    parser.add_argument(
        "--warm",
        type=str,
        default=None,
        help="Names G221, z152, 850 etc. in factors.npz",
    )
    args = parser.parse_args()
    base.mkdir(exist_ok=True)
    subprocess.run(
        [
            os.environ.get("CXX", "g++"),
            "-std=c++20",
            "-Ofast",
            "-march=native",
            "-shared",
            "-fPIC",
            ROOT / "search" / "fit.cpp",
            "-o",
            base / "fit.so",
        ],
        check=True,
    )
    warm = None
    if args.warm:
        data = np.load(ROOT / "factors.npz", allow_pickle=False)
        warm = tuple(data[p + args.warm] for p in "fhb")
    run(
        args.index,
        24,
        27,
        warm=warm,
        mu=args.mu,
        slope=args.price,
        edge=args.width / 1000,
    )
