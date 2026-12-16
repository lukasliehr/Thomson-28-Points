"""Restrict one orbit at a time after the .87 enumeration."""

import sys, tempfile
from pathlib import Path
import numpy as np
from multiprocessing import get_context

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "maps"))
from replay import centers, certify, PERMS, I, J, U, Q, S, A, setup, require, types
from fast import D

sys.path.insert(0, str(HERE.parent / "local"))
from modes import REPS, orbits, candidate

mus = [15, 15, 15, 10, 10, 9]


def pack(work):
    data = {}
    for i, mu in enumerate(mus):
        trial = 850 if i < 3 else 815 if i < 5 else 825
        path = work / f"orb{i}-870-{mu}-{trial}-221.npz"
        if i < 3 and not path.exists():
            path = work / f"orb{i}-870-15-221.npz"
        z = np.load(path)
        for k, scale, dt in [
            ("F", S, np.int32),
            ("h", A, np.int64),
            ("B", A, np.int64),
        ]:
            data[k + str(i)] = np.rint(z[k] * scale).astype(dt)
    np.savez_compressed(HERE / "orbits.npz", **data)


def position(e):
    return next(
        i
        for i, (u, v) in enumerate(zip(I, J))
        if set(e) == {PERMS[221][u], PERMS[221][v]}
    )


def test(z):
    i, cut = z
    f, h, b = arrays[i]
    wid = 870
    n = (cut - 560) * D // (wid - 560)
    e = position(REPS[i])
    require(n > 0 and (wid - 560) * n <= (cut - 560) * D and types(221)[e] < 0)
    mu = Q(mus[i], 1000)
    v = certify(
        lib,
        221,
        f,
        h,
        b,
        {e: (n, D)},
        (2 if i == 5 else 4) * U * U // 10**6,
        180 if i == 5 else 136,
        width=wid,
        penalty=(mu, ref[221], den),
        crossing=True,
    )
    obj = v + mu * (Q(133, 100) - Q(1, 10**7))
    print(f"orbit {i} cut {cut} surplus {float(obj)}", flush=True)
    return obj > 0


def run(cuts):
    global ref, den, lib, arrays
    ref, den = centers()
    orbits(candidate())
    with (
        tempfile.TemporaryDirectory() as work,
        np.load(HERE / "orbits.npz", allow_pickle=False) as data,
    ):
        lib = setup(work)
        arrays = [[data[k + str(i)] for k in "FhB"] for i in range(6)]
        with get_context("fork").Pool(3) as pool:
            result = pool.map(test, cuts)
    return result


if __name__ == "__main__":
    if len(sys.argv) > 1:
        pack(Path(sys.argv[1]))
    require(all(run([(i, 815 if i < 5 else 825) for i in range(6)])))
    print(
        "PASS  Width .87, graph 221. Only the twelve longest reference edges can exceed .825."
    )
