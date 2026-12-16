"""Probe the only regular graph still open through .87, one long orbit at a time."""

from pathlib import Path
import numpy as np
from multiprocessing import Pool
import sys, subprocess

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "maps"))
from replay import PERMS, I, J, S, A
import search.fit as fit

edges = [(0, 16), (16, 18), (4, 27), (4, 20), (4, 23), (4, 11), (0, 9)]


def position(e):
    return next(
        i
        for i, (u, v) in enumerate(zip(I, J))
        if set(e) == {PERMS[221][u], PERMS[221][v]}
    )


def run(args):
    oid, width, mu, cut = args
    w = np.load(HERE.parent / "maps/factors.npz")
    init = tuple(w[k + "G"] for k in "fhb")
    fit.base = dest
    score = fit.run(
        221,
        d=24,
        r=27,
        warm=init,
        tag="orb%d-%d-%d-%d-" % (oid, width, mu, cut),
        edge=width / 1000,
        contact=0.903,
        num=1.0,
        deep=True,
        mu=mu / 1000,
        marked=position(edges[oid]),
        cutoff=cut / 1000,
    )
    print("orbit", oid, width, mu, cut, score, score + 1.33 * mu / 1000, flush=True)


if __name__ == "__main__":
    dest = Path(sys.argv[1]).resolve()
    dest.mkdir(exist_ok=True, parents=True)
    src = (
        (HERE.parent / "maps/search/fit.cpp")
        .read_text()
        .replace(
            "k == 0 ? gap : contact", "k == 0 ? gap : k==1 ? (1-.97*.97/2) : contact"
        )
    )
    (dest / "orbit.cpp").write_text(src)
    subprocess.run(
        [
            "g++",
            "-Ofast",
            "-march=native",
            "-fPIC",
            "-shared",
            dest / "orbit.cpp",
            "-o",
            dest / "fit.so",
        ],
        check=True,
    )
    w = np.load(HERE.parent / "maps/factors.npz")
    trial = [(i, 870, 15, 850) for i in range(7)] + [
        (6, k, 15, 850) for k in (853, 855, 860)
    ]
    tighten = [(i, 870, m, 815) for m in (15, 10, 19) for i in (3, 4, 5)] + [
        (i, 870, 15, 832) for i in (3, 4, 5)
    ]
    last = [(5, 870, m, c) for m in (3, 6, 9, 12) for c in (815, 825, 835)]
    with Pool(4) as p:
        p.map(
            run,
            last if len(sys.argv) > 3 else tighten if len(sys.argv) > 2 else trial,
            chunksize=1,
        )
