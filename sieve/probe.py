"""Numerical pilot for the seven edge orbits."""

from pathlib import Path
import numpy as np
from multiprocessing import Pool
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "maps"))
import search.fit as fit


def run(args):
    width, mu = args
    w = np.load(HERE.parent / "maps/factors.npz")
    init = tuple(w[k + "G"] for k in "fhb")
    fit.base = dest
    score = fit.run(
        221,
        d=24,
        r=27,
        warm=init,
        tag="pen%d-%d-" % (width, mu),
        edge=width / 1000,
        contact=0.903,
        num=1.5,
        deep=True,
        mu=mu / 1000,
    )
    print("penalty", width, mu, -1000 * score / mu, flush=True)


if __name__ == "__main__":
    dest = Path(sys.argv[1]).resolve()
    with Pool(3) as p:
        p.map(
            run,
            [(870, 15), (865, 15), (860, 15), (870, 21), (865, 21), (860, 21)],
            chunksize=1,
        )
