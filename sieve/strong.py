"""Refine using a longer nonedge interval endpoint for a single common neighbor."""

from finish import *
import search.fit as fit
import subprocess


def run(i):
    fit.base = dest
    fit.types = lambda idx: labels(rows[idx])
    z = np.load(dest / f"new{i}.npz")
    warm = tuple(z[k] * s for k, s in [("F", S), ("h", A), ("B", A)])
    score = fit.run(
        i,
        d=24,
        r=27,
        warm=warm,
        tag="strong",
        edge=0.90,
        contact=0.903,
        num=1.6,
        deep=True,
    )
    print("stronger", i, score, flush=True)


if __name__ == "__main__":
    dest = Path(sys.argv[1]).resolve()
    src = (
        (HERE.parent / "maps/search/fit.cpp")
        .read_text()
        .replace(
            "k == 0 ? gap : contact", "k == 0 ? gap : k==1 ? (1-.97*.97/2) : contact"
        )
    )
    (dest / "strong.cpp").write_text(src)
    subprocess.run(
        [
            "g++",
            "-Ofast",
            "-march=native",
            "-fPIC",
            "-shared",
            dest / "strong.cpp",
            "-o",
            dest / "fit.so",
        ],
        check=True,
    )
    rows = (dest / "left15-16-108").read_text().splitlines()
    ix = [19, 22, 23, 74, 91, 111, 162, 205]
    with Pool(4) as p:
        p.map(run, ix, chunksize=1)
