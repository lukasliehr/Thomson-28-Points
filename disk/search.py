"""Generate optional proposals. Work under a scratch directory."""

from terminal import *
from multiprocessing import Pool
import subprocess

sys.path.insert(0, str(ROOT / "mixed/search"))
import fit


def one(i):
    fit.types = lambda idx: labels(rows[idx])
    fit.base = dest
    return fit.run(
        i,
        20,
        22,
        sc2=0.45,
        sc3=0.72,
        warm=None,
        tag="t",
        edge=0.90,
        contact=0.903,
        schedule=fit.wide,
        deep=False,
    )


if __name__ == "__main__":
    dest = Path(sys.argv[1]).resolve()
    dest.mkdir(exist_ok=True, parents=True)
    subprocess.run(
        [
            "g++",
            "-Ofast",
            "-std=c++20",
            "-march=native",
            "-fPIC",
            "-shared",
            ROOT / "mixed/search/fit.cpp",
            "-o",
            dest / "fit.so",
        ],
        check=True,
    )
    rows = (HERE / "end.txt").read_text().splitlines()
    with Pool(2) as p:
        print(p.map(one, range(len(rows))), flush=True)
    data = {"codes": np.array(rows)}
    for i in range(len(rows)):
        z = np.load(dest / f"t{i}.npz")
        for k, scale, t in [("F", S, np.int32), ("h", A, np.int64), ("B", A, np.int64)]:
            data[k + str(i)] = np.rint(z[k] * scale).astype(t)
    np.savez_compressed(HERE / "edges.npz", **data)
    run(rows)
