from pathlib import Path
import numpy as np, sys, os, lzma, ctypes, subprocess, time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "sieve"))
from angles import labels, I, J
from edge import code


def graphs():
    return [
        code("28 " + s.split()[0]) for s in lzma.open(ROOT / "residual/hulls.xz", "rt")
    ]


def build(work, d=15, r=16, rooted=False):
    global lib, D, R
    D, R = d, r
    work = Path(work)
    work.mkdir(exist_ok=True, parents=True)
    file = work / f"mark{d}-{r}.so"
    args = ["-mprefer-vector-width=512"] if os.uname().machine == "x86_64" else []
    if rooted:
        args.append("-DROOTED")
    subprocess.run(
        [
            os.environ.get("CXX", "g++"),
            "-Ofast",
            "-march=native",
            "-std=c++20",
            "-fPIC",
            "-shared",
            f"-DDEPTH={d}",
            f"-DRANK={r}",
            *args,
            HERE / "fit.cpp",
            "-o",
            file,
        ],
        check=True,
    )
    lib = ctypes.CDLL(str(file.resolve()))
    lib.propose.argtypes = [ctypes.c_void_p] * 3 + [ctypes.c_int] * 5


def fit(g, n=3, lo=2, hi=9, turn=1, force=None, allowed=None):
    t = labels(g)
    t = np.where(t < 0, 5, np.minimum(t, 3)).astype(np.int32)
    if force is not None:
        force = [int(force)] if np.ndim(force) == 0 else list(force)
        assert np.all(t[force] == 5)
        for e in np.flatnonzero(t == 5):
            if e not in allowed:
                t[e] = 4
        t[force] = 6
    x = np.zeros(28 * D * R + 28 + 5 * 378 + 2)
    out = np.zeros(378)
    for j in range(n):
        cnt = lib.propose(
            t.ctypes.data, x.ctypes.data, out.ctypes.data, int(j > 0), j, turn, lo, hi
        )
        yield j, out[0], x


if __name__ == "__main__":
    dest = Path(sys.argv[1])
    build(dest)
    rows = graphs()
    for i in [*map(int, sys.argv[2:])] or [
        0,
        201,
        800,
        1020,
        2200,
        3200,
        3950,
        4050,
        4460,
        4698,
    ]:
        start = time.monotonic()
        vals = []
        for j, y, x in fit(rows[i], 3):
            vals.append(round(y, 5))
        print(
            i,
            rows[i].count("E"),
            rows[i].count("H"),
            vals,
            round(time.monotonic() - start, 3),
            x[-2:],
            flush=True,
        )
        np.save(dest / f"t{i}", x)
