"""Numerical fitting for two missing contacts, followed by separate pair-specific interval checks."""

from proof import *
import trial, ctypes, os, subprocess, lzma
from multiprocessing import get_context


def targets():
    d = {}
    for line in lzma.open(HERE / "allowed.xz", "rt"):
        i, l, *r = line.split()
        if int(l) != 2:
            continue
        d[int(i)] = [
            (u, v)
            for u, token in enumerate(r)
            for v in range(u)
            if (int(token, 16) >> v) & 1
        ]
    return d


def build(dest, chosen=False, dissect=False):
    global lib
    args = ["-mprefer-vector-width=512"] if os.uname().machine == "x86_64" else []
    file = dest / "two.so"
    if dissect:
        args.append("-DDISSECT")
    if chosen:
        args.append("-DPAIR_TRIAL")
    subprocess.run(
        [
            os.environ.get("CXX", "g++"),
            "-Ofast",
            "-march=native",
            *args,
            "-std=c++20",
            "-fPIC",
            "-shared",
            "-DTURN_FIT",
            "-DCONTACT_TRIAL",
            "-DDEPTH=24",
            "-DRANK=26",
            HERE / "fit.cpp",
            "-o",
            file,
        ],
        check=True,
    )
    lib = ctypes.CDLL(str(file.resolve()))
    lib.propose.argtypes = [ctypes.c_void_p] * 3 + [ctypes.c_int] * 5


def one(i):
    x = np.load(folder / "adapt" / f"b{i}.npy", allow_pickle=False)
    t = trial.labels(rows[i])
    t = np.where(t < 0, 5, np.minimum(t, 3)).astype(np.int32)
    y = np.zeros(378)
    x[-2:] = [0.2, 0.35]
    best = -1e30
    for j in [1, 2, 3]:
        lib.propose(t.ctypes.data, x.ctypes.data, y.ctypes.data, 1, j, 2, 2, 2)
        if float(y[0]) > best:
            best = float(y[0])
            out = x.copy()
        if best > 0.004:
            break
    np.save(folder / "pair" / f"b{i}", out)
    return best


def fit(dest, jobs):
    global rows, folder
    folder = dest
    rows = graphs()
    (dest / "pair").mkdir(exist_ok=True, parents=True)
    build(dest / "pair")
    ids = targets()
    print("Hulls", len(ids), "marks", sum(len(g) for g in ids.values()), flush=True)
    with get_context("fork").Pool(jobs) as pool:
        out = pool.map(one, list(ids), chunksize=1)
    print(
        "Trial quantiles",
        np.quantile(out, [0, 0.1, 0.25, 0.5, 0.75, 0.9, 1]),
        flush=True,
    )


if __name__ == "__main__":
    fit(Path(sys.argv[1]), int(sys.argv[2]))
