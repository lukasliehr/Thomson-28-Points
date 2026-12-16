"""Refine continuous turn multipliers on the remaining hulls."""

from proof import *
import trial, tempfile, ctypes, subprocess, os
from multiprocessing import get_context


def tasks():
    records = {}
    for s in (HERE / "remaining.txt").read_text().splitlines()[1:]:
        i, f, b, L = s.split()
        if int(f) >= 2:
            continue
        records[int(i)] = list(map(int, L))
    return records


def one(i):
    prev = np.load(folder / "third" / f"b{i}.npy", allow_pickle=False)
    x = np.r_[prev[:-2], np.zeros(378), 0.04, 0.42]
    t = trial.labels(rows[i])
    t = np.where(t < 0, 5, np.minimum(t, 3)).astype(np.int32)
    y = np.zeros(378)
    best = -1e30
    for j in [1, 2, 3, 4]:
        lib.propose(t.ctypes.data, x.ctypes.data, y.ctypes.data, 1, j, 2, 2, 9)
        if y[0] > best:
            best = float(y[0])
            out = x.copy()
        if y[0] > 0.0013 or y[0] < (
            -0.018 if j == 1 else -0.006 if j == 2 else -0.0018
        ):
            break
    np.save(folder / "adapt" / f"b{i}", out)
    return best, j


def run(dest, jobs):
    global lib, rows, folder
    rows = graphs()
    folder = dest
    ids = list(tasks())
    t = time.monotonic()
    good = 0
    (folder / "adapt").mkdir(parents=True, exist_ok=True)
    file = folder / "adapt" / "fit.so"
    args = ["-mprefer-vector-width=512"] if os.uname().machine == "x86_64" else []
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
    with get_context("fork").Pool(jobs) as pool:
        for i, (y, j) in enumerate(pool.imap(one, ids, chunksize=1), 1):
            good += y > 0
            if i % 20 == 0 or i == len(ids):
                print(
                    "Variable turns",
                    i,
                    "positive trials",
                    good,
                    "seconds",
                    round(time.monotonic() - t, 2),
                    flush=True,
                )


if __name__ == "__main__":
    run(Path(sys.argv[1]), int(sys.argv[2]))
