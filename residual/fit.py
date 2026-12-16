"""Numerical proposals for the one-quadrilateral graphs with two or more fours."""

from pathlib import Path
import sys, os, subprocess
from multiprocessing import get_context

HERE = Path(__file__).resolve().parent
SRC = HERE.parent / "mixed/one"
sys.path.insert(0, str(SRC))
import discover as fit
from discover import np, labels, I, J


def solve(i):
    row = rows[i]
    left, right = map(lambda c: ord(c) - 97, row[-2:])
    e = int(np.flatnonzero((I == left) & (J == right))[0])
    fit.types = lambda idx: labels(rows[idx][:-2])
    schedule = [
        (5, 48, 0.00012, 140),
        (7, 64, 0.00003, 240),
        (9, 84, 0.000008, 350),
        (14, 132, 0.000001, 330),
        (20, 280, 0.00000018, 180),
        (52, 1200, 1e-8, 0),
    ]
    y = fit.run(
        i,
        d=15,
        r=16,
        tag="t",
        edge=0.90,
        contact=0.903,
        longcase=(e, 0.90, 1.078, 0.25),
        deep=False,
        schedule=schedule,
    )
    print("trial", i, y, flush=True)
    return y


def search(src, work, jobs):
    global rows
    rows = src.read_text().splitlines()
    fit.base = work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    subprocess.run(
        [
            os.environ.get("CXX", "g++"),
            "-std=c++20",
            "-Ofast",
            "-march=native",
            "-shared",
            "-fPIC",
            SRC / "long.cpp",
            "-o",
            work / "long.so",
        ],
        check=True,
    )
    with get_context("fork").Pool(jobs) as pool:
        ans = pool.map(solve, range(len(rows)), chunksize=1)
    print(
        "Lowest proposal",
        min(ans),
        "possible further work",
        [(i, x) for i, x in enumerate(ans) if x < 0.003],
    )


if __name__ == "__main__":
    search(Path(sys.argv[1]), Path(sys.argv[2]), int(sys.argv[3]))
