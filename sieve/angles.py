"""Decode a row, fit a face bound as an optional experiment or verify signed factors."""

import numpy as np
from pathlib import Path
import tempfile, sys, subprocess
from multiprocessing import Pool

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "maps"))
from fast import require, certify, setup, U, S, N, I, J, A


def labels(code):
    g = np.zeros((N, N), np.int64)
    pos = 0
    for i in range(N):
        k = ord(code[pos]) - 65
        require(4 <= k <= 8)
        pos += 1
        for c in code[pos : pos + k]:
            j = ord(c) - 97
            require(0 <= j < N and i != j and not g[i, j])
            g[i, j] = 1
        pos += k
    require(pos == len(code) and g.sum() == 156 and (g == g.T).all())
    cm = g @ g
    require(np.all(cm[g == 1] == 2))
    return np.where(g[I, J], -1, cm[I, J])


def fitone(i):
    import search.fit as fit

    fit.base = dest
    fit.types = lambda index: labels(rows[index])
    score = fit.run(
        i, d=15, r=16, warm=None, tag="t", edge=width / 1000, num=0.8, deep=False
    )
    print("fit", i, score, flush=True)
    return score


def certone(i):
    F, h, B, t = book[i]
    return bool(
        certify(
            lib,
            i,
            F,
            h,
            B,
            {},
            t * U * U // 10**6,
            100,
            width=width,
            labels=labels(rows[i]),
        )
        > 0
    )


def generate(folder, edge, jobs):
    global dest, rows, width
    dest = Path(folder).resolve()
    width = int(edge)
    rows = (dest / "left15-16-108").read_text().splitlines()
    subprocess.run(
        [
            "g++",
            "-Ofast",
            "-march=native",
            "-fPIC",
            "-shared",
            ROOT / "maps/search/fit.cpp",
            "-o",
            dest / "fit.so",
        ],
        check=True,
    )
    with Pool(int(jobs)) as p:
        q = p.map(fitone, range(len(rows)), chunksize=1)
    print("proposed", sum(v > 0.001 for v in q), "of", len(q), "minimum", min(q))


if __name__ == "__main__":
    generate(*sys.argv[1:])
