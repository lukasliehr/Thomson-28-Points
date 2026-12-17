"""Alternate harmonic/angle trials for the unsettled rows of the matching pass."""

from pathlib import Path
import sys, time, lzma
from multiprocessing import get_context
from trial import np, build, graphs, fit, ROOT


def one(i):
    g = rows[i]
    best = -100.0
    score = None
    for j, y, x in fit(g, 3, lo=2, hi=9, turn=2):
        if float(y) > best:
            best = float(y)
            score = x.copy()
        if y > 0.0018 or (j == 1 and y < -0.011) or (j == 0 and y < -0.025):
            break
    np.save(folder / f"b{i}", score)
    return i, best, j


def run(work, ids, jobs):
    global rows, folder
    folder = Path(work)
    folder.mkdir(parents=True, exist_ok=True)
    rows = graphs()
    build(folder, 20, 20)
    t = time.monotonic()
    good = 0
    beyond = 0
    out = []
    with get_context("fork").Pool(jobs) as pool:
        for i, (idx, v, j) in enumerate(pool.imap(one, ids, chunksize=1), 1):
            good += v > 0.00005
            beyond += j == 2
            out.append((idx, v))
            if i % 100 == 0 or i == len(ids):
                print(
                    "Second pass",
                    i,
                    "positive trials",
                    good,
                    "deeper",
                    beyond,
                    "seconds",
                    round(time.monotonic() - t, 2),
                    flush=True,
                )
    return out


def active(scores):
    names = set(s.split()[0] for s in lzma.open(ROOT / "high/reduced.xz", "rt"))
    W = [s.split()[0] for s in lzma.open(ROOT / "residual/hulls.xz", "rt")]
    return [i for i, w in enumerate(W) if w in names and min(scores[i][2:]) <= 0]


if __name__ == "__main__":
    dest = Path(sys.argv[1])
    ids = active(np.loadtxt(dest / "fastmarks", dtype=int))
    print(len(ids), flush=True)
    data = run(dest / "alternate", ids, int(sys.argv[2]))
    (dest / "altscores").write_text("".join(f"{i} {v}\n" for i, v in data))
