"""Generate one proposal per triangulation. No floating-point score discards a graph."""

import sys, time
from pathlib import Path
from multiprocessing import get_context
from trial import np, build, graphs, fit


def one(i):
    g = rows[i]
    ybest = -100
    steps = []
    for j, y, x in fit(g, 2, lo=2, hi=9, turn=1):
        steps.append(y)
        if y > ybest:
            ybest = float(y)
            best = x.copy()
        if y > 0.0012 or y < -0.028:
            break
    if scratch is not None:
        np.save(scratch / f"b{i}", best)
    return i, ybest, len(steps)


def run(work, jobs, save=None, subset=None):
    global rows, scratch
    rows = graphs()
    scratch = save
    if save:
        save.mkdir(exist_ok=True, parents=True)
    build(work)
    ids = list(range(len(rows))) if subset is None else list(subset)
    t = time.monotonic()
    good = second = 0
    scores = {}
    with get_context("fork").Pool(jobs) as pool:
        for m, (i, y, n) in enumerate(pool.imap(one, ids, chunksize=2), 1):
            good += y > 0.00005
            second += n > 1
            scores[i] = y
            if m % 100 == 0 or m == len(ids):
                print(
                    "proposed",
                    m,
                    "positive",
                    good,
                    "second",
                    second,
                    "seconds",
                    round(time.monotonic() - t, 2),
                    flush=True,
                )
    if save:
        (save / "scores").write_text("".join(f"{i} {v}\n" for i, v in scores.items()))
    return scores


if __name__ == "__main__":
    run(Path(sys.argv[1]), int(sys.argv[2]), Path(sys.argv[1]) / "round")
