"""Refine near-threshold proposals. Reuse the 20 by 20 factors as an initial point."""

from pathlib import Path
import numpy as np, sys, time
from multiprocessing import get_context
import trial


def one(i):
    path = folder / "alternate" / f"b{i}.npy"
    prev = np.load(path, allow_pickle=False)
    n = 28 * 20 * 20
    f = np.random.default_rng(42).normal(size=(28, 24, 26)) * 0.00012
    f[:, :20, :20] = prev[:n].reshape(28, 20, 20)
    x = np.r_[f.ravel(), prev[n:]]
    t = trial.labels(rows[i])
    t = np.where(t < 0, 5, np.minimum(t, 3)).astype(np.int32)
    y = np.zeros(378)
    k = 0
    for step in (1, 2, 3):
        trial.lib.propose(t.ctypes.data, x.ctypes.data, y.ctypes.data, 1, step, 2, 2, 9)
        k += 1
        if (
            y[0] > 0.00135
            or (step == 1 and y[0] < -0.016)
            or (step == 2 and y[0] < -0.006)
        ):
            break
    np.save(folder / "third" / f"b{i}", x)
    return i, float(y[0]), k


def run(work, ids, jobs):
    global folder, rows
    folder = Path(work)
    (folder / "third").mkdir(exist_ok=True, parents=True)
    rows = trial.graphs()
    trial.build(folder / "third", 24, 26)
    t = time.monotonic()
    good = 0
    beyond = 0
    out = []
    with get_context("fork").Pool(jobs) as pool:
        for i, (idx, v, j) in enumerate(pool.imap(one, ids, chunksize=1), 1):
            good += v > 0.00005
            beyond += j == 3
            out.append((idx, v))
            if i % 25 == 0 or i == len(ids):
                print(
                    "Third pass",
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


if __name__ == "__main__":
    dest = Path(sys.argv[1])
    ids = [int(x) for x in (dest / "third-ids").read_text().splitlines()]
    result = run(dest, ids, int(sys.argv[2]))
    (dest / "thirdscores").write_text("".join(f"{i} {v}\n" for i, v in result))
