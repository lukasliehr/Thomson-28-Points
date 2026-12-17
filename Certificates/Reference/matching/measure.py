"""A single checked proposal for every hull on the full catalogue."""

import sys, time, tempfile
from pathlib import Path
from multiprocessing import get_context
from proof import batch, round_trial, certify, graphs, Q, ROOT, HERE, np

WEAK = -1000000


def certificate(row, x, tol=32, pieces=90):
    cp = round_trial(x)
    penalty = []
    if cp is None:
        return [WEAK] * 10, penalty
    costs, _ = certify(row, cp, tol=tol, pieces=pieces, linear=penalty)
    return [int((1000000 * c).lower().floor().unique_fmpz()) for c in costs], penalty


def work(i):
    path = folder / f"b{i}.npy"
    if watch:
        for _ in range(1200):
            if path.exists() and path.stat().st_size > 8 * (
                28 * 15 * 16 + 28 + 5 * 378 + 2
            ):
                break
            time.sleep(1)
        if not path.exists():
            raise ValueError("incomplete proposal run")
    return certificate(rows[i], np.load(path, allow_pickle=False))


def measure(fit, workdir, jobs, target, watching=False, limit=None, cuts=None):
    global folder, rows, watch
    rows = graphs()
    if limit is not None:
        rows = rows[:limit]
    assert 1 <= jobs <= 32
    folder, watch = fit, watching
    import kernel

    kernel.build(workdir)
    t = time.monotonic()
    work(0)
    print("Main process tables ready", round(time.monotonic() - t, 2), flush=True)
    scores = []
    with target.open("w") as writer, get_context("fork").Pool(jobs) as pool:
        for i, (rec, forms) in enumerate(
            pool.imap(work, range(len(rows)), chunksize=2), 1
        ):
            if cuts is not None and i - 1 in cuts:
                cuts[i - 1].extend(forms)
            writer.write(" ".join(map(str, rec)) + "\n")
            scores.append(rec)
            if i % 100 == 0 or i == len(rows):
                K = np.array(scores)
                print(
                    "Rows",
                    i,
                    "left",
                    int((K[:, 2:].min(1) <= 0).sum()),
                    "by count",
                    (K <= 0).sum(0).tolist(),
                    "min",
                    K[:, 2:].min(),
                    "seconds",
                    round(time.monotonic() - t, 3),
                    flush=True,
                )
                writer.flush()
    return scores


if __name__ == "__main__":
    dest = Path(sys.argv[1])
    with tempfile.TemporaryDirectory() as d:
        measure(dest / "round", Path(d), int(sys.argv[2]), dest / "fastmarks", True)
