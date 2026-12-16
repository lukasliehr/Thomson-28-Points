"""Checked bounds for the second batch. The proposal scores are ignored."""

from proof import *
from refit_dual import active
import kernel, tempfile
from multiprocessing import get_context


def one(i):
    forms = []
    path = folder / f"b{i}.npy"
    if wait:
        for _ in range(1200):
            if path.exists() and path.stat().st_size > 8 * (
                28 * depth * rank + 28 + 5 * 378 + 2
            ):
                break
            time.sleep(1)
    args = round_trial(np.load(path, allow_pickle=False), depth, rank)
    if args is None:
        return [-(10**6)] * 10, forms
    vals, count = certify(rows[i], args, turn=2, tol=tol, pieces=pieces, linear=forms)
    return [int((1000000 * z).lower().floor().unique_fmpz()) for z in vals], forms


def run(dest, ids, jobs, output, pending=False, final=False, cuts=None):
    global folder, rows, wait, depth, rank, tol, pieces
    depth, rank, tol, pieces = (24, 26, 10, 118) if final else (20, 20, 24, 102)
    wait = pending
    rows = graphs()
    folder = dest
    t = time.monotonic()
    with tempfile.TemporaryDirectory() as d:
        kernel.build(Path(d))
        one(ids[0])
        scores = {}
        print("Tables ready", round(time.monotonic() - t, 2), flush=True)
        with output.open("w") as writer, get_context("fork").Pool(jobs) as pool:
            for j, (i, (b, forms)) in enumerate(
                zip(ids, pool.imap(one, ids, chunksize=2), strict=True), 1
            ):
                if cuts is not None and i in cuts:
                    cuts[i].extend(forms)
                scores[i] = b
                print(i, *b, file=writer)
                if j % 100 == 0 or j == len(ids):
                    k = np.array(list(scores.values()))
                    print(
                        "Verified",
                        j,
                        "left in pass",
                        int((k[:, 2:].min(1) <= 0).sum()),
                        "by count",
                        (k <= 0).sum(0).tolist(),
                        "seconds",
                        round(time.monotonic() - t, 2),
                        flush=True,
                    )
                    writer.flush()
    return scores


if __name__ == "__main__":
    dest = Path(sys.argv[1])
    ids = active(np.loadtxt(dest / "fastmarks", dtype=int))
    run(dest / "alternate", ids, int(sys.argv[2]), dest / "more", True)
