"""Reprice the small residual set with simultaneous affine inequalities."""

from proof import *
import kernel, tempfile
from multiprocessing import get_context


def targets():
    return [
        int(s.split()[0]) for s in (HERE / "quads.txt").read_text().splitlines()[1:]
    ]


def one(i):
    g = rows[i]
    path = folder / key / f"b{i}.npy"
    x = np.load(path, allow_pickle=False)
    opts = {}
    if key == "adapt":
        t = np.rint(
            np.minimum(2.0, (np.sqrt(0.5) + 1.8 * x[-380:-2]) ** 2) * 16384
        ).astype(np.int64)
        x = np.r_[x[:-380], x[-2:]]
        opts["allowed"] = set(np.flatnonzero(labels(g) < 0))
    else:
        t = power
    args = round_trial(x, depth, rank)
    assert args is not None
    return certify(g, args, turn=t, tol=tol, pieces=pieces, linear=True, **opts)


def run(dest, jobs):
    global folder, rows, key, depth, rank, tol, pieces, power
    rows = graphs()
    folder = dest
    ids = targets()
    t = time.monotonic()
    result = {i: [] for i in ids}
    with tempfile.TemporaryDirectory() as d:
        kernel.build(Path(d))
        for key, depth, rank, tol, pieces, power in [
            ("round", 15, 16, 32, 90, 1),
            ("alternate", 20, 20, 24, 102, 2),
            ("third", 24, 26, 10, 118, 2),
            ("adapt", 24, 26, 3, 136, 2),
        ]:
            one(ids[0])
            print("Repricing", key, round(time.monotonic() - t, 2), flush=True)
            with get_context("fork").Pool(jobs) as pool:
                for i, p in zip(ids, pool.imap(one, ids, chunksize=1), strict=True):
                    result[i] += p
            print(
                "Verified",
                len(ids),
                "hulls",
                round(time.monotonic() - t, 2),
                flush=True,
            )
    return result


if __name__ == "__main__":
    dest = Path(sys.argv[1])
    out = run(dest, int(sys.argv[2]))
    np.savez(
        dest / "affine.npz", idx=np.array(list(out)), m=np.array(list(out.values()))
    )
