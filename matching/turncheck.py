"""Certify proposed turn refinements and verify every last hull/count inclusion."""

from proof import *
from adapt import tasks
import kernel, tempfile
from multiprocessing import get_context


def one(i):
    forms = []
    path = folder / f"b{i}.npy"
    if wait:
        for _ in range(1200):
            if path.exists() and path.stat().st_size > 8 * (
                28 * 24 * 26 + 28 + 6 * 378 + 2
            ):
                break
            time.sleep(1)
    x = np.load(path, allow_pickle=False)
    assert x.shape == (28 * 24 * 26 + 28 + 6 * 378 + 2,) and np.max(np.abs(x)) < 10
    args = round_trial(np.r_[x[:-380], x[-2:]], 24, 26)
    t = np.rint(np.minimum(2.0, (np.sqrt(0.5) + 1.8 * x[-380:-2]) ** 2) * 16384).astype(
        np.int64
    )
    allowed = set(np.flatnonzero(labels(rows[i]) < 0))
    prices, _ = certify(
        rows[i], args, turn=t, tol=3, pieces=136, allowed=allowed, linear=forms
    )
    return [int((1000000 * z).lower().floor().unique_fmpz()) for z in prices], forms


def final(data, write=False):
    from collections import Counter

    g = graphs()
    todo = tasks()
    closed = {}
    assert set(todo) == set(data)
    for i, ls in todo.items():
        n = "".join(str(k) for k in ls if data[i][k] <= 0)
        if n:
            closed[i] = n
    target = HERE / "quads.txt"
    if write:
        target.write_text(
            "hull n4 n7 L\n"
            + "".join(
                f"{i} {g[i].count('E')} {g[i].count('H')} {n}\n"
                for i, n in closed.items()
            )
        )
    left = {}
    for s in target.read_text().splitlines()[1:]:
        a, b, c, z = s.split()
        i = int(a)
        assert (
            i in todo
            and i not in left
            and (int(b), int(c)) == (g[i].count("E"), g[i].count("H"))
        )
        assert z and set(map(int, z)) <= set(todo[i])
        left[i] = z
    for i, charges in data.items():
        assert all(str(k) in left.get(i, "") or charges[k] > 0 for k in todo[i])
    for n in range(2, 10):
        ids = [i for i in left if str(n) in left[i]]
        print(
            "Quadrilaterals",
            n,
            "hulls",
            len(ids),
            sorted(Counter((g[i].count("E"), g[i].count("H")) for i in ids).items()),
            flush=True,
        )
    print(
        "PASS  Final cover",
        len(left),
        "hulls",
        sum(map(len, left.values())),
        "hull/count pairs",
        flush=True,
    )


def run(dest, jobs, pending=False, write=False, cuts=None):
    global folder, rows, wait
    wait = pending
    rows = graphs()
    folder = dest / "adapt"
    t = time.monotonic()
    ids = list(tasks())
    with tempfile.TemporaryDirectory() as d:
        kernel.build(Path(d))
        one(ids[0])
        scores = {}
        print("Tables ready", round(time.monotonic() - t, 2), flush=True)
        with get_context("fork").Pool(jobs) as pool:
            for j, (i, (b, forms)) in enumerate(
                zip(ids, pool.imap(one, ids, chunksize=1), strict=True), 1
            ):
                if cuts is not None and i in cuts:
                    cuts[i].extend(forms)
                scores[i] = b
                if j % 50 == 0 or j == len(ids):
                    k = np.array(list(scores.values()))
                    print(
                        "Verified",
                        j,
                        "left in pass",
                        int((k[:, 2:].min(1) <= 0).sum()),
                        "seconds",
                        round(time.monotonic() - t, 2),
                        flush=True,
                    )
    final(scores, write)


if __name__ == "__main__":
    run(
        Path(sys.argv[1]), int(sys.argv[2]), "--wait" in sys.argv, "--write" in sys.argv
    )
