"""Refine one representative for each of the last two-deletion classes."""

from isolate import *
import isolate


def subset():
    rows, classes = focus()
    index = {(i, *p[0]): k for k, (i, e, p) in enumerate(rows)}
    need = {}
    for s in (HERE / "duos.txt").read_text().splitlines()[1:]:
        i, a, b, n = map(int, s.split())
        k = index[i, a, b]
        assert len(classes[k]) == n and k not in need
        need[k] = (i, a, b, n)
    return need


def one(k):
    i, a, b, m = need[k]
    x = np.load(folder / "isolate" / f"b{k}.npy", allow_pickle=False)
    t = trial.labels(rows[i])
    edges = np.flatnonzero(t < 0)
    active = edges[np.array([a, b])].astype(np.int32)
    assert active.shape == (2,) and active.flags.c_contiguous
    t = np.where(t < 0, 4, np.minimum(t, 3)).astype(np.int32)
    t[active] = 5
    y = np.zeros(378)
    x[-2:] = 0
    best = -1e30
    twocuts.lib.set_pairs(active.ctypes.data, 1)
    for j in [2, 3, 4]:
        twocuts.lib.propose(t.ctypes.data, x.ctypes.data, y.ctypes.data, 1, j, 2, 2, 2)
        if float(y[0]) > best:
            best = float(y[0])
            out = x.copy()
        if j >= 3 and best > 0.0015:
            break
    np.save(folder / "polish" / f"b{k}", out)
    return best


def fit(dest, jobs):
    global rows, folder, need
    folder = dest
    rows = graphs()
    need = subset()
    (dest / "polish").mkdir(exist_ok=True, parents=True)
    twocuts.build(dest / "polish", True)
    twocuts.lib.set_pairs.argtypes = [ctypes.c_void_p, ctypes.c_int]
    n = len(need)
    good = 0
    t = time.monotonic()
    print("Representatives to refine", n, flush=True)
    with get_context("fork").Pool(jobs) as pool:
        for i, v in enumerate(pool.imap(one, list(need), chunksize=1), 1):
            good += v > 0
            if i % 50 == 0 or i == n:
                print(
                    i,
                    "positive",
                    good,
                    "seconds",
                    round(time.monotonic() - t, 1),
                    flush=True,
                )


if __name__ == "__main__":
    fit(Path(sys.argv[1]), int(sys.argv[2]))
