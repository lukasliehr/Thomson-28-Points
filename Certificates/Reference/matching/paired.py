"""Refit one inequality for a list of specified pairs on the same hull."""

from twocuts import *
import twocuts


def inputs():
    return {
        int(i): [divmod(int(k), 78) for k in ks]
        for i, *ks in (line.split() for line in lzma.open(HERE / "two.xz", "rt"))
    }


def one(i):
    x = np.load(folder / "pair" / f"b{i}.npy", allow_pickle=False)
    t = trial.labels(rows[i])
    edges = np.flatnonzero(t < 0)
    active = edges[np.array(options[i], int)].astype(np.int32)
    assert active.shape == (len(options[i]), 2) and active.flags.c_contiguous
    t = np.where(t < 0, 4, np.minimum(t, 3)).astype(np.int32)
    t[active.ravel()] = 5
    y = np.zeros(378)
    x[-2:] = 0
    best = -1e30
    twocuts.lib.set_pairs(active.ctypes.data, len(active))
    for j in [1, 2, 3, 4]:
        twocuts.lib.propose(t.ctypes.data, x.ctypes.data, y.ctypes.data, 1, j, 2, 2, 2)
        if float(y[0]) > best:
            best = float(y[0])
            out = x.copy()
        if best > 0.0014 or (j == 3 and best < -0.006):
            break
    np.save(folder / "paired" / f"b{i}", out)
    return best


def fit(dest, jobs):
    global rows, folder, options
    folder = dest
    rows = graphs()
    options = inputs()
    (dest / "paired").mkdir(exist_ok=True, parents=True)
    twocuts.build(dest / "paired", True)
    twocuts.lib.set_pairs.argtypes = [ctypes.c_void_p, ctypes.c_int]
    print(
        "Hulls",
        len(options),
        "marks",
        sum(len(g) for g in options.values()),
        flush=True,
    )
    with get_context("fork").Pool(jobs) as pool:
        out = pool.map(one, list(options), chunksize=1)
    print(
        "Trial quantiles",
        np.quantile(out, [0, 0.1, 0.25, 0.5, 0.75, 0.9, 1]),
        flush=True,
    )


if __name__ == "__main__":
    fit(Path(sys.argv[1]), int(sys.argv[2]))
