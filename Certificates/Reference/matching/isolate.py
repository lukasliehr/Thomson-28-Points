"""Refit the two-diagonal inequality on a single marked isomorphism class."""

from groups import *
import groups


def focus():
    from paired_keys import classes

    full = split()
    parent = {(i, a, b): k for k, (i, e, w) in enumerate(full) for a, b in w}
    items = []
    retained = []
    gs = [s.split()[0] for s in lzma.open(ROOT / "residual/hulls.xz", "rt")]
    for line in lzma.open(HERE / "groups.xz", "rt"):
        i, *codes = map(int, line.split())
        v = [divmod(c, 78) for c in codes]
        for group in classes(gs[i], v):
            a, b = group[0]
            items.append((i, parent[i, a, b], [(a, b)]))
            retained.append(group)
    return items, retained


def one(k):
    i, e, group = cases[k]
    x = np.load(folder / "groups" / f"b{e}.npy", allow_pickle=False)
    t = trial.labels(rows[i])
    edges = np.flatnonzero(t < 0)
    active = edges[np.array(group, int)].astype(np.int32)
    assert active.shape == (1, 2) and active.flags.c_contiguous
    t = np.where(t < 0, 4, np.minimum(t, 3)).astype(np.int32)
    t[active.ravel()] = 5
    y = np.zeros(378)
    x[-2:] = 0
    best = -1e30
    twocuts.lib.set_pairs(active.ctypes.data, 1)
    for j in [1, 2, 3, 4]:
        twocuts.lib.propose(t.ctypes.data, x.ctypes.data, y.ctypes.data, 1, j, 2, 2, 2)
        if float(y[0]) > best:
            best = float(y[0])
            out = x.copy()
        if best > 0.0015 or (j == 2 and best < -0.006):
            break
    np.save(folder / "isolate" / f"b{k}", out)
    return best


def fit(dest, jobs):
    global rows, folder, cases
    folder = dest
    rows = graphs()
    cases, _ = focus()
    (dest / "isolate").mkdir(exist_ok=True, parents=True)
    twocuts.build(dest / "isolate", True)
    twocuts.lib.set_pairs.argtypes = [ctypes.c_void_p, ctypes.c_int]
    n = len(cases)
    good = 0
    t = time.monotonic()
    print("Individual representatives", n, flush=True)
    with get_context("fork").Pool(jobs) as pool:
        for i, v in enumerate(pool.imap(one, range(n), chunksize=1), 1):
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
