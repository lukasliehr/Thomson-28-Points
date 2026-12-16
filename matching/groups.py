"""One compulsory long edge per group, with an explicit cover of its partners."""

from twocuts import *
import twocuts
from collections import Counter


def split():
    out = []
    for line in lzma.open(HERE / "end.xz", "rt"):
        i, *codes = map(int, line.split())
        pairs = [divmod(v, 78) for v in codes]
        while pairs:
            count = Counter(e for uv in pairs for e in uv)
            root = max(count, key=count.get)
            group = [uv for uv in pairs if root in uv]
            assert group
            out.append((i, root, group))
            pairs = [uv for uv in pairs if root not in uv]
    return out


def one(k):
    i, e, group = cases[k]
    x = np.load(folder / "paired" / f"b{i}.npy", allow_pickle=False)
    t = trial.labels(rows[i])
    edges = np.flatnonzero(t < 0)
    active = edges[np.array(group, int)].astype(np.int32)
    assert active.shape == (len(group), 2) and active.flags.c_contiguous
    t = np.where(t < 0, 4, np.minimum(t, 3)).astype(np.int32)
    t[active.ravel()] = 5
    y = np.zeros(378)
    x[-2:] = 0
    best = -1e30
    twocuts.lib.set_pairs(active.ctypes.data, len(active))
    for j in [1, 2]:
        twocuts.lib.propose(t.ctypes.data, x.ctypes.data, y.ctypes.data, 1, j, 2, 2, 2)
        if float(y[0]) > best:
            best = float(y[0])
            out = x.copy()
        if best > 0.0015 or best < -0.025:
            break
    np.save(folder / "groups" / f"b{k}", out)
    return best


def fit(dest, jobs):
    global rows, folder, cases
    folder = dest
    rows = graphs()
    cases = split()
    (dest / "groups").mkdir(exist_ok=True, parents=True)
    twocuts.build(dest / "groups", True)
    twocuts.lib.set_pairs.argtypes = [ctypes.c_void_p, ctypes.c_int]
    n = len(cases)
    good = 0
    t = time.monotonic()
    print("Groups", n, "marks", sum(len(g) for _, e, g in cases), flush=True)
    with get_context("fork").Pool(jobs) as pool:
        for i, v in enumerate(pool.imap(one, range(n), chunksize=2), 1):
            good += v > 0
            if i % 100 == 0 or i == n:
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
