"""A binary subdivision after the four simultaneous and individual passes."""

from batch import *
from collections import Counter
from multiprocessing import get_context
import tempfile


def cover(paths, prefix=()):
    if paths == [prefix]:
        return
    assert paths and all(
        len(s) > len(prefix) and s[: len(prefix)] == prefix for s in paths
    )
    (edge,) = {abs(p[len(prefix)]) for p in paths}
    for sign in (-1, 1):
        child = prefix + (sign * edge,)
        cover([p for p in paths if p[: len(child)] == child], child)


def branch(k):
    i, e, turn, *legs = map(int, keys[k])
    graph = labels(data[i][0][:-2])
    marks = np.array([e], np.int64)
    assert 560 * D + 340 * 1536 == 815 * D
    bounds = {}
    for j in legs:
        if j == 0:
            break
        q = abs(j) - 1
        assert 0 <= q < P and q != e and graph[q] < 0 and q not in bounds
        bounds[q] = (0, 1536) if j < 0 else (1536, D)
    ans, n = price(
        graph,
        marks,
        *[a[k] for a in arrays],
        tol=1,
        pieces=185,
        turn=turn,
        windows=bounds,
    )
    return bool(ans[0] > 0), float(ans[0]), n


def positions():
    found = set()
    for line in (HERE / "left.txt").read_text().splitlines():
        i, e, u, v = map(int, line.split())
        assert (
            0 <= i < len(data)
            and 0 <= e < P
            and e in selection(data[i])
            and (I[e], J[e]) == (u, v)
        )
        assert (i, e) not in found
        found.add((i, e))
    return found


def verify(jobs):
    global data, keys, arrays
    start = time.monotonic()
    data = rows()
    remaining = positions()
    with np.load(HERE / "windows.npz", allow_pickle=False) as f:
        keys = f["keys"]
        arrays = [f[k] for k in "FhB"]
    assert (
        keys.ndim == 2 and keys.shape[1] >= 4 and np.issubdtype(keys.dtype, np.integer)
    )
    groups = {}
    for k, row in enumerate(keys):
        i, e, turn, *legs = map(int, row)
        assert (i, e) in remaining and 0 <= turn <= 8
        path = tuple(x for x in legs if x)
        assert path and tuple(legs[: len(path)]) == path
        groups.setdefault((i, e), []).append((path, k))
    for group in groups.values():
        cover([s for s, k in group])
    with get_context("fork").Pool(jobs) as pool:
        receipts = pool.map(branch, range(len(keys)), chunksize=1)
    winners = []
    for mark, group in groups.items():
        if all(receipts[k][0] for s, k in group):
            winners.extend(k for s, k in group)
            remaining.remove(mark)
        else:
            raise ArithmeticError(mark)
    out = "".join(f"{i} {e} {int(I[e])} {int(J[e])}\n" for i, e in sorted(remaining))
    assert (HERE / "pending.txt").read_text() == out
    margins = [receipts[k][1] for k in winners]
    print(
        "Closed binary leaves",
        len(winners),
        "minimum margin",
        min(margins),
        "seconds",
        round(time.monotonic() - start, 2),
        flush=True,
    )
    counts = Counter(
        (data[i][0].count("E"), data[i][0].count("H")) for i, e in remaining
    )
    print(
        "PASS  Remaining",
        len(remaining),
        "marks on",
        len({i for i, e in remaining}),
        "hulls",
        sorted(counts.items()),
        flush=True,
    )
    return remaining


if __name__ == "__main__":
    from run import prepare

    with tempfile.TemporaryDirectory() as work:
        build(Path(work))
        prepare(24, 185)
        verify(int(sys.argv[1]) if len(sys.argv) > 1 else 3)
