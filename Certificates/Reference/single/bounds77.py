"""A certified integer lower bound on E-U at every remaining mark."""

from batch import *
from multiprocessing import get_context
from collections import Counter
import tempfile
from windows import cover
from edge import code
from check_exclusions import graphs


def row(k):
    i, e, turn, *legs = map(int, keys[k])
    graph = labels(data[i][0][:-2])
    windows = {}
    for j in legs:
        if j == 0:
            break
        q = abs(j) - 1
        assert 0 <= q < P and q != e and graph[q] < 0 and q not in windows
        windows[q] = (0, 1536) if j < 0 else (1536, D)
    ans, n = price(
        graph,
        np.array([e], np.int64),
        *[v[k] for v in arrays],
        turn=turn,
        tol=1,
        pieces=185,
        windows=windows,
    )
    z = int((ans[0] * 10**9).lower().floor().unique_fmpz()) - 1
    assert ans[0] > Q(z, 10**9)
    return i, e, z


def verify(jobs):
    global keys, data, arrays
    data = rows()
    want = set()
    assert 560 * D + 340 * 1536 == 815 * D
    relabel = {20: 11, 135: 40, 188: 65, 350: 152}
    for line in (HERE / "pending.txt").read_text().splitlines():
        i, e, u, v = map(int, line.split())
        assert (
            0 <= i < len(data)
            and 0 <= e < P
            and e in selection(data[i])
            and (I[e], J[e]) == (u, v)
        )
        assert data[i][0][:-2] == code(graphs[relabel[i]])
        want.add((i, e))
    with np.load(HERE / "prices.npz", allow_pickle=False) as f:
        keys = f["keys"]
        arrays = [f[k] for k in "FhB"]
    assert (
        keys.ndim == 2 and keys.shape[1] >= 3 and np.issubdtype(keys.dtype, np.integer)
    )
    groups = {}
    for key in keys:
        i, e, turn, *legs = map(int, key)
        assert (i, e) in want and 0 <= turn <= 8
        path = tuple(x for x in legs if x)
        assert tuple(legs[: len(path)]) == path
        groups.setdefault((i, e), []).append(path)
    assert set(groups) == want
    for paths in groups.values():
        cover(paths)
    with get_context("fork").Pool(jobs) as pool:
        receipts = pool.map(row, range(len(keys)), chunksize=1)
    scores = {p: min(z for i, e, z in receipts if (i, e) == p) for p in want}
    text = "".join(
        f"{i} {e} {int(I[e])} {int(J[e])} {scores[i, e]}\n" for i, e in sorted(want)
    )
    print(text, end="")
    assert (HERE / "scores.txt").read_text() == text
    remaining = {(i, e) for i, e in want if scores[i, e] < 0}
    counts = Counter(
        (data[i][0].count("E"), data[i][0].count("H")) for i, e in remaining
    )
    print(
        "PASS  Checked",
        len(keys),
        "leaves. Minimum 10^9(E-U) strictly above",
        min(scores.values()),
    )
    print(
        "Remaining",
        len(remaining),
        "marks on",
        len({i for i, e in remaining}),
        "hulls",
        sorted(counts.items()),
    )
    return remaining


if __name__ == "__main__":
    from run import prepare

    with tempfile.TemporaryDirectory() as work:
        build(Path(work))
        prepare(24, 185)
        verify(int(sys.argv[1]) if len(sys.argv) > 1 else 3)
