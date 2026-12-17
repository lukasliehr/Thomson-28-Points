"""Verification of single-diagonal witnesses and binary coverage."""

from pathlib import Path
from collections import defaultdict
from multiprocessing import get_context
import tempfile, sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "matching"))
import kernel
from proof import np, I, J, labels, graphs
from isolated_check import rounded_price
from windows import cover


def specs():
    result = []
    for s in (ROOT / "single/orbits.txt").read_text().splitlines()[1:]:
        i, e, u, v = map(int, s.split()[:4])
        assert (I[e], J[e]) == (u, v)
        result.append((i, e))
    assert len(set(result)) == len(result) == 14
    return result


def one(job):
    k, (i, e), path = job
    graph = labels(rows[i])
    assert graph[e] < 0
    win = {}
    for a in path:
        j = abs(a) - 1
        assert 0 <= j < 378 and graph[j] < 0 and j != e and j not in win
        win[j] = 1536 * (1 if a > 0 else -1)
    turns = np.zeros(378, np.int64)
    turns[e] = turn[k]
    return rounded_price(
        graph, np.array([e], np.int64), F[k], h[k], B[k], turns, 1, 230, win
    )


def run(jobs):
    global rows, F, h, B, turn
    rows = graphs()
    want = specs()
    with np.load(HERE / "one.npz", allow_pickle=False) as data:
        F, h, B, turn, keys = [data[key] for key in ("F", "h", "B", "turn", "keys")]
    assert (
        keys.ndim == 2
        and keys.dtype == np.int32
        and turn.shape == (len(keys),)
        and turn.dtype == np.int64
    )
    assert len(F) == len(h) == len(B) == len(keys)
    paths = defaultdict(list)
    tasks = []
    for k, r in enumerate(keys):
        i, e, *p = map(int, r)
        assert (i, e) in want
        path = tuple(a for a in p if a)
        assert tuple(p[: len(path)]) == path
        paths[i, e].append(path)
        tasks.append((k, (i, e), path))
    for pp in paths.values():
        cover(pp)
    assert 560 * 2048 + 340 * 1536 == 815 * 2048
    with tempfile.TemporaryDirectory() as d:
        kernel.build(Path(d))
        first = one(tasks[0])
        with get_context("fork").Pool(jobs) as pool:
            values = [first] + pool.map(one, tasks[1:], chunksize=1)
    for z, v in zip(tasks, values, strict=True):
        print(z[1], z[2], v, flush=True)
    assert min(values) > 0
    print(
        "PASS  Single diagonal. Exclusions",
        len(paths),
        "leaves",
        len(keys),
        "minimum billionths",
        min(values),
        "remaining",
        sorted(set(want) - paths.keys()),
    )


if __name__ == "__main__":
    run(int(sys.argv[1]))
