"""Last 26 boxes. Each additional cut is in a previously high interval."""

from base import *
from collections import defaultdict


def leaf(job):
    k, p, path = job
    win = window(p)
    for s in path:
        e = abs(s) - 1
        assert win[e] == 1536
        win[e] = (1536, 1792) if s < 0 else (1792, 2048)
    turns = np.zeros(378, np.int64)
    turns[5] = turn[k]
    return rounded_price(graph, MARK, F[k], h[k], B[k], turns, 1, 306, win)


def check(jobs):
    global graph, F, h, B, turn
    graph = labels(graphs()[370])
    plan = domains()
    expected = {p for p, (_, a) in plan.items() if a == "patch"}
    with np.load(HERE / "last.npz", allow_pickle=False) as data:
        F, h, B, turn, keys = [data[name] for name in ("F", "h", "B", "turn", "keys")]
    assert keys.ndim == 2 and keys.shape[1] == 3 and keys.dtype == np.int32
    assert turn.dtype == np.int64 and turn.shape == (len(keys),)
    assert len(F) == len(h) == len(B) == len(keys)
    paths = defaultdict(list)
    tasks = []
    for k, row in enumerate(keys):
        code, *rest = map(int, row)
        p = format(code, "012b")
        path = tuple(a for a in rest if a)
        assert p in expected and list(path) == rest[: len(path)]
        paths[p].append(path)
        tasks.append((k, p, path))
    assert set(paths) == expected and len(expected) == 26
    for seq in paths.values():
        cover(seq)
    assert 560 * 2048 + 340 * 1792 == 2048 * 857 + 1024
    with tempfile.TemporaryDirectory() as d:
        kernel.build(Path(d))
        first = leaf(tasks[0])
        with get_context("fork").Pool(jobs) as pool:
            values = [first] + pool.map(leaf, tasks[1:], chunksize=1)
    for (_, p, path), v in zip(tasks, values, strict=True):
        print(p, path, v, flush=True)
    assert min(values) > 0
    print(
        "PASS  All",
        len(expected),
        "additional boxes excluded by",
        len(tasks),
        "leaves. Minimum surplus in billionths",
        min(values),
    )


if __name__ == "__main__":
    check(int(sys.argv[1]))
