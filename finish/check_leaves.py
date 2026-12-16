"""Last bounds on fully specified deleted sets."""

import sys, tempfile
from pathlib import Path
from collections import defaultdict
from multiprocessing import get_context

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "matching"))
import kernel
from proof import np, I, J, labels, graphs
from isolated_check import rounded_price
from windows import cover


def one(job):
    i, mark, path, k = job
    g = labels(rows[i])
    E = np.flatnonzero(g < 0)
    assert len(E) == 78
    M = E[list(mark)]
    win = {}
    for token in path:
        e = abs(token) - 1
        assert 0 <= e < 378 and g[e] < 0 and e not in M and e not in win
        win[e] = 1536 * (1 if token > 0 else -1)
    return rounded_price(g, M, F[k], h[k], B[k], turns[k], 1, 230, win)


def run(jobs, write):
    global rows, F, h, B, turns
    rows = graphs()
    with np.load(HERE / "leaves.npz", allow_pickle=False) as data:
        F, h, B, turns, keys = [data[c] for c in ("F", "h", "B", "turns", "keys")]
    assert keys.ndim == 2 and keys.dtype == np.int32 and keys.shape[1] >= 6
    assert len(keys) == len(F) == len(h) == len(B) == len(turns)
    groups = defaultdict(list)
    tasks = []
    for k, r in enumerate(keys):
        i, L, *rest = map(int, r)
        assert 0 <= i < len(rows) and 2 <= L <= 4
        mark = tuple(rest[:L])
        assert tuple(sorted(set(mark))) == mark and 0 <= mark[0] and mark[-1] < 78
        assert all(v == -1 for v in rest[L:4])
        path = tuple(a for a in rest[4:] if a)
        assert list(path) == rest[4 : 4 + len(path)]
        groups[i, mark].append(k)
        tasks.append((i, mark, path, k))
    for ids in groups.values():
        cover([tasks[k][2] for k in ids])
    assert 560 * 2048 + 340 * 1536 == 815 * 2048
    with tempfile.TemporaryDirectory() as d:
        kernel.build(Path(d))
        first = one(tasks[0])
        with get_context("fork").Pool(jobs) as pool:
            values = [first] + pool.map(one, tasks[1:], chunksize=1)
    text = "hull L bound deletions\n"
    closed = []
    for (i, mark), ids in sorted(groups.items()):
        v = min(values[k] for k in ids)
        text += " ".join(map(str, (i, len(mark), v, *mark))) + "\n"
        if v > 0:
            closed.append(v)
    file = HERE / "scores.txt"
    if write:
        file.write_text(text)
    assert file.read_text() == text
    print(
        "PASS  Checked",
        len(tasks),
        "leaves for",
        len(groups),
        "positions. Positive",
        len(closed),
        "minimum positive billionths",
        min(closed),
        flush=True,
    )


if __name__ == "__main__":
    run(int(sys.argv[1]), "--write" in sys.argv)
