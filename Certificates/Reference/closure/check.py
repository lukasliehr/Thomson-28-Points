"""One fixed energy certificate for each remaining marked chord assignment."""

from pathlib import Path
from itertools import combinations
from multiprocessing import get_context
from collections import Counter
import tempfile, sys, time
import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "matching"))
import kernel
from proof import graphs, labels, I, J, U, S
from isolated_check import rounded_price

if not __debug__:
    raise SystemExit("Keep assertions enabled.")


def records(path):
    return [s.split() for s in (ROOT / path).read_text().splitlines()]


def domains():
    global G
    G = labels(graphs()[1235])
    E = np.flatnonzero(G < 0)
    pairs = list(combinations(range(28), 2))
    assert len(E) == 78 and list(zip(I, J, strict=True)) == pairs
    maps = []
    for j, (r, t) in enumerate(
        zip(records("remaining.txt")[1:], records("transport.txt")[1:], strict=True)
    ):
        i, L, b, *ranks = map(int, r)
        row, num, flips, *p = t
        p = list(map(int, p))
        assert i == 1235 and b <= 0 and int(row) == j and sorted(p) == list(range(28))
        assert flips == "0" * L and len(ranks) == L and len(set(ranks)) == L
        label = {tuple(sorted((p[a], p[b]))): k for k, (a, b) in enumerate(pairs)}
        maps.append((label, sorted(E[ranks])))
    # Convert every label independently, including the marked pairs.
    head, *boxes = records("finish/boxes.txt")
    assert head[:2] == ["row", "bound"] and len(maps) == 3 and len(boxes) == 165
    spokes = [tuple(map(int, a.split("-"))) for a in head[2:]]
    assert len(set(spokes)) == len(spokes) == 12
    assert 560 * 2048 + 340 * 1536 == 815 * 2048
    for j, v, *bits in boxes:
        j = int(j)
        assert 0 <= j < len(maps) and int(v) <= 0 and set(bits) <= {"0", "1", "M"}
        lookup, expected = maps[j]
        marked = []
        windows = {}
        for pair, s in zip(spokes, bits, strict=True):
            e = lookup[pair]
            assert G[e] < 0
            if s == "M":
                marked.append(e)
            else:
                windows[e] = 1536 if s == "1" else -1536
        assert sorted(marked) == expected and len(windows) + len(marked) == 12
        yield j, np.array(sorted(marked), np.int64), windows


def price_leaf(k):
    j, marks, win = tasks[k]
    return rounded_price(
        G, marks, Fs[k], angles[k], poly[k], weights[k], 1, 230, win, transfers=extra[k]
    )


def main(jobs, write=False):
    global tasks, Fs, angles, poly, weights, extra
    assert 1 <= jobs <= 32
    tasks = list(domains())
    n = len(tasks)
    with np.load(HERE / "spline.npz", allow_pickle=False) as data:
        Fs, angles, poly, weights, extra = [
            data[s] for s in ("F", "h", "B", "turn", "extra")
        ]
    assert all(len(a) == n for a in (Fs, angles, poly, weights, extra))
    assert U == 2**28 and S == 2**21
    start = time.monotonic()
    with tempfile.TemporaryDirectory() as d:
        kernel.build(Path(d))
        first = price_leaf(0)
        print(
            "Built grids and checked the first assignment.",
            round(time.monotonic() - start, 1),
            flush=True,
        )
        with get_context("fork").Pool(jobs) as pool:
            margins = [first] + pool.map(price_leaf, range(1, n), chunksize=1)
    report = "assignment row billionths_above_U\n"
    for k, (v, (j, M, w)) in enumerate(zip(margins, tasks, strict=True)):
        assert type(v) is int and v > 0, (k, j, v)
        report += f"{k} {j} {v}\n"
    path = HERE / "scores.txt"
    if write:
        path.write_text(report)
    assert path.read_text() == report
    for j in range(3):
        part = [v for k, v in enumerate(margins) if tasks[k][0] == j]
        print("Row", j, "assignments", len(part), "minimum billionths", min(part))
    print(
        "PASS  All",
        n,
        "assignments strictly above U. Least surplus in billionths",
        min(margins),
        "seconds",
        round(time.monotonic() - start, 1),
        flush=True,
    )


if __name__ == "__main__":
    main(int(sys.argv[1]), "--write" in sys.argv)
