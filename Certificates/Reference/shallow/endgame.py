"""Direct cover of the 59 full markings in the compact proof."""

from pathlib import Path
import tempfile, sys, time
from collections import defaultdict, Counter
from itertools import combinations
from multiprocessing import get_context
import numpy as np

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parent
sys.path.insert(0, str(PROJECT))
from closure import check as final

sys.path.insert(0, str(PROJECT / "finish"))
import check_leaves as leaf
from remaining import inputs, verify_shape
from masks import elist, perms, PERMS
from proof import I, J, labels, graphs
from windows import cover
import kernel

if not __debug__:
    raise SystemExit("Keep assertions enabled.")


def indexing():
    # Keep the graph's actual labelling. Directly test the action on all edges.
    global E, spokes, rotations
    g = labels(graphs()[1235])
    E = list(map(int, np.flatnonzero(g < 0)))
    spokes = set(map(int, elist()))
    assert len(E) == 78 and len(spokes) == 12 and spokes <= set(E)
    pairs = list(combinations(range(28), 2))
    assert list(zip(I, J, strict=True)) == pairs
    index = list(PERMS[221])
    assert sorted(index) == list(range(28))
    rotations = []
    for p in perms():
        q = [index.index(p[index[j]]) for j in range(28)]
        assert sorted(q) == list(range(28))
        a = {e: pairs.index(tuple(sorted(q[i] for i in pairs[e]))) for e in E}
        assert set(a.values()) == set(E) and {a[e] for e in spokes} == spokes
        rotations.append(a)
    for e in E:
        assert any(p[e] == e for p in rotations)


def patterns(marks, w):
    # Bit j records the side of .815 at the j-th unmarked spoke.
    M = {E[a] for a in marks}
    assert M <= spokes
    ordinary = sorted(spokes - M)
    assert w.keys() <= set(ordinary) and all(abs(v) == 1536 for v in w.values())
    result = 0
    for p in rotations:
        if {p[e] for e in M} != M:
            continue
        care = sum(1 << ordinary.index(p[e]) for e in w)
        high = sum(1 << ordinary.index(p[e]) for e, v in w.items() if v > 0)
        result |= sum(1 << q for q in range(1 << len(ordinary)) if q & care == high)
    return result


def assigned():
    # These obligations must all be checked in the last spline step.
    known = defaultdict(int)
    for j, M, w in final.domains():
        k = (1235, tuple(sorted(E.index(int(e)) for e in M)))
        known[k] |= patterns(k[1], w)
    assert len(known) == 3
    return dict(known)


def decode(a):
    i, L, *rest = map(int, a)
    assert 2 <= L <= 4
    M = tuple(rest[:L])
    assert all(v == -1 for v in rest[L:4])
    path = tuple(v for v in rest[4:] if v)
    assert list(path) == rest[4 : 4 + len(path)]
    return (i, M), path


def region(key, path):
    assert all(1 <= abs(v) <= 378 for v in path)
    w = {abs(v) - 1: 1536 * (1 if v > 0 else -1) for v in path}
    assert len(w) == len(path)
    return patterns(key[1], w)


def universe(key):
    return (1 << (1 << (len(spokes) - len(key[1])))) - 1


def select():
    # Optional construction of the index. The verifier below accepts any
    # list whose actual regions cover and whose scores are strictly positive.
    indexing()
    known = assigned()
    eligible = defaultdict(list)
    with np.load(PROJECT / "finish/leaves.npz", allow_pickle=False) as data:
        keys = data["keys"]
    open_rows = set()
    for line in (PROJECT / "finish/open.txt").read_text().splitlines()[1:]:
        i, L, b, *r = map(int, line.split())
        open_rows.add(((i, tuple(r[:L])), tuple(r[L:])))
    keep = []
    for i, a in enumerate(keys):
        key, path = decode(a)
        if key not in known:
            keep.append(i)
        elif (key, path) not in open_rows:
            eligible[key].append((i, region(key, path)))
    for key, mask in known.items():
        need = universe(key) & ~mask
        while need:
            k, x = max(eligible[key], key=lambda q: (q[1] & need).bit_count())
            assert need & x
            keep.append(k)
            need &= ~x
    assert len(set(keep)) == len(keep)
    (HERE / "leaf-ids.txt").write_text("".join(f"{k}\n" for k in sorted(keep)))
    print("Selected", len(keep), "of", len(keys), "ordinary witnesses.")


def read_data():
    if (PROJECT / "COMPACT.md").exists():
        with np.load(HERE / "reduced.npz", allow_pickle=False) as z:
            return tuple(z[a] for a in ("F", "h", "B", "turns", "keys"))
    indices = list(map(int, (HERE / "leaf-ids.txt").read_text().split()))
    with np.load(PROJECT / "finish/leaves.npz", allow_pickle=False) as z:
        a = z["keys"]
        assert len(indices) == len(set(indices)) and 0 <= min(indices) <= max(
            indices
        ) < len(a)
        return tuple(z[k][indices] for k in ("F", "h", "B", "turns", "keys"))


def run(jobs):
    start = time.monotonic()
    words, levels = inputs(joint=True)
    verify_shape(words, levels)
    indexing()
    known = assigned()
    assert known.keys() <= levels.keys()
    leaf.rows = graphs()
    leaf.F, leaf.h, leaf.B, leaf.turns, keys = read_data()
    assert keys.ndim == 2 and keys.shape[1] >= 6 and keys.dtype == np.int32
    assert all(len(a) == len(keys) for a in (leaf.F, leaf.h, leaf.B, leaf.turns))
    ordinary = defaultdict(list)
    tasks = []
    for n, a in enumerate(keys):
        key, path = decode(a)
        assert key in levels
        if key in known:
            known[key] |= region(key, path)
        else:
            ordinary[key].append(path)
        tasks.append((*key, path, n))
    assert ordinary.keys() | known.keys() == levels.keys()
    for group in ordinary.values():
        cover(group)
    for key, s in known.items():
        assert s == universe(key)
        print(
            "Hull",
            key[0],
            "marks",
            key[1],
            "covered patterns",
            s.bit_count(),
            flush=True,
        )
    assert 560 * 2048 + 340 * 1536 == 815 * 2048
    print(
        "Ordinary trials",
        len(tasks),
        "additional spline trials required",
        165,
        flush=True,
    )
    with tempfile.TemporaryDirectory() as d:
        kernel.build(Path(d))
        values = [leaf.one(tasks[0])]
        with get_context("fork").Pool(jobs) as pool:
            values += pool.map(leaf.one, tasks[1:], chunksize=2)
    assert len(values) == len(keys) and min(values) > 0
    print(
        "PASS  All ordinary trials strictly positive. Least surplus in billionths",
        min(values),
        "seconds",
        round(time.monotonic() - start, 1),
        flush=True,
    )


if __name__ == "__main__":
    if sys.argv[1:] == ["--select"]:
        select()
    else:
        run(int(sys.argv[1]))
