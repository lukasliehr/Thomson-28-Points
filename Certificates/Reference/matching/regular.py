"""One binary cut for each two-deletion survivor with a four or a seven."""

from polish import *
import twocuts, isolated_check as check, kernel, tempfile

# Indices are in the representative list from paired_keys and in all 378 pairs.
schedule = {107: 195, 558: 251, 561: 32, 1535: 32, 2488: 287, 2501: 2}


def test(item):
    k, side = item
    i, a, b, n = need[k]
    graph = labels(rows[i])
    marks = np.flatnonzero(graph < 0)[[a, b]].astype(np.int32)
    e = schedule[k]
    assert 0 <= e < 378 and graph[e] < 0 and e not in marks
    assert 560 * 2048 + 340 * 1536 == 815 * 2048
    split = side * 1536
    flags = np.zeros(378, np.int32)
    flags[e] = split
    tag = np.where(graph < 0, 4, np.minimum(graph, 3)).astype(np.int32)
    tag[marks] = 5
    x = np.load(folder / "polish" / f"b{k}.npy", allow_pickle=False)
    assert (
        x.shape == (28 * 24 * 26 + 28 + 6 * 378 + 2,)
        and x.dtype == np.float64
        and x.flags.c_contiguous
    )
    y = np.zeros(378)
    lib.assign_side(flags.ctypes.data)
    lib.set_pairs(marks.ctypes.data, 1)
    best = -1e30
    for j in [1, 2, 3, 4]:
        lib.propose(tag.ctypes.data, x.ctypes.data, y.ctypes.data, 1, j, 2, 2, 2)
        if float(y[0]) > best:
            best = float(y[0])
            out = x.copy()
        if j >= 3 and best > 0.0020:
            break
    bound = check.price(graph, marks, out, 1, 240, {e: split})
    print("Hull", i, "marks", a, b, "cut", e, side, "billionths", bound, flush=True)
    assert bound > 0
    return bound


def run(dest, jobs):
    global folder, need, rows, lib
    folder = dest
    rows = graphs()
    need = subset()
    last = {
        tuple(map(int, s.split()[:4]))
        for s in (HERE / "last.txt").read_text().splitlines()[1:]
    }
    wanted = [
        k
        for k, (i, a, b, n) in need.items()
        if (i, a, b, n) in last and ("E" in rows[i] or "H" in rows[i])
    ]
    assert set(schedule) == set(wanted) and len(need) >= len(last)
    cases = [(i, s) for i in wanted for s in [-1, 1]]
    with tempfile.TemporaryDirectory() as d:
        path = Path(d)
        kernel.build(path)
        twocuts.build(path, True, True)
        lib = twocuts.lib
        lib.set_pairs.argtypes = [ctypes.c_void_p, ctypes.c_int]
        lib.assign_side.argtypes = [ctypes.c_void_p]
        values = [test(cases[0])]
        with get_context("fork").Pool(jobs) as pool:
            values += pool.map(test, cases[1:], chunksize=1)
    assert len({need[k] for k in need if need[k] in last}) == len(last)
    other = last - {need[k] for k in wanted}
    assert all("E" not in rows[i] and "H" not in rows[i] for i, a, b, n in other)
    print(
        "PASS  All remaining hulls have degrees five and six. Hulls",
        len(set(i for i, a, b, n in other)),
        "pairs",
        sum(n for i, a, b, n in other),
        "representatives",
        len(other),
        "minimum surplus in billionths",
        min(values),
        flush=True,
    )


if __name__ == "__main__":
    run(Path(sys.argv[1]), int(sys.argv[2]))
