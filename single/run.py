"""Check the marked-position cover for exactly 77 contacts.

Numerical trial data may either be regenerated in a temporary directory, or
read from a supplied cache. Both paths use the same integer acceptance tests.
"""

from learn import *
import tempfile, json
from collections import Counter
from multiprocessing import get_context


def masks(i, st):
    e = sets[st].get(i, [])
    return np.array(e, np.int64)


def limits(st, y):
    if st == 0:
        return 95 if y > 0.007 else 32 if y > 0.002 else 10
    if st == 1:
        return 80 if y > 0.007 else 36 if y > 0.003 else 14 if y > 0.0015 else 5
    return (
        80
        if y > 0.007
        else 36
        if y > 0.003
        else 14
        if y > 0.0015
        else 4
        if y > 0.00075
        else 2
    )


def cachepath(st, i, e=None):
    return folder / (
        ["t", "b", "c"][st] + str(i) + ("" if e is None else "_" + str(e)) + ".npz"
    )


def launch(task):
    st, i, e = task
    t = indices(data[i])
    active = masks(i, st) if st < 2 else np.array([e], np.int64)
    assert len(active) > 0 and (t[active] == 5).all()
    t[t == 5] = 4
    t[active] = 5
    if st == 0:
        x = None
    else:
        with np.load(cachepath(st - 1, i), allow_pickle=False) as prev:
            x = prev["x"]
        if st == 1:
            x = lift(x)
    phases = paths[st][str(i) if st < 2 else f"{i}_{e}"]
    for phase in phases:
        x, y, n = fit(t, phase, x, second=st > 0)
    np.savez(cachepath(st, i, e), t=t, x=x, y=y)


def run_trial(task):
    st, i, e = task
    if not cached:
        launch(task)
    dest = masks(i, st) if st < 2 else np.array([e], np.int64)
    want = np.setdiff1d(dest, masks(i, st + 1))
    if not len(want):
        return (0, 0, 1.0, 0)
    graph = labels(data[i][0][:-2])
    with np.load(cachepath(st, i, e), allow_pickle=False) as z:
        x = z["x"]
        F, h, B = rounded(x, st > 0)
        bottom = float(np.min(z["y"][want]))
    tol = limits(st, bottom)
    # The tolerance can only change how much refinement is attempted.
    ans, n = price(graph, want, F, h, B, tol=tol, pieces=72 if st == 0 else 110)
    if not all(q > 0 for q in ans):
        ans, n = price(graph, want, F, h, B, tol=1, pieces=110)
    failed = [int(m) for m, q in zip(want, ans, strict=True) if not q > 0]
    assert not failed, (i, st, failed, float(min(ans)))
    return (len(ans), 1, min(map(float, ans)), n)


def last(k):
    i, e, turn = map(int, keys[k])
    graph = labels(data[i][0][:-2])
    marks = np.array([e], np.int64)
    ans, n = price(graph, marks, *[a[k] for a in arrays], tol=1, pieces=185, turn=turn)
    return i, e, bool(ans[0] > 0), float(ans[0]), n


def validate(data):
    assert len(data) == 1550 and sum(map(len, data)) == 25284
    with lzma.open(HERE / "steps.xz", "rt") as f:
        raw = json.load(f)
    paths = raw["phases"]
    sets = [{i: list(map(int, selection(row))) for i, row in enumerate(data)}]
    for key in ["one", "two", "three"]:
        subset = {int(i): s for i, s in raw[key].items()}
        for i, s in subset.items():
            assert len(s) == len(set(s)) > 0 and set(s) <= set(sets[-1][i])
        sets.append(subset)
    return sets, paths


def count(group):
    return sum(map(len, group.values())), len(group)


def prepare(d, pieces):
    # Populate immutable tables before the fork.
    from check_exclusions import interval_table

    a, b = 1 - Q(900, 1000) ** 2 / 2, 1 - Q(562, 1000) ** 2 / 2
    for k in range(4):
        lo = Q(-1) if not k else 2 * k * a * a / (1 + (k - 1) * b) - 1
        hi = 1 - Q((1160 if not k else 970 if k == 1 else 903), 1000) ** 2 / 2
        interval_table(lo, hi, pieces, d)
    extended_grid(900, 1078)
    for x, y in [(560, 900), (900, 1078)]:
        tables(d, x, y)


def verify(work, jobs, cache=None):
    global data, sets, paths, folder, cached, keys, arrays
    assert __debug__ and 1 <= jobs <= 32
    start = time.monotonic()
    data = rows()
    sets, paths = validate(data)
    folder = work if cache is None else cache
    cached = cache is not None
    print(
        "Starting positions and hulls",
        count(sets[0]),
        "workers",
        jobs,
        "cached trial factors",
        cached,
        flush=True,
    )
    build(work)
    if not cached:
        solver(work)
        solver(work, True)
    for st in range(3):
        if st == 0:
            prepare(15, 72)
        if st == 1:
            prepare(24, 110)
        tasks = (
            [(st, i, None) for i in sets[st]]
            if st < 2
            else [
                (st, i, e)
                for i in sets[2]
                for e in sets[2][i]
                if e not in sets[3].get(i, [])
            ]
        )
        with get_context("fork").Pool(jobs) as pool:
            receipts = pool.map(run_trial, tasks, chunksize=1)
        checked, num, margins, leaves = zip(*receipts, strict=True)
        assert sum(checked) + count(sets[st + 1])[0] == count(sets[st])[0]
        print(
            "Pass",
            st + 1,
            "excluded",
            sum(checked),
            "trials",
            sum(num),
            "minimum margin",
            min(margins),
            "leaves",
            sum(leaves),
            "remaining",
            count(sets[st + 1]),
            "seconds",
            round(time.monotonic() - start, 2),
            flush=True,
        )
    with np.load(HERE / "tail.npz", allow_pickle=False) as f:
        keys = f["keys"]
        arrays = [f[k] for k in "FhB"]
    assert (
        keys.ndim == 2 and keys.shape[1] == 3 and np.issubdtype(keys.dtype, np.integer)
    )
    assert len(keys) == len(set((int(i), int(e)) for i, e, _ in keys))
    for i, e, turn in keys:
        assert e in sets[3][i] and 0 <= turn <= 8
    prepare(24, 185)
    with get_context("fork").Pool(jobs) as pool:
        receipts = pool.map(last, range(len(keys)), chunksize=1)
    remain = {(i, e) for i, marks in sets[3].items() for e in marks}
    good = []
    for i, e, ok, margin, n in receipts:
        if ok:
            remain.remove((i, e))
            good.append(margin)
        else:
            raise ArithmeticError((i, e, margin))
    report(remain)
    print(
        "Pass 4 excluded",
        len(good),
        "minimum margin",
        min(good),
        "leaves",
        sum(w[4] for w in receipts),
        "seconds",
        round(time.monotonic() - start, 2),
        flush=True,
    )
    out = "".join(f"{i} {e} {int(I[e])} {int(J[e])}\n" for i, e in sorted(remain))
    assert (HERE / "left.txt").read_text() == out
    print("PASS  All positions outside single/left.txt excluded.", flush=True)
    import windows, bounds77

    split = windows.verify(jobs)
    priced = bounds77.verify(jobs)
    assert split == priced


def report(remain):
    profiles = Counter(
        (data[i][0].count("E"), data[i][0].count("H")) for i, e in remain
    )
    print(
        "Remaining",
        len(remain),
        "marks on",
        len(set(i for i, e in remain)),
        "hulls",
        sorted(profiles.items()),
        flush=True,
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    with tempfile.TemporaryDirectory() as td:
        verify(Path(td), int(sys.argv[1]) if len(sys.argv) > 1 else 3)
