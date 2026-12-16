"""Simultaneous exclusion on the quadrilateral branch for L >= 3."""

from lower import *
import domain


def build_solver(work):
    global lib
    file = work / "depth.so"
    args = ["-mprefer-vector-width=512"] if os.uname().machine == "x86_64" else []
    subprocess.run(
        [
            os.environ.get("CXX", "g++"),
            "-Ofast",
            "-march=native",
            *args,
            "-std=c++20",
            "-fPIC",
            "-shared",
            HERE / "schedule.cpp",
            "-o",
            file,
        ],
        check=True,
    )
    lib = ctypes.CDLL(str(file.resolve()))
    lib.deepen.argtypes = [ctypes.c_void_p] * 3 + [ctypes.c_int] * 3


def proposal(i, t, use):
    x = np.load(folder / "adapt" / f"b{i}.npy", allow_pickle=False)
    assert (
        x.shape == (28 * 24 * 26 + 28 + 6 * 378 + 2,)
        and x.dtype == np.float64
        and x.flags.c_contiguous
    )
    y = np.zeros(378)
    best = -1e30
    for j in range(6):
        lib.deepen(t.ctypes.data, x.ctypes.data, y.ctypes.data, j, min(use), max(use))
        if y[0] > best:
            best = float(y[0])
            prev = x.copy()
        if y[0] > 0.004:
            break
    return factors(prev), best


def root(i):
    t, use, _ = cell(i, ())
    if saved is not None:
        with np.load(saved / f"a{i}.npz", allow_pickle=False) as data:
            fx, m = factors(data["x"]), float(data["m"])
    else:
        fx, m = proposal(i, t, use)
    tol = 32 if m > 0.007 else 10 if m > 0.003 else 3
    scores, n = price(i, t, use, fx, tol=tol, pieces=136)
    assert set(scores) == set(use)
    return scores, n


def ledger():
    expected = defaultdict(dict)
    lines = (HERE / "roots.txt").read_text().splitlines()
    assert lines[0] == "hull L score"
    for line in lines[1:]:
        i, L, v = map(int, line.split())
        assert i in domain.todo and L in domain.todo[i] and L not in expected[i]
        expected[i][L] = v
    for i in domain.todo:
        assert set(expected[i]) == set(domain.todo[i])
    return dict(expected)


def check_roots(jobs):
    expected = ledger()
    start = time.monotonic()
    prepare(136)
    leaves = 0
    positive = []
    with get_context("fork").Pool(jobs) as pool:
        for k, (i, (s, n)) in enumerate(
            zip(domain.todo, pool.imap(root, domain.todo, chunksize=1), strict=True), 1
        ):
            leaves += n
            # Compare every replay to the certified integer lower bounds.
            for L, v in expected[i].items():
                assert s[L] >= v, (i, L, v, s[L])
                if v > 0:
                    positive.append(v)
            if k % 20 == 0 or k == len(domain.todo):
                print(
                    "Hulls",
                    k,
                    "closed counts",
                    len(positive),
                    "seconds",
                    round(time.monotonic() - start, 1),
                    flush=True,
                )
    assert sum(map(len, expected.values())) == 881
    print(
        "PASS  Roots",
        len(expected),
        "closed counts",
        len(positive),
        "minimum positive billionths",
        min(positive),
        "leaves",
        leaves,
        flush=True,
    )
    return expected


def leaf(k):
    i, path = tasks[k]
    t, use, windows = cell(i, path)
    fx = tuple(a[k] for a in arrays)
    F, h, B, jump, lam, turns = fx
    assert jump.shape == (378,) and jump.dtype == np.int64 and type(lam) == np.int64
    return price(i, t, use, fx, tol=1, pieces=190, windows=windows)


def load_leaves(name):
    global tasks, arrays
    tasks = []
    groups = defaultdict(list)
    with np.load(HERE / name, allow_pickle=False) as data:
        keys = data["keys"]
        arrays = [data[key] for key in ("F", "h", "B", "jump", "lam", "turns")]
    assert keys.ndim == 2 and keys.shape[1] % 2 == 1 and keys.dtype == np.int32
    assert all(len(a) == len(keys) for a in arrays)
    for j, row in enumerate(keys):
        i = int(row[0])
        pairs = tuple(zip(map(int, row[1::2]), map(int, row[2::2]), strict=True))
        s = tuple((e, r) for e, r in pairs if e >= 0)
        assert pairs[: len(s)] == s and all(p == (-1, 0) for p in pairs[len(s) :])
        tasks.append((i, s))
        groups[i].append(j)
    for i, ids in groups.items():
        cover(i, [tasks[j][1] for j in ids])
    return groups


def check_leaves(expected, jobs, name):
    groups = load_leaves(name)
    prepare(190)
    start = time.monotonic()
    with get_context("fork").Pool(jobs) as pool:
        receipts = pool.map(leaf, range(len(tasks)), chunksize=1)
    for i, ids in groups.items():
        values = []
        for L in expected[i]:
            v = min((receipts[k][0][L] for k in ids if L in receipts[k][0]), default=1)
            values.append(v)
            expected[i][L] = max(expected[i][L], v)
        print("Hull", i, "cells", len(ids), "scores", values, flush=True)
    print(
        "PASS ",
        name,
        "cells",
        len(tasks),
        "leaves",
        sum(n for _, n in receipts),
        "seconds",
        round(time.monotonic() - start, 1),
        flush=True,
    )


def report(expected):
    left = {(i, L): v for i, b in expected.items() for L, v in b.items() if v <= 0}
    for i, L in left:
        assert not ("E" in domain.rows[i] or "H" in domain.rows[i]), (i, L)
    text = "hull L score\n" + "".join(
        f"{i} {L} {v}\n" for (i, L), v in sorted(left.items())
    )
    assert (HERE / "remaining.txt").read_text() == text
    print(
        "PASS  All mixed hulls excluded. Remaining",
        len(left),
        "counts on",
        len({i for i, L in left}),
        "regular hulls.",
        flush=True,
    )


def verify(work, jobs, cache=None):
    global folder, saved
    assert 1 <= jobs <= 64 and __debug__
    setup_node()
    folder = work
    saved = cache
    with tempfile.TemporaryDirectory() as d:
        dest = Path(d)
        kernel.build(dest)
        if saved is None:
            build_solver(dest)
        expected = check_roots(jobs)
        check_leaves(expected, jobs, "mixed.npz")
        check_leaves(expected, jobs, "regular.npz")
        report(expected)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    verify(Path(sys.argv[1]), int(sys.argv[2]) if len(sys.argv) > 2 else 4)
