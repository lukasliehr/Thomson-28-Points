"""One to several inequalities per group of remaining two-diagonal positions."""

from collections import defaultdict, Counter
from pathlib import Path
import ctypes, sys, os, subprocess, tempfile, time
from multiprocessing import get_context

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "matching"))
import kernel
from proof import np, I, J, labels, graphs, U
from twocheck import scores
from isolated_check import price


def inputs():
    rows = graphs()
    table = defaultdict(list)
    for r in (ROOT / "matching/last.txt").read_text().splitlines()[1:]:
        i, a, b, n, m = map(int, r.split())
        if not ("E" in rows[i] or "H" in rows[i]):
            table[i].append((a, b, n))
    assert len(table) == 11 and sum(map(len, table.values())) == 311
    return table


def build(d, trim):
    path = Path(d) / ("trim.so" if trim else "initial.so")
    opts = ["-mprefer-vector-width=512"] if os.uname().machine == "x86_64" else []
    if trim:
        opts += ["-DTRIM_WEIGHTS"]
    subprocess.run(
        [
            os.environ.get("CXX", "g++"),
            "-Ofast",
            "-march=native",
            *opts,
            "-std=c++20",
            "-fPIC",
            "-shared",
            HERE / "pairs.cpp",
            "-o",
            path,
        ],
        check=True,
    )
    obj = ctypes.CDLL(str(path.resolve()))
    pv = ctypes.c_void_p
    obj.fit_set.argtypes = [pv, pv, ctypes.c_int, pv, ctypes.c_int]
    obj.fit_set.restype = ctypes.c_double
    return obj


def solve(i, indices, x, phases, trim):
    g = labels(rows[i])
    pairs = [table[i][k][:2] for k in indices]
    edges = np.flatnonzero(g < 0)
    pos = edges[pairs].astype(np.int32)
    assert pos.shape == (len(pairs), 2) and pos.flags.c_contiguous
    t = np.where(g < 0, 4, np.minimum(3, g)).astype(np.int32)
    t[pos.ravel()] = 5
    assert (
        x.shape == (28 * 24 * 26 + 28 + 6 * 378 + 2,)
        and x.flags.c_contiguous
        and x.dtype == np.float64
    )
    for j in phases:
        libs[trim].fit_set(t.ctypes.data, pos.ctypes.data, len(pos), x.ctypes.data, j)
    return x


def root(i):
    x = np.load(folder / "adapt" / f"b{i}.npy", allow_pickle=False)
    return solve(i, list(range(len(table[i]))), x, range(15, ends[i] + 1), False)


def one(job):
    i, indices, phases = job
    x = roots[i].copy()
    if phases:
        solve(i, indices, x, phases, True)
    g = labels(rows[i])
    pairs = [table[i][k][:2] for k in indices]
    if len(pairs) == 1:
        marks = np.flatnonzero(g < 0)[list(pairs[0])]
        values = [price(g, marks, x, 1, 230)]
    else:
        values = [int(v) * 10**9 // U**2 for v in scores(g, x, pairs, 1, 230)]
    return [(i, k, v) for k, v in zip(indices, values, strict=True)]


def replay(folder0, jobs, write):
    global rows, table, libs, folder, ends, roots
    rows = graphs()
    table = inputs()
    folder = folder0
    ends = {}
    tasks = []
    need = {(i, k) for i, q in table.items() for k in range(len(q))}
    for s in (HERE / "plan.txt").read_text().splitlines():
        i, j, p, *indices = s.split()
        i = int(i)
        j = int(j)
        assert i in table and ends.setdefault(i, j) == j and 15 <= j <= 22
        indices = list(map(int, indices))
        assert indices
        for k in indices:
            need.remove((i, k))
        phases = [] if p == "-" else list(map(int, p))
        tasks.append((i, indices, phases))
    assert not need
    start = time.monotonic()
    with tempfile.TemporaryDirectory() as d:
        kernel.build(Path(d))
        libs = [build(d, t) for t in (False, True)]
        print("Compiled.", flush=True)
        with get_context("fork").Pool(jobs) as pool:
            roots = dict(
                zip(table, pool.map(root, list(table), chunksize=1), strict=True)
            )
        print("Roots", len(roots), round(time.monotonic() - start, 1), flush=True)
        one(tasks[0])
        results = []
        with get_context("fork").Pool(jobs) as pool:
            for j, r in enumerate(pool.imap(one, tasks, chunksize=1), 1):
                results.extend(r)
                if j % 40 == 0:
                    print(
                        "Groups",
                        j,
                        "cases",
                        len(results),
                        "seconds",
                        round(time.monotonic() - start, 1),
                        flush=True,
                    )
    assert len(results) == 311
    records = [(i, *table[i][k], v) for i, k, v in sorted(results)]
    path = HERE / "scores.txt"
    text = "hull a b multiplicity bound\n" + "".join(
        " ".join(map(str, row)) + "\n" for row in records
    )
    if write:
        path.write_text(text)
    assert path.read_text() == text
    remains = [r for r in records if r[-1] <= 0]
    print(
        "PASS  Verified",
        len(records),
        "representatives with",
        len(tasks),
        "trials. Remaining",
        len(remains),
        "classes,",
        sum(r[3] for r in remains),
        "placements.",
        sorted(Counter(r[0] for r in remains).items()),
        "seconds",
        round(time.monotonic() - start, 1),
    )


if __name__ == "__main__":
    replay(Path(sys.argv[1]), int(sys.argv[2]), "--write" in sys.argv)
