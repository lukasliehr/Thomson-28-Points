"""Last 77-contact position. A complete cover by closed chord intervals."""

from pathlib import Path
import numpy as np
from multiprocessing import get_context
import tempfile, sys, ctypes, subprocess, os, time
from itertools import product

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "matching"))
import kernel
from proof import labels, graphs, I, J
from isolated_check import price, rounded_price
from windows import cover

ORDER = [371, 225, 307, 340, 215, 282, 108, 1, 313, 251, 3, 110]
MARK = np.array([5], np.int64)


def domains():
    plan = {}
    for line in (HERE / "plan.txt").read_text().splitlines():
        p, n, a = line.split()
        assert p not in plan and 3 <= len(p) <= 12 and set(p) <= {"0", "1"}
        assert a in {"cut", "patch", "closed"}
        assert a != "patch" or len(p) == 12
        plan[p] = int(n), a
    expected = {"".join(b) for b in product("01", repeat=3)}
    for p, (_, a) in sorted(plan.items(), key=lambda z: len(z[0])):
        expected.remove(p)
        if a == "cut":
            expected.update((p + "0", p + "1"))
    assert not expected
    return plan


def window(word):
    return {e: 1536 * (2 * int(b) - 1) for e, b in zip(ORDER, word)}


def prepare(work):
    global graph, tag, lib
    graph = labels(graphs()[370])
    assert graph[5] < 0 and (I[5], J[5]) == (0, 6)
    assert len(set(ORDER)) == 12 and all(e != 5 and graph[e] < 0 for e in ORDER)
    tag = np.where(graph < 0, 4, np.minimum(3, graph)).astype(np.int32)
    tag[5] = 5
    filename = work / "steps.so"
    opts = ["-mprefer-vector-width=512"] if os.uname().machine == "x86_64" else []
    subprocess.run(
        [
            os.environ.get("CXX", "g++"),
            "-Ofast",
            "-march=native",
            *opts,
            "-std=c++20",
            "-fPIC",
            "-shared",
            HERE / "search.cpp",
            "-o",
            filename,
        ],
        check=True,
    )
    lib = ctypes.CDLL(str(filename.resolve()))
    lib.advance.argtypes = [ctypes.c_void_p] * 3 + [ctypes.c_int]
    lib.advance.restype = None
    kernel.build(work)


def step(job):
    p, x, n, status = job
    if status == "patch":
        return None, None
    cuts = np.zeros(378, np.int32)
    windows = window(p)
    for e, y in windows.items():
        cuts[e] = y
    assert (
        x.shape == (28 * 24 * 26 + 28 + 6 * 378 + 2,)
        and x.flags.c_contiguous
        and x.dtype == np.float64
        and np.max(np.abs(x)) < 10
    )
    phases = [1, 2, 3, 4, 5] if len(p) == 3 else [10, 11, 2, 3, 4, 5]
    assert 1 <= n <= len(phases)
    x = x.copy()
    for k in phases[:n]:
        lib.advance(tag.ctypes.data, cuts.ctypes.data, x.ctypes.data, k)
    if status == "cut":
        return x, None
    return None, price(graph, MARK, x, 1, 230, windows)


def check_main(jobs):
    plan = domains()
    seed = np.load(HERE / "seed.npy", allow_pickle=False)
    parents = {"".join(a): seed for a in product("01", repeat=2)}
    trial = next((k, n, a) for k, (n, a) in plan.items() if a == "closed")
    step((trial[0], seed, *trial[1:]))
    checked = {}
    start = time.monotonic()
    with get_context("fork").Pool(jobs) as pool:
        for size in range(3, 13):
            todo = [
                (p, parents[p[:-1]], n, a)
                for p, (n, a) in plan.items()
                if len(p) == size
            ]
            parents = {}
            for (p, _, _, status), (x, v) in zip(
                todo, pool.imap(step, todo, chunksize=1), strict=True
            ):
                if status == "cut":
                    parents[p] = x
                elif status == "closed":
                    checked[p] = v
            print(
                "Depth",
                size,
                "open prefixes",
                len(parents),
                "checked leaves",
                len(checked),
                "least billionths",
                min(checked.values(), default="-"),
                "elapsed",
                round(time.monotonic() - start, 1),
                flush=True,
            )
    assert not parents and len(checked) == sum(a == "closed" for _, a in plan.values())
    for p, v in checked.items():
        if v <= 0:
            print("Insufficient", p, v, flush=True)
    assert min(checked.values()) > 0
    return sorted(p for p, (_, a) in plan.items() if a == "patch")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as d:
        prepare(Path(d))
        print("Compiled.", flush=True)
        words = check_main(int(sys.argv[1]))
        print("PASS. Remaining terminal intervals", len(words))
