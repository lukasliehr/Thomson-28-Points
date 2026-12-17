"""One marked angular inequality for each remaining hull with at least two fours."""

from pathlib import Path
import sys, io, zipfile, time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "mixed/one"))
from longproof import I, J, build, price, Q, A, S, require, tempfile, np
from angles import labels
from multiprocessing import get_context

ARCHIVE = HERE / "angular.npz"


def pack(src, path):
    words = src.read_text().splitlines()
    out = {"words": np.array(words)}
    for key, scale, dt in [("F", S, np.int32), ("h", A, np.int64), ("B", A, np.int64)]:
        mats = []
        for i in range(len(words)):
            with np.load(path / f"t{i}.npz", allow_pickle=False) as data:
                m = np.rint(data[key] * scale).astype(dt)
                mats.append(m)
        out[key] = np.stack(mats)
    with zipfile.ZipFile(ARCHIVE, "w", compression=zipfile.ZIP_LZMA) as z:
        for k, m in out.items():
            f = io.BytesIO()
            np.save(f, m, allow_pickle=False)
            z.writestr(k + ".npy", f.getvalue())


def one(i):
    row = words[i]
    left, right = map(lambda c: ord(c) - 97, row[-2:])
    (e,) = np.flatnonzero((I == left) & (J == right))
    graph = labels(row[:-2])
    require(graph[e] < 0)

    def test(tol):
        return price(
            libs,
            0,
            tuple(m[i] for m in arrays),
            high=1078,
            turn=Q(1, 4),
            marker=int(e),
            graph=graph,
            name="marked-" + str(i),
            tolerance=tol,
        )

    margin = test(32)
    if margin <= 0:
        margin = test(3)
    return bool(margin > 0), float(margin)


def verify(wanted, jobs):
    global words, libs, arrays
    start = time.monotonic()
    with np.load(ARCHIVE, allow_pickle=False) as data:
        words = data["words"].tolist()
        arrays = [data[k] for k in "FhB"]
    require(words == wanted and len(words) > 0 and 1 <= jobs <= 32)
    with tempfile.TemporaryDirectory() as d:
        libs = build(d)
        with get_context("fork").Pool(jobs) as pool:
            ans = pool.map(one, range(len(words)), chunksize=1)
    left = [i for i, (ok, v) in enumerate(ans) if not ok]
    print(
        "Minimum",
        min(v for ok, v in ans),
        "failed",
        left,
        "seconds",
        round(time.monotonic() - start, 2),
        flush=True,
    )
    require(not left)
    print("PASS  All", len(words), "marked graph witnesses verified.", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    src = Path(sys.argv[1])
    if len(sys.argv) > 3:
        pack(src, Path(sys.argv[3]))
    verify(src.read_text().splitlines(), int(sys.argv[2]))
