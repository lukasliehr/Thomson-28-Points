"""Sharp per-edge turn charges for the remaining maps with two degree-four vertices."""

from proof import *
import kernel, tempfile, io, zipfile
from multiprocessing import get_context

path = HERE / "turns.npz"
cuts = {4211: 377, 4543: 78}


def cases():
    for line in (HERE / "remaining.txt").read_text().splitlines()[1:]:
        idx, f, s, l = line.split()
        if int(f) >= 2:
            i = int(idx)
            for tag in [0, 1] if i in cuts else [-1]:
                yield i, tag, list(map(int, l))


def pack(folder):
    data = []
    for i, tag, counts in cases():
        name = f"new{i}" if tag < 0 else f"z{i}-{cuts[i]}-{tag}"
        x = np.load(folder / (name + ".npy"), allow_pickle=False)
        coefs = round_trial(np.r_[x[:-380], x[-2:]], 24, 26)
        kappa = np.rint(
            np.minimum(2.0, (np.sqrt(0.5) + 1.8 * x[-380:-2]) ** 2) * 16384
        ).astype(np.int64)
        data.append((*coefs, kappa))
    with zipfile.ZipFile(path, "w", compression=zipfile.ZIP_LZMA) as w:
        for name, items in zip("FhBjlt", zip(*data), strict=True):
            f = io.BytesIO()
            np.save(f, np.stack(items), allow_pickle=False)
            w.writestr(name + ".npy", f.getvalue())


def one(k):
    i, tag, counts = tasks[k]
    row = words[i]
    T = set(np.flatnonzero(labels(row) < 0))
    must = None
    if tag >= 0:
        edge = cuts[i]
        assert edge in T
        if tag == 1:
            must = edge
        else:
            T.remove(edge)
    F, h, B, J, l, t = (v[k] for v in arrays)
    prices, n = certify(
        row, (F, h, B, J, int(l)), turn=t, tol=1, pieces=190, root=must, allowed=T
    )
    v = min(int((prices[m] * 10**9).lower().floor().unique_fmpz()) for m in counts)
    print(i, tag, counts, "lower margin in billionths", v, flush=True)
    return v


def verify(jobs):
    global words, arrays, tasks
    words = graphs()
    tasks = list(cases())
    assert len(tasks) > 0
    with np.load(path, allow_pickle=False) as data:
        arrays = [data[name] for name in "FhBjlt"]
    assert all(len(v) == len(tasks) for v in arrays)
    with tempfile.TemporaryDirectory() as d:
        kernel.build(Path(d))
        vals = [one(0)]
        with get_context("fork").Pool(jobs) as pool:
            vals += pool.map(one, range(1, len(tasks)), chunksize=1)
    assert min(vals) > 0
    print(
        "PASS  No second four in a hull with only triangles and quadrilaterals.",
        flush=True,
    )


if __name__ == "__main__":
    if len(sys.argv) > 2:
        pack(Path(sys.argv[2]))
    verify(int(sys.argv[1]) if len(sys.argv) > 1 else 3)
