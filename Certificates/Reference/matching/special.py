"""Supplemental witnesses at the weakest hulls, with an orbit cover on the regular candidate graph."""

import sys, tempfile, time, zipfile, io
from pathlib import Path
from multiprocessing import get_context
from proof import *
import kernel
from orbit import partition
from double import split

keys = [370, 1352, 870, 365, 1112, 366, 47, 533, 338, 217, 371]
archive = HERE / "special.npz"


def pack(src, sub):
    raw = (
        [np.load(src / f"b{i}.npy") for i in keys]
        + [np.load(sub / f"branch{i}.npy") for i in range(7)]
        + [np.load(sub.parent / f"double/pair{i}.npy") for i in range(11)]
    )
    raw[0] = np.load(sub.parent / "extra0-2.npy")
    raw[len(keys) + 7 + 4] = np.load(sub.parent / "extra1-2.npy")
    data = [round_trial(x, 24, 26) for x in raw]
    with zipfile.ZipFile(archive, "w", compression=zipfile.ZIP_LZMA) as w:
        for name, items in zip(["F", "h", "B", "j", "l"], zip(*data), strict=True):
            f = io.BytesIO()
            np.save(f, np.stack(items), allow_pickle=False)
            w.writestr(name + ".npy", f.getvalue())


def one(i):
    if i < len(keys):
        row, root, allowed = words[keys[i]], None, None
    else:
        row, root, allowed = cells[i - len(keys)][:3]
    data = tuple(v[i] for v in arrays)
    pay = (*data[:4], int(data[4]))
    vals, _ = certify(
        row,
        pay,
        turn=2,
        tol=2 if i in (0, len(keys) + 11) else 18,
        pieces=144,
        root=root,
        allowed=allowed,
    )
    out = [int((1000000 * z).lower().floor().unique_fmpz()) for z in vals]
    print("Supplement", i, out[2:], flush=True)
    return out


def run(work, jobs):
    global arrays, words, cells
    words = graphs()
    cells = partition() + split()
    with np.load(archive, allow_pickle=False) as data:
        arrays = [data[name] for name in "FhBjl"]
        assert all(len(v) == len(keys) + len(cells) for v in arrays)
    kernel.build(work)
    vals = [one(0)]
    with get_context("fork").Pool(jobs) as pool:
        vals += pool.map(one, range(1, len(arrays[0])), chunksize=1)
    records = dict(zip(keys, vals[: len(keys)], strict=True))
    tail = vals[len(keys) :]
    assert len(tail) == 18
    base = np.min(tail[:6], axis=0).tolist()
    for n in range(2, 7):
        branches = [
            v[n]
            for v, (_, _, _, lo, hi) in zip(tail[7:], cells[7:], strict=True)
            if lo <= n <= hi
        ]
        assert branches
        base[n] = min(base[n], max(min(branches), tail[6][n]))
    for n in range(7, 10):
        base[n] = min(base[n], tail[6][n])
    records[1235] = base
    print("Minimum over the candidate graph cells", records[1235][2:], flush=True)
    return records


if __name__ == "__main__":
    if len(sys.argv) > 2:
        pack(Path(sys.argv[2]), Path(sys.argv[3]))
    with tempfile.TemporaryDirectory() as d:
        result = run(Path(d), int(sys.argv[1]))
        if len(sys.argv) > 4:
            Path(sys.argv[4]).write_text(
                "".join(
                    f"{i} " + " ".join(map(str, v)) + "\n" for i, v in result.items()
                )
            )
