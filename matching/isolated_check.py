"""One exact contact graph at a time in the final two-quadrilateral list."""

from proof import *
from isolate import focus
from collections import Counter
import kernel, tempfile, lzma
from multiprocessing import get_context


def one(k):
    i, e, pairs = items[k]
    graph = labels(rows[i])
    marks = np.flatnonzero(graph < 0)[list(pairs[0])]
    path = folder / f"b{k}.npy"
    if watch:
        for _ in range(1200):
            if path.exists() and path.stat().st_size > 8 * (
                28 * 24 * 26 + 28 + 6 * 378 + 2
            ):
                break
            time.sleep(1)
    x = np.load(path, allow_pickle=False)
    assert x.shape == (28 * 24 * 26 + 28 + 6 * 378 + 2,) and np.max(np.abs(x)) < 10
    return price(
        graph,
        marks,
        x,
        1 if folder.name == "polish" else 4,
        214 if folder.name == "polish" else 144,
    )


def price(graph, marks, x, tol, pieces, windows=None):
    F, h, B, _, _ = round_trial(np.r_[x[:-380], x[-2:]], 24, 26)
    turns = np.rint(
        np.minimum(2.0, (np.sqrt(0.5) + 1.8 * x[-380:-2]) ** 2) * 16384
    ).astype(np.int64)
    return rounded_price(graph, marks, F, h, B, turns, tol, pieces, windows)


def rounded_price(
    graph, marks, F, h, B, turns, tol, pieces, windows=None, transfers=None
):
    base, z, face, axis, ids, sg, out, n = kernel.parts(
        graph, marks, F, h, B, turns, tol, windows, transfers
    )
    assert 1 <= len(marks) <= 4
    assert len(set(map(int, face))) == 2 * len(marks) and len(out) == 52 + 2 * len(
        marks
    )
    total = sum(map(int, out)) - sum(int(out[f]) for f in face)
    adj = np.zeros((28, 28), np.int64)
    adj[I, J] = adj[J, I] = graph < 0
    adj[I[marks], J[marks]] = adj[J[marks], I[marks]] = 0
    assert adj.sum() == 156 - 2 * len(marks)
    common = np.minimum(3, (adj @ adj)[I, J])
    a, b = 1 - Q(900, 1000) ** 2 / 2, 1 - Q(562, 1000) ** 2 / 2
    for j in range(4):
        sel = (graph >= 0) & (common == j)
        if not sel.any():
            continue
        lo = Q(-1) if j == 0 else 2 * j * a * a / (1 + (j - 1) * b) - 1
        hi = 1 - Q(1160 if j == 0 else 970 if j == 1 else 903, 1000) ** 2 / 2
        W = z[sel]
        C = W // 1024
        assert int(np.max(np.abs(C).sum(1))) * (2 * tab + 1) < 2**63
        offset = ((W % 1024).sum(1) + 1) // 2
        table = interval_table(lo, hi, pieces, z.shape[1] - 1)
        assert np.max(np.abs(table)) <= 2 * tab and table.shape[1] <= 16384
        v = np.empty(len(C), np.int64)
        aa, tt, ptr = batch.pointers(C, table, v)
        batch.lib.columns(aa, tt, len(C), C.shape[1], table.shape[1], ptr)
        total += (
            sum(map(int, (v + np.minimum(C, 0).sum(1)) // (1 << 17) - offset)) << 16
        )
    return int(((base + Q(total, U**2)) * 10**9).lower().floor().unique_fmpz())


def check(dest, jobs, write=False, pending=False):
    global items, rows, folder, watch
    watch = pending
    items, groups = focus()
    rows = graphs()
    folder = dest / "isolate"
    print(
        "Representatives", len(items), "actual pairs", sum(map(len, groups)), flush=True
    )
    t = time.monotonic()
    keep = []
    with tempfile.TemporaryDirectory() as d:
        kernel.build(Path(d))
        one(0)
        with get_context("fork").Pool(jobs) as pool:
            for k, v in enumerate(pool.imap(one, range(len(items)), chunksize=2)):
                if v <= 0:
                    keep.append(k)
                if (k + 1) % 200 == 0:
                    print(k + 1, len(keep), round(time.monotonic() - t, 1), flush=True)
    by = Counter(items[k][0] for k in keep)
    print(
        "Hulls",
        len(by),
        "pairs",
        sum(len(groups[k]) for k in keep),
        "representatives",
        len(keep),
        "by hull",
        sorted(by.items()),
        flush=True,
    )
    out = "hull a b multiplicity\n"
    for k in keep:
        i, _, pair = items[k]
        u, v = pair[0]
        out += f"{i} {u} {v} {len(groups[k])}\n"
    path = HERE / "duos.txt"
    if write:
        path.write_text(out)
    assert path.read_text() == out
    print(
        "PASS  All remaining pairs represented in duos.txt.",
        round(time.monotonic() - t, 1),
        "seconds",
        flush=True,
    )


if __name__ == "__main__":
    check(
        Path(sys.argv[1]), int(sys.argv[2]), "--write" in sys.argv, "--wait" in sys.argv
    )
