"""Use the actual contact graph for every surviving pair of deleted edges."""

from proof import *
from twocuts import targets
import kernel, tempfile, lzma
from multiprocessing import get_context
from collections import Counter


def nonedge(z, g, pieces):
    # Lower prices in units 2^-40 for the four possible contact codegrees.
    W = z[g >= 0]
    assert len(W) == 300 and S == 2**21 and tab == 2**25
    C = W // 1024
    assert int(np.max(np.abs(C).sum(1))) * (2 * tab + 1) < 2**63
    offset = ((W % 1024).sum(1) + 1) // 2
    a = 1 - Q(900, 1000) ** 2 / 2
    b = 1 - Q(562, 1000) ** 2 / 2
    out = []
    for k in range(4):
        lo = Q(-1) if not k else 2 * k * a * a / (1 + (k - 1) * b) - 1
        hi = 1 - Q(1160 if k == 0 else 970 if k == 1 else 903, 1000) ** 2 / 2
        B = interval_table(lo, hi, pieces, z.shape[1] - 1)
        assert B.dtype == np.int64 and np.max(np.abs(B)) <= 2 * tab
        v = ((C @ B).min(1) + np.minimum(C, 0).sum(1)) // (1 << 17) - offset
        assert int(np.max(np.abs(v))) < 2**53
        out.append(v)
    return np.stack(out)


def one(i, slot=None, group=None):
    g = labels(rows[i])
    marks = np.flatnonzero(g < 0)
    x = np.load(
        folder / level / f"b{i if slot is None else slot}.npy", allow_pickle=False
    )
    pairs = wanted[i] if group is None else group
    return [
        pair
        for pair, v in zip(
            pairs,
            scores(
                g,
                x,
                pairs,
                1 if level != "pair" else 4,
                180 if level != "pair" else 150,
            ),
            strict=True,
        )
        if v <= 0
    ]


def scores(g, x, pairs, tol, pieces):
    marks = np.flatnonzero(g < 0)
    assert x.shape == (28 * 24 * 26 + 28 + 6 * 378 + 2,) and np.max(np.abs(x)) < 10
    F, h, B, _, _ = round_trial(np.r_[x[:-380], x[-2:]], 24, 26)
    t = np.rint(np.minimum(2.0, (np.sqrt(0.5) + 1.8 * x[-380:-2]) ** 2) * 16384).astype(
        np.int64
    )
    base, z, face, axis, ids, sg, out, n = kernel.parts(g, marks, F, h, B, t, tol)
    prices = nonedge(z, g, pieces)
    assert len(marks) == 78 and len(out) == 208
    base = int((base * U**2).lower().floor().unique_fmpz()) + sum(map(int, out[:52]))
    delta = []
    for j, e in enumerate(marks):
        assert all(ids[face[k], axis[k]] == e for k in [2 * j, 2 * j + 1])
        delta.append(
            sum(int(out[52 + k]) - int(out[face[k]]) for k in [2 * j, 2 * j + 1])
        )
    result = []
    adj = np.zeros((28, 28), np.int8)
    adj[I, J] = adj[J, I] = g < 0
    for start in range(0, len(pairs), 256):
        block = pairs[start : start + 256]
        H = np.tile(adj, (len(block), 1, 1))
        m = np.arange(len(block))
        for side in range(2):
            c = marks[np.asarray(block)[:, side]]
            H[m, I[c], J[c]] = H[m, J[c], I[c]] = 0
        count = np.minimum(3, (H @ H)[:, I[g >= 0], J[g >= 0]])
        assert np.min(count) >= 0
        pay = prices[count, np.arange(300)].sum(1)
        for (u, v), pr in zip(block, pay, strict=True):
            assert (
                len({face[2 * u], face[2 * u + 1], face[2 * v], face[2 * v + 1]}) == 4
            )
            result.append(base + delta[u] + delta[v] + (int(pr) << 16))
    return result


def verify(dest, jobs, write=False, paired=False):
    global rows, wanted, folder, level
    from paired import inputs

    level = "paired" if paired else "pair"
    folder = dest
    rows = graphs()
    wanted = inputs() if paired else targets()
    start = time.monotonic()
    with tempfile.TemporaryDirectory() as d:
        kernel.build(Path(d))
        one(next(iter(wanted)))
        with get_context("fork").Pool(jobs) as pool:
            outs = pool.map(one, list(wanted), chunksize=1)
    left = {i: v for i, v in zip(wanted, outs, strict=True) if v}
    print(
        "Hulls",
        len(left),
        "positions",
        sum(map(len, left.values())),
        "degrees",
        sorted(Counter((rows[i].count("E"), rows[i].count("H")) for i in left).items()),
        "seconds",
        round(time.monotonic() - start, 1),
        flush=True,
    )
    file = HERE / ("end.xz" if paired else "two.xz")
    data = "".join(
        f"{i} " + " ".join(str(78 * a + b) for a, b in v) + "\n"
        for i, v in left.items()
    ).encode()
    if write:
        file.write_bytes(lzma.compress(data))
    assert data == lzma.decompress(file.read_bytes())
    print("PASS  All remaining pairs of quadrilateral diagonals covered.", flush=True)


if __name__ == "__main__":
    verify(
        Path(sys.argv[1]),
        int(sys.argv[2]),
        "--write" in sys.argv,
        "--paired" in sys.argv,
    )
