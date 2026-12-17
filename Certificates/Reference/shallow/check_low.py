"""One common hull catalogue for zero and one missing contact."""

from pathlib import Path
from multiprocessing import get_context
from itertools import combinations
import lzma, sys, tempfile, time

BASE = Path(__file__).resolve().parent
PROJECT = BASE.parent
sys.path.insert(0, str(PROJECT / "matching"))
import kernel
from proof import np, I, J, graphs, labels, U
from twocheck import nonedge
from isolated_check import rounded_price

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def number_list():
    ids = list(map(int, (BASE / "hulls.txt").read_text().split()))
    assert (
        len(ids) == len(set(ids)) == 109 and 370 in ids and 870 in ids and 1235 in ids
    )
    return ids


def check_first_passes(scores):
    catalogue = words()
    assert len(set(catalogue)) == len(catalogue) == 4702
    assert scores.shape == (4702, 2) and scores.dtype == np.int64
    pending = set(number_list())
    active = {s.split()[0] for s in lzma.open(PROJECT / "high/reduced.xz", "rt")}
    assert len(active) == 3695 and active <= set(catalogue)
    checked = []
    for i, w in enumerate(catalogue):
        if w in active and i not in pending:
            assert min(scores[i]) > 0, (i, scores[i])
            checked.append(int(min(scores[i])))
    assert len(checked) == 3695 - len(pending)
    print(
        "PASS  Both low counts excluded on",
        len(checked),
        "hulls. Minimum millionths",
        min(checked),
        flush=True,
    )


def joint(g, fx, tol, pieces):
    # A single set of coefficients gives all 79 bounds.
    M = np.flatnonzero(g < 0)
    F, h, B, t = fx
    base, z, face, axis, ids, sg, out, n = kernel.parts(g, M, F, h, B, t, tol)
    u = U**2
    base = int((base * u).lower().floor().unique_fmpz()) + sum(map(int, out[:52]))
    assert len(M) == 78 and len(out) == 208
    delta = [0]
    for j, e in enumerate(M):
        assert face[2 * j] != face[2 * j + 1]
        assert all(ids[face[k], axis[k]] == e for k in [2 * j, 2 * j + 1])
        delta.append(
            sum(int(out[52 + k]) - int(out[face[k]]) for k in [2 * j, 2 * j + 1])
        )
    costs = nonedge(z, g, pieces)
    A = np.zeros((79, 28, 28), np.int64)
    A[:, I, J] = A[:, J, I] = g < 0
    ix = np.arange(1, 79)
    A[ix, I[M], J[M]] = A[ix, J[M], I[M]] = 0
    counts = np.minimum(3, (A @ A)[:, I[g >= 0], J[g >= 0]])
    pay = costs[counts, np.arange(300)].sum(1)
    return [
        ((base + v + (int(s) << 16)) * 10**9) // u
        for v, s in zip(delta, pay, strict=True)
    ]


def attempt(k):
    i, e = keys[k]
    g = labels(rows[i])
    fx = tuple(a[k] for a in arrays)
    if e == -2:
        return joint(g, fx, 4, 125)
    if e == -1:
        return [joint(g, fx, 1, 190)[0]]
    M = np.flatnonzero(g < 0)[[e]]
    return [rounded_price(g, M, *fx, 1, 190)]


def words():
    return [s.split()[0] for s in lzma.open(PROJECT / "residual/hulls.xz", "rt")]


def exemptions():
    # These cases have separate certificates in mixed, near and narrow.
    from edge import code

    sys.path.append(str(PROJECT))
    from remaining import oriented

    w = words()
    g = graphs()
    regular = (PROJECT / "maps/h6.txt").read_text().splitlines()
    assert all(g[i] == code(regular[r]) for i, r in [(370, 40), (1235, 221)])
    done = {(370, -1)} | {(1235, j) for j in range(-1, 78)}
    pairs = list(combinations(range(28), 2))
    with np.load(PROJECT / "near/one.npz", allow_pickle=False) as data:
        solved = {tuple(map(int, a[:2])) for a in data["keys"]}
    # near/one covers 13 classes, and narrow covers the last one.
    assert (370, 5) not in solved and len(solved) == 13
    solved.add((370, 5))
    assert pairs[5] == (0, 6)
    for i, e in solved:
        E = list(np.flatnonzero(labels(g[i]) < 0))
        assert e in E
        key = oriented(w[i], *pairs[e])
        for j, c in enumerate(E):
            if oriented(w[i], *pairs[c]) == key:
                done.add((i, j))
    return done


def run(jobs):
    global keys, arrays, rows
    start = time.monotonic()
    rows = graphs()
    need = {(i, j) for i in number_list() for j in range(-1, 78)}
    done = exemptions()
    assert all(0 <= i < len(rows) and -1 <= j < 78 for i, j in done)
    need -= done
    with np.load(BASE / "bounds.npz", allow_pickle=False) as z:
        a = z["keys"]
        arrays = [z[k] for k in ("F", "h", "B", "turn")]
    assert (
        all(len(b) == len(a) for b in arrays)
        and a.ndim == 2
        and a.shape[1] == 2
        and a.dtype == np.int32
    )
    keys = [tuple(map(int, z)) for z in a]
    assert all(0 <= i < len(rows) and -2 <= e < 78 for i, e in keys)
    print(
        "Required",
        len(need),
        "of",
        79 * 109,
        "positions. Trials",
        len(keys),
        flush=True,
    )
    with tempfile.TemporaryDirectory() as d:
        kernel.build(Path(d))
        attempt(0)
        results = {}
        with get_context("fork").Pool(jobs) as pool:
            for (i, e), v in zip(
                keys, pool.imap(attempt, range(len(keys)), chunksize=1), strict=True
            ):
                for a, b in zip(range(-1, 78) if e == -2 else [e], v, strict=True):
                    results[i, a] = max(results.get((i, a), b), b)
    assert need <= results.keys()
    failed = {k: results[k] for k in need if results[k] <= 0}
    assert not failed, failed
    print(
        "PASS  All required zero- and one-deletion positions. Least surplus in billionths",
        min(results[k] for k in need),
        "seconds",
        round(time.monotonic() - start, 1),
        flush=True,
    )


if __name__ == "__main__":
    run(int(sys.argv[1]))
