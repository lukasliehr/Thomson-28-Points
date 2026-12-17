"""Recompute the final inequalities directly from their integer witnesses.

Only data files are shared with Reference. This independent audit is optional.
"""

from pathlib import Path
from math import comb, isqrt
from itertools import combinations
from functools import cache
from multiprocessing import get_context
from concurrent.futures import ProcessPoolExecutor
from time import monotonic
import argparse, ctypes, os, lzma, subprocess, tempfile
import numpy as np
from flint import fmpq as Q, fmpq_poly as Poly, fmpq_mat as Matrix, arb, ctx

if not __debug__:
    raise RuntimeError("Enable assertions.")
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent / "Reference"
ctx.prec = 128
D = 8192
UNIT = 1 << 36
PIECES = 448
PAIRS = list(combinations(range(28), 2))
P = Poly([0, 1])
LEG = [Poly([1]), P]
for l in range(1, 24):
    LEG.append(((2 * l + 1) * P * LEG[-1] - l * LEG[-2]) / (l + 1))


@cache
def transform(n):
    return Matrix(
        [
            [Q(comb(k, i), comb(n, i)) if i <= k else 0 for i in range(n + 1)]
            for k in range(n + 1)
        ]
    )


def bernstein(polys, degree, x):
    rows = []
    for f in polys:
        g = f(x)
        assert g.degree() <= degree
        rows.append([g[i] for i in range(degree + 1)])
    return (transform(degree) * Matrix(rows).transpose()).tolist()


def floor36(x):
    return int((x * UNIT).floor())


def outside(k):
    # Work in inner products. The cubic Taylor polynomial of the reciprocal
    # distance is a lower bound since the fourth derivative is positive.
    a, b = Q(595, 1000), Q(842078, 1000000)
    low = 2 * k * a * a / (1 + (k - 1) * b) - 1 if k else Q(-1)
    high = 1 - Q([1160, 970, 903, 903][k], 1000) ** 2 / 2
    step = (high - low) / PIECES
    rows = []
    for j in range(PIECES):
        m = low + (j + Q(1, 2)) * step
        assert step < (1 - m) / 20
        s = (P - m) / (1 - m)
        c = Q(isqrt(int((2**128 / (2 - 2 * m)).floor())), 2**64)
        assert c * c * (2 - 2 * m) <= 1
        g = c * (1 + s / 2 + 3 * s**2 / 8 + 5 * s**3 / 16)
        for row in bernstein([g] + LEG[1:], 24, low + (j + P) * step):
            rows.append([floor36(v) for v in row])
    return rows


def edge_data(tag):
    a, w = [(560, 340), (900, 178)][tag]
    f = [g(1 - P**2 / 2) for g in LEG[1:]]
    v = P - Q(725, 1000)
    f.extend([v, 6 * v**2])

    def chord(u):
        return (a + w * u) / 1000

    values = []
    for i in range(D + 1):
        r = chord(Q(i, D))
        den = 2 * (1000 * D) ** 2
        t = den - (a * D + w * i) ** 2
        values.append(
            [a * D + w * i, t, isqrt(den * den - t * t), floor36(1 / (2 * r))]
            + [floor36(g(r)) for g in f]
        )
    checks = []
    # r^3 times each second derivative. A positive Bernstein coefficient
    # of r^3 is the denominator used for the corresponding bound.
    diff = [Poly([1])] + [P**3 * g.derivative().derivative() for g in f]
    for j in range(12):
        for den, *z in bernstein([P**3] + diff, 49, chord((j + P) / 12)):
            assert den > 0
            checks.append([floor36(v / den) for v in z])
    return values, checks


def tables():
    t0 = monotonic()
    t = [edge_data(tag) for tag in range(2)]
    grid = np.array([v[0] for v in t], np.int64)
    curvature = np.array([v[1] for v in t], np.int64)
    assert grid.shape == (2, D + 1, 30) and 0 < grid.min(axis=(0, 1))[0]
    assert curvature.shape == (2, 600, 27)
    assert (
        abs(grid.astype(object)).max() < 2**48
        and abs(curvature.astype(object)).max() < 2**60
    )
    m = 1 << 18
    cosine = np.fromiter(
        (
            int(((arb(i) / m).acos() * UNIT).lower().floor().unique_fmpz())
            for i in range(-m, m + 1)
        ),
        np.int64,
    )
    print("Chord and angle tables", round(monotonic() - t0, 1), flush=True)
    nonedge = np.array([outside(k) for k in range(4)], np.int64)
    assert (
        nonedge.shape == (4, 25 * PIECES, 25)
        and abs(nonedge.astype(object)).max() < 3 * UNIT
    )
    print("Nonedge tables", round(monotonic() - t0, 1), flush=True)
    return grid, curvature, cosine, nonedge


@cache
def mesh(index):
    rows = words[index].split(",")
    assert len(rows) == 28
    adj = [set(ord(c) - 97 for c in r) for r in rows]
    assert all(
        len(adj[i]) == len(rows[i]) and i not in adj[i] and adj[i] <= set(range(28))
        for i in range(28)
    )
    assert all((i in adj[j]) == (j in adj[i]) for i, j in PAIRS)
    edges = [e for e, (i, j) in enumerate(PAIRS) if i in adj[j]]
    faces = []
    used = set()
    for a, b, c in combinations(range(28), 3):
        if b not in adj[a] or c not in adj[b] or a not in adj[c]:
            continue
        row = [a, b, c]
        for pair in [(b, c), (a, c), (a, b)]:
            e = PAIRS.index(pair)
            row.extend([e, -1 if e in used else 1])
            used.add(e)
        faces.append(row)
    assert len(edges) == 78 and used == set(edges) and len(faces) == 52
    for e in edges:
        assert sorted(
            f[4 + 2 * i] for f in faces for i in range(3) if f[3 + 2 * i] == e
        ) == [-1, 1]
    return edges, np.array(faces, np.int64)


def spline_domains():
    links = (ROOT / "transport.txt").read_text().splitlines()[1:]
    head, *rows = [
        s.split() for s in (ROOT / "finish/boxes.txt").read_text().splitlines()
    ]
    assert len(rows) == 165
    edges, _ = mesh(1235)
    for k, (g, _, *bits) in enumerate(rows):
        j = int(g)
        row, num, flips, *p = links[j].split()
        p = list(map(int, p))
        assert int(row) == j and sorted(p) == list(range(28))
        deleted = []
        limits = {}
        for e, v in zip(head[2:], bits, strict=True):
            i = PAIRS.index(tuple(sorted(p.index(int(t)) for t in e.split("-"))))
            assert i in edges and i not in limits and i not in deleted
            if v == "M":
                deleted.append(i)
            else:
                assert v in ["0", "1"]
                limits[i] = (0, 3 * D // 4) if v == "0" else (3 * D // 4, D)
        assert (
            sorted(edges.index(i) for i in deleted)
            == [[2, 31], [2, 45], [2, 31, 67]][j]
        )
        yield k, 1235, deleted, limits


def ordinary_domains():
    for k, key in enumerate(data["keys"]):
        hull, n, *rest = map(int, key)
        edges, _ = mesh(hull)
        marks = [edges[t] for t in rest[:n]]
        assert len(set(marks)) == n and 2 <= n <= 4
        limits = {}
        for token in rest[4:]:
            if token == 0:
                continue
            u, e = divmod(abs(token) - 1, 378)
            assert e in edges
            cut = 4 * ([1536, 1792][u] if u < 2 else u - 2)
            a, b = limits.get(e, (0, D))
            assert a < cut < b
            limits[e] = (a, cut) if token < 0 else (cut, b)
        yield k, hull, marks, limits


def price(task):
    k, hull, marks, limits = task
    edges, faces = mesh(hull)
    adj = [set() for _ in range(28)]
    for e in set(edges) - set(marks):
        a, b = PAIRS[e]
        adj[a].add(b)
        adj[b].add(a)
    domains = []
    for e, (a, b) in enumerate(PAIRS):
        code = (
            (-2 if e in marks else -1) if e in edges else min(3, len(adj[a] & adj[b]))
        )
        domains.append([code, *limits.get(e, (0, D))])
    f, h, B = [data[s][k] for s in ["F", "h", "B"]]
    assert (
        f.shape == (24, 26, 28)
        and f.dtype == np.int32
        and abs(f.astype(np.int64)).max() < 2**21
    )
    assert h.shape == (28,) and B.shape == (4, 378)
    grams = np.array([y.T @ y for y in f.astype(np.int64)], np.int64)
    z = np.ascontiguousarray([grams[:, i, j] for i, j in PAIRS])
    const = -Q(310491543, 1000000) - Q(sum(int(v.trace()) for v in grams), 2**42)
    base = arb(const) + arb.pi() * sum(map(int, h)) / 2**27
    if mode == "spline":
        w, A = data["turn"][k], data["extra"][k]
        assert w.shape == A.shape == (378, 9)
    else:
        w, A = data["turns"][k], np.zeros((378, 9), np.int64)
        assert w.shape == (378,)
    out = np.zeros(3, np.int64)
    arrays = (*precomputed, np.array(domains, np.int64), faces, z, h, B, w, A, out)
    assert all(v.dtype == np.int64 and v.flags.c_contiguous for v in arrays)
    native.verify(
        *(ctypes.c_void_p(v.ctypes.data) for v in arrays), int(mode == "spline"), PIECES
    )
    bound = int(
        ((base + Q(int(out[0]) + int(out[1]), UNIT)) * 10**9)
        .lower()
        .floor()
        .unique_fmpz()
    )
    return k, bound, int(out[2])


def load(key):
    if key == "spline":
        path = ROOT / "closure/spline.npz"
        ids = None
    else:
        path = ROOT / "shallow/reduced.npz"
        ids = None
        if not path.exists():
            path = ROOT / "finish/leaves.npz"
            ids = list(map(int, (ROOT / "shallow/leaf-ids.txt").read_text().split()))
    with np.load(path, allow_pickle=False) as archive:
        return {
            k: np.ascontiguousarray(archive[k] if ids is None else archive[k][ids])
            for k in archive.files
        }


def run(jobs, stages, limit, write):
    global native, precomputed, data, words, mode
    start = monotonic()
    words = [s.split()[0] for s in lzma.open(ROOT / "residual/hulls.xz", "rt")]
    with tempfile.TemporaryDirectory() as d:
        path = Path(d) / "independent.so"
        subprocess.run(
            [
                os.environ.get("CXX", "g++"),
                "-O3",
                "-std=c++20",
                "-fPIC",
                "-shared",
                HERE / "bound.cpp",
                "-o",
                path,
            ],
            check=True,
        )
        native = ctypes.CDLL(str(path))
        native.verify.argtypes = [ctypes.c_void_p] * 12 + [ctypes.c_int] * 2
        native.verify.restype = None
        precomputed = tables()
        for mode in stages:
            data = load(mode)
            tasks = list(spline_domains() if mode == "spline" else ordinary_domains())
            assert len(tasks) == (165 if mode == "spline" else 2254)
            assert all(len(v) == len(tasks) for v in data.values())
            answers = []
            with ProcessPoolExecutor(
                max_workers=jobs, mp_context=get_context("fork")
            ) as pool:
                for k, v, count in pool.map(price, tasks[:limit], chunksize=1):
                    answers.append((v, k))
                    if v <= 0 or (k + 1) % 50 == 0 or k == 0:
                        print(
                            mode, k, v, count, round(monotonic() - start, 1), flush=True
                        )
            print(
                mode,
                len(answers),
                "least billionths and index",
                min(answers),
                "positive",
                sum(x > 0 for x, k in answers),
                flush=True,
            )
            assert min(answers)[0] > 0
            if limit is None:
                rows = "case billionths_above_U\n" + "".join(
                    f"{k} {v}\n" for v, k in answers
                )
                ledger = HERE / (mode + ".txt")
                if write:
                    ledger.write_text(rows)
                assert ledger.read_text() == rows
                print("Verified", ledger.name, flush=True)
        print(
            "PASS",
            "Sample only" if limit else "All requested inequalities",
            round(monotonic() - start, 1),
            "seconds",
        )


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--jobs", type=int, default=3)
    ap.add_argument("--stage", choices=["spline", "ordinary", "both"], default="both")
    ap.add_argument("--limit", type=int)
    ap.add_argument(
        "--write",
        action="store_true",
        help="Regenerate score ledgers only after all selected inequalities have passed.",
    )
    args = ap.parse_args()
    assert 1 <= args.jobs <= 32 and (args.limit is None or args.limit > 0)
    run(
        args.jobs,
        ["spline", "ordinary"] if args.stage == "both" else [args.stage],
        args.limit,
        args.write,
    )
