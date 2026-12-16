"""Small proof replay. No fitting or Plantri dependency."""

import os, sys, tempfile, subprocess
from pathlib import Path
from functools import lru_cache
import numpy as np
from flint import fmpq as Q, arb, ctx
from fast import (
    HERE,
    setup,
    U,
    A,
    S,
    E,
    I,
    J,
    N,
    P,
    types,
    require,
    certify,
    end,
    tab,
    interval_table,
)
from check_exclusions import graphs

_A = [
    4,
    11,
    27,
    3,
    23,
    20,
    14,
    18,
    2,
    26,
    10,
    19,
    13,
    7,
    0,
    16,
    12,
    22,
    5,
    15,
    17,
    8,
    24,
    9,
    6,
    21,
    1,
    25,
]
_B = [
    16,
    0,
    14,
    18,
    12,
    9,
    24,
    7,
    20,
    4,
    11,
    2,
    22,
    6,
    25,
    8,
    13,
    23,
    3,
    27,
    26,
    5,
    21,
    1,
    17,
    19,
    10,
    15,
]
_C = [
    0,
    7,
    20,
    16,
    9,
    24,
    8,
    13,
    23,
    4,
    14,
    18,
    12,
    6,
    25,
    1,
    17,
    19,
    3,
    27,
    11,
    2,
    22,
    21,
    15,
    10,
    26,
    5,
]
PERMS = {37: _B, 40: _B, 152: _C, 221: _A, 264: _A}
F1 = ((0, 9), (16, 24))
FLIPS = {
    37: [F1, ((1, 15), (17, 21))],
    40: [F1],
    152: [((0, 14), (16, 20)), ((2, 12), (18, 22))],
    221: [],
    264: [F1, ((3, 10), (19, 27))],
}
PAIR_STAGES = [(8, 8, 16), (11, 12, 48), (15, 16, 108)]
ANGLE_STAGES = [(15, 16), (20, 22)]
CORNER = Q(5768, 10000)


@lru_cache(None)
def table(k, pieces, d):
    require(k in (-1, 0, 1, 2, 3))
    if k < 0:
        lo, hi = CORNER, end
    else:
        lo = Q(-1) if not k else 2 * k * CORNER**2 / (1 + (k - 1) * end) - 1
        hi = 1 - Q(114 if k == 0 else 90, 100) ** 2 / 2
    return interval_table(lo, hi, pieces, d)


def pair(i, F, d, r, m):
    require(F.shape == (N, d, r) and F.dtype == np.int32)
    V = 2**17
    X = F.astype(np.int64).transpose(1, 2, 0)
    require(int(abs(X).max()) <= 4 * V)
    M = X.transpose(0, 2, 1) @ X
    z = np.vstack([np.full(len(I), V**2, dtype=np.int64), -2 * M[:, I, J]]).T.copy()
    require(int(np.abs(z).sum(1).max()) * 2 * tab < 2**63)
    labels = np.minimum(3, types(i))
    total = -int((X * X).sum()) * tab
    for k in set(map(int, labels)):
        w = z[labels == k]
        v = w @ table(k, m, d)
        total += sum(map(int, v.min(1))) + int(np.minimum(w, 0).sum())
    return Q(total, tab * V**2) - E


def cover(work):
    exe = Path(work) / "cover"
    subprocess.run(
        [
            os.environ.get("CXX", "g++"),
            "-O3",
            "-march=native",
            "-std=c++20",
            HERE / "cover.cpp",
            "-o",
            exe,
        ],
        check=True,
    )
    subprocess.run([exe, HERE / "h6.txt"], check=True)


def centers():
    sys.path.insert(0, str(HERE.parent / "local"))
    from candidate import candidate, dot

    x = candidate()
    den = 10**12
    ref = {}
    base = {(int(i), int(j)) for i, j in zip(I, J) if dot(x[i], x[j]) > arb(CORNER)}
    require(len(base) == 78)
    for i, perm in PERMS.items():
        require(sorted(perm) == list(range(28)))
        d = [dot(x[perm[a]], x[perm[b]]) for a, b in zip(I, J)]
        z = [int((t * den).floor().unique_fmpz()) for t in d]
        require(all(abs(t - arb(v) / den) < arb("1e-11") for t, v in zip(d, z)))
        current = {
            tuple(sorted((perm[a], perm[b])))
            for a, b, k in zip(I, J, types(i))
            if k < 0
        }
        require(base - current == {e for e, f in FLIPS[i]})
        require(current - base == {f for e, f in FLIPS[i]})
        for (u, v), (a, b) in FLIPS[i]:
            require(
                all(
                    tuple(sorted((r, t))) in base & current
                    for r in (u, v)
                    for t in (a, b)
                )
            )
        ref[i] = z
    ctx.prec = 96
    return ref, den


def row(task):
    i, F, h, B, tol = task
    require(certify(lib, i, F, h, B, {}, tol * U * U // 10**6, 80, width=920) > 0)
    return i


def replay(work, workers=1):
    global lib
    cover(work)
    book = np.load(HERE / "factors.npz", allow_pickle=False)
    require(len(graphs) == 437)
    left = set(range(len(graphs)))
    for d, r, m in PAIR_STAGES:
        margin = []
        for i, F in zip(book[f"p{d}"], book[f"F{d}"], strict=True):
            i = int(i)
            left.remove(i)
            surplus = pair(i, F, d, r, m)
            require(surplus > 0)
            margin.append(surplus)
        print(
            "degree",
            d,
            "excluded",
            len(margin),
            "minimum surplus x 10^9",
            int((min(margin) * 10**9).floor()),
            flush=True,
        )
    lib = setup(work)
    todo = []
    for d, r in ANGLE_STAGES:
        for i, F, h, B, t in zip(*(book[f"{p}{d}"] for p in "afhbt"), strict=True):
            i = int(i)
            left.remove(i)
            require(F.shape == (d, r, N))
            require(1 <= int(t) <= 1000)
            todo.append((i, F, h, B, int(t)))
    require(1 <= workers <= 4)
    if workers == 1:
        checked = list(map(row, todo))
    else:
        import multiprocessing

        with multiprocessing.get_context("fork").Pool(workers) as pool:
            checked = pool.map(row, todo, chunksize=1)
    require(len(checked) == len(todo))
    require(left == set(PERMS))
    print("PASS  Width 0.92, graph IDs", sorted(left), flush=True)
    finish(book, lib)


def finish(book, lib):
    ref, den = centers()
    left = set(PERMS)
    for i in sorted(left):
        F, h, B = [book[f"{p}G{i}"] for p in "fhb"]
        margin = certify(
            lib,
            i,
            F,
            h,
            B,
            {},
            int(0.000006 * U * U),
            100,
            width=920,
            penalty=(Q(12, 1000), ref[i], den),
        )
        radius = Q({37: 63, 40: 64, 152: 83, 221: 65, 264: 60}[i], 10)
        require(margin + Q(12, 1000) * (radius - Q(1, 10**7)) > 0)
        print("PASS  Width 0.92, graph", i, "G_X <", float(arb(radius)), flush=True)
    for i in [37, 152, 264]:
        F, h, B = [book[f"{p}z{i}"] for p in "fhb"]
        tol = 1 if i == 152 else 40
        require(
            certify(
                lib,
                i,
                F,
                h,
                B,
                {},
                tol * U * U // 10**6,
                176 if i == 152 else 100,
                width=900,
            )
            > 0
        )
        left.remove(i)
    print("PASS  Width 0.90, graph IDs", sorted(left), flush=True)
    F, h, B = [book[f"{p}short40"] for p in "fhb"]
    require(certify(lib, 40, F, h, B, {}, int(0.0001 * U * U), 80, width=870) > 0)
    left.remove(40)
    require(left == {221})
    margin = certify(
        lib,
        221,
        book["fG"],
        book["hG"],
        book["bG"],
        {},
        int(0.000002 * U * U),
        128,
        penalty=(Q(15, 1000), ref[221], den),
    )
    require(margin + Q(15, 1000) * (Q(2285, 1000) - Q(1, 10**7)) > 0)
    print("PASS  Width 0.87, graph ID 221, G_X < 2.285", flush=True)
    F, h, B = [book[f"{p}850"] for p in "fhb"]
    margin = certify(
        lib,
        221,
        F,
        h,
        B,
        {},
        int(0.000002 * U * U),
        128,
        width=850,
        penalty=(Q(15, 1000), ref[221], den),
    )
    require(margin + Q(15, 1000) * (Q(1273, 1000) - Q(1, 10**7)) > 0)
    print("PASS  Width 0.85, graph ID 221, G_X < 1.273", flush=True)
    for i, width, k, n in COUNT_TESTS:
        F, h, B = [book[f"{p}C{i}-{width}"] for p in "fhb"]
        pen = (Q(15, 1000), ref[i], den) if i == 221 else None
        margin = certify(
            lib,
            i,
            F,
            h,
            B,
            {},
            int(0.000003 * U * U),
            100,
            width=width,
            penalty=pen,
            price=k,
        )
        bonus = Q(15, 1000) * (Q(133, 100) - Q(1, 10**7)) if pen else 0
        require(margin + bonus > Q(k * (n - 1), 10000))
        print(
            "PASS  Width",
            width,
            "graph",
            i,
            "noncandidate needs at least",
            n,
            "edges longer than 0.815",
            flush=True,
        )


COUNT_TESTS = [
    (221, 870, 35, 5),
    (221, 920, 150, 2),
    (40, 900, 60, 4),
    (40, 920, 100, 3),
    (37, 920, 100, 5),
    (152, 920, 100, 3),
    (264, 920, 100, 4),
]

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    with tempfile.TemporaryDirectory() as work:
        replay(work, int(sys.argv[1]) if len(sys.argv) > 1 else 1)
