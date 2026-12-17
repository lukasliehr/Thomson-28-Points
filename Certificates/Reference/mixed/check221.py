"""Check the closed chord windows and Gram bounds on regular row 221."""

from pathlib import Path
import tempfile, sys
from multiprocessing import get_context
from masks import ROOT, PERMS, np, I, J, types, require, edges, elist, perms, actions
from fast import D, U, A, S, Q, setup, certify
from replay import centers

GRAM = Q(2468, 1000)


def cover(patterns):
    E = elist()
    edge_set = {
        tuple(sorted((PERMS[221][i], PERMS[221][j])))
        for i, j, z in zip(I, J, types(221), strict=True)
        if z < 0
    }
    require(
        len(E) == 12 and len(edge_set) == 78 and len(set(patterns)) == len(patterns)
    )
    for pat in patterns:
        require(len(pat) == 12 and set(pat) <= {"0", "1", "x"})
    transforms = actions()
    require(len(transforms) > 0)
    for p, q in zip(perms(), transforms, strict=True):
        require(sorted(p) == list(range(28)) and sorted(q) == list(range(12)))
        require({tuple(sorted((p[i], p[j]))) for i, j in edge_set} == edge_set)
        for k, (i, j) in enumerate(edges):
            require(set(edges[q[k]]) == {p[i], p[j]})
    covered = set()
    for pat in patterns:
        # Either choice at equality is allowed. Check the image labels directly.
        for q in transforms:
            initial = sum(1 << k for k in range(12) if pat[q[k]] == "1")
            vals = [initial]
            for k in range(12):
                if pat[q[k]] == "x":
                    vals += [m + (1 << k) for m in vals]
            covered.update(vals)
    require(covered == set(range(4096)))
    print(
        "PASS  All 4096 assignments covered by",
        len(patterns),
        "patterns and checked graph automorphisms.",
        flush=True,
    )


def windows(pattern):
    return {
        i: ((0, (270 * D + 339) // 340) if c == "0" else (270 * D // 340, D))
        for i, c in zip(elist(), pattern, strict=True)
        if c != "x"
    }


def prepare(t):
    global ref, den, lib
    ref, den = centers()
    lib = setup(t)


def check(task):
    pattern, F, h, B, m = task
    mu = Q(int(m), 1000)
    f = certify(
        lib,
        221,
        F,
        h,
        B,
        windows(pattern),
        3 * U * U // 10**6,
        136,
        width=900,
        penalty=(mu, ref[221], den),
        crossing=True,
    )
    b = -f / mu + Q(1, 10**7)
    print("pattern", pattern, "G bound", float(b), flush=True)
    return b


def strict(task):
    b = check(task)
    require(b < GRAM)
    return float(b)


def main(jobs=1):
    if not __debug__:
        raise SystemExit("Run without -O")
    require(1 <= jobs <= 3)
    with (
        tempfile.TemporaryDirectory() as work,
        np.load(ROOT / "regular.npz", allow_pickle=False) as data,
    ):
        patterns = data["patterns"].tolist()
        cover(patterns)
        prepare(work)
        tasks = list(zip(patterns, *(data[c] for c in "FhBm"), strict=True))
        if jobs == 1:
            upper = list(map(strict, tasks))
        else:
            with get_context("fork").Pool(jobs) as pool:
                upper = pool.map(strict, tasks, chunksize=1)
    print("PASS  Regular row 221, maximum Gram bound", max(upper), flush=True)


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
