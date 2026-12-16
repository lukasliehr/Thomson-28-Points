"""Successive upper cuts in the seven tetrahedral edge orbits."""

from pathlib import Path
import tempfile, sys
import numpy as np
from peel import (
    HERE,
    S,
    A,
    U,
    Q,
    D,
    REPS,
    I,
    J,
    PERMS,
    centers,
    position,
    candidate,
    orbits,
    setup,
    certify,
    require,
    types,
)
from modes import dot, SIGNS


def pack(work):
    data = {}
    for name in ["cap870-12", "end870-15", "end860-15", "end857-15"]:
        src = np.load(work / f"{name}-221.npz")
        for k, scale, dt in [
            ("F", S, np.int32),
            ("h", A, np.int64),
            ("B", A, np.int64),
        ]:
            data[k + name] = np.rint(src[k] * scale).astype(dt)
    np.savez_compressed(HERE / "newcut.npz", **data)


def run():
    x = candidate()
    edges = orbits(x)
    orb = [set() for _ in range(7)]
    for k in range(3):
        for s in SIGNS:
            y = [[s[a] * p[a - k] for a in range(3)] for p in x]
            perm = [next(i for i, p in enumerate(x) if dot(p, z) > 0.999) for z in y]
            require(sorted(perm) == list(range(28)))
            for t, (i, j) in enumerate(REPS):
                orb[t].add(position((perm[i], perm[j])))
    require(set.union(*orb) == {i for i, v in enumerate(types(221)) if v < 0})
    require(sum(map(len, orb)) == 78)
    ref, den = centers()
    with (
        tempfile.TemporaryDirectory() as work,
        np.load(HERE / "newcut.npz", allow_pickle=False) as data,
    ):
        lib = setup(work)

        def price(oid, cut, width, mu, tag, bound):
            windows = {
                e: (0, ((815 - 560) * D + width - 561) // (width - 560))
                for group in orb[:oid]
                for e in group
            }
            require(len(windows) == (54 if oid == 5 else 66))
            edge = position(REPS[oid])
            require(edge not in windows)
            windows[edge] = ((cut - 560) * D // (width - 560), D)
            f, h, b = [data[k + tag] for k in "FhB"]
            m = Q(mu, 1000)
            v = certify(
                lib,
                221,
                f,
                h,
                b,
                windows,
                2 * U * U // 10**6,
                176,
                width=width,
                penalty=(m, ref[221], den),
                crossing=True,
            )
            print(
                "orbit",
                oid,
                "chord cap",
                width,
                "upper G",
                float(-v / m + Q(1, 10**7)),
                flush=True,
            )
            return v + m * (Q(bound, 1000) - Q(1, 10**7)) > 0

        require(price(5, 815, 870, 12, "cap870-12", 1330))
        print("PASS  All 66 ordinary edges below .815.")
        require(price(6, 850, 870, 15, "end870-15", 1801))
        require(price(6, 850, 860, 15, "end860-15", 1407))
        require(price(6, 850, 857, 15, "end857-15", 1330))
        print("PASS  Width .857 ruled out. Through .870 only G < 1.801 remains.")


if __name__ == "__main__":
    if len(sys.argv) > 1:
        pack(Path(sys.argv[1]))
    run()
