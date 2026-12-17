"""Verification of residual graphs with the existing integral face bound."""

from pathlib import Path
import tempfile, sys
import numpy as np

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent / "sieve"))
from angles import A, S, U, I, J, labels, certify, setup, require
from check_exclusions import types as regular


def types(i):
    if i == 40:
        return regular(i)
    row = (ROOT.parent / "pending/left900.txt").read_text().splitlines()[i]
    with np.load(ROOT.parent / "sieve/extra.npz") as data:
        require(row == str(data[f"c{i}"].item()))
    return labels(row)


def proposed(i, tag="a"):
    with np.load(ROOT / f"tmp/{tag}{i}.npz") as data:
        return tuple(
            np.rint(data[k] * scale).astype(dt)
            for k, scale, dt in [
                ("F", S, np.int32),
                ("h", A, np.int64),
                ("B", A, np.int64),
            ]
        )


def check(lib, i, triplet, windows=None, tol=3, pieces=136):
    return certify(
        lib,
        i,
        *triplet,
        windows or {},
        tol * U * U // 10**6,
        pieces,
        width=900,
        labels=types(i),
        crossing=True,
    )


def main():
    if not __debug__:
        raise SystemExit("Run without -O")
    with (
        tempfile.TemporaryDirectory() as td,
        np.load(ROOT / "mixed.npz", allow_pickle=False) as data,
    ):
        lib = setup(td)
        for i in [19, 22, 205]:
            f = check(lib, i, tuple(data[k + str(i)] for k in "FhB"))
            require(f > 0)
    print("PASS  Excluded mixed rows 19, 22 and 205 through 0.90")


if __name__ == "__main__":
    main()
