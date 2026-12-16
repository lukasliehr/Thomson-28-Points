"""Last graph cells in the two-four and three-four families."""

from pathlib import Path
import tempfile, sys
import numpy as np
from solve import ROOT, canonical
from angles import labels, certify, setup, S, A, U, require

HERE = Path(__file__).resolve().parent


def run(rows):
    with (
        np.load(HERE / "edges.npz", allow_pickle=False) as data,
        tempfile.TemporaryDirectory() as work,
    ):
        lib = setup(work)
        left = set(map(canonical, rows))
        for i, row in enumerate(data["codes"].tolist()):
            key = canonical(row)
            F, h, B = (data[k + str(i)] for k in "FhB")
            margin = certify(
                lib,
                i,
                F,
                h,
                B,
                {},
                12 * U * U // 10**6,
                136,
                width=900,
                labels=labels(row),
                crossing=True,
            )
            require(margin > 0)
            left.discard(key)
        require(not left)
    print("PASS  All last mixed cells through .90")


if __name__ == "__main__":
    run((HERE / "end.txt").read_text().splitlines())
