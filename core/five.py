"""Final five angular witnesses for the .85 theorem."""

from pathlib import Path
import sys, tempfile
import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "maps"))
from replay import centers, certify, setup, require, graphs, U, Q

IDS = (37, 40, 152, 221, 264)


def code(s):
    return "".join(chr(65 + len(z)) + z for z in s.split()[1].split(","))


def finish(file):
    actual = Path(file).read_text().splitlines()
    expected = [code(graphs[i]) for i in IDS]
    require(sorted(actual) == sorted(expected))
    ref, den = centers()
    with (
        tempfile.TemporaryDirectory() as work,
        np.load(HERE / "five.npz", allow_pickle=False) as book,
    ):
        lib = setup(work)
        for i, k in zip(IDS, ("z37", "short40", "z152", "850", "z264"), strict=True):
            f, h, b = [book[letter + k] for letter in "fhb"]
            penalty = (Q(15, 1000), ref[i], den) if i == 221 else None
            margin = certify(
                lib,
                i,
                f,
                h,
                b,
                {},
                (2 if i == 221 else 5 if i == 152 else 120) * U * U // 10**6,
                128,
                penalty=penalty,
                width=850,
            )
            if i == 221:
                require(margin + Q(15, 1000) * (Q(1273, 1000) - Q(1, 10**7)) > 0)
            else:
                require(margin > 0)
    print("PASS  Under the .85 hypothesis only row 221 remains, G < 1.273")


if __name__ == "__main__":
    finish(sys.argv[1])
