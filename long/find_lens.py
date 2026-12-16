"""Numerical proposals for the larger pair gap. Run from a scratch directory."""

import json
import os
import sys
from pathlib import Path

D = Path(__file__).parent.resolve()
sys.path.insert(0, str(D.parent / "caps"))
sys.path.insert(0, str(D.parent / "caps/search"))
save = Path.cwd()
os.chdir(D.parent / "caps")
from fit_pack import opt

os.chdir(save)


def row(k, a, b):
    lb, cm, x = opt(k / 1000, a=a / 1000 if a else None, b=b / 1000, n=22, its=5)
    print(k, a, b, lb, flush=True)
    return [k, round(cm[0] * 1e14), [round(v * 1e14) for v in x]]


if __name__ == "__main__":
    rows = []
    for lo, hi, a, b, c, n in [
        (1140, 1154, 920, 976, 1024, 24),
        (1154, 1160, 920, 981, 1030, 28),
    ]:
        rows.append(
            [
                lo,
                hi,
                a,
                b,
                c,
                n,
                *[row(k, w, r) for w, r in [(a, b), (0, c)] for k in (lo, hi)],
            ]
        )
    Path("lens.json").write_text(json.dumps(rows, indent=1) + "\n")
