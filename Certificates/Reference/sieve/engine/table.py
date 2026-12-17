"""Generate exact lower tables for scalar Bernstein inequalities."""

from pathlib import Path
import numpy as np
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT.parent / "maps"))
from check_exclusions import interval_table, Q, tab


def make(depth, pieces, path, caps, edge, gap, longside):
    T = []
    for k in range(5):
        a, b = (
            (longside, caps)
            if k == 4
            else (
                (Q(-1), gap)
                if not k
                else (2 * k * longside**2 / (1 + (k - 1) * caps) - 1, edge)
            )
        )
        T.append(interval_table(a, b, pieces, depth))
    assert tab == 2**25
    P = np.stack(T).astype(np.int64)
    assert np.abs(P).max() <= 2 * tab
    assert P.shape == (5, depth + 1, (2 * depth + 2) * pieces)
    P.tofile(path)
