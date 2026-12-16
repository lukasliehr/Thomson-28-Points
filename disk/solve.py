"""Consolidate complete adjacencies before the independent integer check."""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "sieve"))
from edge import code, go
from finish import canonical
from collections import Counter


def solve(dir, width, njobs, rows):
    chosen = {}
    for s in rows:
        c = code(s)
        key = canonical(c)
        chosen.setdefault(key, s)
    print("unique", len(chosen), "from", len(rows), flush=True)
    return go(dir, width, njobs, allgraphs=True, source=list(chosen.values()))


if __name__ == "__main__":
    result = solve(
        Path(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), list(sys.stdin)
    )
    print("left", len(result))
