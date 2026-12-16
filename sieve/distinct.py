"""Consolidate the wide catalogue by full rooted adjacency strings."""

from collections import Counter
import sys
from pathlib import Path
from edge import code
from finish import canonical


def classify(inputs):
    book = {}
    for s in inputs:
        line = code(s)
        key = canonical(line)
        book.setdefault(key, line)
    return list(book.values())


if __name__ == "__main__":
    rows = classify(Path(sys.argv[1]).read_text().splitlines())
    print("Distinct", len(rows), flush=True)
    for k in (0, 1):
        a = [s for s in rows if s.count("E") == k]
        print(
            "fours",
            k,
            len(a),
            "(n7,n8)",
            sorted(Counter((s.count("H"), s.count("I")) for s in a).items()),
            flush=True,
        )
    if len(sys.argv) > 2:
        Path(sys.argv[2]).write_text("".join(s + "\n" for s in rows))
