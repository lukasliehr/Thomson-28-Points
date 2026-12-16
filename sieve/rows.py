"""Combine the global incidence restrictions with the broad map cover."""

import lzma, sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def main():
    with lzma.open(ROOT / "pending/distinct.xz", "rt") as f:
        profiles = Counter((s.count("E"), s.count("H"), s.count("I")) for s in f)
    lines = (ROOT / "incidence/profiles.txt").read_text().splitlines()
    if lines[0] != "n4 n7 n8 L p":
        raise ValueError
    P = [tuple(map(int, l.split())) for l in lines[1:]]

    def info(name, P):
        print(name, len(P), "hull profiles", len({q[:3] for q in P}))

    info("Incidence", P)
    P = [r for r in P if r[0] <= 6]
    info("Separators", P)
    P = [
        r
        for r in P
        if r[0] > 1
        or (
            r[:3] in profiles
            and (r[3] > 0 or r[:3] in [(0, 0, 0), (1, 0, 0), (0, 1, 0)])
        )
    ]
    info("All restrictions", P)
    print(Counter(r[0] for r in P))
    print("full hull profile multiplicities", sorted(profiles.items()))
    expected = (ROOT / "pending/profiles.txt").read_text().splitlines()[1:]
    if [tuple(map(int, l.split())) for l in expected] != P:
        raise ArithmeticError("combined profile mismatch")
    if len(sys.argv) > 1:
        Path(sys.argv[1]).write_text(
            lines[0] + "\n" + "".join(" ".join(map(str, row)) + "\n" for row in P)
        )


if __name__ == "__main__":
    main()
