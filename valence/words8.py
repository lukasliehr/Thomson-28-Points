"""Dihedral words on the eight neighbours of a degree-eight vertex."""

from itertools import product
import sys


def words(f, b, c):
    totals = (f, 12 - 2 * f + b + 2 * c, 16 + f - 2 * b - 3 * c, b, c - 1)
    assert min(totals) >= 0
    values = [i + 4 for i, n in enumerate(totals) if n]
    for w in product(values, repeat=8):
        if not 6 <= sum(w) - 32 <= 19:
            continue
        if any(w.count(i + 4) > n for i, n in enumerate(totals)):
            continue
        if any(w[i] == w[i - 1] == 4 for i in range(8)):
            continue
        if any(x[i:] + x[:i] < w for x in (w, w[::-1]) for i in range(8)):
            continue
        yield "".join(map(str, w))


if __name__ == "__main__":
    print(*words(*map(int, sys.argv[1:])), sep="\n")
