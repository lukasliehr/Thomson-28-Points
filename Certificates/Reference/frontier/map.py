"""Find matching earlier records by their entire relabelled adjacency."""

from narrow import *


def catalogue():
    parts = {}
    for name, file in [
        ("disk", "disk/end.txt"),
        ("sieve", "pending/left900.txt"),
        ("regular", "maps/h6.txt"),
    ]:
        for i, s in enumerate((ROOT / file).read_text().splitlines()):
            c = code(s) if name == "regular" else s
            parts.setdefault(canonical(c), (name, i))
    return parts


if __name__ == "__main__":
    rows = Path(sys.argv[1]).read_text().splitlines()
    ref = catalogue()
    from collections import Counter

    m = [ref.get(canonical(c), ("other", i)) for i, c in enumerate(rows)]
    print(Counter(x[0] for x in m))
    for k in ["regular", "other"]:
        print(k, [x[1] for x in m if x[0] == k])
