"""Proof by a shared triangle price and exact redistribution to cyclic words."""

from classes import *
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "sieve"))
from verify import verify


def check(path):
    data = verify(path, width=900)
    assert len(data["vertex"]) == 4
    stars = allstars()
    indices = sorted({link(d, s, i) for d, s in stars for i in range(len(s))})
    ok = faces(stars)
    print(
        "stars", len(stars), "windows", len(indices), "face types", len(ok), flush=True
    )
    by_type = dict(zip(ALL, data["face"], strict=True))
    charges = []
    for raw in json.loads(path.with_suffix(".dual").read_text()):
        assert all(type(x) == int for x in raw)
        w = dict(zip(indices, raw, strict=True))
        for t in ok:
            assert sum(w[a] for a in windows(t)) <= by_type[t]
        v = [
            min(
                sum(w[link(d, s, i)] for i in range(len(s))) for c, s in stars if c == d
            )
            + data["vertex"][d]
            for d in C
        ]
        charges.append((v, data["base"][0] - 3104915430000))
    return charges


def screen(charges, f, s):
    n = profile(f, s)
    return max(b + sum(z * k for z, k in zip(v, n, strict=True)) for v, b in charges)


def run(paths):
    if not __debug__:
        raise SystemExit("Python assertions must be enabled")
    prices = sum((check(p) for p in paths), [])
    unresolved = []
    for f in range(2, 7):
        for s in range(9 - f):
            if f + 2 * s > 14:
                continue
            val = screen(prices, f, s)
            print("fours", f, "sevens", s, "score", val, flush=True)
            if val <= 0:
                unresolved.append((f, s))
    return unresolved


if __name__ == "__main__":
    paths = [Path(p) for p in sys.argv[1:]] or [HERE / "f24.json"]
    left = run(paths)
    assert not any(s >= 4 for f, s in left) and (5, 3) not in left
    print("PASS  No four or more sevens with at least two fours.")
