"""Combine current restrictions. Optimize incidence prices over integer roles."""

from pathlib import Path
import lzma, sys, time
from functools import lru_cache
from collections import Counter
import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "incidence"))
from count import FEES, Row, S, U
from boxes import Q, arb

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def initial():
    wide = {}
    for s in lzma.open(HERE / "hulls.xz", "rt"):
        word, value = s.split()
        deg = list(map(len, word.split(",")))
        f, b = deg.count(4), deg.count(7)
        assert not deg.count(8) and b <= 3 and int(value) <= 0
        key = (f, b, 0)
        wide[key] = min(wide.get(key, 0), int(value))
    solo = Counter()
    for s in lzma.open(HERE / "single.xz", "rt"):
        word, a, b, c = s.split()
        d = list(map(len, word.split(",")))
        solo[d.count(4), d.count(7), d.count(8)] += sum(
            int(x).bit_count() for x in [a, b, c]
        )
    print("Wide margins", sorted(wide.items()), flush=True)
    P = [
        tuple(map(int, l.split()))
        for l in (ROOT / "profiles87/link-profiles.txt").read_text().splitlines()[1:]
    ]
    assert len(P) == 751
    print("After face and link bounds", len(P), flush=True)
    P = [
        x
        for x in P
        if x[3]
        and x[2] == 0
        and ((x[0] >= 2 and x[1] >= 4) or x[:3] in wide)
        and (x[3] != 1 or x[:3] in solo)
    ]
    print(
        "After removing the triangular case, eights and impossible map counts",
        len(P),
        flush=True,
    )
    return P, wide


def price(R, P):
    inf = 1 << 60
    terms = [[] for _ in range(8)]
    for d, k, e, g, a, b, t in R.terms():
        if d > 7 or b + e > 1:
            continue
        for y in range(min(a, 1 - b - e) + 1):
            # A pentagon has distinct vertices. y marks either ear.
            counts = (k - 2 * e - b, a - y, e, b, y)
            assert min(counts) >= 0 and sum(counts) == g and abs(t) < 2**53
            terms[d].append((counts, t))
    out = {}
    for L, p in sorted(set(row[3:] for row in P)):
        q = L - 2 * p
        target = (2 * q, 2 * q, p, 2 * p, 2 * p)
        shape = tuple(i + 1 for i in target)
        moves = [[] for _ in range(8)]
        for d in range(4, 8):
            for counts, t in terms[d]:
                if sum(counts[:2]) > q or sum(counts[2:]) > p:
                    continue
                src = tuple(slice(0, u - v) for u, v in zip(shape, counts))
                dst = tuple(slice(v, u) for u, v in zip(shape, counts))
                moves[d].append((src, dst, t))

        @lru_cache(None)
        def dp(seq):
            z = np.full(shape, inf, dtype=np.int64)
            if not seq:
                z[(0,) * 5] = 0
            else:
                x = dp(seq[:-1])
                for src, dst, t in moves[seq[-1]]:
                    np.minimum(z[dst], x[src] + t, out=z[dst])
            return z

        i, j, h = R.eps
        base = (
            756 * R.h[0]
            - 28 * sum(R.h[1:])
            - 2 * 300 * (S // 10**7)
            - (52 - 2 * L + p) * i
            - 2 * (L - p) * j
            - p * h
        )
        for row in P:
            if row[3:] != (L, p):
                continue
            f, s, c = row[:3]
            assert c == 0
            seq = (
                (6,) * (16 + f - 2 * s) + (5,) * (12 - 2 * f + s) + (4,) * f + (7,) * s
            )
            assert len(seq) == 28
            price = int(dp(seq)[target])
            assert abs(price) < inf // 2
            out[row] = base + price
        dp.cache_clear()
    return out


def main():
    start = time.monotonic()
    P, wide = initial()
    assert S == 10**13
    bound = {
        r: (int(2 * S * U) + 2000 * wide[r[:3]] if r[:3] in wide else 0) for r in P
    }
    for name, eps in FEES.items():
        scores = price(Row(name, eps), P)
        for key in P:
            bound[key] = max(bound[key], scores[key])
        print(
            name,
            "eliminates",
            sum(x > int(2 * S * U) for x in scores.values()),
            "cumulative",
            sum(x > int(2 * S * U) for x in bound.values()),
            round(time.monotonic() - start, 2),
            flush=True,
        )
    assert min(bound.values()) >= 6208258430540000
    assert min(b for row, b in bound.items() if row[3] >= 7 or row[4]) > int(
        2 * S * Q(31044311, 100000)
    )
    P = [r for r in P if bound[r] <= int(2 * S * U)]
    assert all(
        c == 0
        and (L != 1 or (f <= 1 and b <= 2))
        and (b <= 3 or (f >= 2 and not p and L >= 2))
        for f, b, c, L, p in P
    )

    print("Survivors", len(P), "hull profiles", len(set(x[:3] for x in P)), flush=True)
    print(
        "Energy lower",
        min(bound.values()),
        "in units of 1/(2S)",
        float(arb(Q(min(bound.values()), 2 * S))),
        flush=True,
    )
    print("Worst", sorted(bound.items(), key=lambda x: x[1])[:6], flush=True)
    for L, p in sorted(set(row[3:] for row in P)):
        K = [x for x in P if x[3:] == (L, p)]
        print(
            "Long",
            L,
            "pentagon",
            p,
            "profiles",
            len(K),
            "maxima",
            max(x[0] for x in K),
            max(x[1] for x in K),
            "lower",
            min(bound[x] for x in K) / (2 * S),
            flush=True,
        )
    print("Remaining degree pairs", sorted(set(r[:2] for r in P)), flush=True)
    path = HERE / "counts.txt"
    data = "n4 n7 n8 L p\n" + "".join(" ".join(map(str, row)) + "\n" for row in P)
    if "--write" in sys.argv:
        path.write_text(data)
    assert path.read_text() == data


if __name__ == "__main__":
    main()
