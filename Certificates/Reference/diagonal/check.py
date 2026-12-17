"""One exceptional side per face. Applies to any number of disjoint dual edges."""

from pathlib import Path
import sys, json, time
from itertools import combinations_with_replacement, product
from functools import lru_cache

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "incidence"))
from boxes import (
    X,
    S,
    Q,
    G,
    u,
    z,
    v,
    T,
    alpha,
    chord,
    lag,
    mu_bound,
    mu_table,
    boxes,
    legs,
    positive,
)
from count import angular

if not __debug__:
    raise SystemExit("Run with assertions enabled")
base = HERE.parent / "sieve/short900.json"


def verify(source=HERE / "change.json", verbose=False):
    data = json.loads(base.read_text())
    prices = json.loads(source.read_text())
    assert len(prices) == 36 and all(
        len(row) == 7 and all(type(x) == int for x in row) for row in prices
    )
    assert S == 10**13 and not any(data["spline"])
    pairs = list(combinations_with_replacement(range(3), 2))
    H = legs([0, *data["h"]]) / 10**12
    beta = [Q(y, 10**12) for y in data["lam"]]
    assert len(beta) == 3 and max(beta) <= 0
    positive((24 + H.derivative().derivative()) * X**3 - 2, u, z)
    # T[a,b,c] is the regular per-face lower price in internal units.
    T0 = dict(
        zip(
            combinations_with_replacement(range(9), 3),
            [1000 * n for n in data["face"]],
            strict=True,
        )
    )

    @lru_cache(None)
    def val(i):
        r = Q(chord(i), G)
        return int(((1 / r - H(r)) * S / 2).floor())

    assert len(data["transfer"]) == 18
    polys = []
    for a, b in product(range(3), repeat=2):
        k = 3 * pairs.index(tuple(sorted((a, b))))
        c0, c1, c2 = data["transfer"][k : k + 3]
        d = X - Q(3, 4)
        polys.append((c0 * d + c1 * d**2 + c2 * d**3) * ((a > b) - (a < b)) * 10)
    dc = max(abs(p.derivative().derivative()(x)) for p in polys for x in (u, v)) / S

    @lru_cache(None)
    def transfers(i):
        return [int(p(Q(chord(i), G)).ceil()) for p in polys]

    t = time.monotonic()
    total = 0
    for ix, (tip, tip2) in enumerate(pairs):
        for iy, (b, c) in enumerate(pairs):
            row = prices[6 * ix + iy]
            mu = [Q(x, 10**10) for x in row[:3]]
            assert min(mu) >= 0
            charge = mu_table(mu)
            curv = max(mu_bound(mu))
            psi = lag([Q(x, 10**10) for x in row[3:6]])
            assert tip != tip2 or not any(row[3:6])
            curve = 12 + dc + curv + abs(psi.derivative().derivative()[0])
            mark = 1000 * row[6]
            for a, o in sorted(set([(tip, tip2), (tip2, tip)])):
                angles = [beta[h] for h in (a, b, c)]
                sign = (a < o) - (a > o)
                patterns = []
                for i, j in product(range(3), repeat=2):
                    k, l = b * 3 + i, c * 3 + j
                    patterns.append((k, l, T0[tuple(sorted((3 * a + o, k, l)))]))

                def bound(D):
                    return curve + angular(angles, T(z), D)

                @lru_cache(None)
                def big(i):
                    return val(i) - mark - int((sign * psi(Q(chord(i), G)) * S).ceil())

                @lru_cache(None)
                def floor(i, j, k):
                    p, q = transfers(j), transfers(k)
                    cost = max(p[x] + q[y] + h for x, y, h in patterns)
                    r = big(i) + val(j) + val(k) + charge(i, j, k) - cost
                    b0, b1, b2 = (data["lam"][v0] for v0 in (a, b, c))
                    return (
                        r
                        - (
                            b0 * alpha(i, min(j, k), max(j, k))
                            + b1 * alpha(j, k, i)
                            + b2 * alpha(k, j, i)
                            + 10**12
                            - 1
                        )
                        // 10**12
                    )

                try:
                    cnt = boxes(
                        (1, 0, 0),
                        floor,
                        bound,
                        lambda i, j, k: (
                            chord(i) * 1000 < 1078 * G and (b != c or j >= k)
                        ),
                    )
                except AssertionError:
                    print("failed", ix, iy, a, o, b, c, flush=True)
                    raise
                total += cnt
                if verbose:
                    print(
                        "proved",
                        ix,
                        iy,
                        a,
                        o,
                        b,
                        c,
                        cnt,
                        round(time.monotonic() - t, 2),
                        flush=True,
                    )
                floor.cache_clear()
    print(
        "PASS  All exceptional prices",
        total,
        "leaves, worst pair loss",
        -min(row[-1] for row in prices) * 2 / 1e10,
        flush=True,
    )
    return [2 * row[-1] for row in prices]


if __name__ == "__main__":
    verify(verbose=True)
