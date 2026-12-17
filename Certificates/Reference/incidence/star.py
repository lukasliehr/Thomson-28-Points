"""One marked vertex. All counts on the short and long spokes of its link."""

from boxes import (
    HERE,
    Q,
    S,
    U,
    X,
    alpha,
    arb,
    boxes,
    chord,
    G,
    legs,
    lru_cache,
    mu_bound,
    mu_table,
    positive,
    u,
    v,
    z,
)
from time import monotonic
import json

UNIT = 10**11
ab = [(i, j) for j in range(4) for i in range(j + 1)]


def verify(name):
    data = json.loads((HERE / (name + ".json")).read_text())
    F = data["F"]
    assert all(len(r) == 4 and all(type(v) is int for v in r) for f in F for r in f)

    def row(key):
        assert all(type(v) is int for v in data[key])
        return [Q(v, UNIT) for v in data[key]]

    H = [
        legs([0] + [Q(sum(q[i] * q[j] for q in f), UNIT**2) for f in F]) for i, j in ab
    ]
    B = [b - Q(2, 10**6) for b in row("B")]
    A = [a - Q(15, 10**5) for a in row("A")]
    m, g = row("params")
    m -= Q(2, 10**6)
    assert g >= 0
    lam = row("lam")
    charge = mu_table(lam)
    axis, other = mu_bound(lam)
    for i in range(6):
        positive(1 - X * (H[i] + B[i]), v if i < 3 else u, Q(2))
    positive(1 - X * (H[8] + m), v, Q(2))
    for i in [0, 1, 2, 6, 7]:
        positive((50 + H[i].derivative().derivative()) * X**3 - 2, u, z)

    @lru_cache(None)
    def value(i, k):
        r = Q(chord(i), G)
        return int(((1 / r - H[k](r)) * S).floor())

    leaves = 0
    for j in range(3):
        long1, long2 = j == 2, j >= 1
        off = int((S * (A[j] + B[j])).ceil())

        @lru_cache(None)
        def floor(p, q, w):
            k = (value(p, 6 + long1) + value(q, 6 + long2)) // 2 + value(w, j) - off
            k += int((g * alpha(w, min(p, q), max(p, q))).floor())
            if long1:
                k += charge(p, q, w)
            if long2:
                k += charge(q, p, w)
            return k

        def bound(h):
            return 50 + g * (10 / h + Q(21, 10) / h**3) + (axis if j else 0) + j * other

        for rim in (False, True):
            leaves += boxes(
                (long1, long2, rim), floor, bound, lambda p, q, w: j == 1 or p <= q
            )
        floor.cache_clear()

    def margin(d, k, e):
        counts = [d - k, k, 27 - d, 1]
        pairs = [
            counts[i] * (counts[j] - (i == j)) // (1 + (i == j)) for i, j in ab[:6]
        ]
        edges = [d - 2 * k + e, 2 * (k - e), e]
        lower = sum(a * b for a, b in zip(B, pairs))
        lower += sum(a * b for a, b in zip(A, edges))
        lower -= sum(counts[i] * H[ab.index((i, i))](0) for i in range(4)) / 2
        lower += m * counts[2] - Q(62831854, 10**7) * g
        return lower - U

    print(name, "leaves", leaves, flush=True)
    return margin


def main():
    start = monotonic()
    nine = verify("star9")
    eight = verify("star8")
    n = 0
    for d in range(8, 28):
        for k in range(d + 1):
            for e in range(max(0, 2 * k - d), k + (k in (0, d))):
                if d == 8 and k >= 2:
                    continue
                q = max(nine(d, k, e), eight(d, k, e))
                assert q > 0, (d, k, e, float(arb(q)))
                n += 1
    print(
        "Every hull degree is at most 8. Degree 8 requires two spokes >0.90.",
        n,
        "cases",
        round(monotonic() - start, 2),
        "s",
    )


if __name__ == "__main__":
    main()
