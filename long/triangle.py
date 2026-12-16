"""Smallest-chord exclusion in every supporting triangle."""

import numpy as np
from prove import (
    D,
    Q,
    U,
    ctx,
    factorial,
    incidence,
    json,
    load,
    prove_lp,
    require,
    t,
    table,
)


from height import cosgrid, down, split


def angular(V, lo, hi):
    # bisection into two height slabs, each with 4096 cosine intervals
    a = down(table(V))[:, :, 0]
    N = 1024
    M = 4096
    xmin, xmax = cosgrid(N)
    count = 0
    for part, b in enumerate(split(a, 1)):
        f = b[None, :, :]
        for j in range(12):
            f = np.stack(split(f, 1), axis=1).reshape(2 * len(f), *f.shape[1:])
        grid = f.min((1, 2))
        H = lo + (hi - lo) * part / 2
        corner = 1 - Q(85, 100) ** 2 / (2 * (1 - H * H))
        require(corner < 0)
        vals = []
        for i in range(N - 1, -1, -1):
            left = xmin[i + 1]
            right = min(corner, xmax[i])
            if left > right:
                break
            j = int(((1 + left) * M).floor())
            k = int(((1 + right) * M).floor())
            require(0 <= j <= k < M)
            vals.append(grid[j : k + 1].min())
        z = np.array(vals, dtype=np.int64)
        # 0 <= i <= j <= k, i+j+k in [N-3,N].
        for i in range(len(z)):
            for total in range(N - 3, N + 1):
                a0 = max(i, total - i - len(z) + 1)
                a1 = min(len(z), (total - i) // 2 + 1)
                if a1 <= a0:
                    continue
                q = total - i - a1 + 1
                require(np.all(z[i] + z[a0:a1] + z[q : q + a1 - a0][::-1] > 0))
                count += a1 - a0
    return count


def check(row1, row2, p, loss):
    L, R, H, B, c, m, A, count = incidence(row1, row2, p, loss)
    # x = cos(alpha) = -1+t. Support imposes x <= 1-.85^2/(2*B).
    X = -1 + t
    C = [ctx.constant(1), X]
    for k in range(2, 16):
        C.append(2 * X * C[-1] - C[-2])
    cost = ctx.constant(0)
    for (l, k), v in A.items():
        norm = Q(factorial(l + k), factorial(l - k) * (2 if k else 1))
        cost += v * v * norm * B**k * (3 + 6 * C[k]) / (2 * p[l])
    require(min(row1[1], row2[1]) > -(10**23))
    from math import comb

    r = Q(88, 100)
    y = 1 - 2 * B * (1 - X) / r**2
    rate = sum(Q(comb(2 * k, k), 4**k) * y**k for k in range(18)) / r
    V = Q(25, 2) * (25 * p[0] - sum(p)) - U + 75 * m - cost + 3 * (1 + c * H) * rate
    cnt = angular(V, L, R)
    print("slab", L, R, "free leaves", count, "angular triples", cnt, flush=True)


if __name__ == "__main__":
    rows = json.loads((D / "triangle.json").read_text())
    require(all(type(v) is int for row in rows for v in row))
    require(
        rows[0][0] == 838000 and 3 * (1 - Q(rows[-1][0], 10**6) ** 2) < Q(85, 100) ** 2
    )
    p = load()
    prove_lp(p)
    for l, r in zip(rows, rows[1:]):
        check(l, r, p, 320 if l[0] < 850000 else 365 if l[0] < 859000 else 250)
    print("PASS. Every supporting triangle has a side shorter than 0.85.")
