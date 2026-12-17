"""Optional high-precision discovery of the exact T-symmetric candidate."""

from itertools import combinations

import mpmath as mp

mp.mp.dps = 160
signs = ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1))


def dot(p, q):
    return sum(a * b for a, b in zip(p, q))


def points(a, b, c, d):
    x = []
    for p in ([1, 1, 1], [a, b, 1], [c, 1, d]):
        r = mp.sqrt(dot(p, p))
        for k in range(1 if p == [1, 1, 1] else 3):
            x.extend([[t * z / r for t, z in zip(p, s)] for s in signs])
            p = p[-1:] + p[:-1]
    return x


def equations(a, b, c, d):
    x = points(a, b, c, d)

    def g(i, k):
        p = x[i]
        return sum(
            (q[k] - p[k] * dot(p, q)) / (2 - 2 * dot(p, q)) ** mp.mpf("1.5")
            for j, q in enumerate(x)
            if i != j
        )

    return g(4, 0), g(4, 1), g(16, 0), g(16, 2)


if __name__ == "__main__":
    root = mp.findroot(equations, (-0.73, 0.26, 0.33, 0.117))
    x = points(*root)
    for t in root:
        print(mp.nstr(t, 140))
    print(
        mp.nstr(sum(1 / mp.sqrt(2 - 2 * dot(p, q)) for p, q in combinations(x, 2)), 140)
    )
    with open("candidate.txt", "w") as f:
        for p in x:
            print(*(mp.nstr(t, 126) for t in p), file=f)
