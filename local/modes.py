"""Seven edge orbits, a three-dimensional tangent subspace and a 0.87 edge test."""

from itertools import combinations

import numpy as np
from candidate import (
    PAIRS,
    SIGNS,
    A,
    M,
    Mat,
    N,
    candidate,
    check,
    cross,
    ctx,
    dot,
    hessian,
    identity,
    positive,
    sub,
)

REPS = [(0, 16), (16, 18), (4, 27), (4, 20), (4, 23), (4, 11), (0, 9)]


def orbits(x):
    maps = []
    for k in range(3):
        for s in SIGNS:
            y = [[s[a] * p[a - k] for a in range(3)] for p in x]
            # By construction each signed cycle acts by a permutation.
            perm = [
                next(i for i, p in enumerate(x) if dot(p, z) > A(".999")) for z in y
            ]
            check(sorted(perm) == list(range(N)), "permutation")
            maps.append(perm)
    all_edges = {e for e in PAIRS if dot(x[e[0]], x[e[1]]) > A(".6")}
    seen = set()
    for i, j in REPS:
        current = {tuple(sorted((p[i], p[j]))) for p in maps}
        check(not seen & current, "orbits")
        seen.update(current)
        check(len(current) == (6 if (i, j) == (16, 18) else 12), "size")
    check(all_edges == seen, "cover")
    r = lambda i, j: (2 - 2 * dot(x[i], x[j])).sqrt()
    check(all(A(".813761") < r(i, j) < A(".813762") for i, j in current), "long orbit")
    check(all(A(".648226") < r(i, j) < A(".722662") for i, j in seen - current), "rest")
    print("PASS  Seven edge orbits with representatives", REPS)
    return sorted(current)


def approx(m):
    return np.array(m.tolist(), float)


def pd(m):
    vec = Mat(np.linalg.eigh(approx(m))[1].tolist())
    positive(vec.transpose() * m * vec)


def tangent_frame(x, h):
    rot = Mat([[t for p in x for t in cross(e, p)] for e in identity(3).tolist()])
    rad = Mat(N, M)
    for i, p in enumerate(x):
        for a in range(3):
            rad[i, 3 * i + a] = p[a]
    proj = identity(M) - rad.transpose() * rad - (rot.transpose() * rot) * (A(3) / 56)
    W = np.linalg.svd(np.vstack([approx(rad), approx(rot)]), full_matrices=True)[2][
        N + 3 :
    ].T
    V = proj * Mat((W @ np.linalg.eigh(W.T @ approx(h) @ W)[1][:, :3]).tolist())
    u = V.transpose() * V
    positive(u - identity(3) * A(".999999"))
    positive(identity(3) * A("1.000001") - u)
    positive(u * A(".361834") - V.transpose() * h * V)
    pd(h + V * V.transpose() * A(".7") - identity(M) * A("1.049"))
    print(
        "PASS  Three tangent directions below 0.361834, complementary curvature above 1.049."
    )
    return V


def support(x, edges, h, V):
    Q = Mat(len(edges), M)
    for l, (i, j) in enumerate(edges):
        for k, r in enumerate(sub(x[i], x[j])):
            Q[l, 3 * i + k] = r
            Q[l, 3 * j + k] = -r
    L = (Q * V).tolist()
    check(all(A(".3077") ** 2 < dot(p, p) < A(".3078") ** 2 for p in L), "length")
    for j in range(4):
        rows = [p for p, e in zip(L, edges, strict=True) if j in e]
        t = list(map(sum, zip(*rows)))
        check(len(rows) == 3 and dot(t, t) < A(".0112") ** 2, "anchor")
    count = 0
    for i, j, k in combinations(range(len(L)), 3):
        n = cross(sub(L[j], L[i]), sub(L[k], L[i]))
        t = dot(L[i], n)
        if all(t * (t - dot(n, p)) > 0 for m, p in enumerate(L) if m not in (i, j, k)):
            check(t**2 > A(".1565") ** 2 * dot(n, n), "support")
            count += 1
    check(count == 20, "20 supporting triangles")
    B = h + V * V.transpose() * 10000
    inv = B.inv()
    C = Q * inv * Q.transpose()
    check(all(C[i, i] < A(".395") ** 2 for i in range(len(edges))), "dual norm")
    check(A(".813762") * (A(".87") - A(".813761")) < A(".0458"), "dot change")
    # For D >= .38, a small orthogonal component would force large stretch.
    check(
        A(".38") ** 2 > A("1.000001") * A(".378") ** 2 + A(".0011") / A("1.049"),
        "projection",
    )
    check(
        A(".1565") * A(".378") > A(".0458") + A(".395") * A(".0011").sqrt(),
        "separation",
    )
    print(
        "PASS  For D >= 0.38, the twelve chord bounds <= 0.87 force z^T H24 z > 0.0011."
    )


if __name__ == "__main__":
    x = candidate()
    ctx.prec = 160
    E = orbits(x)
    h = hessian(x, 24)
    V = tangent_frame(x, h)
    support(x, E, h, V)
