"""Rigorous equilibrium, geometry, and tangent curvature of the T configuration."""

from itertools import combinations
from pathlib import Path

from flint import arb as A
from flint import arb_mat as Mat
from flint import ctx

N = 28
M = 3 * N
PAIRS = list(combinations(range(N), 2))
HERE = Path(__file__).resolve().parent
SIGNS = ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1))
PARAM = [
    "-0.72656619246183110199877872610426196182533457761909771358534647219621321887266106316387899658554342476885155942541749753253775635691031080946",
    "0.26254263976931437781412113328989297806090334634633692656085614380957934873850335478462784323987734346208033677720997724505110781185255217469",
    "0.3349469694286205593746821692366242248049210651372777625439006790949719717165754482735238172525121482641020343693659120941816700390772494669",
    "0.11671763297885855123892061357407532962690169448379294360241112046780334682137163576358375149436832253411702284195070292805265174291942343993",
]
E0 = "310.4915423582018490412778350807168821101621712695741929934570716111897230427383299656746852951042844697"


def check(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def sub(x, y):
    return [a - b for a, b in zip(x, y, strict=True)]


def cross(x, y):
    return [x[i - 2] * y[i - 1] - x[i - 1] * y[i - 2] for i in range(3)]


def identity(n):
    v = Mat(n, n)
    for i in range(n):
        v[i, i] = 1
    return v


def positive(b):
    for i, row in enumerate(b.tolist()):
        check(
            row[i] > sum(abs(t) for j, t in enumerate(row) if i != j),
            f"diagonal dominance, row {i}",
        )


def equations(u):
    """Project the two forces onto vectors e_a - u[k] e_b, orthogonal to the corresponding rows."""
    x, dx = [], []
    params = [(4, 0, 2), (4, 1, 2), (16, 0, 1), (16, 2, 1)]
    for p in ([A(1)] * 3, [u[0], u[1], A(1)], [u[2], A(1), u[3]]):
        start = len(x)
        n = dot(p, p).sqrt()
        dp = [
            [(A(a == i) - p[a] * p[i] / n**2) * int(h == start) / n for i in range(3)]
            for h, a, b in params
        ]
        for k in range(3 if start else 1):
            for s in SIGNS:
                x.append([s[i] * p[i - k] / n for i in range(3)])
                dx.append([[s[i] * v[i - k] for i in range(3)] for v in dp])
    F, J = Mat(4, 1), Mat(4, 4)
    for k, (i, a, b) in enumerate(params):
        for j in range(N):
            if j == i:
                continue
            d = sub(x[i], x[j])
            r = dot(d, d).sqrt()
            h = x[j][a] - u[k] * x[j][b]
            F[k, 0] += h / r**3
            for l in range(4):
                dh = dx[j][l][a] - u[k] * dx[j][l][b] - int(k == l) * x[j][b]
                J[k, l] += dh / r**3 - 3 * h * dot(d, sub(dx[i][l], dx[j][l])) / r**5
    return x, F, J


def candidate():
    ctx.prec = 576
    eps = A("1e-132")
    m = list(map(A, PARAM))
    _, f, H = equations(m)
    x, _, J = equations([t + A(0, eps) for t in m])
    B = H.inv()
    R = identity(4) - B * J
    check(all(abs(t) < eps / 4 for t in (B * f).entries()), "residual")
    check(all(abs(t) < A(1) / 16 for t in R.entries()), "contraction")
    tab = list(map(A, (HERE / "candidate.txt").read_text().split()))
    check(
        all(abs(t - z) < A("1e-125") for t, z in zip(tab, sum(x, []), strict=True)),
        "table",
    )
    r = {(i, j): (2 - 2 * dot(x[i], x[j])).sqrt() for i, j in PAIRS}
    E = sum(1 / d for d in r.values())
    check(E > A(E0) and E < A(E0) + A("1e-100"), "energy")
    check(
        all(
            (d > A(".648226") and d < A(".813762")) or d > A("1.062153")
            for d in r.values()
        ),
        "chords",
    )
    edges = [e for e, d in r.items() if d < 1]
    check(
        len(edges) == 78
        and [sum(i in e for e in edges) for i in range(N)] == [6] * 16 + [5] * 12,
        "edges",
    )
    triangles = [
        t
        for t in combinations(range(N), 3)
        if all(e in edges for e in combinations(t, 2))
    ]
    check(len(triangles) == 52, "facets")
    for a, b, c in triangles:
        n = cross(sub(x[b], x[a]), sub(x[c], x[a]))
        h = dot(n, x[a])
        check(
            all(h * (h - dot(n, x[i])) > 0 for i in set(range(N)) - {a, b, c}),
            "strict facet",
        )
    # Separate the tetrahedron by incidences of a chord of length sqrt(8/3).
    check(
        all(abs(d**2 - A(8) / 3) > A("0.001") for (i, j), d in r.items() if j >= 4),
        "tetrahedron",
    )
    check(
        all(dot(sub(x[4][::-1], p), sub(x[4][::-1], p)) > A("0.001") for p in x),
        "no reflection",
    )
    print(
        "PASS  Unique root in parameter box, T symmetry, 78 hull edges and 52 triangles."
    )
    print("PASS  E =", E.str(112))
    return x


def hessian(x, normal):
    axes = identity(3).tolist()
    rot = Mat([[t for p in x for t in cross(e, p)] for e in axes])
    h = rot.transpose() * rot
    for i, p in enumerate(x):
        for a, b in ((a, b) for a in range(3) for b in range(3)):
            h[3 * i + a, 3 * i + b] += normal * p[a] * p[b]
    for i, j in PAIRS:
        v = sub(x[i], x[j])
        r = dot(v, v).sqrt()
        for a in range(3):
            for k in (i, j):
                h[3 * k + a, 3 * k + a] += 1 / (2 * r)
            for b in range(3):
                w = 3 * v[a] * v[b] / r**5 - int(a == b) / r**3
                for k in (i, j):
                    h[3 * k + a, 3 * k + b] += w
                    h[3 * k + a, 3 * (i + j - k) + b] -= w
    return h


def curvature(x):
    import numpy as np

    ctx.prec = 112
    h = hessian(x, 10**6) - A(".361833") * identity(M)
    p = Mat(np.linalg.eigh(np.array(h.tolist(), float))[1].tolist())
    positive(p.transpose() * h * p)
    print("PASS  Tangent curvature perpendicular to rotations exceeds 0.361833.")


if __name__ == "__main__":
    curvature(candidate())
