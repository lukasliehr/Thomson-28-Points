"""Reconstruct the equilibrium by differentiating the total energy twice.

This audit needs only the Python standard library. The inputs shared with the
reference solver are decimal strings, read without importing that solver.
"""

from pathlib import Path
from itertools import product, permutations, combinations
from math import isqrt, prod
import ast, sys

if not __debug__:
    raise RuntimeError("Enable assertions.")
HERE = Path(__file__).resolve().parent
LOCAL = HERE.parent / "Reference/local"
S = 10**200
N = range(4)


class Box:
    __slots__ = ("l", "u")

    def __init__(self, l, u):
        assert isinstance(l, int) and isinstance(u, int) and l <= u
        self.l = l
        self.u = u

    def __add__(self, b):
        return Box(self.l + b.l, self.u + b.u)

    def __neg__(self):
        return Box(-self.u, -self.l)

    def __sub__(self, b):
        return self + -b

    def __mul__(self, b):
        p = (self.l * b.l, self.l * b.u, self.u * b.l, self.u * b.u)
        return Box(min(p) // S, -((-max(p)) // S))

    def inv(self):
        assert self.l > 0 or self.u < 0
        return Box(S * S // self.u, -((-S * S) // self.l))

    def rsqrt(self):
        assert self.l > 0
        return Box(isqrt(S**3 // self.u), isqrt(S**3 // self.l) + 1)

    def mag(self):
        return max(abs(self.l), abs(self.u))


def number(s):
    head, _, tail = str(s).lstrip("-").partition(".")
    den = 10 ** len(tail)
    assert S % den == 0
    q = int(head + tail) * (S // den) * (-1 if str(s).startswith("-") else 1)
    return Box(q, q)


zero, one, half = number(0), number(1), number("0.5")


class Jet:
    def __init__(self, v, g, h):
        self.v = v
        self.g = g
        self.h = h

    def __add__(self, b):
        return Jet(
            self.v + b.v,
            [self.g[i] + b.g[i] for i in N],
            [[self.h[i][j] + b.h[i][j] for j in N] for i in N],
        )

    def __neg__(self):
        return Jet(-self.v, [-x for x in self.g], [[-x for x in row] for row in self.h])

    def __mul__(self, b):
        return Jet(
            self.v * b.v,
            [self.g[i] * b.v + self.v * b.g[i] for i in N],
            [
                [
                    self.h[i][j] * b.v
                    + self.v * b.h[i][j]
                    + self.g[i] * b.g[j]
                    + self.g[j] * b.g[i]
                    for j in N
                ]
                for i in N
            ],
        )

    def rsqrt(self):
        y = self.v.rsqrt()
        first = -half * y * y * y
        second = number("0.75") * y * y * y * y * y
        return Jet(
            y,
            [first * x for x in self.g],
            [
                [first * self.h[i][j] + second * self.g[i] * self.g[j] for j in N]
                for i in N
            ],
        )


def jet(x, index=None):
    return Jet(x, [one if i == index else zero for i in N], [[zero] * 4 for _ in N])


signs = [s for s in product((1, -1), repeat=3) if prod(s) == 1]


def total(parameters):
    a, b, c, d = [jet(v, i) for i, v in enumerate(parameters)]
    k = jet(one)
    pts = []
    for p in ([k, k, k], [a, b, k], [c, k, d]):
        length = sum((u * u for u in p), jet(zero)).rsqrt()
        v = [u * length for u in p]
        for _ in range(1 if not pts else 3):
            for signs0 in signs:
                pts.append(
                    [x if s == 1 else -x for x, s in zip(v, signs0, strict=True)]
                )
            v = [v[2], v[0], v[1]]
    assert len(pts) == 28
    energy = jet(zero)
    for x, y in combinations(pts, 2):
        delta = [u + -v for u, v in zip(x, y, strict=True)]
        energy = energy + sum((z * z for z in delta), jet(zero)).rsqrt()
    return energy, [[x.v for x in p] for p in pts]


def inverse(h):
    rows = [list(r) + [one if i == j else zero for j in N] for i, r in enumerate(h)]
    for i in N:
        f = rows[i][i].inv()
        rows[i] = [x * f for x in rows[i]]
        for j in N:
            if i == j:
                continue
            t = rows[j][i]
            rows[j] = [x - t * y for x, y in zip(rows[j], rows[i], strict=True)]
    return [r[4:] for r in rows]


def dot(a, b):
    return sum((x * y for x, y in zip(a, b, strict=True)), zero)


def diff(a, b):
    return [x - y for x, y in zip(a, b, strict=True)]


def length2(x, y):
    v = diff(x, y)
    return dot(v, v)


def cross(u, v):
    return [u[i - 2] * v[i - 1] - u[i - 1] * v[i - 2] for i in range(3)]


def prove():
    origin = ast.parse((LOCAL / "candidate.py").read_text())
    literals = {
        node.targets[0].id: ast.literal_eval(node.value)
        for node in origin.body
        if isinstance(node, ast.Assign)
        and isinstance(node.targets[0], ast.Name)
        and node.targets[0].id in ("PARAM", "E0")
    }
    center = list(map(number, literals["PARAM"]))
    E0 = number(literals["E0"])
    eps = 10 ** (200 - 132)
    trial, _ = total(center)
    energy, x = total([q + Box(-eps, eps) for q in center])
    C = inverse(trial.h)
    cols = list(zip(*energy.h, strict=True))
    for i in N:
        assert 4 * dot(C[i], trial.g).mag() < eps
        assert (
            4 * sum(((one if i == j else zero) - dot(C[i], cols[j])).mag() for j in N)
            < S
        )
    E = energy.v
    assert E0.u < E.l <= E.u < E0.l + 10**100 < number("310.491543").l
    text = (LOCAL / "candidate.txt").read_text().split()
    assert all(
        (a - number(b)).mag() < 10**75 for a, b in zip(sum(x, []), text, strict=True)
    )
    assert len(signs) == 4
    vertices = range(28)
    edges = set()
    for i, j in combinations(vertices, 2):
        d = length2(x[i], x[j])
        if j >= 4:
            assert 3 * d.l > 8 * S or 3 * d.u < 8 * S
        if d.u < 813762**2 * (S // 10**12):
            assert d.l > 648226**2 * (S // 10**12)
            edges.add((i, j))
        else:
            assert d.l > 1062153**2 * (S // 10**12)
    assert (
        len(edges) == 78
        and [sum(i in e for e in edges) for i in vertices] == [6] * 16 + [5] * 12
    )
    # The tetrahedron has at most 24 symmetries. All signed permutations
    # with product of the three signs +1 are distinct and preserve it.
    for p in permutations(range(3)):
        even = (p[0] + 1) % 3 == p[1]
        if even:
            continue
        for sign in signs:
            u = [x[4][i] if s == 1 else -x[4][i] for i, s in zip(p, sign, strict=True)]
            assert all(length2(u, v).l > 0 for v in x)
    faces = []
    for i, j, k in combinations(vertices, 3):
        v = x[i]
        n = cross(diff(x[j], v), diff(x[k], v))
        # Test all 3,276 triples. The two orientations are treated equally.
        z = [dot(n, diff(x[t], v)) for t in vertices if t not in [i, j, k]]
        if all(a.u < 0 for a in z) or all(a.l > 0 for a in z):
            faces.append((i, j, k))
        else:
            assert any(a.u < 0 for a in z) and any(a.l > 0 for a in z)
    assert len(faces) == 52 and {e for f in faces for e in combinations(f, 2)} == edges
    assert all(sum(set(e) <= set(f) for f in faces) == 2 for e in edges)
    return "".join(f"{i:2} {j:2} {k:2}\n" for i, j, k in faces)


if __name__ == "__main__":
    result = prove()
    path = HERE / "faces.txt"
    if sys.argv[1:] == ["--write"]:
        path.write_text(result)
    assert result == path.read_text()
    print("PASS  Restricted energy gradient, four parameters within 10^-132.")
    print("PASS  Coordinate errors below 10^-125. Energy bracket of width 10^-100.")
    print("PASS  Tetrahedral rotation group, 78 edges, 52 strict triangular facets.")
