"""Audit exactly the compact endgame domains, including the geometric rotations."""

from collections import defaultdict, Counter
from itertools import combinations, product
from fractions import Fraction as Q
from math import prod
from pathlib import Path
import lzma
import reprice as r

HERE = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("Enable assertions.")


def numbers(file):
    return [tuple(map(int, s.split())) for s in file.read_text().splitlines()[1:]]


def arithmetic():
    # Bound coefficients of the maximum angular weight and of its spread.
    for a, d, i, j in [(Q(".595"), Q(".25"), 9, 31), (Q(".4"), Q(".18"), 50, 160)]:
        b = Q(".844")
        A = max(1 - 2 * a / (1 + b), 2 * b / (1 + a) - 1)
        R = (b - a) / (1 - b)
        V = max((1 - a * a) ** 2 / 2, 2 * (1 - a) * (b * b - a))
        T = 1 + V / (d * d)
        assert (T * A + 4 * b * (1 - a) / (1 + a) ** 2) / d < i
        assert (T * max(1, (1 + R) / 2) + R) / d < j
    for x, y, z in product([Q(".595"), Q(".8432")], repeat=3):
        assert 1 + 2 * x * y * z - x * x - y * y - z * z > Q(".25") ** 2
    assert (Q(".838") * Q(".9") * Q(".56") ** 2) ** 2 > 4 * (1 - Q(".838") ** 2) * Q(
        ".21"
    ) ** 2
    assert Q(".25") * Q("1.078") ** 2 / Q(".56") ** 4 < 3
    assert Q(".25") / Q(".56") ** 2 < 1 and 2 * Q("1.078") / Q(".56") ** 2 < 7
    assert (1 - Q(".996") ** 2) ** 3 * 1600**2 > Q(".996") ** 2
    assert r.D == 8192 and r.UNIT == 2**36 and r.PIECES == 448
    print("PASS  Curvature, determinant, angle and turn constants.")


def marked_sets():
    # This list of keys is compared separately to the outputs of the two-
    # and many-deletion checks by Reference/audit/check.py. Ignore its scores.
    result = set()
    for i, n, _, *marks in numbers(r.ROOT / "finish/scores.txt"):
        edges, _ = r.mesh(i)
        assert 2 <= n <= 4 and marks == sorted(set(marks)) and len(marks) == n
        assert all(0 <= u < 78 for u in marks)
        result.add((i, tuple(sorted(edges[u] for u in marks))))
    assert Counter(len(m) for i, m in result) == {2: 21, 3: 30, 4: 8}
    return result


def collection(mode):
    r.data = r.load(mode)
    tasks = list(r.ordinary_domains() if mode == "ordinary" else r.spline_domains())
    scores = numbers(HERE / (mode + ".txt"))
    assert len(scores) == len(tasks) == (2254 if mode == "ordinary" else 165)
    groups = defaultdict(list)
    for k, ((idx, hull, marks, limits), (num, score)) in enumerate(
        zip(tasks, scores, strict=True)
    ):
        assert idx == num == k and score > 0
        groups[hull, tuple(sorted(marks))].append(limits)
    return groups


def volume(boxes):
    total = 0
    for cube in boxes:
        assert all(0 <= lo < hi <= r.D for lo, hi in cube.values())
        total += prod(Q(hi - lo, r.D) for lo, hi in cube.values())
    assert total == 1
    # Positive volume of an open intersection is equivalent to strict
    # interval overlap in every coordinate. Only common keys can separate.
    for u, v in combinations(boxes, 2):
        assert any(
            u[e][1] <= v[e][0] or v[e][1] <= u[e][0] for e in u.keys() & v.keys()
        )


def reference():
    coords = [
        tuple(map(Q, line.split()))
        for line in (r.ROOT / "local/candidate.txt").read_text().splitlines()
    ]
    assert len(set(coords)) == 28 and all(len(p) == 3 for p in coords)
    sq = {
        e: sum((x - y) ** 2 for x, y in zip(coords[i], coords[j], strict=True))
        for e, (i, j) in enumerate(r.PAIRS)
    }
    edges = {e for e, a in sq.items() if a < Q(".9") ** 2}
    orbit = {e for e in edges if sq[e] > Q(".8") ** 2}
    assert len(edges) == 78 and len(orbit) == 12
    rotations = []
    for shift in range(3):
        for signs in product([-1, 1], repeat=3):
            if prod(signs) < 0:
                continue
            # Propose the permutation from the coordinate table. The images
            # of the full edge set and of the orbit are tested below.
            p = []
            for x in coords:
                y = tuple(signs[t] * x[(t + shift) % 3] for t in range(3))
                (j,) = [
                    i
                    for i, z in enumerate(coords)
                    if max(abs(a - b) for a, b in zip(z, y)) < Q(1, 10**120)
                ]
                p.append(j)
            assert sorted(p) == list(range(28))
            h = action(p)
            assert {h[e] for e in edges} == edges and {h[e] for e in orbit} == orbit
            rotations.append(h)
    assert len(set(rotations)) == 12
    return edges, orbit, rotations


def action(p):
    return tuple(r.PAIRS.index(tuple(sorted((p[i], p[j])))) for i, j in r.PAIRS)


def complete(ordinary, splines):
    edges, orbit, rotations = reference()
    lookup = {}
    for i, n, flips, *p in numbers(r.ROOT / "transport.txt"):
        assert sorted(p) == list(range(28)) and flips == 0
        a = action(p)
        graph, _ = r.mesh(1235)
        assert {a[e] for e in graph} == edges
        labels = [[(0, 7), (1, 15)], [(0, 7), (3, 4)], [(0, 7), (1, 15), (2, 11)]][i]
        marked = {r.PAIRS.index(e) for e in labels}
        key = 1235, tuple(sorted(a.index(e) for e in marked))
        lookup[key] = (i, a, marked)
    assert lookup.keys() == splines.keys()
    for key, (i, a, marked) in lookup.items():
        variables = sorted(orbit - marked)
        rotations0 = [p for p in rotations if {p[e] for e in marked} == marked]
        words = set()
        for box in ordinary[key] + splines[key]:
            assert all(a[e] in variables for e in box)
            cut = r.D * 3 // 4
            assert all(v in [(0, cut), (cut, r.D)] for v in box.values())
            for p in rotations0:
                constraints = {p[a[e]]: int(v[0] == cut) for e, v in box.items()}
                choices = [
                    (constraints[e],) if e in constraints else (0, 1) for e in variables
                ]
                words.update(product(*choices))
        assert words == set(product((0, 1), repeat=len(variables)))
        print(
            "Row",
            i,
            "stabilizer",
            len(rotations0),
            "words",
            len(words),
            "spline witnesses",
            len(splines[key]),
        )


def main():
    arithmetic()
    r.words = [s.split()[0] for s in lzma.open(r.ROOT / "residual/hulls.xz", "rt")]
    expected = marked_sets()
    ordinary = collection("ordinary")
    splines = collection("spline")
    assert set(ordinary) == expected and set(splines) < expected and len(splines) == 3
    for key in expected - splines.keys():
        volume(ordinary[key])
    print("PASS  Volume one and disjoint interiors on 56 ordinary partitions.")
    complete(ordinary, splines)
    print("PASS  All 59 markings covered by 2,419 independently priced witnesses.")


if __name__ == "__main__":
    main()
