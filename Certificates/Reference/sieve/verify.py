"""Certificate for arbitrary vertex labels on a triangulated minimum.
Per graph the only required check is addition of 28 + 52 signed integers.
"""

from functools import lru_cache
from itertools import combinations_with_replacement, product
from pathlib import Path
import sys, json
from flint import fmpq as Q, fmpq_poly, arb, ctx

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "separators"))
from kernel import legendre, positive

ctx.prec = 96
HERE = Path(__file__).resolve().parent
MIN, MAX = Q(5620, 10000), Q(1092, 1000)
S = 10**10


def require(cond):
    if not cond:
        raise ArithmeticError("bulk table verification failed")


def verify(path, update=False, width=1092):
    MAX = Q(width, 1000)
    data = json.loads(Path(path).read_text())

    def vec(key, scale):
        vals = data[key]
        require(all(type(x) == int for x in vals))
        return [Q(v, 10**scale) for v in vals]

    lam = vec("lam", 12)
    C = len(lam)
    require(2 <= C <= 6)
    E = list(combinations_with_replacement(range(C), 2))
    eid = {
        (a, b): E.index(tuple(sorted((a, b)))) for a, b in product(range(C), repeat=2)
    }
    types = list(combinations_with_replacement(range(C * C), 3))
    h = vec("h", 12)
    w = vec("spline", 12)
    transfers = vec("transfer", 12)
    vertices = vec("vertex", 10)
    faces = vec("face", 10)
    (c,) = vec("nonedge", 12)
    (base,) = vec("base", 10)
    require(len(vertices) == C and len(faces) == len(types))
    require(len(w) == len(E) * 6 and len(transfers) == len(E) * 3)
    require(min(h + w) >= 0)
    require(base <= 300 * c - 14 * sum(h))
    require(all(v < 2 * arb.pi() * l for v, l in zip(vertices, lam)))
    require(max(abs(x) for x in data["vertex"] + data["face"] + data["base"]) < 2**52)
    H = legendre(h)
    X = fmpq_poly([0, 1])
    positive(1 - X * (H + c), Q(900, 1000), 2)
    J = -1 - X * X * H.derivative()
    knots = [Q(66 + 7 * i, 100) for i in range(8)]
    ends = sorted(set([MIN, MAX] + [v for v in knots if MIN < v < MAX]))
    blocks = list(zip(ends, ends[1:]))

    @lru_cache(None)
    def side(seg, id, sign):
        a, b = seg
        m = (a + b) / 2
        r = (b - a) / 2
        y = arb(m, r)
        z = arb(m)
        p = 0
        dp = 0
        wt = [0] + w[id * 6 : id * 6 + 6] + [0]
        for i, (l, u) in enumerate(zip(knots, knots[1:])):
            if l <= m <= u:
                dp = (wt[i + 1] - wt[i]) / (u - l)
                p = wt[i] + dp * (m - l)
        t = J(fmpq_poly([m, r]))
        gp = arb(t[0], sum(abs(c) for c in t.coeffs()[1:])) / (2 * y * y)
        g = arb((1 / m - H(m)) / 2)
        if sign:
            j = 3 * (abs(sign) - 1)
            u, v, s = [arb(x) * (1 if sign > 0 else -1) for x in transfers[j : j + 3]]
            g -= (z - 0.75) * (u + (z - 0.75) * (v + (z - 0.75) * s))
            gp -= u + (y - 0.75) * (2 * v + 3 * (y - 0.75) * s)
        return y, z, arb(0, r), g, gp, arb(p), arb(p, abs(dp) * r), arb(dp)

    @lru_cache(120000)
    def geo(box):
        x, m = zip(*((v[0], v[1]) for v in [side(seg, 0, 0) for seg in box]))
        A, B, C = (v * v for v in x)
        a, b, c = m
        d, e, f = (v * v for v in m)

        def det(q):
            g0 = 4 * d * e - (d + e - f) ** 2 - q * d * e * f
            v = (
                g0
                + (A - d) * (2 * (B + C - A) - q * B * C)
                + (B - e) * (2 * (C + A - B) - q * C * A)
                + (C - f) * (2 * (A + B - C) - q * A * B)
            )
            return g0, v

        r0, dom = det(1 / arb(".546") ** 2)
        if dom < 0:
            return False
        _, disc = det(1)
        if not disc > 0:
            return None
        R = disc.sqrt()
        result = []
        for i in range(3):
            j, k = (i + 1) % 3, (i + 2) % 3
            a, b, c = m[i], m[j], m[k]
            q = (b * b + c * c - a * a) / (2 * b * c)
            s = (2 * q / (4 - a * a).sqrt()).asin()
            a, b, c = x[i], x[j], x[k]
            d, e, f = a * a, b * b, c * c
            qr = (e + f - d) / (2 * b * c)
            result.append(
                (
                    q,
                    s,
                    qr,
                    a / (b * c),
                    (d + e - f) / (2 * d * c),
                    (d + f - e) / (2 * d * b),
                    a * (e + f - d) / ((4 - d) * R),
                    (d + e - f) / (a * R),
                    (d + f - e) / (a * R),
                )
            )
        return r0, result

    def visit(box, depth):
        nonlocal threshold
        if any(box[i][0] > box[j][1] for i, j in order):
            return 0
        require(depth < 82)
        mat = geo(box)
        if mat is False:
            return 0
        if mat is not None:
            r0, feat = mat
            _, _, dx, g, gp, p, P, pp = zip(
                *(side(s, j, v) for s, j, v in zip(box, edge, sg))
            )
            z = sum(g)
            for i in range(3):
                z -= p[i] * feat[i][0] + L[i] * feat[i][1]
            if z < threshold and r0 >= 0:
                if not update:
                    raise ArithmeticError((typ, z, threshold))
                data["face"][typ] = int((z * S).lower().floor().unique_fmpz()) - 400000
                threshold = Q(data["face"][typ], S)
            budget = []
            for i in range(3):
                j, k = (i + 1) % 3, (i + 2) % 3
                _, _, q, u, v, y, d0, d1, d2 = feat[i]
                grad = gp[i] - pp[i] * q + P[i] * u - P[j] * v - P[k] * y
                grad -= L[i] * d0 + (L[j] - L[i]) * d1 + (L[k] - L[i]) * d2
                budget.append(dx[i] * grad)
            if z + sum(budget) > threshold:
                return 1
            if depth > 40 and update:
                data["face"][typ] -= 500000
                threshold = Q(data["face"][typ], S)
            axis = max(range(3), key=lambda j: float(budget[j].rad()))
        else:
            axis = max(range(3), key=lambda j: box[j][1] - box[j][0])
        a, b = box[axis]
        m = (a + b) / 2
        return sum(
            visit(box[:axis] + (q,) + box[axis + 1 :], depth + 1)
            for q in ((a, m), (m, b))
        )

    total = 0
    for typ, t in enumerate(types):
        order = [(i, j) for i in range(3) for j in range(i + 1, 3) if t[i] == t[j]]
        labels = [v // C for v in t]
        opp = [v % C for v in t]
        edge = [eid[labels[i - 2], labels[i - 1]] for i in range(3)]
        L = [arb(lam[labels[i - 2]] + lam[labels[i - 1]]) for i in range(3)]
        sg = [((a > b) - (a < b)) * (eid[a, b] + 1) for a, b in zip(labels, opp)]
        threshold = faces[typ]
        total += sum(visit(box, 0) for box in product(blocks, repeat=3))
        if update and typ % 20 == 0:
            print(typ, total, flush=True)
    if update:
        Path(path).write_text(json.dumps(data, separators=(",", ":")) + "\n")
    print(
        Path(path).name, len(types), "face types", total, "accepted boxes", flush=True
    )
    return data


if __name__ == "__main__":
    for name in sys.argv[1:] or sorted(HERE.glob("table*.json")):
        verify(name)
