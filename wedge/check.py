"""Sharp hull-edge thresholds by marked vertices of valence four."""

from pathlib import Path
from functools import lru_cache
from itertools import combinations_with_replacement, product
import json, sys
from flint import fmpq as Q, fmpq_poly as Poly, arb, ctx

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "separators"))
from kernel import positive, legendre


def require(v, detail="invalid witness"):
    if not v:
        raise ArithmeticError(detail)


def prove(top, m, D, eps, high=False):
    knee = Q(78 if high else 80, 100)
    ctx.prec = 96
    hi = Q(top, 1000)
    lo = Q(562, 1000)
    v = json.loads((HERE / ("high.json" if high else f"q{m}.json")).read_text())
    require(len(v) == 3 * D + 12 and all(type(t) == int for t in v))
    v = [Q(t, 10**12) for t in v]
    h = [v[j : j + D] for j in range(0, 3 * D, D)]
    c, u, b = [v[j : j + 3] for j in range(3 * D, 3 * D + 9, 3)]
    q, transfer, loss = v[-3:]
    require(loss >= 0 and transfer >= 0)
    for a, z, t in zip(*h):
        require(a >= 0 and t >= 0 and a * t >= z * z)
    H = [legendre(y) for y in h]
    x = Poly([0, 1])
    for i in range(3):
        positive(1 - x * (H[i] + c[i]), Q(903, 1000), 2)
    J = [-1 - x * x * g.derivative() for g in H]
    Z = arb.pi() * 2
    P = min((d * u[d >= 6] + Z * b[d >= 6] - q * d).lower() for d in range(4, 9))
    LB = (
        (28 - m) * P
        + (156 - 4 * m) * q
        + m * (4 * u[2] + Z * b[2])
        - loss * m * (m - 1)
    )
    if high:
        require(m == 2 and top == 850 and u[1] > q)
        LB += 2 * (u[1] - q)
    LB += (
        ((28 - m) * (27 - m) // 2 - 78 + 4 * m) * c[0]
        + m * (24 - m) * c[1]
        + (m * (m - 1) // 2) * c[2]
    )
    tol = Q(eps, 10**6)
    LB -= ((28 - m) * sum(h[0]) + m * sum(h[2])) / 2 + 52 * tol
    print(m, "marks", "hull max", top, "lower bound", LB, flush=True)
    require(LB > arb("310.491543"))

    @lru_cache(None)
    def side(seg, id, sign):
        a, b = seg
        mid, r = (a + b) / 2, (b - a) / 2
        y = arb(mid, r)
        z = arb(mid)
        g = arb((1 / mid - H[id](mid)) / 2)
        T = J[id](Poly([mid, r]))
        gp = arb(T[0], sum(abs(t) for t in T.coeffs()[1:])) / (2 * y * y)
        if a >= knee:
            g += sign * transfer * (10 * (z - knee)) ** 2
            gp += sign * transfer * 20 * (10 * (y - knee))
        return y, z, arb(0, r), g, gp

    def boxcheck(box, n=0):
        require(n < 75, (box, lab))
        if any(box[i][0] > box[j][1] for i, j in order):
            return 0
        y, x, dx, g, gp = zip(*(side(s, k, h) for s, k, h in zip(box, edge, sg)))
        A, B, C = [v * v for v in y]
        a, c, d = [v * v for v in x]
        det = (
            4 * a * c
            - (a + c - d) ** 2
            - a * c * d
            + (A - a) * (2 * (B + C - A) - B * C)
            + (B - c) * (2 * (C + A - B) - C * A)
            + (C - d) * (2 * (A + B - C) - A * B)
        )
        if det > 0:
            z = sum(g) + base
            bound = []
            R = det.sqrt()
            for i in range(3):
                j = (i + 1) % 3
                k = (i + 2) % 3
                r, s, t = x[i], x[j], x[k]
                z -= (
                    lam[i]
                    * ((s * s + t * t - r * r) / (s * t * (4 - r * r).sqrt())).asin()
                )
                r, s, t = y[i], y[j], y[k]
                U, V, W = r * r, s * s, t * t
                grad = (
                    gp[i]
                    - (
                        lam[i] * r * (V + W - U) / (4 - U)
                        + (
                            (lam[j] - lam[i]) * (U + V - W)
                            + (lam[k] - lam[i]) * (U + W - V)
                        )
                        / r
                    )
                    / R
                )
                bound.append(dx[i] * grad)
            if z + sum(bound) > 0:
                return 1
            require(not z < 0, (lab, sg, x, z))
            i = max(range(3), key=lambda j: float(bound[j].rad()))
        else:
            i = max(range(3), key=lambda j: box[j][1] - box[j][0])
        a, c = box[i]
        h = (a + c) / 2
        return sum(
            boxcheck(box[:i] + (s,) + box[i + 1 :], n + 1) for s in [(a, h), (h, c)]
        )

    cuts = [lo, knee, hi]
    blocks = list(zip(cuts, cuts[1:]))
    tot = 0
    for lab in combinations_with_replacement(range(3), 3):
        if lab[1] == 2:
            continue
        order = [(i, j) for i in range(3) for j in range(i + 1, 3) if lab[i] == lab[j]]
        marked = lab[2] == 2
        edge = [1, 1, 0] if marked else [0] * 3
        lam = [arb(b[lab[i - 2]] + b[lab[i - 1]]) for i in range(3)]
        for miss in [0, 1] if marked and m > 1 else [0]:
            sg = [0, 0, 1 - miss] if marked else [-1] * 3
            base = tol + loss * miss - sum(u[i] for i in lab)
            tot += sum(boxcheck(box) for box in product(blocks, repeat=3))
    print("certified leaves", tot, flush=True)


if __name__ == "__main__":
    if len(sys.argv) == 1 or "high" in sys.argv[1:]:
        prove(850, 2, 19, 64, True)
    for args in [(815, 1, 20, 110), (843, 2, 24, 39), (850, 3, 20, 180)]:
        if len(sys.argv) == 1 or str(args[1]) in sys.argv[1:]:
            prove(*args)
