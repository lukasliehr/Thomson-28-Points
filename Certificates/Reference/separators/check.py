"""Check short separating cycles and the number of degree-four vertices."""

import sys, json
from functools import lru_cache
from pathlib import Path
from itertools import product
from flint import fmpq as Q, fmpq_poly, arb, ctx

from kernel import legendre, positive

ctx.prec = 96
lo, non, hi = Q(5620, 10000), Q(870, 1000), Q(1092, 1000)


def require(p):
    if not p:
        raise ArithmeticError("separator test failed")


def verify(k):
    pair = k == 2
    four = k == 7
    pent = k in (41, 42)
    require(k in (2, 3, 7, 41, 42))
    raw = json.loads(Path(__file__).with_name(f"cert{k}.json").read_text())
    require(all(type(x) == int for x in raw))
    raw = [Q(v, 10**11) for v in raw]
    L = 13 if pair or pent else 9
    h, cn, C, lam, mu = raw[:L], raw[L], raw[L + 1 : L + 5], raw[L + 5], raw[L + 6]
    if four:
        m0, m1, m2 = raw[:15], raw[15:30], raw[30:45]
        require(
            all(a >= 0 and c >= 0 and a * c >= b * b for a, b, c in zip(m0, m1, m2))
        )
        cn = raw[45:48]
        C = raw[48:50]
        lam, nu = raw[50:52]
        w = raw[52:]
        require(len(w) == 20 and min(w) >= 0)
        t = 10
        delta = Q(5, 100)
        st = Q(72, 100)
        counts = [52 - 4 * k, 4 * k]
        mu = 0
    elif pair:
        nu = raw[L + 7]
        w = raw[L + 8 :]
        t = 10
        delta = Q(5, 100)
        st = Q(72, 100)
        counts = [2, 4, 42, 4]
    else:
        nu = 0
        w = raw[L + 7 :]
        t = 6
        delta = Q(8, 100)
        st = Q(80, 100)
        counts = (
            [2 * (k // 10) - 2, 44 - 2 * (k // 10), 5, 5] if pent else [4, 40, 4, 4]
        )
        if pent:
            lower, middle, upper = arb(".56"), arb("1.02"), arb("1.16")
            require(
                2 * (arb(lo) / 2).asin() > lower
                and 2 * (arb(hi) / 2).asin() < upper < 2 * arb.pi() / 5
            )
            a0, a1 = (lower, middle) if k % 10 == 1 else (middle, upper)

            def reg(x):
                return ((arb.pi() / 5).cos() / (x / 2).cos()).asin() - 3 * arb.pi() / 10

            slope = (reg(a1) - reg(a0)) / (a1 - a0)
            offset = reg(a0) - slope * a0
        require(C[0] > C[1])
    if four:
        LB = (
            ((28 - k) * (27 - k) // 2 - (78 - 4 * k)) * cn[0]
            + (k * (24 - k)) * cn[1]
            + (k * (k - 1) // 2) * cn[2]
            + counts[0] * C[0]
            + counts[1] * C[1]
            + (2 * lam + 2 * k * nu) * arb.pi()
        )
        LB -= ((28 - k) * sum(m0) + k * sum(m2)) / 2
    else:
        require(len(w) == (7 if pair else 4) * t)
        require(min(h + w[: -t * (2 if pair else 1)] + [mu]) >= 0)
        LB = (
            300 * cn
            - 14 * sum(h)
            + (2 * lam + 4 * nu) * arb.pi()
            + sum(c * r for c, r in zip(C, counts))
        )
    print("certificate", k, "lower bound", LB, flush=True)
    require(LB > arb("310.491543"))
    X = fmpq_poly([0, 1])
    kernels = [legendre(v) for v in ((m0, m1, m2) if four else (h,))]
    for j, H in enumerate(kernels):
        positive(1 - X * (H + (cn[j] if four else cn)), non, 2)
    derivs = [-1 - X * X * H.derivative() for H in kernels]
    knots = [st + i * delta for i in range(-1, t + 1)]

    def linear(m, j):
        if j < 0:
            return 0, 0
        y = [0] + w[j * t : (j + 1) * t] + [0]
        for i, (l, r) in enumerate(zip(knots, knots[1:])):
            if l <= m <= r:
                d = (y[i + 1] - y[i]) / delta
                return y[i] + (m - l) * d, d
        return 0, 0

    @lru_cache(None)
    def side(seg, id, sign):
        a, b = seg
        mid, r = (a + b) / 2, (b - a) / 2
        y = arb(mid, r)
        z = arb(mid)
        p, dp = linear(mid, id)
        H, J = kernels[id if four else 0], derivs[id if four else 0]
        g = (1 / mid - H(mid)) / 2
        T = J(fmpq_poly([mid, r]))
        gp = arb(T[0], sum(abs(x) for x in T.coeffs()[1:])) / (2 * y * y)
        if id == (3 if pair else 2):
            # psi/4 per incidence
            if pent:
                g -= mu / 2 * (offset + slope * 2 * (z / 2).asin())
                gp -= mu * slope / (4 - y * y).sqrt()
            else:
                g -= mu / 4 * (z * z / (4 - z * z)).asin()
                gp -= (
                    mu
                    / 4
                    * (8 * y / (4 - y * y) ** 2)
                    / (1 - (y * y / (4 - y * y)) ** 2).sqrt()
                )
        if sign:
            val, der = linear(mid, (5 if id == 1 else 6) if pair else 3)
            g -= sign * val
            gp -= sign * der
        return y, z, arb(0, r), arb(g), gp, arb(p), arb(p, abs(dp) * r), arb(dp)

    def test(box, n):
        if any(box[i][0] > box[j][1] for i, j in order):
            return 0
        x, m, dx, g, gp, p, P, pp = zip(
            *(side(s, j, v) for s, j, v in zip(box, ids, sgn))
        )
        A, B, F = [v * v for v in x]
        T = 4 * A * B - (A + B - F) ** 2
        a, b, c = m
        d, e, f = (v * v for v in m)

        def plane(q):
            g0 = 4 * d * e - (d + e - f) ** 2 - q * d * e * f
            grad = tuple(
                2 * x[i] * (2 * (t + u - v) - q * t * u)
                for i, (v, t, u) in enumerate(((A, B, F), (B, F, A), (F, A, B)))
            )
            return g0, grad, g0 + sum(dx[i] * grad[i] for i in range(3))

        cap, H, rng = plane(1 / arb(".546") ** 2)
        if rng < 0:
            return 0
        det0, _, det = plane(1)
        if det > 0:
            det0 /= 4
            det /= 4
            area = (det0.sqrt() / (4 - (d + e + f) / 2)).atan()
            z = sum(g) - C[typ] - ell * area
            z -= (
                p[0] * (e + f - d) / (2 * b * c)
                + p[1] * (f + d - e) / (2 * c * a)
                + p[2] * (d + e - f) / (2 * a * b)
            )
            if eta:
                z -= eta * ((d + e - f) / (a * b * (4 - f).sqrt())).asin()
            budget = []
            grad = []
            ss = det.sqrt()
            for i, j, v in [(0, 1, 2), (1, 2, 0), (2, 0, 1)]:
                a, b, c = x[i], x[j], x[v]
                d, e, f = a * a, b * b, c * c
                deriv = gp[i] - pp[i] * (e + f - d) / (2 * b * c) + P[i] * a / (b * c)
                deriv -= P[j] * (d + e - f) / (2 * d * c) + P[v] * (d + f - e) / (
                    2 * d * b
                )
                da = a * (e + f - d) / (2 * (4 - d) * ss)
                deriv -= ell * da
                # s_3 = asin((a^2+b^2-c^2)/(ab sqrt(4-c^2)))
                if eta:
                    if i == 0:
                        ds = (d + f - e) / (2 * a * ss)
                    elif i == 1:
                        ds = (d + e - f) / (2 * a * ss)
                    else:
                        ds = da - a / ss
                    deriv -= eta * ds
                grad.append(deriv)
                budget.append(dx[i] * deriv)
            if z + sum(budget) > 0:
                return 1
            if not rng > 0:
                for i in sorted(range(3), key=lambda j: -float(budget[j].rad())):
                    if H[i].mid().contains(0):
                        continue
                    mult = (grad[i].mid() / H[i].mid()).mid()
                    if mult > 0:
                        t = [dx[j] * (grad[j] - mult * H[j]) for j in range(3)]
                        if z - mult * cap + sum(t) > 0:
                            return 1
            if z < 0 and cap > 0:
                raise ArithmeticError((k, typ, [float(u) for u in m], z))
            ix = max(range(3), key=lambda j: float(budget[j].rad()))
        else:
            ix = max(range(3), key=lambda j: box[j][1] - box[j][0])
        if n > 90:
            raise ArithmeticError((k, typ, [float(u) for u in m], z))
        a, b = box[ix]
        mid = (a + b) / 2
        return sum(
            test(box[:ix] + (s,) + box[ix + 1 :], n + 1) for s in ((a, mid), (mid, b))
        )

    ends = sorted(set([lo, hi] + [v for v in knots if lo < v < hi]))
    blocks = list(zip(ends, ends[1:]))
    for typ in range(2 if four else 4):
        if four:
            ids = [(0, 0, 0), (1, 1, 0)][typ]
            sgn = (0, 0, 0)
            ell = lam + nu * typ
            eta = -nu * typ
            C[typ] += nu * typ * arb.pi() / 2
        elif pair:
            ids = [(1, 1, 0), (2, 1, 3), (4, 4, 4), (4, 4, 3)][typ]
            sgn = [(1, 1, 0), (0, -1, 1), (0, 0, 0), (0, 0, -1)][typ]
            ell = lam - (mu if typ < 2 else 0)
            eta = 0
            if typ < 2:
                # angles s1+s2+s3 = pi/2 + T
                ell += nu
                C[typ] += nu * arb.pi() / 2
                eta = nu if typ == 0 else -nu
        else:
            ids = [(0, 0, 0), (1, 1, 1), (0, 0, 2), (1, 1, 2)][typ]
            sgn = (0, 0, [0, 0, 1, -1][typ])
            ell = lam - (mu if typ % 2 == 0 else 0)
            eta = 0
        order = [(i, j) for i in range(3) for j in range(i + 1, 3) if ids[i] == ids[j]]
        count = sum(test(box, 0) for box in product(blocks, repeat=3))
        print("class", typ, "verified leaves", count, flush=True)


if __name__ == "__main__":
    for k in map(int, sys.argv[1:]) if sys.argv[1:] else [3, 2, 41, 42, 7]:
        verify(k)
