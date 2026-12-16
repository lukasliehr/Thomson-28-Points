"""Four-point stationary exclusion of short nonedges."""

import json
from functools import lru_cache
from math import factorial
from pathlib import Path

from check import P, Q, U, bern, derivative, prove_lp, require, x
from flint import arb, arb_poly, ctx

ctx.prec = 96
HERE = Path(__file__).parent


def read(name):
    return json.loads((HERE / name).read_text())


data = read("certificate.json")
p = [Q(v, data["scale"]) for v in data["p"]]
data = read("jets.json")
scale = 10**14
b = [[Q(v, scale) for v in row] for row in data["beta"]]
c = Q(data["c"], scale)
m = Q(data["m"], scale)
require(len(p) == len(b) == 16 and all(len(row) == 3 for row in b))
for l in range(16):
    for k in range(3):
        require(not b[l][k] or (l >= max(1, k) and p[l] > 0))


def certify_free():
    r = x
    t = 1 - r * r / 2
    T = 1 - t * t
    z = [sum(b[l][j] * derivative(P[l], j)(t) for l in range(1, 16)) for j in range(3)]
    A = r * r + r**3 * (z[0] - m - T * z[2])
    B = c + r**3 * z[1]
    D = 2 * r**3 * z[2]
    F = A + D * T
    polys = [F, F**2 - B**2 * T, -D, 4 * A * D - B**2, B**2 - 4 * D**2 * T]

    def subdivide(rows, depth=0):
        a, b, d, e, f = rows
        if min(a) > 0 and min(b) > 0 and (min(d) >= 0 or min(e) > 0 or min(f) > 0):
            return 1
        require(depth < 30)

        def half(row):
            l = []
            r = []
            while row:
                l.append(row[0])
                r.append(row[-1])
                row = [(v + w) / 2 for v, w in zip(row, row[1:])]
            return l, r[::-1]

        return sum(subdivide(x, depth + 1) for x in zip(*(half(row) for row in rows)))

    return subdivide([bern(g, Q(562, 1000), Q(2)) for g in polys])


def cost_poly(i, j, k):
    return derivative(
        sum(P[l] * b[l][i] * b[l][j] / p[l] for l in range(1, 16) if p[l]), k
    )


def constant():
    diag = sum(
        b[l][k] ** 2 * Q(factorial(l + k), factorial(l - k) * (2 if k else 1)) / p[l]
        for l in range(1, 16)
        if p[l]
        for k in range(min(l, 2) + 1)
    )
    return 12 * (24 * p[0] - sum(p)) - U + 96 * m - 2 * diag


def polynomials():
    t = x
    T = 1 - t * t
    C = cost_poly
    A = C(2, 2, 2)
    B = C(2, 2, 3)
    D = C(2, 2, 4)
    return [
        -C(0, 0, 0) + 2 * T * C(0, 2, 2) - T**2 * D + 4 * t * T * B + (2 * T + 4) * A,
        -C(0, 1, 1) + T * C(1, 2, 3) - 2 * t * C(1, 2, 2),
        -2 * C(0, 2, 2) + 2 * T * D - 8 * t * B - 4 * A,
        -C(1, 1, 2),
        -C(1, 1, 1),
        -2 * C(1, 2, 3),
        -4 * C(1, 2, 2),
        -4 * D,
        -16 * B,
        -8 * A,
    ]


G = polynomials()


@lru_cache(None)
def tables(i):
    a = Q(i, 32)
    return [
        [arb_poly([arb(q) for q in derivative(g(x + a), k).coeffs()]) for g in G]
        for k in range(3)
    ]


def costs(t, K):
    i = int(float(t.mid()) * 32)
    e = t - arb(Q(i, 32))
    R = tables(i)
    f = (2 - 2 * t).sqrt()
    y = 1 / f
    a = [y, 1 / f**3, 3 / f**5, 15 / f**7]
    P = []
    for k in range(K + 1):
        g = [q(e) for q in R[k]]
        g[0] += a[k]
        g[1] += arb(c) * a[k + 1]
        P.append(g)
    return P


def terms(u, v, s):
    A = u + v
    B = u * v
    return [1, A, u * u + v * v, B, s, A * B, s * A, B * B, B * s, s * s]


def terms1(u, v, s, p, q, r):
    A = u + v
    B = u * v
    C = p + q
    D = p * v + q * u
    return [
        0,
        C,
        2 * (u * p + v * q),
        D,
        r,
        C * B + A * D,
        r * A + s * C,
        2 * B * D,
        D * s + B * r,
        2 * s * r,
    ]


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def angular(alpha, beta, z):
    # alpha=cos(theta_i+theta_j), beta=cos(theta_i-theta_j), z=(1+cos(phi_i-phi_j))/2
    L = (1 - alpha * alpha).sqrt()
    da = 1 - alpha * alpha
    db = 1 - beta * beta
    t = alpha + z * (beta - alpha)
    if t > arb(Q(843, 1000)):
        return True
    if not t < 1:
        return False
    s = z * (alpha + beta) - alpha
    A = 2 * (1 - z) * L
    B = (1 - z) ** 2 * da - z * z * db
    C = -2 * L
    D = -2 * ((1 - z) * da + z * db)
    E = 2 * (da - db)
    r = alpha + beta
    dt = beta - alpha
    T = [
        1,
        A,
        2 * ((1 - z) ** 2 * da + z * z * db),
        B,
        s,
        A * B,
        s * A,
        B * B,
        B * s,
        s * s,
    ]
    T1 = [
        0,
        C,
        4 * (z * db - (1 - z) * da),
        D,
        r,
        C * B + A * D,
        r * A + s * C,
        2 * B * D,
        D * s + B * r,
        2 * s * r,
    ]
    T2 = [
        0,
        0,
        4 * (da + db),
        E,
        0,
        2 * C * D + A * E,
        2 * r * C,
        2 * (D * D + B * E),
        E * s + 2 * D * r,
        2 * r * r,
    ]
    g, g1, g2 = costs(t, 2)
    return dot(g, T2) + 2 * dt * dot(g1, T1) + dt * dt * dot(g2, T) > 0


def polar(a, b, mode):
    R = (1 - a * a).sqrt()
    S = (1 - b * b).sqrt()
    t = a * b + mode * R * S
    if t > arb(Q(843, 1000)) and mode == 0:
        return True
    u = R * b - mode * a * S
    v = S * a - mode * b * R
    s = R * S + mode * a * b
    T = terms(u, v, s)
    g, g1 = costs(t, 1)
    if mode == -1:
        # directional derivative in azimuth cosine at -1
        if not (
            R * S * dot(g1, T) + dot(g, terms1(u, v, s, -a * S, -b * R, a * b)) > 0
        ):
            return False
    # Positive derivatives in each height.
    T1 = terms1(u, v, s, -t, s, -v)
    T2 = terms1(u, v, s, s, -t, -u)
    return u * dot(g1, T) + dot(g, T1) > 0 and v * dot(g1, T) + dot(g, T2) > 0


def interval(a, b):
    return arb((a + b) / 2, (b - a) / 2)


def split(fn, boxes, depth=0):
    v = [interval(a, b) for a, b in boxes]
    if fn(*v):
        return 1
    if depth > 40:
        print("failed", v)
        require(False)
    i = max(
        range(len(boxes)),
        key=lambda i: (boxes[i][1] - boxes[i][0]) * (1 if i < 2 else Q(1, 2)),
    )
    a, b = boxes[i]
    m = (a + b) / 2
    return sum(
        split(fn, boxes[:i] + [x] + boxes[i + 1 :], depth + 1) for x in [(a, m), (m, b)]
    )


def pair(a, b, k):
    R = (1 - a * a).sqrt()
    S = (1 - b * b).sqrt()
    t = a * b + k * R * S
    u = R * b - k * a * S
    v = S * a - k * b * R
    s = R * S + k * a * b
    return dot(costs(t, 0)[0], terms(u, v, s))


def shape():
    d = Q(903, 1000)
    r = Q(562, 1000) ** 2
    X = d * d / 2 - r
    h = (1 - arb(d * d / 4)).sqrt()
    B = arb(constant()) + pair(h, h, -1)
    worst = 10
    for i in range(512):
        x = i * X / 512
        x1 = (i + 1) * X / 512
        y = x1 / (
            1 - max(2 * x1 / (r + x1), 4 * x1 / (d * d) + (2 * (X - x1) / (d * d)) ** 2)
        )
        H = h + arb(x) / (2 * h)
        A = h - arb(y) / (2 * h)
        require(
            H >= arb(Q(892, 1000)) and H <= arb(Q(944, 1000)) and A > arb(Q(798, 1000))
        )
        score = B + 2 * pair(h, H, 0) + 2 * pair(h, A, 0) + pair(H, A, -1)
        require(score > arb(Q(17, 10000)))
        worst = min(worst, float(score.lower()))
    print("Minimum four-point surplus", worst)


def geometry():
    d = Q(903, 1000)
    r = Q(562, 1000) ** 2
    T = 1 - r / 2
    X = d * d / 2 - r
    L, U = Q(892, 1000), Q(944, 1000)
    A = Q(798, 1000)
    # Height bounds for a pair that might fail to be exposed.
    require(0 < X and 4 * X < d * d)
    require(
        1 - d * d / 4 > L * L
        and T < Q(919, 1000) ** 2
        and T * T < U * U * (1 - d * d / 4)
    )
    # beta_min is at U,A and alpha_min at L,A.
    require(U * A < Q(95, 100))
    require((1 - U * U) * (1 - A * A) > (Q(95, 100) - U * A) ** 2)
    require(L * A > Q(438, 1000))
    require((1 - L * L) * (1 - A * A) < (L * A - Q(438, 1000)) ** 2)
    require(2 * U * U - 1 < Q(79, 100))
    # The upper estimate for x/R^2 + b^2/R^2 is increasing in x.
    require(2 * X / (r + X) < 1 and 4 * X / (d * d) < 1)


def main():
    prove_lp(p)
    geometry()
    print("Free incidence leaves", certify_free(), flush=True)
    shape()
    for k in [-1, 0]:
        box = [
            (Q(892, 1000), Q(944 if k == -1 else 919, 1000)),
            (Q(798, 1000), Q(944, 1000)),
        ]
        print(
            "Polar leaves at cosine",
            k,
            split(lambda a, b: polar(a, b, k), box),
            flush=True,
        )
    print(
        "Convexity leaves",
        split(angular, [(Q(438, 1000), Q(79, 100)), (Q(95, 100), Q(1)), (Q(0), Q(1))]),
    )
    print("PASS. Every chord of length at most 0.903 is an exposed hull edge.")


if __name__ == "__main__":
    main()
