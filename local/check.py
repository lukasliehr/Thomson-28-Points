"""Larger certified neighborhoods through a quartic sum-of-squares test."""

import ctypes
import os
import subprocess
import tempfile
from itertools import combinations_with_replacement
from pathlib import Path

import numpy as np
from candidate import (
    PAIRS,
    A,
    M,
    Mat,
    N,
    candidate,
    check,
    ctx,
    curvature,
    dot,
    hessian,
    identity,
    positive,
    sub,
)
from scalar import chord
from trial import corrections

HERE = Path(__file__).resolve().parent
KAPPA = 24
COLS = list(combinations_with_replacement(range(M), 2))
L = len(PAIRS)
D = len(COLS)
SIZE = M + D
SCALE = 2**40


def null_matrix(pos, coeff):
    check(
        pos.dtype == np.int32
        and coeff.dtype == np.int32
        and pos.shape == coeff.shape
        and pos.ndim == 1,
        "integer correction format",
    )
    check(0 <= pos[0] and pos[-1] < SIZE**2 and np.all(pos[1:] > pos[:-1]), "indices")
    u, v = pos // SIZE, pos % SIZE
    check(np.all(u >= v), "lower triangle")
    # Index i means c_i times the sentinel 1. Index M+j means the
    # product of the two coordinates in COLS[j]. The sentinel has index M.
    pairs = np.array([(i, M) for i in range(M)] + COLS, dtype=np.int32)
    keys = np.column_stack([pairs[u], pairs[v]])
    keys.sort(axis=1)
    code = np.zeros(len(u), np.int64)
    for z in keys.T:
        code = code * (M + 1) + z
    ix = np.argsort(code)
    indices = np.r_[0, 1 + np.flatnonzero(np.diff(code[ix]))]
    weights = coeff.astype(np.int64) * (1 + (u != v).astype(np.int64))
    check(
        np.all(np.add.reduceat(weights[ix], indices) == 0),
        "nonzero polynomial correction",
    )
    ans = np.zeros((SIZE, SIZE), np.int64)
    ans[u, v] = ans[v, u] = coeff
    return ans


def round1(x):
    y = x * SCALE
    n = round(float(y))
    check(abs(y - n) < 1, "one unit rounding")
    return n


def rounded(z):
    return [round1(x) for x in z]


def form(b):
    h = b.transpose() * b
    return [h[j, k] * (1 + int(j != k)) for j, k in COLS]


def arrays(x, F, ell, abc, rad, theta, ke, eta):
    h = hessian(x, KAPPA)
    alpha = A(eta) / 1000
    gamma = alpha / (4 * (1 - 2 * alpha))
    tau = (1 - 3 * alpha) / (1 - 2 * alpha)
    f = Mat(F.tolist())
    ell = list(map(A, ell.tolist()))
    check(all(v > 0 for v in ell), "positive quadratic coefficients")
    positive(f.transpose() * f - identity(M) * A("0.999999"))
    g = f.transpose() * h * f
    for i in range(M):
        g[i, i] -= ell[i]
    positive(g)
    diag = rounded(
        [(A(1) / 2 - theta) * v for v in ell]
        + [
            theta * A("0.999999") * (1 + int(j != k)) * (ell[j] + ell[k]) / (2 * rad**2)
            for j, k in COLS
        ]
    )
    fr = f.tolist()
    fv = [Mat(fr[3 * i : 3 * i + 3]) for i in range(N)]
    Z = np.zeros((2 * L + N, SIZE), np.int64)
    R = np.zeros_like(Z)
    W = [form(b) for b in fv]
    lin = [
        [ke * z / 2 for z in (Mat([list(x[i])]) * fv[i]).entries()] for i in range(N)
    ]
    quad = [[(ke / 4 - A(KAPPA) / 8) * z for z in w] for w in W]
    for e, (i, j) in enumerate(PAIRS):
        v = sub(x[i], x[j])
        r = dot(v, v).sqrt()
        abc0 = tuple(map(int, abc[:3, e]))
        a, b, c = [A(q) / 1000 / r**5 for q in abc0]
        if eta:
            raw = tuple(map(int, abc[3:, e]))
            au, av = [A(q) / 1000 for q in raw]
            for step, coeffs, flag in [(5, abc0, False), (10, raw, True)]:
                t = step * int(np.ceil(float(100 * A(2).sqrt() * rad / r) / step))
                step = 10 if flag else 1
                lo = step * int(np.floor(float(A("56.2") / r) / step))
                hi = step * int(np.ceil(float(200 / r) / step))
                check(
                    (t * r) ** 2 > 20000 * rad**2
                    and lo * r < A("56.2")
                    and hi * r > 200,
                    "chord interval",
                )
                chord(eta, t, lo, hi, coeffs, flag)
        else:
            tm = next(k for k in range(1, 10) if 2 * rad**2 < (A(k) * r / 10) ** 2)
            chord(0, 10 * tm, 0, 200, abc0)
        df = fv[i] - fv[j]
        U = form(df)
        q = (Mat([list(v)]) * df).entries()
        V = [q[k] * q[t] * (1 + int(k != t)) / r**2 for k, t in COLS]
        Z[e, M:] = rounded(U)
        Z[L + e, M:] = rounded(V)
        R[e, :M] = rounded(tau * 3 * z / (2 * r**5) for z in q)
        R[L + e, :M] = rounded(-tau * 5 * z / (2 * r**5) for z in q)
        ru = [a * y - b * z / 2 for y, z in zip(U, V)]
        rv = [c * z - b * y / 2 for y, z in zip(U, V)]
        if eta:
            m = gamma / r**3
            um = m * au / 2
            vm = m * av / 2
            for k, t in enumerate(q):
                lin[i][k] += m * t
                lin[j][k] += m * t
            for k, (u, vv) in enumerate(zip(U, V)):
                p = W[i][k] + W[j][k]
                w = um * u + vm * vv
                ru[k] -= um * p
                rv[k] -= vm * p
                quad[i][k] -= w
                quad[j][k] -= w
        R[e, M:] = rounded(ru)
        R[L + e, M:] = rounded(rv)
    for i in range(N):
        j = 2 * L + i
        Z[j, M:] = rounded(W[i])
        R[j, :M] = rounded(lin[i])
        R[j, M:] = rounded(quad[i])
    return (
        np.array(diag, dtype=np.int64),
        np.ascontiguousarray(Z.T),
        np.ascontiguousarray(R.T),
    )


def positive_trial(diag, K, Z, R):
    block = (Z.astype(float) / SCALE) @ (R.astype(float).T / SCALE)
    T = (block + block.T) / 2 + K.astype(float) / 2**26
    T[np.diag_indices(SIZE)] += diag.astype(float) / SCALE - 2.0**-15
    lower = np.linalg.cholesky(T)
    lower[np.abs(lower) < 1.0e-11] = 0.0
    return np.ascontiguousarray(np.rint(SCALE * lower), dtype=np.int64)


def certify(library, x, stationary):
    if stationary:
        data = np.load(HERE / "equilibrium.npz")
        radius, gram, theta, ke = map(A, ["0.38", "1.33", "0.315", "20"])
        eta = 180
        beta = A("0.072")
        ratios = [A("21.1"), A("9.26")]
        slopes = [
            ("0.70", "0.0026"),
            ("0.90", "0.0024"),
            ("1.10", "0.0013"),
            ("1.33", "0.00004"),
        ]
    else:
        data = np.load(HERE / "certificate.npz")
        radius, gram, theta, ke = map(A, ["0.275", "0.70", "0.275", "20"])
        eta = 0
        beta = A("0.099")
        ratios = [A(21), A("9.295")]
        slopes = [
            ("0.40", "0.0035"),
            ("0.50", "0.003"),
            ("0.65", "0.00079"),
            ("0.70", "0.00004"),
        ]
    mu = A(28) / 3
    f = Mat(data["F"].tolist())
    positive(identity(M) * A("1.000001") - f.transpose() * f)
    check(
        all(
            (1 - A(eta) / 500) * theta * A(t) > beta * A("1.000001")
            for t in data["ell"].tolist()
        ),
        "reserve",
    )
    check((2 * mu.sqrt() + radius) ** 2 < 2 * ratios[0], "upper Gram")
    check(mu - radius**2 / 2 > ratios[1], "lower Gram")
    for cutoff, slope in slopes:
        for ratio in ratios:
            check(
                beta / ratio * (1 - A(cutoff) / (ratio * radius**2)) > A(slope),
                f"growth {cutoff}",
            )
    check(gram < (mu - radius**2 / 2) * radius**2, "Gram to coordinate conversion")
    diag, Z, R = arrays(x, data["F"], data["ell"], data["abc"], radius, theta, ke, eta)
    K = null_matrix(*corrections(data, Z, R, radius, SCALE))
    print(
        "PASS  Chord bounds, basis and polynomial correction. Testing matrix.",
        flush=True,
    )
    LL = positive_trial(diag, K, Z, R)
    inputs = [diag, K, Z, R, LL]
    for v, shape in zip(
        inputs,
        [(SIZE,), (SIZE, SIZE), (SIZE, 2 * L + N), (SIZE, 2 * L + N), (SIZE, SIZE)],
    ):
        check(
            v.dtype == np.int64 and v.flags.c_contiguous and v.shape == shape,
            "integer layout",
        )
    result = library.verify_positive(*(ctypes.c_void_p(a.ctypes.data) for a in inputs))
    check(result == 0, f"integer residual test failed at {result}")
    print("PASS  " + ", ".join(f"slope {h} through {g}" for g, h in slopes))
    print(
        f"PASS  {'stationary and separated' if stationary else 'unconditional'}  D <= {float(radius):.4f} or G <= {float(gram):.4f}."
    )


def main():
    ctx.threads = 2
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / "positive.so"
        subprocess.run(
            [
                os.environ.get("CXX", "g++"),
                "-std=c++20",
                "-O3",
                "-shared",
                "-fPIC",
                "-pthread",
                str(HERE / "positive.cpp"),
                "-o",
                str(path),
            ],
            check=True,
        )
        library = ctypes.CDLL(str(path))
        library.verify_positive.argtypes = [ctypes.c_void_p] * 5
        library.verify_positive.restype = ctypes.c_int
        x = candidate()
        curvature(x)
        ctx.prec = 112
        import sys
        for stationary in ((True,) if "--stationary" in sys.argv else (False, True)):
            certify(library, x, stationary)


if __name__ == "__main__":
    main()
