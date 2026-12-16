"""Gram-basin extension for the regular graph."""

import ctypes
import os
import subprocess
import sys
import tempfile
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
LOCAL = HERE.parent / "local"
sys.path.insert(0, str(LOCAL))
from bound import chord
from candidate import (
    PAIRS,
    A,
    M,
    Mat,
    N,
    candidate,
    check,
    ctx,
    dot,
    hessian,
    identity,
    positive,
    sub,
)
from check import (
    COLS,
    KAPPA,
    SCALE,
    SIZE,
    L,
    form,
    null_matrix,
    positive_trial,
    rounded,
)
from trial import corrections

MARKED = "--marked" in sys.argv
ORBIT = "--orbit" in sys.argv
if ORBIT:
    PATH, RADIUS, GRAM, ETA, EXTRAS, PROPOSAL = (
        "orbit.npz",
        ".4657",
        "2.000",
        200,
        76,
        0.466,
    )
elif MARKED:
    PATH, RADIUS, GRAM, ETA, EXTRAS, PROPOSAL = (
        "marked.npz",
        ".500",
        "2.300",
        200,
        84,
        0.502,
    )
else:
    PATH, RADIUS, GRAM, ETA, EXTRAS, PROPOSAL = (
        "trial.npz",
        ".5193",
        "2.480",
        194,
        88,
        0.520,
    )
LONG = {(0, 9), (1, 8), (2, 11), (3, 10)}


def window(x, i, j, r):
    if r < 1:
        if ORBIT and r > A(".8"):
            return A(".562"), A("1.447")
        if MARKED and (i, j) in LONG:
            check(r > A(".8"), "long reference edge")
            return A(".562"), A("1.092")
        return A(".562"), A(".90")
    check(r > 1, "nonedge")
    k = sum(dot(x[i], p) > A(".6") and dot(x[j], p) > A(".6") for p in x)
    return A(["1.14", ".97", ".90" if ORBIT else ".903"][min(k, 2)]), A(2)


def arrays(x, data, rad, theta, ke, eta):
    F, ell, abc, caps = [data[k] for k in ("F", "ell", "abc", "caps")]
    index = tuple(map(int, data["indices"]))
    signs = tuple(map(int, data["sign"]))
    check(
        len(index) == len(signs)
        and all(0 <= i < L for i in index)
        and all(abs(i) == 1 for i in signs),
        "constraint list",
    )
    extra = len(index) + N
    check(extra == EXTRAS and extra <= 512, "constraint count")
    Q = Mat(M, M)
    VX = data["X"]
    VM = data["M"]
    check(VX.shape == (N, M, M) and VM.shape == (len(index), M, M), "multiplier layout")

    def add_constraint(t, bias, direction, u, coef):
        k = 2 * L + N + t
        row = coef.tolist()
        combo = [row[j][l] * (1 + int(j != l)) for j, l in COLS]
        Z[k, M:] = rounded(combo)
        R[k, :M] = rounded(direction)
        R[k, M:] = rounded(a * bias for a in u)
        return combo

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
        [(A(1) / 2 - t) * v for t, v in zip(theta, ell, strict=True)]
        + [
            A("0.999999")
            * (1 + int(j != k))
            * (ell[j] * theta[j] + ell[k] * theta[k])
            / (2 * rad**2)
            for j, k in COLS
        ]
    )
    fr = f.tolist()
    fv = [Mat(fr[3 * i : 3 * i + 3]) for i in range(N)]
    Z = np.zeros((2 * L + N + extra, SIZE), np.int64)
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
        raw = tuple(map(int, abc[3:, e]))
        au, av = [A(q) / 1000 for q in raw]
        cap_e = tuple(map(int, caps[:, e]))
        t, lo, hi = cap_e
        lb, ub = window(x, i, j, r)
        check(
            (t * r) ** 2 > 20000 * rad**2 and lo * r < 100 * lb and hi * r > 100 * ub,
            "chord interval",
        )
        chord(eta, t, lo, hi, abc0)
        chord(eta, t, lo, hi, raw, True)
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
        for t, idx in enumerate(index):
            if idx != e:
                continue
            sign = signs[t]
            P = Mat(VM[t].tolist()) * A(2) ** -24
            C = P.transpose() * P
            offset = (r**2 - (ub if sign > 0 else lb) ** 2) * sign / 2
            Q += C * offset
            vv = add_constraint(t, A(sign) / 4, [sign * y for y in q], U, C)
            for k, y in enumerate(vv):
                ru[k] += sign * y / 4
        R[e, M:] = rounded(ru)
        R[L + e, M:] = rounded(rv)
    for i in range(N):
        j = 2 * L + i
        Z[j, M:] = rounded(W[i])
        R[j, :M] = rounded(lin[i])
        C = Mat(VX[i].tolist()) * A(2) ** -25
        C += C.transpose()
        direction = (Mat([list(x[i])]) * fv[i]).entries()
        vv = add_constraint(len(index) + i, A(1) / 4, direction, W[i], C)
        R[j, M:] = rounded(y + z / 4 for y, z in zip(quad[i], vv))
    correction = np.zeros((M, M), dtype=np.int64)
    for i in range(M):
        for j in range(i, M):
            y = Q[i, j] * 2**26
            n = round(float(y))
            check(abs(y - n) < 1, "quadratic rounding")
            correction[i, j] = correction[j, i] = n - (M if i == j else 0)
    return (
        correction,
        np.array(diag, dtype=np.int64),
        np.ascontiguousarray(Z.T),
        np.ascontiguousarray(R.T),
    )


def certify(library, x):
    data = np.load(HERE / PATH)
    radius, gram, ke = map(A, [RADIUS, GRAM, "20"])
    eta = int(ETA)
    check(0 < eta < 500, "scalar weight")
    theta = [A(int(t)) / 1000 for t in data["theta"]]
    check(len(theta) == M and all(0 < t < A(1) / 2 for t in theta), "positive weights")
    check(
        0 < radius < 1
        and 0 < gram < 5
        and gram < (A(28) / 3 - radius**2 / 2) * radius**2,
        "Gram conversion",
    )
    C, diag, Z, R = arrays(x, data, radius, theta, ke, eta)
    # The numerical scaling used for the null polynomial is independent
    # of the radius in the energy inequality. Its coefficients are checked.
    K = null_matrix(*corrections(data, Z, R, PROPOSAL, SCALE))
    check(-(2**50) < int(C.min()) and int(C.max()) < 2**50, "quadratic size")
    K[:M, :M] += C
    print(
        "PASS  Chord bounds, basis and polynomial correction. Testing matrix.",
        flush=True,
    )
    LL = positive_trial(diag, K, Z, R)
    inputs = [diag, K, Z, R, LL]
    for v, shape in zip(
        inputs,
        [
            (SIZE,),
            (SIZE, SIZE),
            (SIZE, 2 * L + N + EXTRAS),
            (SIZE, 2 * L + N + EXTRAS),
            (SIZE, SIZE),
        ],
    ):
        check(
            v.dtype == np.int64 and v.flags.c_contiguous and v.shape == shape,
            "integer layout",
        )
    result = library.verify_positive(*(ctypes.c_void_p(a.ctypes.data) for a in inputs))
    check(result == 0, f"integer residual test failed at {result}")
    print(f"PASS  D <= {float(radius):.4f} or G <= {float(gram):.5f}.")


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
                f"-DEXTRAS={EXTRAS}",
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
        ctx.prec = 112
        certify(library, x)


if __name__ == "__main__":
    main()
