"""Fit edge-specific changes to a common triangle table. No numerical assertion is used in the proof."""

from pilot import *
from pathlib import Path

here = Path(__file__).resolve().parent


def fit(N=40):
    C, h, l, W, price = setup(here.parent / "sieve/short900.json")
    a = np.linspace(0.562, 0.90, N)
    d = np.linspace(0.90, 1.092, N)
    X = np.stack(np.meshgrid(d, a, a), axis=-1).reshape(-1, 3)
    A = X * X
    B = np.roll(A, -1, 1)
    Z = np.roll(A, 1, 1)
    ok = (
        4 * A[:, 1] * A[:, 2] - (A[:, 1] + A[:, 2] - A[:, 0]) ** 2
        >= A.prod(1) / 0.546**2
    )
    X = X[ok]
    A = A[ok]
    B = B[ok]
    Z = Z[ok]
    cc = (B + Z - A) / (2 * np.sqrt(B * Z))
    S = np.arcsin(cc / np.sqrt(1 - A / 4))
    ang = S.sum(1)[:, None] - S
    G = (1 / X - legval(1 - A * 0.5, h)).sum(1) / 2
    t = X - 0.75
    H = np.stack([t, t * t, t * t * t], axis=1)
    L = np.full((C, C, C, C, len(G)), 1.0e3)
    for i, j, x, y in product(range(C), repeat=4):
        base = G - ang @ l[[i, x, y]]
        for p, q in product(range(C), repeat=2):
            k = tuple(sorted((C * i + j, C * x + p, C * y + q)))
            z = base - W[x, p] @ H[:, :, 1].T - W[y, q] @ H[:, :, 2].T - price[k]
            L[i, j, x, y] = np.minimum(L[i, j, x, y], z)
    u = (X[:, 0] - 0.90) / 0.192
    basis = np.stack([(1 - u) ** 2, 2 * u * (1 - u), u * u], axis=-1)
    bc = basis * cc[:, 0, None] * 2

    def pricepair(a, b):
        # Bound m*2 cos, add a signed quadratic multiple on each face.
        selected = np.arange(0, len(a), max(1, len(a) // 90))
        constraints = [
            np.c_[bc[selected], i * basis[selected], np.ones(len(selected))]
            for i in [1, -1]
        ]
        rhs = [v[selected] for v in [a, b]]
        for j in range(45):
            res = linprog(
                [0] * 6 + [-1],
                A_ub=np.vstack(constraints),
                b_ub=np.hstack(rhs),
                bounds=[(0, 0.3)] * 3 + [(-0.3, 0.3)] * 3 + [(-1, 1)],
                options={"threads": 1, "primal_feasibility_tolerance": 1e-10},
            )
            assert res.success
            z = res.x
            worst = 0
            for sign, v in [(1, a), (-1, b)]:
                f = v - bc @ z[:3] - sign * basis @ z[3:6] - z[6]
                ids = np.argsort(f)[:3]
                worst = min(worst, f[ids[0]])
                constraints.append(np.c_[bc[ids], sign * basis[ids], np.ones(len(ids))])
                rhs.append(v[ids])
            if worst > -1e-8:
                break
        z[6] += worst - 0.00045
        return np.rint(z * 1.0e10).astype(int).tolist()

    keys = list(combinations_with_replacement(range(C), 2))
    rows = []
    for t, (i, j) in enumerate(keys):
        for x, y in keys:
            v = pricepair(L[i, j, x, y], L[j, i, x, y])
            if i == j:
                v[3:6] = [0] * 3
            print(i, j, x, y, v[-1] * 2.0e-10, flush=True)
            rows.append(v)
    return rows


if __name__ == "__main__":
    (here / "change.json").write_text(json.dumps(fit(), separators=(",", ":")) + "\n")
