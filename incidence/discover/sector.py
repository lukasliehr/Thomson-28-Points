import sys, pathlib

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2] / "caps"))
from direct import U, factorial, np, sp, clarabel
from scipy.special import lpmv


def sector(a, p, rad=0.9, n=26, rk=5, iters=4, verbose=False):
    # open sector cos(phi)>a has no r<radius
    L = 27
    keys = [(l, k) for l in range(1, len(p)) if p[l] for k in range(0, min(rk, l + 1))]
    D = len(keys)
    B = L * (L * p[0] - sum(p)) / 2 - U
    q = np.r_[np.zeros(D), 0, -L]
    H = sp.diags(np.r_[np.ones(D), 0, 0], format="csc")
    settings = clarabel.DefaultSettings()
    settings.verbose = False
    settings.tol_gap_abs = 1e-10
    settings.tol_gap_rel = 1e-10
    settings.tol_feas = 1e-10
    settings.max_threads = 1
    Z = np.vstack(
        [
            np.stack(np.meshgrid(np.linspace(rlo, rhi, 2 * n), np.linspace(-1, w, n)))
            .reshape(2, -1)
            .T
            for rlo, rhi, w in [(0.562, rad, a), (rad, 2, 1)]
        ]
    )
    for it in range(iters + 1):
        Z = np.unique(Z, axis=0)
        r, c = Z.T
        u = 1 - r * r / 2
        phi = np.arccos(c)
        v = np.sqrt(1 - u * u) * c
        F = np.stack(
            [
                lpmv(k, l, u)
                * np.cos(k * phi)
                * np.sqrt(p[l] * (1 + (k > 0)) * factorial(l - k) / factorial(l + k))
                for l, k in keys
            ],
            axis=1,
        )
        A = np.c_[F, v / r**3, np.ones(len(r))]
        so = clarabel.DefaultSolver(
            H, q, sp.csc_matrix(A), 1 / r, [clarabel.NonnegativeConeT(len(A))], settings
        ).solve()
        h = np.array(so.x)
        lb = B - so.obj_val
        if verbose:
            print(a, it, len(r), lb, so.status, "c", h[-2:], flush=True)
        if it == iters:
            break
        y = np.array(so.z)
        I = np.where(y > 1e-5)[0]
        delta = np.stack(np.meshgrid(*[np.linspace(-1, 1, 7)] * 2)).reshape(2, -1).T
        W = (Z[I, None, :] + delta * [1 / n, 2 / n] * 0.34**it).reshape(-1, 2)
        W[:, 1] = np.clip(W[:, 1], -1, 1)
        W[:, 0] = np.clip(W[:, 0], 0.562, 2)
        W1 = W.copy()
        W[:, 0] = np.maximum(W[:, 0], rad)
        W1[:, 1] = np.minimum(W1[:, 1], a)
        Z = np.vstack([Z[np.argsort(y)[-200:]], W, W1])
    return lb, h


if __name__ == "__main__":
    import json

    here = pathlib.Path(__file__).parent.parent
    data = json.loads((here.parent / "caps/certificate.json").read_text())
    p = np.asarray(data["p"]) / data["scale"]
    b, v = sector(0, p, 0.9, n=32, rk=3, iters=6)
    print("Gap", b, v[-2:], flush=True)
    keys = [(l, k) for l in range(1, len(p)) if p[l] for k in range(min(l + 1, 3))]
    w = [
        v[j]
        * (-1) ** k
        * np.sqrt(p[l] * (1 + (k > 0)) * factorial(l - k) / factorial(l + k))
        for j, (l, k) in enumerate(keys)
    ]
    out = [int(round(z * 1.0e14)) for z in [v[-1] - 0.00021, v[-2]] + w]
    (pathlib.Path("sector.json")).write_text(json.dumps(out, indent=1) + "\n")
