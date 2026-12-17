"""Optional LP and QP searches. Run separately in a fresh directory."""

import os

os.environ["OPENBLAS_NUM_THREADS"] = "1"
import json
from pathlib import Path

import numpy as np
from direct import fixed
from numpy.polynomial.legendre import legval, legvander
from scipy.optimize import linprog

N = 28
U = 310.491543


def lp(d, res=5000, minr=0, penalty=lambda r: 0.0, verbose=True):
    r0 = np.linspace(max(minr, 0.1), 2, res)

    def solve(r):
        x = 1 - r**2 / 2
        P = legvander(x, d)
        c = -0.5 * N * np.r_[N - 1, -np.ones(d)]
        b = 1 / r - penalty(r)
        ls = linprog(
            c,
            A_ub=P,
            b_ub=b,
            bounds=(0, None),
            method="highs",
            options={
                "threads": 1,
                "dual_feasibility_tolerance": 1e-8,
                "primal_feasibility_tolerance": 1e-9,
            },
        )
        return ls

    r = r0
    ls = solve(r)
    for i in range(3):
        basis = -ls.ineqlin.marginals > 1e-7
        r = np.unique(
            np.clip(
                np.r_[
                    r,
                    (
                        r[basis, None]
                        + np.arange(-5, 6) * (r0[1] - r0[0]) / 10 ** (i + 1)
                    ).flatten(),
                ],
                r0[0],
                2,
            )
        )
        ls = solve(r)
    p = ls.x
    b = -ls.fun
    gap = U - b
    v = 1 / r - legval(1 - r**2 / 2, p)
    if verbose:
        print("d", d, "lb", b, "gap", gap, "minr", r[v <= gap][0])
        print("coeffs", [(i, round(float(z), 6)) for i, z in enumerate(p) if z > 1e-8])
        w = -ls.ineqlin.marginals
        print(
            "nodes",
            [
                (round(float(z), 6), round(float(a), 6))
                for z, a in zip(r, w)
                if a > 1e-7
            ],
        )
    return p, b


def generate(folder):
    folder.mkdir(exist_ok=True, parents=True)
    scale = 10**14

    def quantize(x):
        return int(round(x * scale))

    p = lp(15, res=4000, verbose=False)[0]
    p[0] -= 5e-9
    raw = list(map(quantize, p))
    p = np.array(raw) / scale
    pairs = []
    mind = 0.459
    for j in [520, 550, 560, 562]:
        val, h, c = fixed(j / 1000, p, 3, 35, 5, mind=mind, full=True, keep_mesh=False)
        print("distance", j, "margin", val - U, flush=True)
        pairs.append([j, quantize(c), list(map(quantize, h))])
        mind = j / 1000
    (folder / "certificate.json").write_text(
        json.dumps(dict(scale=scale, p=raw, pairs=pairs), indent=2) + "\n"
    )


if __name__ == "__main__":
    generate(Path("."))
