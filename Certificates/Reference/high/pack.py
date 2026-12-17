"""Numerical proposals. All signs and all intervals must pass the independent verifier."""

from pathlib import Path
import numpy as np, sys, json


def pack(src, path):
    x = np.load(src, allow_pickle=False)
    A = {
        k: np.rint(x[k] * 1e13).astype("int64").tolist()
        for k in ("h", "c", "lam", "tr", "mu", "psi", "ell", "dual")
    }
    A["c"] -= 1000000
    A["h"] = [max(0, r) for r in A["h"]]
    A["mu"] = [[max(0, r) for r in row] for row in A["mu"]]
    Path(path).write_text(json.dumps(A, separators=(",", ":")) + "\n")


if __name__ == "__main__":
    pack(*sys.argv[1:])
