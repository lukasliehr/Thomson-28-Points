"""Round the LP solution for independent verification."""

import numpy as np, sys, json
from pathlib import Path

src, dest = sys.argv[1:]
x = np.load(src)
data = {
    k: np.rint(x[k] * 1e13).astype("int64").tolist()
    for k in ("h", "c", "lam", "tr", "mu", "ell", "dual")
}
if "phi" in x.files:
    data["phi"] = int(round(float(x["phi"]) * 1e13))
data["c"] -= 10**6
data["h"] = [max(0, r) for r in data["h"]]
data["mu"] = [[max(0, r) for r in row] for row in data["mu"]]
Path(dest).write_text(json.dumps(data, indent=1) + "\n")
