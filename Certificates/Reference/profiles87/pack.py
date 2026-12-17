"""Round proposed coefficients and leave the final validation to check.py."""

from pathlib import Path
import numpy as np, sys, json

S = 10**12


def pack(key):
    path = Path(key)
    data = np.load(path)
    H = data["H"].copy()
    H[[0, 2]] += 4e-9
    obj = {
        k: v.tolist()
        if k in ["options", "labels", "longmax"]
        else np.rint(v * S).astype("int64").tolist()
        for k, v in data.items()
    }
    obj["H"] = np.rint(H * S).astype("int64").tolist()
    obj["c"] = np.rint((data["c"] - 5.0e-7) * S).astype("int64").tolist()
    name = Path("r%d_%d%d%d%d.json" % tuple(obj["options"][:5]))
    if "longmax" in obj:
        if not obj["longmax"]:
            obj["options"][0] = 900
            ids = [i for i, row in enumerate(obj["labels"]) if row[0] <= 7]
            for tag in ["coeff", "labels"]:
                obj[tag] = [obj[tag][i] for i in ids]
            for tag in ["longmax", "mu", "ell"]:
                obj.pop(tag)
            name = Path("r%d_%d%d%d%d.json" % tuple(obj["options"][:5]))
            name.write_text(json.dumps(obj, indent=1) + "\n")
            return
        name = Path(
            "g%d_%d_%d.json" % (obj["options"][1], obj["options"][2], obj["longmax"])
        )
        for key in ["L", "ell"]:
            obj[key] = max(0, obj[key])
        obj["J"] = [max(0, x) for x in obj["J"]]
        obj["mu"] = [[max(0, x) for x in row] for row in obj["mu"]]
        obj["dual"][-1] = max(0, obj["dual"][-1])
    name.write_text(json.dumps(obj, indent=1) + "\n")


if __name__ == "__main__":
    for key in sys.argv[1:]:
        pack(key)
