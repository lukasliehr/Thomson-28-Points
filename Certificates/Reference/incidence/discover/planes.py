"""Generate integer supporting planes for the final incidence enumeration."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from count import FEES, Row, basic, survivors, describe, evaluate, S, json
import numpy as np
from scipy.optimize import linprog


def generate():
    rows = {k: Row(k, eps) for k, eps in FEES.items()}
    cuts = basic(rows)
    out, lower = survivors(cuts)
    describe(out, lower)
    extra = {}
    for key, r in rows.items():
        A = []
        B = []
        for d, k, e, g, a, b, score in r.terms():
            if b + e > 1:
                continue
            A.append(list(np.eye(5)[d - 4]) + [k, e, a, b])
            B.append(score / S)
        A = np.asarray(A)
        for n4, n7, n8, L, p in out:
            if any(evaluate(c, n4, n7, n8, L, p) > 0 for c in extra.values()):
                continue
            if n4 + n7 + n8 < 2 and p == 0:
                continue
            target = np.array(
                [
                    n4,
                    12 - 2 * n4 + n7 + 2 * n8,
                    16 + n4 - 2 * n7 - 3 * n8,
                    n7,
                    n8,
                    2 * L,
                    p,
                    2 * (L - p),
                    2 * p,
                ]
            )
            res = linprog(
                -target, A, B, bounds=(-2, 2), method="highs", options={"threads": 1}
            )
            if not res.success:
                continue
            rates = tuple(int(round(t * S)) for t in res.x[-4:])
            c = r.supports(list(rates), True)
            if evaluate(c, n4, n7, n8, L, p) > 0:
                extra[(key, rates)] = c
        print(key, len(extra), flush=True)
    # Greedy subset with identical exclusions
    planes = []
    while out:
        if not extra:
            break
        k = max(extra, key=lambda k: sum(evaluate(extra[k], *n) > 0 for n in out))
        cover = extra.pop(k)
        kept = [n for n in out if evaluate(cover, *n) <= 0]
        if len(kept) == len(out):
            break
        planes.append(k)
        out = kept
        cuts.append(cover)
    Path("planes.json").write_text(json.dumps(planes, indent=1) + "\n")
    print("planes", len(planes), flush=True)
    describe(*survivors(cuts))
    print([r for r in out if r[0] + r[1] + 3 * r[2] >= 8][:50])


if __name__ == "__main__":
    generate()
