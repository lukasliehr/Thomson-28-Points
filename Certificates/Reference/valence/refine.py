"""Numerical discovery for triangulations containing a degree-eight vertex."""

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "sieve"))
from fit import *
from verify import verify


def cyclic(w):
    # Reconstruct a rotation system from ordered faces.
    a = [set(ord(c) - 97 for c in k) for k in w.split(",")]
    order = [None] * 28

    def visit(i, j, k):
        if order[i] is not None:
            return
        z = []
        for _ in range(len(a[i])):
            z.append(j)
            j, k = k, next(iter((a[i] & a[k]) - {j}))
        assert set(z) == a[i]
        order[i] = "".join(chr(c + 97) for c in z)
        for u, v in zip(z, z[1:] + z[:1]):
            visit(u, v, i)

    j = min(a[0])
    visit(0, j, min(a[0] & a[j]))
    return ",".join(order)


def train8(work, C=3):
    from pathlib import Path

    def decode(s):
        i = 0
        t = []
        while i < len(s):
            k = ord(s[i]) - 65
            t.append(s[i + 1 : i + 1 + k])
            i += 1 + k
        return ",".join(t)

    words = [
        decode(c.strip())
        for c in lzma.open(ROOT / "pending/distinct.xz", "rt")
        if "I" in c
    ]
    for f in sorted(work.glob("left1??")):
        words.extend(cyclic(x.split()[1]) for x in f.read_text().splitlines())
    print("training", len(words), flush=True)
    lib = ct.CDLL(str(work / "lib.so"))
    D = np.array([list(map(len, x.split(","))) for x in words])
    y = np.array([0, 0, 1, 1, 2] if C == 3 else [0, 1, 2, 2, 3])[D - 4]
    g = get_grid(0.015)
    for it in range(3):
        nodes, counts, _, _ = codes(words, y, C)
        nodes += 0.001
        nodes *= 28 / nodes.sum()
        counts += 0.0002
        counts *= 52 / counts.sum()
        x = fit(g, nodes, counts, C, ssize=3, cap=0.3)
        b, V, F = table(x, get_grid(0.010), C)
        val, y = evaluation(lib, words, C, b, V, F)
        print(
            "results",
            len(words),
            np.quantile(val, [0, 0.1, 0.25, 0.5, 0.75, 0.9, 1]),
            (val < 0.003).sum(),
            flush=True,
        )
        path = work / f"price{C}_{it}.json"
        pack(x, C, path)
        if val.min() > 0.004:
            break
        mask = val < 0.014
        if mask.sum() > 7:
            words = [w for w, q in zip(words, mask) if q]
            y = y[mask]


if __name__ == "__main__":
    train8(Path(sys.argv[1]), int(sys.argv[2]))
