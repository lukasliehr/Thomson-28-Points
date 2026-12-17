"""Generate integer proposals with two or three selected fours."""

from pathlib import Path
import numpy as np, json, sys

HERE = Path(__file__).resolve().parent


def pack(m):
    D = 21
    x = np.load(f"tmp/extra{m}.npy")
    x[:D] += 5e-9
    x[2 * D : 3 * D] += 5e-9
    x[3 * D : 3 * D + 3] -= 8e-7
    a = x[3 * D :]
    j = np.where(a[13:-1] > 1.0e-10)[0]
    assert len(j) == 1 and 6 <= j[0] <= 11
    knot = 70 + 2 * (j[0] - 6)
    v = np.r_[x[: 3 * D], a[:11], a[12], a[13 + j[0]], a[-1]]
    (HERE / f"p{m}.json").write_text(
        json.dumps([int(knot)] + np.rint(v * 1e12).astype(int).tolist()) + "\n"
    )


if __name__ == "__main__":
    if len(sys.argv) > 1:
        sys.path.insert(0, str(HERE.parent / "wedge"))
        from high import price

        for m, k in [(3, 0), (2, 3)]:
            np.save(f"tmp/extra{m}", price(857, m, k, L=21, N=58))
    for m in [2, 3]:
        pack(m)
