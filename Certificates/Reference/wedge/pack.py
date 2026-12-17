from pathlib import Path
import numpy as np, json


def pack(top, m, D):
    v = np.load(f"tmp/w{top}-{m}-{D}.npy")
    v[:D] += 5e-9
    v[2 * D : 3 * D] += 5e-9
    v[3 * D : 3 * D + 3] -= 8e-7
    assert np.max(abs(v[3 * D + 11 : -2])) < 1e-10
    out = np.r_[v[: 3 * D + 9], v[3 * D + 10], v[-2:]]
    data = np.rint(out * 1e12).astype(int).tolist()
    Path(f"wedge/q{m}.json").write_text(json.dumps(data) + "\n")


if __name__ == "__main__":
    for args in [(815, 1, 20), (843, 2, 24), (850, 3, 20)]:
        pack(*args)


def pack_high():
    D = 19
    v = np.load("tmp/high850-2-19.npy")
    v[:D] += 5e-9
    v[2 * D : 3 * D] += 5e-9
    v[3 * D : 3 * D + 3] -= 8e-7
    a = v[3 * D :]
    out = np.r_[v[: 3 * D], a[[0, 1, 2, 3, 4, 6, 7, 8, 10, 12, 23, 25]]]
    Path("wedge/high.json").write_text(
        json.dumps(np.rint(out * 1e12).astype(int).tolist()) + "\n"
    )


if __name__ == "__main__":
    pack_high()
