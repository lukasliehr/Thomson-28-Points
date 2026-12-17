"""Generate integer discharging weights. The replay has no numerical LP."""

from model import *


def round_dual(path, f, s):
    data = json.loads(Path(path).read_text())
    m = Model()
    q = np.array([data["face"][ALL.index(t)] for t in m.faces]) / 1e10
    score, r = m.low(
        q,
        np.array(data["vertex"]) / 1e10,
        data["base"][0] / 1e10 - 310.491543,
        profile(f, s),
        D=1.0,
    )
    print("relaxation", score)
    p = np.rint(r.eqlin.marginals[4:] * 1.0e10).astype(np.int64)
    x = {w: int(p[i]) for i, w in enumerate(m.win)}
    over = max(
        sum(x[w] for w in windows(t)) - data["face"][ALL.index(t)] for t in m.faces
    )
    wts = {k: h - (over + 2) // 3 for k, h in x.items()}
    dd = [
        min(
            sum(wts[link(d, v, i)] for i in range(len(v)))
            for degree, v in m.stars
            if degree == d
        )
        + data["vertex"][d]
        for d in C
    ]
    print("weights", dd, "over", over)
    for a in range(2, 7):
        print(
            a,
            [
                round(
                    (
                        data["base"][0]
                        - 3104915430000
                        + sum(h * t for h, t in zip(profile(a, b), dd))
                    )
                    / 1.0e10,
                    5,
                )
                for b in range(6)
            ],
        )
    return [wts[k] for k in sorted(wts)]


if __name__ == "__main__":
    dest = Path(sys.argv[1])
    out = []
    for val in sys.argv[2:]:
        out.append(round_dual(dest, *map(int, val)))
    dest.with_suffix(".dual").write_text(json.dumps(out, separators=(",", ":")) + "\n")
