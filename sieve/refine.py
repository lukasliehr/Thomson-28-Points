"""Numerically propose improved face bounds for the hard representatives."""

from finish import *
import search.fit as fit


def run(i):
    fit.base = dest
    fit.types = lambda idx: labels(rows[idx])
    z = np.load(dest / f"t{i}.npz")
    warm = tuple(z[k] * s for k, s in [("F", S), ("h", A), ("B", A)])
    score = fit.run(
        i, d=22, r=25, warm=warm, tag="new", edge=width / 1000, num=1.0, deep=True
    )
    print("refined", i, score, flush=True)


if __name__ == "__main__":
    dest = Path(sys.argv[1]).resolve()
    width = int(sys.argv[2])
    rows = (dest / "left15-16-108").read_text().splitlines()
    scores = {
        int(l.split()[1]): float(l.split()[2])
        for l in open(sys.argv[3])
        if l.startswith("fit ")
    }
    ix = [inds[0] for inds in representatives(rows) if scores.get(inds[0], 0) < 0.0055]
    print("refine", len(ix), ix, flush=True)
    with Pool(int(sys.argv[4])) as p:
        p.map(run, ix, chunksize=1)
