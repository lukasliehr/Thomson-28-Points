"""Fit the row-221 cell once its ordinary edges have been bounded."""

from peel import *
from multiprocessing import Pool

sys.path.insert(0, str(HERE.parent / "maps" / "search"))
import fit


def runfit(args):
    width, mu = args
    w = np.load(HERE.parent / "maps/factors.npz")
    init = tuple(w[k + "G"] for k in "fhb")
    fit.base = dest
    marks = {e: 5 for e in safe}
    if width > 850:
        marks[position(REPS[-1])] = 7
    score = fit.run(
        221,
        d=24,
        r=27,
        warm=init,
        tag=f"end{width}-{mu}-",
        edge=width / 1000,
        contact=0.903,
        num=1.0,
        deep=True,
        mu=mu / 1000,
        marked=marks,
        cutoff=0.815,
    )
    print("result", width, mu, score, score + 1.33 * mu / 1000, flush=True)


if __name__ == "__main__":
    dest = Path(sys.argv[1]).resolve()
    x = candidate()
    edges = orbits(x)
    safe = {i for i, v in enumerate(types(221)) if v < 0} - {position(e) for e in edges}
    assert len(safe) == 66
    with Pool(4) as p:
        p.map(
            runfit,
            [
                (k, m)
                for k in (855, 857, 860, 865, 870)
                for m in (12, 15, 17)
                if not (dest / f"end{k}-{m}-221.npz").exists()
            ],
            chunksize=1,
        )
