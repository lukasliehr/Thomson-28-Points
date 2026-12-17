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
        marks[position(REPS[5])] = 6
    score = fit.run(
        221,
        d=24,
        r=27,
        warm=init,
        tag=f"cap{width}-{mu}-",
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
    from modes import SIGNS, dot

    for k in range(3):
        for s in SIGNS:
            y = [[s[a] * p[a - k] for a in range(3)] for p in x]
            perm = [next(i for i, p in enumerate(x) if dot(p, z) > 0.999) for z in y]
            safe.discard(position((perm[4], perm[11])))
    assert len(safe) == 54
    with Pool(4) as p:
        p.map(runfit, [(870, m) for m in (9, 12, 15, 8)], chunksize=1)
