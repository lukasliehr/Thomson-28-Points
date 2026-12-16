"""Candidates with all deletions in the twelve-element orbit. Root two deletions using only automorphisms."""

from pathlib import Path
import tempfile, sys, time, itertools
import trial
from multiprocessing import get_context
from orbit import partition
from proof import np, ROOT, I, J, graphs
from masks import elist, actions


def split():
    g, e, r = partition()[-1]
    E = elist()
    assert set(E) == r and E[0] == e
    # The previously checked group permutations induce these actions on the final orbit.
    res = {}
    for n in range(2, 7):
        for chosen in itertools.combinations(range(12), n):
            possible = [tuple(sorted(a[x] for x in chosen)) for a in actions()]
            # Prefer a large gap, then a short final gap to the tail.
            best = max(
                (u for u in possible if u[0] == 0), key=lambda u: (u[1], -u[-1], u)
            )
            res.setdefault(best[1], set()).add(best)
    out = []
    for k, W in sorted(res.items()):
        allowed = {E[j] for w in W for j in w}
        mandatory = [e, E[k]]
        lo = min(map(len, W))
        hi = max(map(len, W))
        out.append((g, mandatory, allowed, lo, hi))
    return out


def one(i):
    g, e, r, lo, hi = cells[i]
    start = time.monotonic()
    v = []
    for j, y, x in trial.fit(g, 4, lo=lo, hi=hi, turn=2, force=e, allowed=r):
        v.append(round(float(y), 6))
        if y > -0.038 and j >= 1:
            break
    print(i, e, len(r), lo, hi, v, round(time.monotonic() - start, 2), flush=True)
    np.save(work / f"pair{i}", x)


def run(dest, jobs):
    global cells, work
    work = dest
    cells = split()
    print("subcases", len(cells), flush=True)
    trial.build(work, 24, 26, True)
    with get_context("fork").Pool(jobs) as pool:
        pool.map(one, range(len(cells)), chunksize=1)


if __name__ == "__main__":
    run(Path(sys.argv[1]), int(sys.argv[2]))
