"""Relabel the candidate hull so its first missing edge has a specified representative."""

from pathlib import Path
import tempfile, sys, time
import trial
from multiprocessing import get_context
from proof import np, ROOT, I, J, graphs
from longproof import REP, perms, PERMS, regular, coverage
from finish import canonical
from edge import code


def partition():
    coverage()
    g = code((ROOT / "maps/h6.txt").read_text().splitlines()[221])
    assert canonical(graphs()[1235]) == canonical(g)
    ix = [
        tuple(sorted((PERMS[221][i], PERMS[221][j]))) for i, j in zip(I, J, strict=True)
    ]
    T = {i for i, v in enumerate(regular(221)) if v < 0}
    assert T == set(np.flatnonzero(trial.labels(g) < 0))
    remain = T.copy()
    cells = []
    for e in REP:
        a, b = ix[e]
        orb = {ix.index(tuple(sorted((p[a], p[b])))) for p in perms()}
        assert e in orb and orb <= remain
        for p in perms():
            assert {
                ix.index(tuple(sorted((p[ix[m][0]], p[ix[m][1]])))) for m in remain
            } == remain
        cells.append((g, e, remain.copy()))
        remain -= orb
    assert not remain
    return cells


def one(i):
    g, e, r = cells[i]
    start = time.monotonic()
    v = []
    for j, y, x in trial.fit(g, 4, lo=2, hi=6, turn=2, force=e, allowed=r):
        v.append(round(float(y), 6))
        if y > -0.032 and j >= 1:
            break
    print(i, e, len(r), v, round(time.monotonic() - start, 2), flush=True)
    np.save(work / f"branch{i}", x)


def run(dest, jobs):
    global cells, work
    work = dest
    cells = partition()
    trial.build(work, 24, 26, True)
    with get_context("fork").Pool(jobs) as pool:
        pool.map(one, range(len(cells)), chunksize=1)


if __name__ == "__main__":
    run(Path(sys.argv[1]), int(sys.argv[2]))
