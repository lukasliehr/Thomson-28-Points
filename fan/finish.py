"""Verify graph-specific exclusions for the remaining pentagon placements."""
from pathlib import Path
import sys
import lzma
import time
import tempfile
from multiprocessing import get_context
from collections import Counter

import boost, target, pure
from rooted import catalog

HERE = Path(__file__).resolve().parent
if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def solve(row):
    i, k, p, mixed, solo, turn, depth, mask, lower = row
    assert 0 <= mask < 64 and 0 <= i < len(target.gs)
    assert 0 <= mixed <= 2 and 0 <= solo <= 2 and mixed + solo > 0
    assert 0 <= turn <= 2 and depth in (-1, 0, 1, 2, 3, 4, 7)
    origin = boost.np.load(source / f"b{i}.npy", allow_pickle=False)
    assert origin.shape == (28 * 15 * 16 + 28 + 5 * 378 + 2,)
    assert origin.flags.c_contiguous and origin.dtype == boost.np.float64
    score = [-10**9] * 6
    target.fitlib = first
    if mixed:
        _, x = target.fitt(i, k, p, -1, origin)
        if mixed == 2:
            _, x = target.fitt(i, k, p, 1, x)
        score = boost.bound(target.gs[i], [(k, p)], x, tol=22, pieces=80)[k, p]
    if solo:
        _, x = pure.singlefit(i, k, p, origin)
        if solo == 2:
            _, x = pure.singlefit(i, k, p, x, phase=1)
        if depth > 0:
            target.fitlib = second
            for phase in range(1, depth+1):
                _, x = pure.singlefit(i, k, p, x, phase=min(phase, 4), turn=turn)
        tol, pieces = (22, 80) if depth == -1 else (1, 248) if depth == 7 else (4, 136)
        q = pure.price(target.gs[i], k, p, x, tol=tol, pieces=pieces, turn=turn)
        score[0] = max(score[0], q)
    return score


def run(folder, jobs):
    global source, first, second
    source = folder.resolve() / "round"
    assert source.is_dir() and 1 <= jobs <= 32
    start = time.monotonic()
    target.gs, rows = boost.rows()
    groups = catalog(target.gs, rows)
    assert len(groups) == 838 and sum(map(len, groups)) == 1030
    schedule = [tuple(map(int, s.split())) for s in (HERE/"schedule.txt").read_text().splitlines()]
    assert len(schedule) == len(groups)
    assert [r[:3] for r in schedule] == [g[0] for g in groups]
    assert all(len(r) == 9 for r in schedule)
    print("Placements", sum(map(len, groups)), "rooted representatives", len(groups), flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        boost.build(work)
        target.build_fit(work)
        first = target.fitlib
        target.build_fit(work, tight=True)
        second = target.fitlib
        with get_context("fork").Pool(jobs) as pool:
            result = []
            for j, score in enumerate(pool.imap(solve, schedule), 1):
                result.append(score)
                row = schedule[j-1]
                if score[0] < row[8] or any(v <= 0 and not (row[7] & (1 << q)) for q, v in enumerate(score)):
                    print("Insufficient proposal", j-1, row, score, flush=True)
                if j % 100 == 0 or j == len(schedule):
                    print("Checked",j,"seconds",round(time.monotonic()-start,1),flush=True)
    for r, score in zip(schedule, result, strict=True):
        i, k, p, mixed, solo, turn, depth, mask, lower = r
        assert score[0] >= lower and lower > -1000000, (i, k, p, score[0], lower)
        assert all(v > 0 or mask & (1 << q) for q, v in enumerate(score)), (r, score)
    print("Least L=2 surplus in millionths",min(s[0] for s in result),flush=True)
    print("L    placements    rooted    hulls    degree counts",flush=True)
    for q in range(6):
        live = [g for g,r in zip(groups,schedule) if r[7] & (1<<q)]
        rows = [r for g in live for r in g]
        degrees = Counter((target.gs[i].count("E"),target.gs[i].count("H")) for i,_,_ in rows)
        print(q+2,len(rows),len(live),len(set(i for i,_,_ in rows)),sorted(degrees.items()),flush=True)
        if q == 0:
            print("Remaining L=2 representatives", [g[0] for g in live],flush=True)
    print("PASS. All exclusions and lower bounds checked.",flush=True)


if __name__ == "__main__":
    run(Path(sys.argv[1]), int(sys.argv[2]) if len(sys.argv)>2 else 1)
