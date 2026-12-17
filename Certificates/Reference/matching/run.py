"""Price every dual matching without listing any of its edge subsets."""

from pathlib import Path
from collections import Counter
import argparse, sys, time, lzma, tempfile
import numpy as np
from trial import ROOT, HERE
import sweep, measure, refit_dual, second, finalfit, special, adapt, fours, turncheck

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def strengthen(scores, records):
    assert all(0 <= i < len(scores) and len(v) == 10 for i, v in records.items())
    for i, v in records.items():
        scores[i] = np.maximum(scores[i], v)


def summary(scores, write=False):
    """The upper coverage tests use integer signs, with equality left open."""
    assert scores.shape == (4702, 10) and scores.dtype == np.int64
    W = [s.split()[0] for s in lzma.open(ROOT / "residual/hulls.xz", "rt")]
    reduced = {
        s.split()[0]: int(s.split()[1])
        for s in lzma.open(ROOT / "high/reduced.xz", "rt")
    }
    assert len(set(W)) == 4702 and len(reduced) == 3695 and set(reduced) <= set(W)
    active = [i for i, w in enumerate(W) if w in reduced]

    def profile(i):
        d = list(map(len, W[i].split(",")))
        return d.count(4), d.count(7)

    for i in active:
        # The previous price on the chosen labelled hull is another bound.
        scores[i, 2:] = np.maximum(scores[i, 2:], reduced[W[i]] // 10000)
    worst = min(int(scores[i, l]) for i in active for l in range(2, 7))
    print("Minimum at two to six quadrilaterals, in millionths", worst, flush=True)
    assert worst >= -50575
    keep = {}
    for i in active:
        f, b = profile(i)
        counts = [str(k) for k in range(2, 10) if scores[i, k] <= 0]
        if counts:
            keep[i] = f"{i} {f} {b} " + "".join(counts)
    path = HERE / "remaining.txt"
    data = "hull n4 n7 L\n" + "".join(s + "\n" for s in keep.values())
    if write:
        path.write_text(data)
    expected = path.read_text().splitlines()
    assert expected[0] == "hull n4 n7 L"
    closed = {}
    for line in expected[1:]:
        i, f, b, L = line.split()
        i = int(i)
        assert i in active and i not in closed and (int(f), int(b)) == profile(i)
        assert L and set(L) <= set("23456789")
        closed[i] = set(map(int, L))
    for i in active:
        for l in range(2, 10):
            assert l in closed.get(i, ()) or scores[i, l] > 0, (i, l, scores[i, l])
    for n in range(2, 10):
        ids = [i for i, ls in closed.items() if n in ls]
        print(
            "Quadrilaterals",
            n,
            "remaining",
            len(ids),
            "minimum",
            min(int(scores[i, n]) for i in active),
            "profiles",
            sorted(Counter(map(profile, ids)).items()),
            flush=True,
        )
    print(
        "Cover",
        len(closed),
        "maps and",
        sum(map(len, closed.values())),
        "map/count pairs",
        flush=True,
    )
    print(
        "PASS  All other hull and count pairs excluded with no pentagon and L >= 2.",
        flush=True,
    )


def verify(work, jobs, low=False):
    start = time.monotonic()
    work.mkdir(parents=True, exist_ok=True)
    cuts = {
        int(s.split()[0]): [] for s in (HERE / "quads.txt").read_text().splitlines()[1:]
    }
    folder = work / "round"
    sweep.run(work, jobs, folder)
    scores = np.array(
        measure.measure(folder, work, jobs, work / "first", cuts=cuts), dtype=np.int64
    )
    ids = sorted(set(refit_dual.active(scores)) | set(adapt.tasks()))
    print("First pass after the tightened table", len(ids), flush=True)
    if ids:
        refit_dual.run(work / "alternate", ids, jobs)
        strengthen(
            scores,
            second.run(work / "alternate", ids, jobs, work / "second", cuts=cuts),
        )
    ids = sorted(set(refit_dual.active(scores)) | set(adapt.tasks()))
    print("After the second pass", len(ids), flush=True)
    if ids:
        finalfit.run(work, ids, jobs)
        strengthen(
            scores,
            second.run(work / "third", ids, jobs, work / "last", final=True, cuts=cuts),
        )
    if low:
        # At this point all three passes have priced counts 0 through 9.
        # Subsequent restricted cells need only cover the higher counts.
        sys.path.insert(0, str(ROOT / "shallow"))
        from check_low import check_first_passes

        check_first_passes(scores[:, :2])
    with tempfile.TemporaryDirectory() as d:
        strengthen(scores, special.run(Path(d), jobs))
    summary(scores)
    fours.verify(jobs)
    adapt.run(work, jobs)
    turncheck.run(work, jobs, cuts=cuts)
    import project

    project.verify(cuts)
    print("Elapsed", round(time.monotonic() - start, 2), "seconds", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("jobs", type=int, nargs="?", default=3)
    parser.add_argument(
        "--out", type=Path, help="Preserve numerical proposals for later checks"
    )
    parser.add_argument(
        "--low", action="store_true", help="Include the zero- and one-deletion cover"
    )
    opt = parser.parse_args()
    assert 1 <= opt.jobs <= 32
    if opt.out is not None:
        verify(opt.out.resolve(), opt.jobs, opt.low)
    else:
        with tempfile.TemporaryDirectory() as d:
            verify(Path(d), opt.jobs, opt.low)
