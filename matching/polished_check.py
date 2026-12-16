"""Fine integer replay of the last marked pairs and lower bounds on their cells."""

import isolated_check as core
from polish import subset
from collections import Counter
import sys, tempfile, time
from pathlib import Path
from multiprocessing import get_context


def run(dest, jobs, write=False, pending=False):
    core.watch = pending
    core.items, groups = core.focus()
    core.rows = core.graphs()
    core.folder = dest / "polish"
    todo = subset()
    start = time.monotonic()
    with tempfile.TemporaryDirectory() as d:
        core.kernel.build(Path(d))
        core.one(next(iter(todo)))
        with get_context("fork").Pool(jobs) as pool:
            prices = pool.map(core.one, list(todo), chunksize=1)
    remaining = [(*todo[k], v) for k, v in zip(todo, prices, strict=True) if v <= 0]
    by = Counter(r[0] for r in remaining)
    print(
        "Hulls",
        len(by),
        "pairs",
        sum(r[3] for r in remaining),
        "representatives",
        len(remaining),
        "by hull",
        sorted(by.items()),
        flush=True,
    )
    print("Least surplus in billionths", min(prices), flush=True)
    out = "hull a b multiplicity margin\n" + "".join(
        " ".join(map(str, row)) + "\n" for row in remaining
    )
    path = core.HERE / "last.txt"
    if write:
        path.write_text(out)
    assert path.read_text() == out
    print(
        "PASS  All remaining pairs represented in last.txt.",
        round(time.monotonic() - start, 1),
        "seconds",
        flush=True,
    )


if __name__ == "__main__":
    run(
        Path(sys.argv[1]), int(sys.argv[2]), "--write" in sys.argv, "--wait" in sys.argv
    )
