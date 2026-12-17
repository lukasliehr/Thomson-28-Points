"""Refine a fixed-count region until each surviving contact graph is specified."""

from fit import *
import fit, counts, lower, kernel, tempfile
from collections import defaultdict, Counter


def expand(i, L, p, first):
    for edge, child, opt in counts.extra(i, p, L):
        remaining = L - sum(s == 3 for e, s in child)
        assert remaining >= 0
        # The first additional mark on a nonsymmetric hull uses the shared
        # interval for all counts. Later calls can force the last choices.
        if not first and (remaining == 0 or opt[1][L].bit_count() == remaining):
            fixed = {e for e, a in child if a == 3}
            if remaining:
                fixed.update(j for j in range(78) if opt[1][L] >> j & 1)
            assert len(fixed) == L
            full = tuple((a, 3 if a in fixed else 0) for a in range(78))
            end = domain.cell(i, full)
            if end is None:
                continue
            assert end[1] == {L: 0}
            yield full, True
        else:
            assert remaining > 0
            yield child, False


def start(parent):
    i, k, j, L = parent
    return counts.started((i, k, j), L)


def trial(job):
    parent, p, full, x = job
    i, k, j, L = parent
    opt = domain.cell(i, p)
    z = fit.tune(opt[0], x, L, mode=1)
    ans = counts.evaluate_cell(i, opt, z)[L]
    return ans, z if ans <= 0 and not full else None


def analyze(jobs):
    parents = [
        tuple(map(int, s.split()))
        for s in (HERE / "follow.txt").read_text().splitlines()
    ]
    assert len(parents) == len(set(parents))
    for i, k, j, L in parents:
        assert (i, k, j) in counts.paths and L in domain.cell(i, counts.paths[i, k, j])[
            1
        ]
    t = time.monotonic()
    with get_context("fork").Pool(jobs) as pool:
        points = pool.map(start, parents, chunksize=1)
        todo = []
        for parent, x in zip(parents, points, strict=True):
            i, k, j, L = parent
            for p, full in expand(i, L, counts.paths[i, k, j], i != 1235):
                todo.append((parent, p, full, x))
        final = defaultdict(list)
        live = []
        print(
            "Parent regions",
            len(parents),
            "seconds",
            round(time.monotonic() - t, 1),
            flush=True,
        )
        while todo:
            children = []
            for job, (value, z) in zip(
                todo, pool.imap(trial, todo, chunksize=1), strict=True
            ):
                parent, p, full, _ = job
                i, k, j, L = parent
                if value > 0 or full:
                    final[parent].append(value)
                    if value <= 0:
                        ids = tuple(a for a, s in p if s == 3)
                        assert len(ids) == L and len(p) == 78
                        live.append((i, k, j, L, ids, value))
                else:
                    for c, end in expand(i, L, p, False):
                        children.append((parent, c, end, z))
            print(
                "Trials",
                len(todo),
                "new children",
                len(children),
                "open terminal positions",
                len(live),
                "seconds",
                round(time.monotonic() - t, 1),
                flush=True,
            )
            todo = children
    return {h: min(final[h], default=1) for h in parents}, live


def run(folder, jobs, write):
    start = time.monotonic()
    domain.setup_node()
    counts.paths = allcells()
    counts.attempts = defaultdict(set)
    for line in (HERE / "plan.txt").read_text().splitlines():
        i, k, j, L = map(int, line.split())
        counts.attempts[i, k, j].add(L)
    with tempfile.TemporaryDirectory() as d:
        d = Path(d)
        kernel.build(d)
        fit.setup(folder, d)
        print("Compiled.", flush=True)
        fit.initialize(jobs)
        lower.prepare(170)
        print("Prepared", round(time.monotonic() - start, 1), "seconds", flush=True)
        scores, live = analyze(jobs)
    text = "hull orbit mark L bound\n" + "".join(
        " ".join(map(str, (*key, v))) + "\n" for key, v in sorted(scores.items())
    )
    positions = "hull orbit mark L bound deletions\n" + "".join(
        " ".join(map(str, (i, k, j, L, v, *ids))) + "\n"
        for i, k, j, L, ids, v in sorted(live)
    )
    for name, s in [("prices.txt", text), ("positions.txt", positions)]:
        path = HERE / name
        if write:
            path.write_text(s)
        assert path.read_text() == s
    print(
        "PASS  All selected regions covered. Open positions",
        sorted(Counter((a, l) for a, k, j, l, ids, v in live).items()),
        flush=True,
    )
    print("Elapsed seconds", round(time.monotonic() - start, 1), flush=True)


if __name__ == "__main__":
    run(Path(sys.argv[1]), int(sys.argv[2]), "--write" in sys.argv)
