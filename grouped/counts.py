"""Combine certified first-deletion bounds and verify the orbit covers."""

from fit import *
import fit, lower, kernel, tempfile
from collections import defaultdict, Counter

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def evaluate_cell(i, opt, x):
    t, use, win = opt
    scores, n = lower.price(i, t, use, lower.factors(x), tol=2, pieces=170, windows=win)
    assert set(scores) == set(use)
    return scores


def preliminary(key):
    i, k, j = key
    p = paths[key]
    opt = domain.cell(i, p)
    t, use, win = opt
    x = fit.proposal(i, k, t, use)
    results = evaluate_cell(i, opt, x)
    for L in attempts[key]:
        assert L in use
        z = fit.tune(t, x, L)
        scores = evaluate_cell(i, opt, z)
        results = {l: max(v, scores[l]) for l, v in results.items()}
    return results


def started(key, L):
    i, k, j = key
    p = paths[key]
    t, use, win = domain.cell(i, p)
    x = fit.proposal(i, k, t, use)
    if L in attempts[key]:
        x = fit.tune(t, x, L)
    return x


# Binary restrictions used at a single count.
splits = [
    ((365, -1, 8), 6, 55),
    ((365, -1, 55), 3, 37),
    ((1352, -1, 66), 7, 63),
    ((1352, -1, 67), 7, 51),
    ((1352, -1, 67), 8, 3),
    ((370, -1, 38), 8, 42),
    ((370, -1, 65), 8, 5),
    ((370, -1, 29), 8, 52),
    ((1235, 3, 0), 9, 25),
]


def binary(job):
    key, L, e = job
    i, k, j = key
    p = paths[key]
    x = started(key, L)
    opt = domain.cell(i, p)
    modes = (0, 3)
    mode = 1
    if key == (365, -1, 55):
        # The only two available further deletions are both compulsory.
        assert (
            L == 3
            and opt[1][L] == (1 << 5) | (1 << 70)
            and sum(r == 3 for a, r in p) == 1
        )
        p += ((5, 3), (70, 3))
        fixed = domain.cell(i, p)
        x = fit.tune(fixed[0], x, L, mode=1)
        assert (e, 0) in p
        p = tuple((a, r) for a, r in p if a != e)
        modes = (-1, 1)
        mode = 2
    else:
        assert opt[1][L] >> e & 1
    values = []
    for side in modes:
        opt = domain.cell(i, p + ((e, side),))
        if not opt or L not in opt[1]:
            continue
        z = fit.tune(opt[0], x, L, opt[2], mode)
        values.append(evaluate_cell(i, opt, z)[L])
    return min(values, default=1)


def extensions(i, p, ordered, counts):
    # First additional deletion in the specified order. A count can be
    # skipped only if the admissible set is empty for this count.
    t, use, _ = domain.cell(i, p)
    E = domain.descriptor(i)[1]
    counts = set(counts) & set(use)
    assert len(ordered) == len(set(ordered))
    assert all(t[E[v]] == 5 for v in ordered)
    for L in counts:
        assert L > sum(r == 3 for a, r in p)
        assert use[L] & ~sum(1 << e for e in ordered) == 0
    for v in ordered:
        child = p + ((v, 3),)
        opt = domain.cell(i, child)
        if opt and counts.intersection(opt[1]):
            yield v, child, opt
        p += ((v, 0),)


def extra(i, p, L=None):
    t, use, _ = domain.cell(i, p)
    E = domain.descriptor(i)[1]
    if L is not None:
        indices = [e for e in order(i) if use[L] >> e & 1]
        return extensions(i, p, indices, [L])
    assert i == 1235
    last = set(elist())
    indices = sorted(
        (a for a, e in enumerate(E) if t[e] == 5), key=lambda m: (E[m] in last, m)
    )
    return extensions(i, p, indices, use)


def choice(key, v, p, opt):
    i, k, j = key
    L = 7 if k < 0 else min(8 if k == 3 else 6, max(opt[1]))
    t, use, _ = opt
    x = started(key, L)
    z = fit.tune(t, x, L, mode=1)
    ans = evaluate_cell(i, opt, z)
    if (k, v) == (3, 15):
        values = defaultdict(list)
        for _, _, child in extra(i, p):
            if max(child[1]) < 5:
                continue
            point = fit.tune(child[0], z, min(6, max(child[1])), mode=1)
            for l, b in evaluate_cell(i, child, point).items():
                values[l].append(b)
        for l in use:
            if l >= 5:
                ans[l] = max(ans[l], min(values[l], default=1))
    return ans


def follow(job):
    key, v, p, code = job
    return choice(key, v, p, domain.cell(key[0], p))


def exact(w):
    opt = exactcell(w)
    assert opt[1] == {len(w): 0}
    return evaluate_cell(1235, opt, fit.exact(w))[len(w)]


def analyze(jobs):
    global paths, attempts
    paths = allcells()
    attempts = defaultdict(set)
    for line in (HERE / "plan.txt").read_text().splitlines():
        i, k, j, L = map(int, line.split())
        assert (i, k, j) in paths
        attempts[i, k, j].add(L)
    for key in paths:
        attempts[key] = sorted(attempts[key])
    print(
        "Initial cells",
        len(paths),
        "further trials",
        sum(map(len, attempts.values())),
        flush=True,
    )
    start = time.monotonic()
    with get_context("fork").Pool(jobs) as pool:
        bounds = {}
        for n, (key, res) in enumerate(
            zip(paths, pool.imap(preliminary, paths, chunksize=1), strict=True), 1
        ):
            bounds[key] = res
            if n % 60 == 0 or n == len(paths):
                print(
                    "Checked",
                    n,
                    "seconds",
                    round(time.monotonic() - start, 1),
                    flush=True,
                )
        for (key, L, e), v in zip(
            splits, pool.map(binary, splits, chunksize=1), strict=True
        ):
            print("Cut", key, L, e, v, flush=True)
            bounds[key][L] = max(bounds[key][L], v)
        cells = {}
        for i, seq in ((370, [29, 51, 38, 33, 65, 27, 30, 68, 8, 26]), (870, [70, 76])):
            for j in seq:
                key = i, -1, j
                cells[key] = [7]
        for k, j in [(3, 0), (4, 0), (5, 5)]:
            key = 1235, k, j
            cells[key] = list(bounds[key])
        tasks = []
        for key in cells:
            i, k, j = key
            for v, p, _ in extra(i, paths[key], 7 if k < 0 else None):
                tasks.append((key, v, p, 0))
        print("Further deletions", len(tasks), flush=True)
        child = defaultdict(list)
        for (key, *_), scores in zip(
            tasks, pool.imap(follow, tasks, chunksize=1), strict=True
        ):
            for L, v in scores.items():
                child[key, L].append(v)
        for key, counts in cells.items():
            for L in counts:
                bounds[key][L] = max(bounds[key][L], min(child[key, L], default=1))
        fixed = dict(configurations(bounds))
        todo = [w for w, s in fixed.items() if s <= 0]
        print(
            "Last orbit",
            len(fixed),
            "classes, individual checks",
            len(todo),
            flush=True,
        )
        for w, v in zip(todo, pool.imap(exact, todo, chunksize=1), strict=True):
            fixed[w] = max(fixed[w], v)
    return bounds, fixed


def report(bounds, fixed, write):
    ledger = "hull orbit mark L score\n"
    summary = defaultdict(list)
    for (i, k, j), values in sorted(bounds.items()):
        for L, v in sorted(values.items()):
            ledger += f"{i} {k} {j} {L} {v}\n"
            if k != 6:
                summary[i, L].append(v)
    for w, v in sorted(fixed.items(), key=lambda z: (len(z[0]), z[0])):
        m = sum(1 << a for a in w)
        ledger += f"1235 7 {m} {len(w)} {v}\n"
        summary[1235, len(w)].append(v)
    parent = {}
    for line in (ROOT / "many/remaining.txt").read_text().splitlines()[1:]:
        i, L, v = map(int, line.split())
        parent[i, L] = v
    assert set(summary) == set(parent)
    out = "hull L bound open_cells\n"
    for (i, L), before in sorted(parent.items()):
        scores = summary[i, L]
        low = max(before, min(scores))
        n = sum(v <= 0 for v in scores)
        out += f"{i} {L} {low} {n}\n"
        if n:
            print(i, L, low, n, flush=True)
    for name, text in [("ledger.txt", ledger), ("summary.txt", out)]:
        path = HERE / name
        if write:
            path.write_text(text)
        assert path.read_text() == text
    print("PASS  All first-deletion and orbit covers checked.", flush=True)


def main(folder, jobs, write):
    start = time.monotonic()
    domain.setup_node()
    with tempfile.TemporaryDirectory() as d:
        d = Path(d)
        kernel.build(d)
        fit.setup(folder, d)
        print("Compiled.", flush=True)
        fit.initialize(jobs)
        lower.prepare(170)
        print("Prepared", round(time.monotonic() - start, 1), "seconds", flush=True)
        report(*analyze(jobs), write)
    print("Elapsed seconds", round(time.monotonic() - start, 1), flush=True)


if __name__ == "__main__":
    main(Path(sys.argv[1]), int(sys.argv[2]), "--write" in sys.argv)
