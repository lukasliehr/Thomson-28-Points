"""One angular test per surviving adjacency, except for rows 40 and 221."""

from narrow import *
from angles import labels, require, setup, certify, U
from multiprocessing import get_context
from collections import Counter
import tempfile


def collect(rows):
    wanted = {canonical(x) for x in rows}
    answers = {}

    def add(row, key, args):
        mark = canonical(row)
        if mark in wanted:
            answers[mark] = (row, key, args)

    T = ROOT / "maps"
    codes = [code(x) for x in (T / "h6.txt").read_text().splitlines()]
    with np.load(T / "factors.npz", allow_pickle=False) as b:
        for d in [15, 20]:
            for i, f, h, r, t in zip(*(b[k + str(d)] for k in "afhbt"), strict=True):
                add(codes[i], f"regular-{i}", (f, h, r, min(35, int(t)), 110))
        for i in [37, 152, 264]:
            add(
                codes[i],
                f"regular-{i}",
                (*(b[k + "z" + str(i)] for k in "fhb"), 4, 170),
            )
    T = ROOT / "sieve"
    old = (ROOT / "pending/left900.txt").read_text().splitlines()
    for path in [T / "e900.npz", T / "extra.npz", ROOT / "mixed/mixed.npz"]:
        with np.load(path, allow_pickle=False) as b:
            for field in b.files:
                if not field.startswith("F"):
                    continue
                idx = field[1:]
                row = str(b["c" + idx].item()) if "c" + idx in b else old[int(idx)]
                tol, pieces = (45, 90) if path.name == "e900.npz" else (5, 150)
                add(row, "mixed-" + idx, (*(b[k + idx] for k in "FhB"), tol, pieces))
    with np.load(ROOT / "disk/edges.npz", allow_pickle=False) as data:
        for i, row in enumerate(data["codes"].tolist()):
            add(row, f"disk-{i}", (*(data[k + str(i)] for k in "FhB"), 12, 136))
    special = {canonical(codes[i]) for i in [40, 221]}
    require(wanted == set(answers) | special and not special.intersection(answers))
    require(len(wanted) == len(rows))
    return list(answers.values())


def one(i):
    row, key, (f, h, b, t, p) = tasks[i]

    def price(t, p):
        return certify(
            lib,
            key,
            f,
            h,
            b,
            {},
            t * U * U // 10**6,
            p,
            width=900,
            labels=labels(row),
            crossing=True,
        )

    margin = price(t, p)
    if margin <= 0:
        margin = price(2, 180)
    return key, float(margin), bool(margin > 0)


def verify(rows, jobs):
    global tasks, lib
    tasks = collect(rows)
    print(
        "angular witnesses",
        len(tasks),
        Counter(k.split("-")[0] for _, k, _ in tasks),
        flush=True,
    )
    with tempfile.TemporaryDirectory() as work:
        lib = setup(work)
        with get_context("fork").Pool(jobs) as pool:
            res = pool.map(one, range(len(tasks)), chunksize=1)
    bad = [k for k, m, ok in res if not ok]
    print("minimum", min(m for k, m, ok in res), "unresolved", bad, flush=True)
    require(not bad)
    print("PASS  All possible triangulations through .90 reduce to 40 and 221.")


if __name__ == "__main__":
    rows = (HERE / "last.txt").read_text().splitlines()
    verify(rows, int(sys.argv[1]) if len(sys.argv) > 1 else 3)
