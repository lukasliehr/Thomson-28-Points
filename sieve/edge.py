from pathlib import Path
import sys
import subprocess as sp
from collections import Counter
import os

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "maps"))
from engine import sweep, table


def code(s):
    return "".join(chr(65 + len(z)) + z for z in s.split()[1].split(","))


def valid(r):
    deg = [len(x) for x in r.split()[1].split(",")]
    return min(deg) < 5 or max(deg) > 6


def summarize(rows):
    d = Counter()
    for l in rows:
        d[(l.count("E"), l.count("H"), l.count("I"))] += 1
    print(len(rows), d, flush=True)


def go(folder, edge, threads=3, passes=3, allgraphs=False, source=None):
    folder = Path(folder).resolve()
    folder.mkdir(exist_ok=True, parents=True)
    file = folder / "mixed"
    rows = [
        code(r)
        for r in (source if source is not None else sys.stdin)
        if allgraphs or valid(r)
    ]
    file.write_text("".join(r + "\n" for r in rows))
    summarize(rows)
    dot = lambda x: 1 - table.Q(x, 1000) ** 2 / 2
    bounds = tuple(map(dot, [562, 903, 1140, int(edge)]))
    for d, r, m, n in [(8, 8, 16, 180), (11, 12, 48, 660), (15, 16, 108, 1400)][
        : int(passes)
    ]:
        if not rows:
            return rows
        k = f"{d}-{r}-{m}"
        if not (folder / ("solve" + k)).exists():
            sp.run(
                ["bash", "engine/build.sh", folder, *map(str, [d, r, m])],
                cwd=ROOT / "sieve",
                check=True,
            )
        table.make(d, m, folder / ("table" + k), *bounds)
        out = folder / ("left" + k)
        sweep.sweep(
            folder,
            0,
            file,
            d,
            r,
            m,
            n,
            tol=0.002,
            threads=int(threads),
            output=out,
            key=k,
            save=folder / ("save" + k),
            bounds=bounds,
        )
        file = out
        rows = file.read_text().splitlines()
        summarize(rows)
    return rows


if __name__ == "__main__":
    go(*sys.argv[1:])
