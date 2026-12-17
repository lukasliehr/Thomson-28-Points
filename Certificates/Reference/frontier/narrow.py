"""One-table .90 pass for all hull degree profiles. Uses the improved one-common-neighbor crossing bound."""

import os, sys, subprocess
from pathlib import Path
import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "sieve"))
from edge import code, summarize
from finish import canonical
from engine.sweep import sweep
from check_exclusions import Q, tab, interval_table

HERE = Path(__file__).resolve().parent


def makesolver(work, d, r, m, diagonal=False):
    args = [
        "-std=c++20",
        "-march=native",
        "-fopenmp",
        f"-DDEPTH={d}",
        f"-DRANK={r}",
        f"-DPIECES={m}",
    ]
    if diagonal:
        args.append("-DONE_DIAGONAL")
    if os.uname().machine == "x86_64":
        args.append("-mprefer-vector-width=512")
    cxx = os.environ.get("CXX", "g++")
    src = ROOT / "sieve/engine"
    solver = (
        (src / "search.cpp")
        .read_text()
        .replace(
            "k == 0 ? gap : contact", "k == 0 ? gap : k==1 ? (1-.97*.97/2) : contact"
        )
    )
    (work / "proposal.cpp").write_text(solver)
    key = f"{d}-{r}-{m}"
    subprocess.run(
        [cxx, *args, "-Ofast", work / "proposal.cpp", "-o", work / f"solve{key}"],
        check=True,
    )
    subprocess.run(
        [cxx, *args, "-O3", src / "replay.cpp", "-o", work / f"verify{key}"], check=True
    )


def go(work, words, threads=3, passes=3):
    if not __debug__:
        raise SystemExit("Run without -O")
    work.mkdir(parents=True, exist_ok=True)
    active = work / "words"
    book = {}
    for s in words:
        line = code(s)
        key = canonical(line)
        book.setdefault(key, line)
    rows = list(book.values())
    active.write_text("".join(s + "\n" for s in rows))
    summarize(rows)
    b, c, h, a = [1 - Q(r, 1000) ** 2 / 2 for r in [562, 903, 1140, 900]]
    for d, r, m, n in [(8, 8, 16, 180), (11, 12, 48, 660), (15, 16, 108, 1400)][
        :passes
    ]:
        k = f"{d}-{r}-{m}"
        if not (work / f"solve{k}").exists():
            makesolver(work, d, r, m)
        tables = [interval_table(-1, h, m, d)]
        for t in (1, 2, 3):
            u = 1 - Q(97, 100) ** 2 / 2 if t == 1 else c
            tables.append(
                interval_table(2 * t * a * a / (1 + (t - 1) * b) - 1, u, m, d)
            )
        tables.append(interval_table(a, b, m, d))
        out = np.stack(tables)
        assert (
            out.shape == (5, d + 1, m * (2 * d + 2))
            and out.dtype == np.int64
            and np.max(np.abs(out)) <= 2 * tab
        )
        out.tofile(work / ("table" + k))
        path = work / ("left" + k)
        sweep(
            work,
            0,
            active,
            d,
            r,
            m,
            n,
            tol=0.002,
            threads=threads,
            output=path,
            key=k,
            save=work / ("save" + k),
            bounds=(b, c, h, a),
        )
        active = path
        rows = path.read_text().splitlines()
        summarize(rows)
        if not rows:
            return []
    return rows


if __name__ == "__main__":
    go(Path(sys.argv[1]), list(sys.stdin), int(sys.argv[2]))
