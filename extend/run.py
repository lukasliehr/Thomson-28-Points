"""Additional two-four cover, to be combined with the wider survey and angular checks."""

import sys, subprocess, tempfile, os
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "sieve"))
from verify import verify
from prices import export
from edge import go
import contextlib


def run(work, jobs):
    exe = work / "cover"
    subprocess.run([sys.executable, "-B", ROOT / "extend/check.py"], check=True)
    table = ROOT / "sieve/short900.json"
    verify(table, width=900)
    path = work / "cost"
    with path.open("w") as f, contextlib.redirect_stdout(f):
        export([table])
    subprocess.run(
        [
            os.environ.get("CXX", "g++"),
            "-O3",
            "-march=native",
            "-std=c++20",
            ROOT / "extend/two.cpp",
            "-o",
            exe,
        ],
        check=True,
    )

    def one(j):
        data = subprocess.run([exe, path, str(j)], stdout=-1, check=True)
        return data.stdout.decode().splitlines()

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        rows = sum(pool.map(one, range(3)), [])
    left = go(work / "fit", 857, jobs, allgraphs=True, source=rows)
    if left:
        raise ArithmeticError("the two-four branch is still open")
    print("PASS  All two-four cases through .857 excluded.", flush=True)
    if "--also-870" in sys.argv:
        left = go(work / "fit", 870, jobs, allgraphs=True, source=rows)
        if left:
            raise ArithmeticError("supplied .870 profiles not closed")
        print("PASS  The same three profiles are excluded through .870.", flush=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as d:
        run(Path(d), int(sys.argv[1]) if len(sys.argv) > 1 else 3)
