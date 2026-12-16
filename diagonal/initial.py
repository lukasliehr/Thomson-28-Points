"""Reprice the two-ring census for a single quadrilateral."""

import contextlib, subprocess, sys, os, time, tempfile
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from check import HERE, base, verify

ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "sieve"))
from verify import verify as price
from prices import export


def collect(work, jobs):
    price(base, width=900)
    fee = verify()
    tbl = work / "table"
    with tbl.open("w") as writer, contextlib.redirect_stdout(writer):
        export([base])
    lines = tbl.read_text().split()
    assert len(lines) == 170 and lines[0] == "1"
    lines[1] = str(int(lines[1]) + min(fee))
    tbl.write_text(" ".join(lines) + "\n")
    exe = work / "cover"
    subprocess.run(
        [
            os.environ.get("CXX", "g++"),
            "-O3",
            "-march=native",
            "-std=c++20",
            ROOT / "disk/cover.cpp",
            "-o",
            exe,
        ],
        check=True,
    )
    cases = [(f, s) for f in range(2, 5) for s in range(4)]

    def test(case):
        t = time.monotonic()
        f, s = case
        r = subprocess.run(
            [exe, tbl, str(f), str(s), "0"], capture_output=True, check=True
        )
        text = r.stderr.decode().splitlines()[-1]
        a, b, c, n, visits, leaves, unresolved, direct, extra = text.split()
        assert a == "done" and int(b) == f and int(c) == s and int(n) > 0
        data = r.stdout.decode().splitlines()
        assert len(data) == int(unresolved) and all(len(w) == 186 for w in data)
        print(text, "time", round(time.monotonic() - t, 2), flush=True)
        return data

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        tasks = {
            k: pool.submit(test, k)
            for k in sorted(cases, key=lambda k: (-k[1], abs(k[0] - 3)))
        }
        rows = sum([tasks[k].result() for k in cases], [])
    return rows


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as d:
        rows = collect(Path(d), int(sys.argv[1]) if len(sys.argv) > 1 else 3)
        print("Total open", len(rows), flush=True)
        if len(sys.argv) > 2:
            Path(sys.argv[2]).write_text("".join(v + "\n" for v in rows))
