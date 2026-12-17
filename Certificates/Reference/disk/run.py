"""Rigorous cover of all triangulations through .90 with at least two fours."""

from pathlib import Path
import contextlib, json, sys, tempfile, os, time, subprocess
from concurrent.futures import ThreadPoolExecutor

ROOT = Path(__file__).resolve().parents[1]
HERE = ROOT / "disk"
sys.path.insert(0, str(ROOT / "sieve"))
from verify import verify as checktable
from prices import export
from solve import solve
from terminal import run as terminal


def execute(work, jobs):
    if not __debug__:
        raise SystemExit("Python assertions must be enabled")
    # The discharging bound certifies the missing profiles, including (5,3).
    subprocess.run([sys.executable, "-B", ROOT / "link/check.py"], check=True)
    names = [ROOT / "sieve/short900.json"]
    for path in names:
        checktable(path, width=900)
    price = work / "table"
    with price.open("w") as stream, contextlib.redirect_stdout(stream):
        export(names)
    exe = work / "disk"
    subprocess.run(
        [
            os.environ.get("CXX", "g++"),
            "-O3",
            "-march=native",
            "-std=c++20",
            HERE / "cover.cpp",
            "-o",
            exe,
        ],
        check=True,
    )
    cases = [
        (f, s) for f in range(2, 7) for s in range(4) if f + s <= 8 and (f, s) != (5, 3)
    ]

    def test(case):
        t = time.monotonic()
        f, s = case
        r = subprocess.run(
            [exe, price, str(f), str(s), "0"], capture_output=True, check=True
        )
        text = r.stderr.decode().splitlines()[-1]
        a, b, c, n, visits, leaves, unresolved, direct, extra = text.split()
        assert a == "done" and int(b) == f and int(c) == s and int(n) > 0
        data = r.stdout.decode().splitlines()
        assert int(unresolved) == len(data) and all(len(w) == 186 for w in data)
        print(text, "time", round(time.monotonic() - t, 2), flush=True)
        return data

    # Dispatch expensive profiles first. Restore deterministic row order at the end.
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        tasks = {
            k: pool.submit(test, k)
            for k in sorted(cases, key=lambda k: (-k[1], abs(k[0] - 3)))
        }
        rows = sum([tasks[k].result() for k in cases], [])
    assert len(rows) == 1861
    if len(sys.argv) == 4 and sys.argv[2] == "--emit":
        Path(sys.argv[3]).write_text("".join(row + "\n" for row in rows))
        print("PASS  Disk stage issued 1861 records for direct interval testing.")
        return
    left = solve(work / "fit", 900, jobs, rows)
    assert left == (HERE / "end.txt").read_text().splitlines()
    terminal(left)
    print(
        "PASS  At most one four in every stationary competitor through .90.", flush=True
    )


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        execute(Path(work), int(sys.argv[1]) if len(sys.argv) > 1 else 3)
