"""Exclude degree eight. Uses the universal sector bound and the wide parent catalogue."""

from pathlib import Path
import tempfile, subprocess, sys, os, time, lzma, contextlib
from concurrent.futures import ThreadPoolExecutor
from sector import HERE, project
from words8 import words

ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "sieve"))
from verify import verify
from prices import export


def text(s):
    i = 0
    t = []
    while i < len(s):
        k = ord(s[i]) - 65
        t.append(s[i + 1 : i + 1 + k])
        i += 1 + k
    assert len(t) == 28 and sum(map(len, t)) == 156
    return "28 " + ",".join(t) + "\n"


def compile_program(source, exe):
    subprocess.run(
        [
            os.environ.get("CXX", "g++"),
            "-O3",
            "-march=native",
            "-std=c++20",
            source,
            "-o",
            exe,
        ],
        check=True,
    )


def write_table(out, names):
    with out.open("w") as writer, contextlib.redirect_stdout(writer):
        export(names)


def low(work, v8):
    compile_program(ROOT / "sieve/scan.cpp", work / "scan")
    write_table(work / "v8", [v8])
    words0 = [
        text(s)
        for s in lzma.open(ROOT / "pending/distinct.xz", "rt").read().splitlines()
        if "I" in s
    ]
    assert len(words0) == 94
    r = subprocess.run(
        [work / "scan", work / "v8"],
        input="".join(words0),
        text=True,
        capture_output=True,
        check=True,
    )
    stats = list(map(int, r.stderr.splitlines()[-1].split()[-8:]))
    print("Zero or one four", stats, flush=True)
    assert sum(stats) == 94 and stats[0] == stats[6] == 0 and not r.stdout


def high(work, v8, margin, jobs):
    allowed = [
        tuple(map(int, l.split()))
        for l in (ROOT / "profiles87/profiles.txt").read_text().splitlines()[1:]
    ]
    cases = sorted(
        set(
            (f, s, c)
            for f, s, c, L, p in allowed
            if c and f >= 2 and margin(f, s, c) <= 0
        )
    )
    print("Generating", cases, flush=True)
    compile_program(HERE / "cover.cpp", work / "cover")
    write_table(
        work / "table", [ROOT / "sieve/table1.json", ROOT / "sieve/table3.json", v8]
    )

    def test(case):
        t = time.monotonic()
        codes = list(words(*case))
        r = subprocess.run(
            [work / "cover", work / "table", *map(str, case)],
            input="\n".join(codes) + "\n",
            text=True,
            capture_output=True,
            check=True,
        )
        status = r.stderr.splitlines()[-1]
        print(status, "seconds", round(time.monotonic() - t, 2), flush=True)
        a, b, c, d, k, visits, leaves, other, *rest = status.split()
        assert (
            a == "done"
            and tuple(map(int, [b, c, d])) == case
            and int(k) == len(codes) > 0
        )
        assert int(other) == 0 and not r.stdout
        return int(visits), int(leaves)

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        out = list(pool.map(test, sorted(cases, key=lambda t: (-t[1], -t[0]))))
    print(
        "Recursive calls and terminal visits", *[sum(x) for x in zip(*out)], flush=True
    )


def run(jobs):
    assert 1 <= jobs <= 32
    start = time.monotonic()
    v8 = HERE / "v8.json"
    data = verify(v8, width=1092)
    margin = project(data)
    with tempfile.TemporaryDirectory() as d:
        low(Path(d), v8)
        high(Path(d), v8, margin, jobs)
    print(
        "PASS  All vertices have degree at most seven.",
        round(time.monotonic() - start, 2),
        "seconds",
        flush=True,
    )


if __name__ == "__main__":
    run(int(sys.argv[1]) if len(sys.argv) > 1 else 3)
