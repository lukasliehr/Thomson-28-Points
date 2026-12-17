"""Generate the actual covers, check shared prices and resolve short hulls."""

import argparse, contextlib, hashlib, os, subprocess, sys, tempfile, time
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from itertools import chain
from verify import verify
from prices import export
from edge import go

ROOT = Path(__file__).resolve().parents[1]
HERE = ROOT / "sieve"
RUN = sys.executable


def require(v):
    if not v:
        raise ArithmeticError("coverage check failed")


def command(*args, **kw):
    return subprocess.run(list(map(str, args)), check=True, **kw)


def build(work, parents_only=False):
    source = HERE / "vendor/plantri.c"
    require(
        hashlib.sha256(source.read_bytes()).hexdigest()
        == "3f70de5a3cacc78b2ed25b6a257588da94a518d8ae1dae74bcd0bf259cea07e8"
    )
    command(
        os.environ.get("CC", "gcc"),
        "-O3",
        "-march=native",
        "-DMAXN=32",
        source,
        "-o",
        work / "p",
    )
    for k, count in ((27, 329824), (28, 1204737)):
        f = work / str(k)
        with f.open("wb") as out:
            command(work / "p", "-m5a", k, stdout=out)
        require(f.stat().st_size == count * (7 * k - 9))
        # Unpadded rows have k-1 commas, 6*k-12 neighbors, number, space and newline.
        print("parent order", k, "count", count, flush=True)
    command(
        os.environ.get("CXX", "g++"),
        "-O3",
        "-march=native",
        "-std=c++20",
        ROOT / "parents/count.cpp",
        "-o",
        work / "count",
    )
    command(work / "count", work / "27", work / "28")
    if parents_only:
        return
    for exe in ["scan", "family"]:
        command(
            os.environ.get("CXX", "g++"),
            "-O3",
            "-march=native",
            "-std=c++20",
            HERE / (exe + ".cpp"),
            "-o",
            work / exe,
        )


def prices(work, key, names):
    for name in names:
        verify(
            HERE / name,
            width={"short850.json": 850, "short900.json": 900}.get(name, 1092),
        )
    target = work / key
    with target.open("w") as writer, contextlib.redirect_stdout(writer):
        export([HERE / name for name in names])
    return target


def scan(work, table, jobs):
    def one(spec):
        engine, size, name = spec
        file = work / (table.name + name)
        with (work / size).open("rb") as src, file.open("wb") as out:
            result = command(work / engine, table, stdin=src, stdout=out, stderr=-1)
        return file, result.stderr.decode()

    specs = [("scan", "28", "high"), ("family", "27", "grow"), ("family", "28", "flip")]
    stages = []
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for path, log in pool.map(one, specs):
            print(path.name, log, flush=True)
            data = path.read_text().splitlines()
            if "parents" in log:
                count = 329824 if "grow" in path.name else 1204737
                require(log.startswith("parents " + str(count) + " "))
                require(int(log.split()[-1]) == len(data))
            else:
                hist = list(map(int, log.splitlines()[-1].split()[-8:]))
                require(sum(hist) == 1204737 and hist[0] == len(data))
            stages += data
    return stages


def classify(work, jobs):
    short = prices(work, "s85", ["short850.json"])
    rows = scan(work, short, jobs)
    require(len(rows) == 581)
    command(
        os.environ.get("CXX", "g++"),
        "-O3",
        "-march=native",
        "-std=c++20",
        ROOT / "core/two.cpp",
        "-o",
        work / "two",
    )
    for sev, expected in [(0, 81), (1, 0)]:
        more = command(work / "two", short, sev, stdout=-1).stdout.decode().splitlines()
        require(len(more) == expected)
        rows += more
    require(len(rows) == 662)
    result = go(work / "fit", 850, jobs, allgraphs=True, source=rows)
    remaining = work / "final"
    remaining.write_text("".join(x + "\n" for x in result))
    command(RUN, "-B", ROOT / "core/five.py", remaining)


def broad(work, jobs):
    base = prices(work, "wide", ["table1.json", "table3.json"])
    rows = scan(work, base, jobs)
    hist = sorted(sum(len(a) == 4 for a in s.split()[1].split(",")) for s in rows)
    print(
        "full hull unresolved, no four / one four",
        hist.count(0),
        hist.count(1),
        flush=True,
    )
    require(len(rows) == 26525 and hist.count(0) == 7104)
    import lzma
    from distinct import classify as representatives

    distinct = representatives(rows)
    with lzma.open(ROOT / "pending/distinct.xz", "rt") as stream:
        require(stream.read().splitlines() == distinct and len(distinct) == 22759)
    print("Compared all", len(distinct), "distinct adjacency words.", flush=True)
    return rows


def survey(work, jobs, out):
    rows = broad(work, jobs)
    t = prices(work, "s90", ["short900.json"])
    p = (
        command(work / "scan", t, input=("\n".join(rows) + "\n").encode(), stdout=-1)
        .stdout.decode()
        .splitlines()
    )
    print("threshold .90", len(p), "records before pair inequalities", flush=True)
    if out:
        out.mkdir(exist_ok=True, parents=True)
        (out / "wide.txt").write_text("".join(s + "\n" for s in rows))
    for edge in (870, 900):
        result = go(work / "fit", edge, jobs, source=p)
        saved = (ROOT / "pending" / f"left{edge}.txt").read_text().splitlines()
        require(saved == result)
        if out:
            (out / f"left{edge}.txt").write_text("".join(s + "\n" for s in result))
        require(len(result) == {870: 27, 900: 373}[edge])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    a = argparse.ArgumentParser()
    a.add_argument("--jobs", type=int, default=3)
    mode = a.add_mutually_exclusive_group()
    mode.add_argument("--survey", action="store_true")
    mode.add_argument("--parents", action="store_true")
    mode.add_argument("--broad", action="store_true")
    a.add_argument("--out", type=Path)
    opt = a.parse_args()
    require(1 <= opt.jobs <= 32)
    with tempfile.TemporaryDirectory() as d:
        path = Path(d)
        start = time.monotonic()
        build(path, opt.parents)
        if opt.parents:
            print("PASS  Parent census", round(time.monotonic() - start, 2), "s")
            sys.exit(0)
        if opt.broad:
            broad(path, opt.jobs)
        elif opt.survey:
            survey(path, opt.jobs, opt.out)
        else:
            classify(path, opt.jobs)
        print("PASS  Sieve", round(time.monotonic() - start, 2), "s")
