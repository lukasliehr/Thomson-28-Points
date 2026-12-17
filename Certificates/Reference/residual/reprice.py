"""One catalogue on the full hull domain and a refinement for one missing contact."""

from pathlib import Path
import contextlib, lzma, json, sys, subprocess, os, tempfile, time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pair import ROOT, code, decode, check
from finish import canonical
from prices import export

HERE = ROOT / "residual"
if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def unpack(s):
    i = 0
    t = []
    while i < len(s):
        k = ord(s[i]) - 65
        t.append(s[i + 1 : i + 1 + k])
        i += k + 1
    assert len(t) == 28 and sum(map(len, t)) == 156
    return ",".join(t)


def profile(w):
    ds = list(map(len, w.split(",")))
    return ds.count(4), ds.count(7)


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


def setup(work):
    compile_program(ROOT / "disk/cover.cpp", work / "cover")
    compile_program(HERE / "refine.cpp", work / "refine")
    for key, names in [
        ("wide", ["sieve/table1.json", "sieve/table3.json", "valence/v8.json"]),
        ("short", ["sieve/short900.json"]),
    ]:
        with (work / key).open("w") as writer, contextlib.redirect_stdout(writer):
            export([ROOT / f for f in names])
    change = json.loads((ROOT / "diagonal/change.json").read_text())
    (work / "adj").write_text(" ".join(str(2 * row[-1]) for row in change) + "\n")


def census(work, jobs):
    def one(case):
        t = time.monotonic()
        f, b = case
        r = subprocess.run(
            [work / "cover", work / "wide", str(f), str(b), "0"],
            capture_output=True,
            check=True,
            text=True,
        )
        status = r.stderr.splitlines()[-1]
        a, h, k, n, visits, leaves, other, *extra = status.split()
        assert a == "done" and int(h) == f and int(k) == b and int(n) > 0
        data = r.stdout.splitlines()
        assert len(data) == int(other) and all(
            len(w) == 186 and w.startswith("28 ") for w in data
        )
        print(status, "seconds", round(time.monotonic() - t, 2), flush=True)
        return [s[3:] for s in data]

    cases = [(f, b) for b in range(4) for f in range(2, 6)]
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        tasks = {
            k: pool.submit(one, k) for k in sorted(cases, key=lambda t: (-t[1], -t[0]))
        }
        data = sum([tasks[k].result() for k in cases], [])
    return data


def relabel(work, rows, n, marked=False):
    if not rows:
        return []
    opts = [work / "short", str(n), work / "adj"] if marked else [work / "wide", str(n)]
    r = subprocess.run(
        [work / "refine", *opts],
        input="".join(s + "\n" for s in rows),
        text=True,
        capture_output=True,
        check=True,
    )
    assert r.stderr == f"{len(rows)} rows processed\n"
    result = r.stdout.splitlines()
    print(
        "Marked" if marked else "Wide",
        "starts",
        n,
        "input",
        len(rows),
        "output",
        len(result),
        flush=True,
    )
    return result


def same(name, rows, write):
    path = HERE / name
    data = "".join(s + "\n" for s in rows).encode()
    if write:
        path.write_bytes(lzma.compress(data))
    assert data == lzma.decompress(path.read_bytes())


def finalize(wide, upper, deeper, write=False):
    # At f >= 2 there can be several rooted copies of a hull.
    # Each individual lower bound is also valid on all isomorphic copies.
    book = {}
    high = {}
    for line in wide:
        word, margin = line.split()
        assert profile(word)[0] < 2 and int(margin) <= 0
        book[word] = int(margin)
    for line in upper:
        word, margin = line.split()
        assert profile(word)[0] >= 2 and int(margin) <= 0
        key = canonical(code("28 " + word))
        if key not in high or high[key][1] < int(margin):
            high[key] = (word, int(margin))
    book.update(high.values())
    print(
        "Wide rows",
        len(book),
        "minimum",
        min(book.values()),
        sorted(Counter(map(profile, book)).items()),
        flush=True,
    )
    same("hulls.xz", [w + " " + str(v) for w, v in book.items()], write)
    assert min(book.values()) >= -786214730
    if deeper is None:
        print("PASS  Full-width list checked.")
        return
    counts = Counter()
    remaining = []
    for row in deeper:
        w = row.split()[0]
        f, b = profile(w)
        if f <= 1 and w in book:
            counts[f, b] += len(decode(row))
            remaining.append(row)
    print(
        "One quadrilateral",
        len(remaining),
        "rows",
        sum(counts.values()),
        "marks",
        sorted(counts.items()),
        flush=True,
    )
    same("single.xz", remaining, write)
    print("PASS  All retained lists checked.", flush=True)


def main(jobs):
    assert 1 <= jobs <= 32
    t = time.monotonic()
    with tempfile.TemporaryDirectory() as d:
        path = Path(d)
        setup(path)
        disk = census(path, jobs)
        low = [
            unpack(s)
            for s in lzma.open(ROOT / "pending/distinct.xz", "rt").read().splitlines()
            if "I" not in s
        ]
        assert len(low) == 22665
        parents = relabel(path, low, 512)
        high = relabel(path, disk, 512)
        focus = [s.split()[0] for s in high if profile(s.split()[0])[0] >= 3]
        high = [s for s in high if profile(s.split()[0])[0] < 3] + relabel(
            path, focus, 8192
        )
        if "--hulls-only" in sys.argv:
            finalize(parents, high, None)
            return
        records = lzma.open(ROOT / "diagonal/remaining.xz", "rt").read().splitlines()
        first = relabel(path, records, 96, True)
        final = relabel(path, first, 512, True)
        passed = check(path / "fit", first, jobs)
        from terminal import verify

        verify(passed, jobs)
        finalize(parents, high, final, "--write" in sys.argv)
    print("Elapsed", round(time.monotonic() - t, 2), flush=True)


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 3)
