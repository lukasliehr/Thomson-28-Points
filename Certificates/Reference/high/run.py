"""Close the last six degree families after the full-interval reduction."""

from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from itertools import product
import sys, time, tempfile, subprocess, contextlib, lzma
from collections import Counter

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "residual"))
from reprice import relabel, setup, profile, export
from verify import verify

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def roots():
    # The canonical word at the chosen four.
    for s in product((5, 6, 7), repeat=4):
        if s.count(5) > 2:
            continue
        if all(s <= v[i:] + v[:i] for i in range(4) for v in (s, s[::-1])):
            yield "".join(map(str, s))


def profiles():
    # The full-domain link test and the exclusion of degree eight
    # already give these six profiles. Do not assume a count restriction
    # inherited from the earlier zero- or one-diagonal calculations.
    rows = [
        tuple(map(int, s.split()))
        for s in (ROOT / "profiles87/link-profiles.txt").read_text().splitlines()[1:]
    ]
    assert len(rows) == 751
    active = set()
    for f, b, c, n, p in rows:
        if c:
            continue
        assert f <= 5
        if f >= 2 and b >= 4:
            assert p == 0 and 2 <= n <= 9
            active.add((f, b))
    assert active == {(2, 4), (2, 5), (3, 4), (3, 5), (4, 4), (5, 4)}
    return sorted(active - {(3, 5), (5, 4)})


def stages(raw, work):
    cases = profiles()
    assert len(set(roots())) == 18
    final = []
    for f, b in cases:
        calls = leaves = 0
        rows = []
        for key in roots():
            status, more = raw(f, b, key)
            a, h, k, n, visits, done, other, *extra = status.split()
            assert a == "done" and (int(h), int(k), int(n)) == (f, b, 1)
            assert int(other) == len(more) and all(
                len(w) == 186 and w.startswith("28 ") and profile(w[3:]) == (f, b)
                for w in more
            )
            calls += int(visits)
            leaves += int(done)
            rows.extend(w[3:] for w in more)
        keep = relabel(work, rows, 8192)
        print(
            "Profile",
            f,
            b,
            "visits",
            calls,
            "terminals",
            leaves,
            "before and after relabelling",
            len(rows),
            len(keep),
            flush=True,
        )
        final += keep
    return final


def exhaustive(work, jobs):
    def one(case):
        f, b, key = case
        r = subprocess.run(
            [work / "cover", work / "wide", str(f), str(b), key],
            text=True,
            capture_output=True,
            check=True,
        )
        status = r.stderr.splitlines()[-1]
        print("Root", key, status, flush=True)
        return status, r.stdout.splitlines()

    cases = [(f, b, key) for f, b in profiles() for key in roots()]
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        tasks = {
            k: pool.submit(one, k)
            for k in sorted(
                cases, key=lambda k: ("6666 6667 6677 6767 5666".find(k[2]) < 0, -k[0])
            )
        }
        return stages(lambda *args: tasks[args].result(), work)


def finish(work, final):
    with (work / "wide").open("w") as writer, contextlib.redirect_stdout(writer):
        export([HERE / "tight.json"])
    assert not relabel(work, [w.split()[0] for w in final], 8192)
    print(
        "PASS  All six high-degree cases excluded. Every remaining T has at most three sevens.",
        flush=True,
    )


def main(jobs):
    assert 1 <= jobs <= 32
    start = time.monotonic()
    subprocess.run([sys.executable, "-B", "-u", HERE / "charge.py"], check=True)
    verify(HERE / "tight.json", width=1092)
    with tempfile.TemporaryDirectory() as d:
        work = Path(d)
        setup(work)
        final = exhaustive(work, jobs)
        finish(work, final)
    print("Elapsed seconds", round(time.monotonic() - start, 2))


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 3)
