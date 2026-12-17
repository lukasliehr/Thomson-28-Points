"""Combine the two ring outputs and the existing wide catalogue of parents."""

from pathlib import Path
import lzma, json, sys, subprocess, os, contextlib
from collections import Counter

ROOT = Path(__file__).resolve().parents[1]
HERE = ROOT / "diagonal"
sys.path.insert(0, str(ROOT / "sieve"))
from edge import code
from finish import canonical
from distinct import classify
from prices import export


def to_row(c):
    s = []
    p = 0
    for _ in range(28):
        d = ord(c[p]) - 65
        p += 1
        s.append(c[p : p + d])
        p += d
    assert p == len(c)
    return "28 " + ",".join(s)


def prep(path):
    rows = [
        to_row(c)
        for c in lzma.open(ROOT / "pending/distinct.xz", "rt").read().splitlines()
        if "I" not in c
    ]
    print("Without an eight", len(rows), flush=True)
    many = classify((path / "many").read_text().splitlines())
    print("Two rings after full adjacency comparisons", len(many), flush=True)
    rows += [to_row(c) for c in many]
    (path / "parents").write_text("".join(s + "\n" for s in rows))
    p = json.loads((HERE / "change.json").read_text())
    (path / "adj").write_text(" ".join(str(2 * row[-1]) for row in p) + "\n")
    with (path / "s90").open("w") as writer, contextlib.redirect_stdout(writer):
        export([ROOT / "sieve/short900.json"])
    subprocess.run(
        [
            os.environ.get("CXX", "g++"),
            "-O3",
            "-march=native",
            "-std=c++20",
            HERE / "edges.cpp",
            "-o",
            path / "edges",
        ],
        check=True,
    )
    with (path / "parents").open("rb") as src, (path / "kept").open("wb") as out:
        r = subprocess.run(
            [path / "edges", path / "s90", path / "adj"],
            stdin=src,
            stdout=out,
            stderr=-1,
            check=True,
        )
    status = r.stderr.decode().split()
    print(" ".join(status), flush=True)
    assert int(status[1]) == len(rows) and int(status[3]) == 78 * len(rows)
    return int(status[-1])


def summarize(path, expected):
    ref = canonical(code((ROOT / "maps/h6.txt").read_text().splitlines()[221]))
    h = Counter()
    s = Counter()
    kept = []
    eliminated = 0
    for line in path.read_text().splitlines():
        word, a, b, c = line.split()
        deg = [len(w) for w in word.split(",")]
        count = sum(int(x).bit_count() for x in [a, b, c])
        assert count and int(c) < 2**14 and len(deg) == 28 and sum(deg) == 156
        if deg.count(4) == deg.count(7) == 0 and canonical(code("28 " + word)) == ref:
            eliminated += count
            continue
        h[deg.count(4), deg.count(7)] += count
        s[deg.count(4), deg.count(7)] += 1
        kept.append(line)
    assert sum(h.values()) + eliminated == expected
    print("Removed by the row 221 proof", eliminated, flush=True)
    print("parents", sum(s.values()), sorted(s.items()), flush=True)
    print("marks", sum(h.values()), sorted(h.items()), flush=True)
    data = "".join(line + "\n" for line in kept).encode()
    file = HERE / "remaining.xz"
    if "--write" in sys.argv:
        file.write_bytes(lzma.compress(data))
    assert lzma.decompress(file.read_bytes()) == data
    print(
        "PASS  All remaining placements on the supplied triangulations are covered.",
        flush=True,
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Keep assertions enabled.")
    dest = Path(sys.argv[1])
    summarize(dest / "kept", prep(dest))
