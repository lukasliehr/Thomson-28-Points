"""Verify the fan tables and compare the complete pentagon list."""
from pathlib import Path
import lzma, os, sys, tempfile, subprocess, time
from collections import Counter
from multiprocessing import get_context

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
from check import check
import eight

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def run(jobs):
    assert 1 <= jobs <= 32
    start = time.monotonic()
    eight.verify()
    files = [HERE / name for name in ("new.json", "hard.json", "two.json")]
    with get_context("fork").Pool(min(jobs, len(files))) as pool:
        checked = pool.map(check, files)
    with tempfile.TemporaryDirectory() as path:
        work = Path(path)
        with (work / "tables").open("w") as f:
            print(len(checked), file=f)
            for vec, aux in checked:
                assert len(vec) == 169 and len(aux) == 1458
                print(*vec, file=f)
            for _, aux in checked:
                print(*aux, file=f)
        command = [os.environ.get("CXX", "g++"), "-std=c++20", "-O3",
                   HERE / "sweep.cpp", "-o", work / "sweep"]
        subprocess.run(command, check=True)
        words = lzma.decompress((ROOT / "residual/hulls.xz").read_bytes())
        assert len(words.splitlines()) == 4702
        lines = subprocess.run(
            [work / "sweep", work / "tables", "2048"], input=words,
            check=True, stdout=subprocess.PIPE
        ).stdout
    target = HERE / "remaining.xz"
    assert lzma.decompress(target.read_bytes()) == lines
    stats = Counter()
    hulls = set()
    for line in lines.decode().splitlines():
        word, face, root = line.split()
        assert 0 <= int(face) < 52 and 0 <= int(root) < 3
        d = list(map(len, word.split(",")))
        stats[d.count(4), d.count(7)] += 1
        hulls.add(word)
    print("Remaining placements by degree counts", sorted(stats.items()))
    assert len(hulls) == 165 and sum(stats.values()) == 1030
    assert all(f <= 1 and b <= 2 for f, b in stats)
    print("PASS. 1030 placements on 165 hulls. Seconds", round(time.monotonic()-start,2))


if __name__ == "__main__":
    run(int(sys.argv[1]) if len(sys.argv)>1 else 1)
