"""Re-use the tightened table on the complete list. Scores are in units 1e-10 above U."""

from run import (
    HERE,
    ROOT,
    setup,
    export,
    relabel,
    profile,
    contextlib,
    tempfile,
    lzma,
    sys,
    Path,
    Counter,
)


def reduce(work, write=False):
    old = {
        w: int(v)
        for w, v in (s.split() for s in lzma.open(ROOT / "residual/hulls.xz", "rt"))
    }
    assert len(old) == 4702
    with (work / "wide").open("w") as writer, contextlib.redirect_stdout(writer):
        export([HERE / "tight.json"])
    new = relabel(work, list(old), 2048)
    result = []
    for line in new:
        w, v = line.split()
        result.append(f"{w} {max(int(v), old[w])}")
    assert len(result) == 3695
    data = "".join(w + "\n" for w in result).encode()
    file = HERE / "reduced.xz"
    if write:
        file.write_bytes(lzma.compress(data))
    assert data == lzma.decompress(file.read_bytes())
    print(
        "Hulls by degree",
        sorted(Counter(profile(w.split()[0]) for w in result).items()),
    )
    print("Minimum integer surplus", min(int(s.split()[1]) for s in result), flush=True)
    print("PASS  The full-width cover reduces to", len(result), "hulls.", flush=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as d:
        setup(Path(d))
        reduce(Path(d), "--write" in sys.argv)
