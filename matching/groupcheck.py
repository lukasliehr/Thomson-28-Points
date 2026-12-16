"""Recompute the nonedge intervals after both deletions in each group."""

from twocheck import *
from groups import split
import twocheck


def task(k):
    i, e, pairs = cases[k]
    return twocheck.one(i, slot=k, group=pairs)


def check(dest, jobs, write=False):
    global cases
    cases = split()
    twocheck.rows = graphs()
    twocheck.folder = dest
    twocheck.level = "groups"
    start = time.monotonic()
    have = {}
    count = 0
    with tempfile.TemporaryDirectory() as d:
        kernel.build(Path(d))
        task(0)
        with get_context("fork").Pool(jobs) as pool:
            for k, remain in enumerate(pool.imap(task, range(len(cases)), chunksize=2)):
                if remain:
                    i, e, g = cases[k]
                    have.setdefault(i, []).extend(remain)
                    count += len(remain)
                if (k + 1) % 100 == 0:
                    print(
                        k + 1,
                        "groups",
                        count,
                        "possible pairs",
                        round(time.monotonic() - start, 1),
                        flush=True,
                    )
    file = HERE / "groups.xz"
    data = "".join(
        f"{i} " + " ".join(str(78 * a + b) for a, b in v) + "\n"
        for i, v in have.items()
    ).encode()
    if write:
        file.write_bytes(lzma.compress(data))
    assert data == lzma.decompress(file.read_bytes())
    print(
        "Hulls",
        len(have),
        "positions",
        count,
        "degrees",
        sorted(
            Counter(
                (twocheck.rows[i].count("E"), twocheck.rows[i].count("H")) for i in have
            ).items()
        ),
        "seconds",
        round(time.monotonic() - start, 1),
        flush=True,
    )
    print("PASS  All remaining pairs covered by groups.xz", flush=True)


if __name__ == "__main__":
    check(Path(sys.argv[1]), int(sys.argv[2]), "--write" in sys.argv)
