"""Verification and coverage of the edge-window exclusions on regular row 40."""

from replay_mixed import *
from multiprocessing import get_context
from fast import D

ROOT40 = 40


def window(path):
    ans = {}
    for token in path:
        pos = abs(token) - 1
        require(0 <= pos < len(I) and pos not in ans and types(ROOT40)[pos] == -1)
        require(560 * D + (900 - 560) * 1536 == 815 * D)
        ans[pos] = (0, 1536) if token < 0 else (1536, D)
    return ans


def cover(leaves, prefix=()):
    if len(leaves) == 1 and leaves[0] == prefix:
        return
    require(all(len(s) > len(prefix) and s[: len(prefix)] == prefix for s in leaves))
    which = {abs(s[len(prefix)]) for s in leaves}
    require(len(which) == 1)
    e = which.pop()
    for t in (-e, e):
        child = [s for s in leaves if s[len(prefix)] == t]
        require(len(child) > 0)
        cover(child, prefix + (t,))


def path(code):
    return tuple(int(k) for k in code.split("_"))


def certify40(factors, key, tol=3, pieces=136):
    return check(lib, ROOT40, factors, window(path(key)), tol, pieces)


def checked(k):
    key, values, tol, pieces = k
    f = certify40(values, key, tol, pieces)
    print("checked", key, float(f), flush=True)
    require(f > 0)
    return float(f)


def main(jobs=1):
    global lib
    if not __debug__:
        raise SystemExit("Run without -O")
    require(1 <= jobs <= 3)
    with (
        tempfile.TemporaryDirectory() as t,
        np.load(ROOT / "forty.npz", allow_pickle=False) as data,
    ):
        lib = setup(t)
        labels = data["labels"].tolist()
        cover([path(s) for s in labels])
        todo = [
            (s, (f, h, b), int(q), int(p))
            for s, f, h, b, q, p in zip(
                labels, *(data[c] for c in "FhBqp"), strict=True
            )
        ]
        require(all(0 < t[2] <= 80 and t[3] in [128, 136, 160, 192] for t in todo))
        if jobs == 1:
            margins = list(map(checked, todo))
        else:
            with get_context("fork").Pool(jobs) as pool:
                margins = pool.map(checked, todo, chunksize=1)
    print(
        "PASS  Regular row 40 discharged in",
        len(margins),
        "leaves, minimum margin",
        min(margins),
    )


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
