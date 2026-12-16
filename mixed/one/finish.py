"""Marked edge (0,9), the remaining eleven last-orbit edges in closed windows."""

from longproof import (
    HERE,
    labels,
    build,
    price,
    PERMS,
    I,
    J,
    Q,
    D,
    elist,
    regular,
    require,
    sys,
    tempfile,
    np,
    perms,
    REP,
)
from replay import centers
from multiprocessing import get_context
from itertools import product

MARK = 295
OTHERS = [e for e in elist() if e != MARK]


def cover(patterns):
    pairs = [
        tuple(sorted((PERMS[221][i], PERMS[221][j]))) for i, j in zip(I, J, strict=True)
    ]
    T = {pairs[i] for i, v in enumerate(regular(221)) if v < 0}
    require(pairs[MARK] == (0, 9) and MARK in elist() and len(OTHERS) == 11)
    require(len(T) == 78 and len(set(patterns)) == len(patterns))
    orbit = set()
    for p in perms():
        require(sorted(p) == list(range(28)))
        require(T == {tuple(sorted((p[i], p[j]))) for i, j in T})
        orbit.add(tuple(sorted((p[0], p[9]))))
    require(orbit == {pairs[e] for e in elist()} and pairs[REP[6]] in orbit)
    H = labels(MARK)
    G = regular(221)
    require(all((g < 0 and h < 0) or (0 <= h <= g) for g, h in zip(G, H, strict=True)))
    seen = set()
    for pat in patterns:
        require(len(pat) == 11 and set(pat) <= {"0", "1", "x"})
        for t in product(*["01" if c == "x" else c for c in pat]):
            seen.add("".join(t))
    require(seen == {"".join(t) for t in product("01", repeat=11)})
    print(
        "PASS  All 2048 assignments covered by", len(patterns), "patterns.", flush=True
    )


def windows(p):
    require(560 * D + (900 - 560) * 1536 == 815 * D)
    return {
        i: ((0, 1536) if c == "0" else (1536, D))
        for i, c in zip(OTHERS, p, strict=True)
        if c != "x"
    }


def prepare(work):
    global libs, ref, den
    libs = build(work)
    ref, den = centers()


def bound(task):
    p, F, h, B = task
    mu = Q(1, 100)
    ans = price(
        libs,
        6,
        (F, h, B),
        windows(p),
        low=900,
        high=1000,
        penalty=(mu, ref[221], den),
        turn=Q(1, 4),
        marker=MARK,
    )
    v = -ans / mu + Q(1, 10**7)
    print("pattern", p, "G bound", float(v), flush=True)
    return v


def check(task):
    v = bound(task)
    require(v < Q(23, 10))
    return float(v)


def main(jobs=1):
    if not __debug__:
        raise SystemExit("Run without -O")
    require(1 <= jobs <= 3)
    with (
        tempfile.TemporaryDirectory() as work,
        np.load(HERE / "rest.npz", allow_pickle=False) as data,
    ):
        pats = data["patterns"].tolist()
        cover(pats)
        prepare(work)
        tasks = list(zip(pats, *(data[c] for c in "FhB"), strict=True))
        if jobs == 1:
            upper = list(map(check, tasks))
        else:
            with get_context("fork").Pool(jobs) as pool:
                upper = pool.map(check, tasks, chunksize=1)
    print("PASS  Marked row 221, maximum Gram bound", max(upper), flush=True)


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
