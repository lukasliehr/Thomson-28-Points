"""Numerical joint orbit pilot for row 221."""

from peel import *
from multiprocessing import Pool

sys.path.insert(0, str(HERE.parent / "maps" / "search"))
import fit
import subprocess


def runfit(i):
    init = np.load(dest / "orb5-870-9-815-221.npz")
    init = tuple(init[k] * v for k, v in zip("FhB", (S, A, A)))
    fit.base = dest
    marks = {e: 5 for e in safe}
    marks[position(REPS[5])] = 6
    marks[position(edges[i])] = 7
    score = fit.run(
        221,
        d=24,
        r=27,
        warm=init,
        tag="two%d-" % i,
        edge=0.87,
        contact=0.903,
        num=0.9,
        deep=True,
        mu=0.009,
        marked=marks,
        cutoff=0.815,
    )
    print("twins", i, edges[i], score, score + 1.33 * 0.009, flush=True)


if __name__ == "__main__":
    dest = Path(sys.argv[1]).resolve()
    src = (
        (dest / "orbit.cpp")
        .read_text()
        .replace(
            "if ((tag[q] == 5 && u > b) || (tag[q] == 6 && u < b))",
            "if ((tag[q] == 5 && u > b) || (tag[q] == 6 && u < b) || (tag[q] == 7 && u<int(floor(.29/.31*(m-1)))))",
        )
    )
    (dest / "two.cpp").write_text(src)
    subprocess.run(
        [
            "g++",
            "-Ofast",
            "-march=native",
            "-fPIC",
            "-shared",
            dest / "two.cpp",
            "-o",
            dest / "fit.so",
        ],
        check=True,
    )
    from modes import SIGNS, dot, PAIRS

    x = candidate()
    edges = orbits(x)
    safe = set()
    for k in range(3):
        for s in SIGNS:
            y = [[s[a] * p[a - k] for a in range(3)] for p in x]
            perm = [next(i for i, p in enumerate(x) if dot(p, z) > 0.999) for z in y]
            safe.update(position((perm[i], perm[j])) for i, j in REPS[:5])
    assert len(safe) == 54
    with Pool(4) as p:
        p.map(runfit, range(12), chunksize=1)
