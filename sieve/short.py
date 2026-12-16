from fit import *
from verify import verify
import verify as v
from flint import fmpq as Q


def do(r):
    g = get_grid(0.015)
    ss = get_grid(0.009)

    def trim(g):
        a = g[0]
        inds = np.where(a.max(1) <= r + 1e-10)[0]
        import fit

        x = np.unique(np.r_[np.unique(a[inds]), r])
        x = x[np.arange(0, len(x), max(1, len(x) // 65))]
        a = np.stack(np.meshgrid(x, x, x), -1).reshape(-1, 3)
        A = a * a
        B = np.roll(A, 1, 1)
        C = np.roll(A, 2, 1)
        K = (B + C - A) / (2 * np.sqrt(B * C))
        S = np.arcsin(K / np.sqrt(1 - A / 4))
        return (
            a,
            S,
            S.sum(1) - np.pi / 2,
            K,
            S.sum(1)[:, None] - S,
            0.5 * (1 / a).sum(1),
            0.5 * LP(1 - A / 2, 16)[:, :, 1:].sum(1),
        )

    g = trim(g)
    ss = trim(ss)
    lib = ct.CDLL("tmp/liblabels.so")
    words = (
        [l.split()[1] for l in open("tmp/survive")]
        + [l.split()[1] for l in open("tmp/one27")][::3]
        + [l.split()[1] for l in open("tmp/one28")]
    )
    D = np.array([list(map(len, x.split(","))) for x in words])
    y = np.array([0, 0, 1, 2, 2])[D - 4]
    import fit as ff

    for it in range(3):
        nodes, counts, _, _ = codes(words, y, 3)
        nodes += 0.001
        nodes *= 28 / nodes.sum()
        counts += 0.0003
        counts *= 52 / counts.sum()
        x = fit(g, nodes, counts, 3, ssize=3, cap=0.2)
        b, V, F = table(x, ss, 3)
        val, y = evaluation(lib, words, 3, b, V, F)
        print(
            "results",
            r,
            it,
            len(words),
            np.quantile(val, [0, 0.1, 0.25, 0.5, 0.75, 0.9, 1]),
            (val < 0).mean(),
            flush=True,
        )
        for n in range(2):
            for j in range(4):
                I = (np.sum(D == 4, axis=1) == n) & (np.sum(D == 7, axis=1) == j)
                if I.any():
                    print(
                        n,
                        j,
                        np.min(val[I]),
                        (val[I] < 0.004).sum(),
                        I.sum(),
                        flush=True,
                    )
        if it == 1 or (it == 0 and False):
            ff.get_grid = lambda step: ss
            path = HERE / ("short%d.json" % int(r * 1000))
            pack(x, 3, path)
            v.MAX = Q(int(r * 1000), 1000)
            verify(path, update=True, width=int(r * 1000))


if __name__ == "__main__":
    do(float(sys.argv[1]))
