from fit import *
from verify import verify


def fit_tables():
    C = 3
    lib = ct.CDLL("tmp/liblabels.so")
    words = [l.split()[1] for l in open("tmp/h5.txt")][::70]
    D = np.array([list(map(len, x.split(","))) for x in words])
    y = np.array([0, 0, 1, 2, 2])[D - 4]
    g = get_grid(0.015)
    for it in range(5):
        nodes, counts, _, _ = codes(words, y, C)
        nodes += 0.001
        nodes *= 28 / nodes.sum()
        counts += 0.0003
        counts *= 52 / counts.sum()
        x = fit(g, nodes, counts, C, ssize=3, cap=0.17)
        print("nodes", nodes)
        b, V, F = table(x, get_grid(0.010), C)
        val, y = evaluation(lib, words, C, b, V, F)
        print(
            "results",
            len(words),
            np.quantile(val, [0, 0.1, 0.25, 0.5, 0.75, 0.9, 1]),
            (val < 0).mean(),
            flush=True,
        )
        np.save("tmp/t90_" + str(it), x)
        if it in (1, 2, 3):
            I = val < 0.027
            if I.sum() > 100:
                words = [w for w, q in zip(words, I) if q]
                y = y[I]
        if it in (1, 3):
            path = HERE / ("table%d.json" % it)
            pack(x, C, path)
            verify(path, update=True)


if __name__ == "__main__":
    fit_tables()
