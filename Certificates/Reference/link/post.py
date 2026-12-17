from model import *

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "sieve"))
from verify import verify
from numpy.polynomial.legendre import legvander as LP
from scipy.optimize import minimize_scalar

D = 16


def pack(dest, vec):
    m = Model()
    x = np.load(vec)
    raw = lambda b: np.rint(np.asarray(b) * 1.0e12).astype("int64").tolist()
    h = np.array(raw(x[:D])) / 1.0e12

    def nc(r):
        return 1 / r - (LP(1 - r * r / 2, D)[:, 1:] @ h)

    r = np.linspace(0.9, 2, 2501)
    n = nc(r)
    minima = np.where((n[1:-1] < n[:-2]) & (n[1:-1] < n[2:]))[0] + 1
    cn = (
        float(
            min(
                [n.min()]
                + [
                    minimize_scalar(
                        lambda t: nc(t).item(),
                        bounds=r[[j - 1, j + 1]],
                        method="bounded",
                        options={"xatol": 1.0e-12},
                    ).fun
                    for j in minima
                ]
            )
        )
        - 1.0e-9
    )
    print("cn", cn, "loss", (x[D] - cn) * 300, flush=True)
    lam = x[D + 1 : D + 5]
    W = x[D + 5 : D + 17].reshape(6, 2)
    sig = np.zeros((4, 4, 2))
    for k, (i, j) in enumerate(it.combinations(C, 2)):
        sig[i, j] = W[k]
        sig[j, i] = -W[k]
    transfer = []
    for i, j in it.combinations_with_replacement(C, 2):
        a, b = sig[i, j]
        transfer += [-a - 0.08 * b, -b, 0]
    faces = [-6.0] * len(ALL)
    t0 = m.A[:, m.N :].T @ x[D + 17 :]
    for j, t in enumerate(m.faces):
        shift = sum(sig[i // 4, i % 4] @ np.array([0.04, 0.04**2]) for i in t)
        faces[ALL.index(t)] = t0[j] + shift - 0.00006
    v = np.floor(2 * np.pi * lam * 1e10 - 3).astype("int64")
    data = dict(
        h=raw(h),
        lam=raw(lam),
        base=[int(np.floor((300 * cn - 14 * h.sum()) * 1e10)) - 5],
        nonedge=raw([cn]),
        vertex=v.tolist(),
        spline=[0] * 60,
        transfer=raw(transfer),
        face=np.floor(np.array(faces) * 1.0e10).astype("int64").tolist(),
    )
    dest.write_text(json.dumps(data, separators=(",", ":")) + "\n")


def assess(dest):
    m = Model()
    z = json.loads(dest.read_text())
    T = np.array([z["face"][ALL.index(t)] for t in m.faces]) / 1e10
    for f in range(2, 7):
        results = []
        for s in range(min(9 - f, 6)):
            n = profile(f, s)
            a, res = m.low(
                T,
                np.array(z["vertex"]) / 1e10,
                z["base"][0] / 1e10 - 310.491543,
                n,
                D=1.0,
            )
            results.append((s, round(a, 6)))
        print("margin", f, results, flush=True)


if __name__ == "__main__":
    path = Path(sys.argv[1])
    if len(sys.argv) > 2:
        pack(path, sys.argv[2])
        assess(path)
        verify(path, update=True, width=900)
    assess(path)
