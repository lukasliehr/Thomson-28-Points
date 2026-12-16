"""Untrusted coefficient generation. Continuous prices are checked separately."""

from priority import *

sys.path.insert(0, str(ROOT / "many"))
import run as many


def build(work, linear):
    name = Path(work) / ("linear.so" if linear else "basic.so")
    opts = ["-mprefer-vector-width=512"] if os.uname().machine == "x86_64" else []
    if linear:
        opts += ["-DLINEAR_PRICE", "-DTRIM_WEIGHTS"]
    subprocess.run(
        [
            os.environ.get("CXX", "g++"),
            "-Ofast",
            "-march=native",
            *opts,
            "-std=c++20",
            "-fPIC",
            "-shared",
            HERE / "linear.cpp",
            "-o",
            name,
        ],
        check=True,
    )
    lib = ctypes.CDLL(str(name.resolve()))
    lib.probe.argtypes = [ctypes.c_void_p] * 4 + [ctypes.c_int] * 3
    return lib


def setup(folder0, d):
    global folder, libs
    folder = folder0
    many.build_solver(d)
    libs = [build(d, j) for j in (False, True)]


def evaluate(t, x, p, L, mask, linear=True):
    y = np.zeros(378)
    assert (
        t.shape == mask.shape == (378,)
        and t.dtype == mask.dtype == np.int32
        and t.flags.c_contiguous
        and mask.flags.c_contiguous
    )
    assert (
        x.shape == (28 * 24 * 26 + 28 + 6 * 378 + 2,)
        and x.dtype == np.float64
        and x.flags.c_contiguous
    )
    libs[linear].probe(
        t.ctypes.data,
        mask.ctypes.data,
        x.ctypes.data,
        y.ctypes.data,
        p,
        L,
        L if linear else 9,
    )
    return float(y[0])


def translate(x):
    a = x[-2] * 0.008 / 0.012
    x[-2:] = np.sqrt([max(a, 0), max(-a, 0)])
    return x


def base(i):
    t, use, _ = domain.cell(i, ())
    x = np.load(folder / "adapt" / f"b{i}.npy", allow_pickle=False)
    assert (
        x.shape == (28 * 24 * 26 + 28 + 6 * 378 + 2,)
        and x.dtype == np.float64
        and x.flags.c_contiguous
    )
    y = np.zeros(378)
    best = -1e30
    for j in range(6):
        many.lib.deepen(
            t.ctypes.data, x.ctypes.data, y.ctypes.data, j, min(use), max(use)
        )
        if y[0] > best:
            best = float(y[0])
            prev = x.copy()
        if y[0] > 0.004:
            break
    return prev


def candidate(k):
    i = 1235
    E = list(domain.descriptor(i)[1])
    _, e, s = parts[k]
    p = tuple((j, 0) for j, z in enumerate(E) if z not in s) + ((E.index(e), 3),)
    t, use, _ = domain.cell(i, p)
    mask = np.zeros(378, np.int32)
    x = bases[i].copy()
    for a in (0, 1, 2, 3):
        y = evaluate(t, x, a, min(use), mask, False)
        if (
            y > 0.003
            or (a >= 2 and y > 0.001)
            or (a == 1 and y < -0.004)
            or (a == 2 and y < -0.0008)
        ):
            break
    if k >= 3:
        x[-2:] = 0
        for a in (8, 9, 5, 2, 3):
            y = evaluate(t, x, a, 3, mask)
            if (a == 2 and y < -0.001) or (a == 5 and y < -0.007) or y > 0.003:
                break
    return x


def initialize(jobs):
    global parts, bases, seeds
    parts = partition()
    ids = [365, 370, 870, 1235, 1352]
    with get_context("fork").Pool(min(jobs, len(ids))) as pool:
        bases = dict(zip(ids, pool.map(base, ids), strict=True))
    with get_context("fork").Pool(min(jobs, 7)) as pool:
        seeds = pool.map(candidate, range(7))


def proposal(i, k, t, use):
    mask = np.zeros(378, np.int32)
    x = (bases[i] if k < 0 else seeds[k]).copy()
    x[-2:] = 0
    if k < 0:
        best = -1e30
        for a in (8, 9, 5, 2, 3):
            y = evaluate(t, x, a, min(5, max(use)), mask)
            if y > best:
                best = y
                z = x.copy()
            if (a == 2 and y < -0.001) or (a == 5 and y < -0.004) or y > 0.0035:
                break
        return translate(z)
    for a in [1, 2, 3] if k < 3 else [8, 9, 5, 2, 3]:
        y = evaluate(t, x, a, min(use), mask)
        if y > 0.0035 or (a == 5 and y < -0.004) or (a == 2 and y < -0.0012):
            break
    return translate(x)


def tune(t, x, L, win=None, mode=0):
    mask = np.zeros(378, np.int32)
    for e, status in (win or {}).items():
        mask[e] = status
    x = x.copy()
    x[-2:] = 0
    best = -1e30
    for a in (0, 1, 2, 3, 4) if mode == 2 else (8, 9, 5, 2, 3, 4):
        y = evaluate(t, x, a, L, mask)
        if y > best:
            best = y
            z = x.copy()
        if (
            (a == 3 and y < -0.00045)
            or (a == 5 and y < -0.004)
            or y > (0.0035 if mode else 0.004)
        ):
            break
    return translate(z)


def exact(w):
    i = 1235
    L = len(w)
    t, use, win = exactcell(w)
    assert use == {L: 0}
    x = seeds[6].copy()
    x[-2:] = 0
    vals = []
    start = time.monotonic()
    best = -1e30
    mask = np.zeros(378, np.int32)
    for a in (8, 9, 5, 2, 3, 4):
        y = evaluate(t, x, a, L, mask)
        vals.append(round(y, 6))
        if y > best:
            best = y
            z = x.copy()
        if (a == 3 and y < -0.00045) or (a == 5 and y < -0.003) or y > 0.003:
            break
    z[-2:] = 0
    return z
