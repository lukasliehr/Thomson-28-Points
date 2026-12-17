"""Untrusted C++ proposals for a common angular inequality on a set of marks."""

from batch import *

CONST = {False: (15, 16), True: (24, 24)}
libfit = {}


def solver(work, second=False):
    d, r = CONST[second]
    target = Path(work) / ("fit%d.so" % d)
    args = ["-DSECOND"] if second else []
    if os.uname().machine == "x86_64":
        args.append("-mprefer-vector-width=512")
    subprocess.run(
        [
            os.environ.get("CXX", "g++"),
            "-Ofast",
            "-march=native",
            "-std=c++20",
            "-fPIC",
            "-shared",
            f"-DDEPTH={d}",
            f"-DRANK={r}",
            *args,
            HERE / "fit.cpp",
            "-o",
            target,
        ],
        check=True,
    )
    setup(target, second)


def setup(target, second=False):
    lib = ctypes.CDLL(str(target.resolve()))
    lib.propose.argtypes = [ctypes.c_void_p] * 3 + [ctypes.c_int] * (3 if second else 2)
    libfit[second] = lib


def fit(t, phase, x=None, second=False, turn=1):
    d, r = CONST[second]
    assert t.dtype == np.int32 and t.shape == (378,) and t.flags.c_contiguous
    warm = x is not None
    if not warm:
        x = np.zeros(28 * d * r + 28 + 4 * 378)
    assert (
        x.shape == (28 * d * r + 28 + 4 * 378,)
        and x.dtype == np.float64
        and x.flags.c_contiguous
    )
    y = np.zeros(378)
    args = [t.ctypes.data, x.ctypes.data, y.ctypes.data, int(warm), phase]
    if second:
        args.append(turn)
    n = libfit[second].propose(*args)
    return x, y, n


def rounded(x, second=False):
    d, r = CONST[second]
    f = 28 * d * r
    F = x[:f].reshape(28, d, r).transpose(1, 2, 0).copy()
    F[:, 0, :] *= 0.11
    h = x[f : f + 28] * 0.32
    B = x[f + 28 :].reshape(4, P) * 0.7
    return (
        np.rint(F * S).astype(np.int32),
        np.rint(h * A).astype(np.int64),
        np.rint(B * A).astype(np.int64),
    )


def lift(x):
    d, r = CONST[False]
    D, R = CONST[True]
    F = x[: 28 * d * r].reshape(28, d, r)
    y = np.random.default_rng(42).normal(size=(28, D, R)) * 0.00012
    y[:, :d, :r] = F
    return np.r_[y.ravel(), x[28 * d * r :]]
