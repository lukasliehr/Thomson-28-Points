"""Numerical fitting with one rate per pair and a turn coefficient per optional edge."""
import ctypes
import os
from pathlib import Path
import subprocess
import numpy as np

HERE = Path(__file__).resolve().parent


def build(work):
    cpu = ["-mprefer-vector-width=512"] if os.uname().machine == "x86_64" else []
    output = Path(work) / "libflex.so"
    subprocess.run([
        os.environ.get("CXX","g++"), "-Ofast", "-march=native", *cpu, "-std=c++20",
        "-fPIC", "-shared", "-DRANK=26", "-DDEPTH=24", "-DFit=FlexFit",
        "-DTables=FlexTables", HERE / "flex.cpp", "-o", output
    ], check=True)
    load(output)


def load(path):
    global fit
    fit = ctypes.CDLL(str(Path(path).resolve()))
    fit.propose.argtypes = [ctypes.c_void_p]*3 + [ctypes.c_int]*5
    fit.propose.restype = ctypes.c_int
    fit.assign_side.argtypes = [ctypes.c_void_p]
    fit.assign_side.restype = None


def solve(x,t,phase,turn=0,lo=1,hi=5,windows=None):
    """Update x in place. The returned number only scores the sampled grid."""
    assert x.shape == (28*24*26 + 28 + 7*378 + 2,)
    assert x.dtype == np.float64 and x.flags.c_contiguous
    assert t.shape == (378,) and t.dtype == np.int32 and t.flags.c_contiguous
    flags = np.zeros(378,np.int32)
    for e,a in (windows or {}).items():
        flags[e] = a
    fit.assign_side(flags.ctypes.data)
    out = np.zeros(378)
    fit.propose(t.ctypes.data,x.ctypes.data,out.ctypes.data,1,phase,turn,lo,hi)
    return float(out[0])
