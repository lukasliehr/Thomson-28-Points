"""Exclude every pentagon placement, allowing zero to five quadrilaterals."""
from functools import partial
from pathlib import Path
from multiprocessing import get_context
import ctypes
import os
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0,str(ROOT / "fan"))
import boost
import target
from boost import I, J, np, faces, labels
from rooted import catalog

import shift
import rates

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def build(work):
    global fit
    path = work / "libfull.so"
    cpu = ["-mprefer-vector-width=512"] if os.uname().machine == "x86_64" else []
    subprocess.run([
        os.environ.get("CXX","g++"), "-Ofast", "-march=native", *cpu, "-std=c++20",
        "-fPIC", "-shared", "-DFULL", HERE / "full.cpp", "-o", path
    ], check=True)
    fit = ctypes.CDLL(str(path.resolve()))
    fit.deep.argtypes = [ctypes.c_void_p]*2 + [ctypes.c_int]*4
    fit.deep.restype = ctypes.c_double
    shift.build(work)
    boost.build(work)
    boost.round_trial = partial(rates.round_trial,d=24,r=26)
    # Share the fixed integer tables among all workers.
    boost.batch.tables(24,560,900)
    boost.batch.tables(24,900,1078)
    boost.extended_grid(900,1078)


def seed(i,adapt):
    if adapt:
        data = np.load(source / "adapt" / f"b{i}.npy",allow_pickle=False)
        assert data.shape == (28*24*26 + 28 + 6*378 + 2,)
        x = np.r_[data[:-380],0.,0.]
    else:
        data = np.load(source / "round" / f"b{i}.npy",allow_pickle=False)
        assert data.shape == (28*15*16 + 28 + 5*378 + 2,)
        rng = np.random.default_rng(42)
        factors = rng.normal(size=(28,24,26))*.0007
        n = 28*15*16
        factors[:,:15,:16] = data[:n].reshape(28,15,16)
        x = np.r_[factors.ravel(),data[n:]]
    x[-2:] = [.03,.22]
    assert x.shape == (28*24*26+28+5*378+2,)
    assert x.dtype == np.float64 and x.flags.c_contiguous
    return x


def tags(i,k,p):
    # Proposal domains only. Both checkers use the actual triangle indices,
    # contact incidence counts and the pentagon exception independently.
    t = target.indices(i,k,p)
    M = np.zeros((28,28),np.int32)
    M[I,J] = M[J,I] = (t==4)|(t==5)
    common = np.minimum((M@M)[I,J],3)
    t[t<4] = common[t<4]
    tri, edges, _ = map(np.array,zip(*faces(labels(target.gs[i]))))
    chosen = edges[k][np.arange(3)!=p]
    v = np.unique(tri[np.isin(edges,chosen).any(1)])
    assert len(v) == 5
    diag = np.isin(I,v)&np.isin(J,v)&(t<4)
    t[diag] = 2
    assert t.shape == (378,) and t.dtype == np.int32 and t.flags.c_contiguous
    return t, diag


def solve(row):
    i,k,p,n,m = row
    assert 1 <= abs(n) <= 7 and 0 <= m <= 6
    g = target.gs[i]
    x = seed(i,n>0)
    t,diag = tags(i,k,p)
    for phase in (0,1,1,2,2,2,2)[:abs(n)]:
        fit.deep(t.ctypes.data,x.ctypes.data,phase,1,1,5)
    if not m:
        return boost.bound(g,[(k,p)],x,turn=1,tol=24,pieces=56)[k,p]
    t[diag] = -1
    x = np.r_[x[:-2],np.zeros(2*378),.16,.19]
    for phase in (0,1,1,2,2,3)[:m]:
        shift.solve(x,t,phase)
    return rates.verify(g,k,p,x,turn=0,tol=25,pieces=56)


def run(folder,jobs):
    global source
    source = folder.resolve()
    start = time.monotonic()
    assert 1 <= jobs <= 32
    target.gs, rows = boost.rows()
    groups = catalog(target.gs,rows)
    plan = [tuple(map(int,s.split())) for s in (HERE/"plan.txt").read_text().splitlines()]
    assert len(plan)==len(groups)==838 and sum(map(len,groups))==1030
    assert [r[:3] for r in plan]==[g[0] for g in groups]
    assert all(len(r)==5 for r in plan)
    print("Placements",sum(map(len,groups)),"rooted representatives",len(groups),
          "using shifts",sum(r[4]!=0 for r in plan),flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        build(Path(tmp))
        print("Compiled",round(time.monotonic()-start,1),flush=True)
        results = []
        # Warm the most common nonedge tables before forking.
        for k in (-1,0,1,2):
            for m in range(1+max(0,2*k)):
                rates.table(k,m,56)
        results.append(solve(plan[0]))
        with get_context("fork").Pool(jobs) as pool:
            for j,v in enumerate(pool.imap(solve,plan[1:]),2):
                results.append(v)
                if min(v)<=0:
                    print("Insufficient proposal",j-1,plan[j-1],v,flush=True)
                if j%100==0 or j==len(plan):
                    print("Checked",j,"minima",np.min(results,axis=0).tolist(),
                          "seconds",round(time.monotonic()-start,1),flush=True)
    assert all(len(v)==6 and min(v)>0 for v in results)
    for charge in (False,True):
        subset = [v for r,v in zip(plan,results,strict=True) if bool(r[4])==charge]
        print("Shifted" if charge else "Ordinary",len(subset),
              "least surplus in millionths",np.min(subset,axis=0).tolist(),flush=True)
    print("PASS. No pentagon at any remaining contact count.",flush=True)


if __name__ == "__main__":
    run(Path(sys.argv[1]),int(sys.argv[2]) if len(sys.argv)>2 else 1)
