"""One fixed pentagon and any number of additional quadrilaterals."""
from pathlib import Path
import sys,time,tempfile,os,ctypes,subprocess,lzma
from collections import defaultdict,Counter
from multiprocessing import get_context
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
sys.path.insert(0,str(ROOT/'matching'))
import kernel
from proof import batch,Q,arb,np,round_trial,labels,graphs,tab,S,A,U
from trial import code
from batch import D,faces,pointers,grids,extended_grid,E,P,I,J,interval_table
def build(work):
 assert __debug__ and U==A==2**28 and S==2**21 and tab==2**25
 global lib
 kernel.build(work)
 exe=work/"center.so"
 subprocess.run([os.environ.get('CXX','g++'),'-O3','-march=native','-std=c++20','-fPIC','-shared',HERE/'center.cpp','-o',exe],check=True)
 lib=ctypes.CDLL(str(exe.resolve()))
 lib.central.argtypes=[ctypes.c_void_p]*5+[ctypes.c_int]*2+[ctypes.c_int64]*2+[ctypes.c_void_p]
 lib.central.restype=ctypes.c_uint64

def center(z,hh,B,ids,sg,tri,k,axis,turn,tol):
 es=ids[k]
 raw=[]
 for j,e in enumerate(es):
    sign=int(sg[k,j])
    shift=B[:2,e]if j==axis else B[2:,e]
    raw.append([2*S*S,*z[e,1:],*(shift*sign*(2*S*S//A))])
 p=[];cur=0
 for j,row in enumerate(raw):
    a,b=(560,900)if j==axis else (900,1078)
    vals,ce=grids(np.array([row],np.int64),a,b)
    p.append(vals[0]);cur+=int(ce[0])
 h=-hh[tri[k]]
 sh,sd=batch.angular(True)
 angular=(sh*int(abs(h).max())+sd*int(np.ptp(h))+100*A-1)//(100*A)
 curvature=cur+3*(angular+40*turn)
 grid=extended_grid(900,1078)
 pmat=np.array(p)
 ptr=pointers(*grid,pmat,h)
 value=np.empty(1,np.int64)
 leaves=lib.central(*ptr,axis,turn,tol*U*U//10**6,curvature,value.ctypes.data)
 return int(value[0])

def prices(z,t,pieces):
 a=1-Q(1078,1000)**2/2
 b=1-Q(562,1000)**2/2
 edge=t<0
 result=np.zeros((3,378),np.int64)
 for k in sorted(set(int(x)for x in t if x>=0)):
    sel=np.flatnonzero(t==k)
    W=z[sel];C=W//1024
    assert int(np.max(np.abs(C).sum(1)))*(2*tab+1)<2**63
    offset=((W%1024).sum(1)+1)//2
    lo=Q(-1) if not k else 2*k*a*a/(1+(k-1)*b)-1
    assert 0<=k<=27
    for j,d in enumerate([1160,970,903]):
        hi=1-Q(d,1000)**2/2
        table=interval_table(lo,hi,pieces,z.shape[1]-1)
        assert np.max(np.abs(table))<=2*tab
        assert table.shape[0]==C.shape[1] and table.shape[1]<=16384
        v=np.empty(len(C),np.int64)
        aa,tt,out=pointers(C,table,v)
        batch.lib.columns(aa,tt,len(C),C.shape[1],table.shape[1],out)
        result[j,sel]=(v+np.minimum(C,0).sum(1))//(1<<17)-offset
 return result
def bound(g,placements,x,turn=1,tol=32,pieces=80):
 t=labels(g)
 assert len(t)==378 and (t<0).sum()==78
 marks=np.flatnonzero(t<0)
 F,h,B,jump,lam=round_trial(x)
 base,z,face,axis,ids,sg,out,leaves=kernel.parts(t,marks,F,h,B,turn,tol)
 costs=prices(z,t,pieces)
 tri=np.array([row[0]for row in faces(t)])
 base+=Q(sum(map(int,out[:52])),U**2)
 edgeidx=np.full((28,28),-1,int)
 edgeidx[I,J]=edgeidx[J,I]=np.arange(378)
 adj=np.zeros((28,28),np.int64)
 adj[I,J]=adj[J,I]=(t<0)
 detail={}
 for k,p in placements:
    root=tri[k,p]
    chosen=[ids[k,j]for j in range(3) if j!=p]
    mask=adj.copy()
    mask[I[chosen],J[chosen]]=mask[J[chosen],I[chosen]]=0
    common=np.minimum((mask@mask)[I,J],2)
    vertices=set(tri[k]);taken={k}
    correction=center(z,h,B,ids,sg,tri,k,p,turn,tol)-int(out[k])
    for e in chosen:
        a,b=np.flatnonzero(marks==e)[0]*2+np.arange(2)
        q=a if face[a]!=k else b
        assert face[q]!=k and ids[face[q],axis[q]]==e and face[q]not in taken
        taken.add(face[q]);vertices.update(tri[face[q]])
        correction+=int(out[52+q])-int(out[face[q]])
    assert len(vertices)==5 and len(taken)==3
    for a in vertices:
        for b in vertices:
            if a<b:common[edgeidx[a,b]]=2
    non=sum(map(int,costs[common,np.arange(378)]))
    opts=[]
    for i,e in enumerate(marks):
        x1,x2=face[2*i:2*i+2]
        if x1 in taken or x2 in taken:continue
        d1,d2=[int(out[52+j])-int(out[face[j]])+U*(int(sg[face[j],axis[j]])*int(jump[e])-lam)for j in [2*i,2*i+1]]
        opts.append((x1,x2,d1,d2))
    w=[0]*52
    for f1,f2,d1,d2 in opts:
        w[f1]=min(w[f1],d1);w[f2]=min(w[f2],d2)
    assert len(opts)==71
    edge=sorted(d1+d2 for _,_,d1,d2 in opts)
    reduced=sorted(d1+d2-w[f1]-w[f2]for f1,f2,d1,d2 in opts)
    prices0=[]
    for q in range(6):
        dual=max(sum(edge[:q]),sum(w)+sum(reduced[:q]))+2*q*lam*U
        lb=base+Q(correction+dual+(non<<16),U**2)
        prices0.append(int((lb*10**6).lower().floor().unique_fmpz()))
    detail[k,p]=prices0
 return detail
def rows():
 gs=graphs(); lookup={g:i for i,g in enumerate(gs)}
 d=defaultdict(list)
 for row in lzma.open(HERE/'remaining.xz','rt'):
    word,k,p=row.split()
    d[lookup[code('28 '+word)]].append((int(k),int(p)))
 return gs,d
