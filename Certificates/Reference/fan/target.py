from boost import *
import trial
def indices(i,k,p):
 t=labels(gs[i]); tri,edges,sg=map(np.array,zip(*faces(t)))
 sel=edges[k][np.arange(3)!=p]
 r=np.isin(edges,sel).any(1)
 v=np.unique(tri[r]); assert len(v)==5
 extra=np.isin(I,v)&np.isin(J,v)
 z=np.where(t<0,5,np.minimum(t,3)).astype(np.int32)
 z[extra&(t<0)]=4;z[sel]=6
 z[extra&(t>=0)]=2
 assert (z==4).sum()==5 and (z==6).sum()==2 and (z==5).sum()==71
 return z
def build_fit(w,tight=False):
 global fitlib
 path=w/('pure.so' if tight else 'fan.so')
 args=['-mprefer-vector-width=512']if os.uname().machine=='x86_64'else[]
 if tight:args.extend(["-DCONTACT_LIMIT", "-DFit=ContactFit", "-DTables=ContactTables"])
 subprocess.run([os.environ.get('CXX','g++'),'-Ofast','-march=native','-std=c++20','-fPIC','-shared',*args,HERE/'fit.cpp','-o',path],check=True)
 fitlib=ctypes.CDLL(str(path.resolve()));fitlib.propose.argtypes=[ctypes.c_void_p]*3+[ctypes.c_int]*5
def fitt(i,k,p,phase,x=None,turn=1):
 t=indices(i,k,p)
 init=int(x is not None)
 x=x.copy()if init else np.zeros(28*15*16+28+5*378+2);out=np.zeros(378)
 cnt=fitlib.propose(t.ctypes.data,x.ctypes.data,out.ctypes.data,init,phase,turn,0,5)
 return out[0],x
