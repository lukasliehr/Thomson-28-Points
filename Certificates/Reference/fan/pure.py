"""Fixed fan with no additional quadrilaterals."""
from boost import *
import target

def singlefit(i,k,p,x,phase=-1,turn=0):
    t=target.indices(i,k,p)
    t[t==5]=4
    M=np.zeros((28,28),np.int32)
    M[I,J]=M[J,I]=(t==4)
    K=np.minimum((M@M)[I,J],3)
    t[t<4]=K[t<4]
    tri,edges,sg=map(np.array,zip(*faces(labels(target.gs[i]))))
    sel=edges[k][np.arange(3)!=p]
    r=np.isin(edges,sel).any(1)
    v=np.unique(tri[r]); assert len(v)==5
    extra=np.isin(I,v)&np.isin(J,v)
    t[extra&(t<4)]=2
    x=x.copy();out=np.zeros(378)
    cnt=target.fitlib.propose(t.ctypes.data,x.ctypes.data,out.ctypes.data,1,phase,turn,0,0)
    return out[0],x

def price(g,k,p,x,tol=22,pieces=80,turn=0):
    t=labels(g)
    tri,edges,signs=map(np.array,zip(*faces(t)))
    marks=edges[k][np.arange(3)!=p]
    F,h,B,jump,lam=round_trial(x)
    base,z,face,axis,ids,sg,out,leaves=batch.price(
        t,marks,F,h,B,turn=turn,tol=tol,parts=True
    )
    s=sum(map(int,out[:52]))
    s+=center(z,h,B,ids,sg,tri,k,p,turn,tol)-int(out[k])
    vertices=set(tri[k]);taken={k}
    for l,e in enumerate(marks):
        a,b=2*l,2*l+1
        q=a if face[a]!=k else b
        assert face[q]!=k and ids[face[q],axis[q]]==e and face[q]not in taken
        taken.add(face[q]);vertices.update(tri[face[q]])
        s+=int(out[52+q])-int(out[face[q]])
    assert len(vertices)==5 and len(taken)==3
    adj=np.zeros((28,28),np.int64)
    adj[I,J]=adj[J,I]=(t<0)
    adj[I[marks],J[marks]]=adj[J[marks],I[marks]]=0
    common=np.minimum((adj@adj)[I,J],3)
    diag=np.isin(I,list(vertices))&np.isin(J,list(vertices))
    a=1-Q(900,1000)**2/2
    b=1-Q(562,1000)**2/2
    total=0
    for j in range(4):
        for d in [903,970,1160]:
            sel=(t>=0)&(common==j)&(np.where(diag,903,1160 if j==0 else 970 if j==1 else 903)==d)
            if not sel.any():continue
            W=z[sel];C=W//1024
            assert int(np.max(np.abs(C).sum(1)))*(2*tab+1)<2**63
            offset=((W%1024).sum(1)+1)//2
            lo=Q(-1) if not j else 2*j*a*a/(1+(j-1)*b)-1
            hi=1-Q(d,1000)**2/2
            table=interval_table(lo,hi,pieces,z.shape[1]-1)
            assert np.max(np.abs(table))<=2*tab
            assert table.shape[0]==C.shape[1] and table.shape[1]<=16384
            v=np.empty(len(C),np.int64)
            aa,tt,ptr=pointers(C,table,v)
            batch.lib.columns(aa,tt,len(C),C.shape[1],table.shape[1],ptr)
            total+=sum(map(int,(v+np.minimum(C,0).sum(1))//(1<<17)-offset))
    lb=base+Q(s+(total<<16),U**2)
    return int((lb*10**6).lower().floor().unique_fmpz())
