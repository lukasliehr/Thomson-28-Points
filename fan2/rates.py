"""Nonedge costs with a price for each lost contact in the chosen paths."""
from collections import defaultdict
from functools import lru_cache
import boost
from boost import S,A,U,Q,tab,labels,faces,I,J,interval_table,pointers,np,batch,kernel
from proof import round_trial

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


@lru_cache(None)
def table(k,m,pieces):
    # k=-1 specifies a diagonal in the pentagon. It has a fixed path of
    # two contacts, but may be below .970 with only one common contact.
    a=1-Q(1078,1000)**2/2
    b=1-Q(562,1000)**2/2
    c=1-Q(900,1000)**2/2
    def contacts(j):
        return 2*j*c*c/(1+(j-1)*b)-1
    if k<0:
        assert k==-1 and m==0
        lo,d=contacts(1),903
    else:
        assert 0<=k<=3 and 0<=m<=2*k
        h=k-(m+1)//2
        d=903 if k==3 or h>=2 else 970 if h else 1160
        lo=contacts(max(0,k-m))
        if k:
            lo=max(lo,((2*k-m)*c+m*a)**2/(2*k*(1+(k-1)*b))-1)
    hi=1-Q(d,1000)**2/2
    result=interval_table(lo,hi,pieces,24)
    assert result.dtype==np.int64 and result.shape==(25,50*pieces)
    assert result.shape[1]<=16384 and np.max(np.abs(result))<=2*tab
    return result


def affine(z,t,selected,vertices,eligible,rates,pieces):
    adj=np.zeros((28,28),np.int32)
    adj[I,J]=adj[J,I]=(t<0)
    adj[I[selected],J[selected]]=adj[J[selected],I[selected]]=0
    assert adj.sum()==156-2*len(selected)
    idx=np.full_like(adj,-1)
    idx[I,J]=idx[J,I]=np.arange(378)
    groups=defaultdict(list)
    charges=[0]*378
    number=0
    for e in np.flatnonzero(t>=0):
        i,j=I[e],J[e]
        if i in vertices and j in vertices:
            groups[-1,0].append(e)
            continue
        paths=np.flatnonzero(adj[i]*adj[j])[:3]
        count=0
        for y in paths:
            for u in (i,j):
                a=int(idx[u,y])
                if a in eligible:
                    charges[a]-=rates[e]
                    count+=1
        groups[len(paths),count].append(e)
    total=0
    for (k,limit),es in groups.items():
        W=z[es]
        C=W//1024
        offset=((W%1024).sum(1)+1)//2
        assert int(np.max(np.abs(C).sum(1)))*(2*tab+1)<2**63
        assert W.shape==(len(es),25)
        minima=[10**30]*len(es)
        for m in range(limit+1):
            values=table(k,m,pieces)
            v=np.empty(len(C),np.int64)
            a,b,out=pointers(C,values,v)
            batch.lib.columns(a,b,len(C),C.shape[1],values.shape[1],out)
            value=(v+np.minimum(C,0).sum(1))//(1<<17)-offset
            for j,e in enumerate(es):
                minima[j]=min(minima[j],int(value[j])+m*rates[e])
        total+=sum(minima)
        number+=len(es)
    assert number==300
    return total,charges


def verify(g,k,p,x,turn=0,tol=12,pieces=72):
    assert x.shape==(28*24*26+28+7*378+2,) and np.all(np.isfinite(x))
    rates=np.rint(x[-758:-380]*.025*2**40).astype(np.int64).tolist()
    turns=np.rint(np.minimum(2.,(.65+1.6*x[-380:-2])**2)*16384).astype(np.int64)
    F,h,B,jump,lam=round_trial(np.r_[x[:-758],x[-2:]],24,26)
    t=labels(g)
    marks=np.flatnonzero(t<0)
    tri,edges,_=map(np.array,zip(*faces(t)))
    selected=edges[k][np.arange(3)!=p]
    turns[selected]=turn*4096
    base,z,face,axis,ids,sg,out,_=kernel.parts(t,marks,F,h,B,turns,tol)
    assert np.array_equal(ids,edges)
    total=sum(map(int,out[:52]))
    taken={k}
    vertices=set(tri[k])
    total+=boost.center(z,h,B,ids,sg,tri,k,p,turn,tol)-int(out[k])
    for e in selected:
        a,b=np.flatnonzero(marks==e)[0]*2+np.arange(2)
        q=a if face[a]!=k else b
        assert face[q]not in taken and ids[face[q],axis[q]]==e
        taken.add(face[q])
        vertices.update(tri[face[q]])
        total+=int(out[52+q])-int(out[face[q]])
    assert len(vertices)==5 and len(taken)==3
    opts={}
    w=[0]*52
    for i,e in enumerate(marks):
        f1,f2=face[2*i:2*i+2]
        if f1 in taken or f2 in taken:continue
        d1,d2=[int(out[52+j])-int(out[face[j]])+U*(int(sg[face[j],axis[j]])*int(jump[e])-lam)for j in [2*i,2*i+1]]
        w[f1]=min(w[f1],d1)
        w[f2]=min(w[f2],d2)
        opts[e]=(f1,f2,d1+d2)
    assert len(opts)==71
    outside,charges=affine(z,t,selected,vertices,opts,rates,pieces)
    edge=sorted(d+(charges[e]<<16)for e,(_,_,d)in opts.items())
    reduced=sorted(d+(charges[e]<<16)-w[f1]-w[f2]for e,(f1,f2,d)in opts.items())
    out=[]
    for q in range(6):
        dual=max(sum(edge[:q]),sum(w)+sum(reduced[:q]))+2*q*lam*U
        lb=base+Q(total+dual+(outside<<16),U**2)
        out.append(int((lb*10**6).lower().floor().unique_fmpz()))
    return out
