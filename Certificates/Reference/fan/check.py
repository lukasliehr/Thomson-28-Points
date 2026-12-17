"""Dyadic interpolation of labelled fan prices. No optimizer in the replay."""

import sys, json, time
from functools import lru_cache
from itertools import combinations_with_replacement, product
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "incidence"))
from boxes import X,S,Q,G,u,z,v,T,alpha,chord,lag,mu_bound,mu_table,boxes,legs,positive,arb
from count import angular
if not __debug__:
    raise SystemExit("Run with assertions enabled.")
assert S==10**13
pairs=list(combinations_with_replacement(range(3),2))
def pair(a,b):
    return pairs.index((min(a,b),max(a,b)))
codes=list(combinations_with_replacement(range(9),3))
ears=[(a,b,c) for a,b,c in product(range(9),repeat=3) if b<=c]
middle=[(a,b,c) for a,b,c in product(range(9),repeat=3) if a<=b]
indices=[{t:i+offset for i,t in enumerate(rows)} for rows,offset in [(codes,0),(ears,165),(middle,570)]]
def index(m,t):
    a,b,c=t
    if m<2:return indices[0][tuple(sorted(t))]
    if m==2:return indices[1][a,min(b,c),max(b,c)]
    return indices[2][min(a,b),max(a,b),c]
def check(file,repair=False,verbose=False):
    data=json.loads(Path(file).read_text())
    def vec(k,n):
        row=data[k]
        assert len(row)==n and all(type(x)==int for x in row)
        return [Q(x,S)for x in row]
    def mat(k,n):
        rows=data[k]
        assert len(rows)==n and all(len(r)==3 and all(type(x)==int for x in r)for r in rows)
        return [[Q(x,S)for x in row]for row in rows]
    H=legs([0,*vec('h',len(data['h']))])
    assert min(data['h'])>=0
    beta=vec('beta',3)
    assert max(beta)<=0
    assert type(data['c'])==type(data['opp'])==int
    c=Q(data['c'],S);opp=Q(data['opp'],S);tau=Q(9,8)
    assert opp>=0
    for p in (Q(0),opp):
        positive(1-X*(H+c+p*(tau-X**2)), Q(903,1000),Q(2))
    positive((24+H.derivative().derivative())*X**3-2,u,z)
    prices=data['P']
    one=data.get('one',0)
    assert type(one)==int and 0<=one<2**40
    assert len(prices) in (165,975) and all(type(x)==int for x in prices)
    ordinary=len(prices)==165
    tr=[mat('tr',6),mat('tr2',6),mat('special',9) if not ordinary else [[Q(0)]*3]*9]
    mu=[mat('mu',6),mat('pmu',6) if not ordinary else [[Q(0)]*3]*6]
    assert all(min(r)>=0 for M in mu for r in M)
    charges=[[mu_table(r)for r in M]for M in mu]
    curv=[[mu_bound(r) for r in M]for M in mu]
    poly=[]
    d=X-Q(3,4)
    for m in range(4):
        t=[]
        for a,b in product(range(3),repeat=2):
            if m<2:
                coeff=tr[m][pair(a,b)]
                sign=(a>b)-(a<b)
            else:
                coeff=tr[2][3*a+b if m==2 else 3*b+a]
                sign=1 if m==2 else -1
            t.append(sign*sum(r*d**(i+1) for i,r in enumerate(coeff)))
        poly.append(t)
    @lru_cache(None)
    def val(i):
        r=Q(chord(i),G)
        return int(((1/r-H(r))*S/2).floor())
    @lru_cache(None)
    def trans(m,i):
        return [int((p(Q(chord(i),G))*S).ceil()) for p in poly[m]]
    @lru_cache(None)
    def angle(a,i,j,k):
        return int((-beta[a]*alpha(i,min(j,k),max(j,k))).floor())
    @lru_cache(None)
    def square(i):
        v=opp*Q(chord(i),G)**2*S
        return int((v/2).floor()),int(v.ceil())
    start=time.monotonic();total=0
    adjustments=0
    for m,w in enumerate([0,1] if ordinary else [0,1,1,2]):
        span=tuple(i<w for i in range(3))
        md=tuple(m if b else 0 for b in span)
        mode=int(m>=2)
        extra=int((S*w*opp*tau/2).floor())-1000*one*(m==1)
        trbound=max(abs(p.derivative().derivative()(x))for j in md for p in poly[j] for x in ((v,z)if j else(u,v)))
        cnt=0
        for a in product(range(3),repeat=3):
            if any(a[i]>a[i+1] and span[i]==span[i+1]for i in [0,1]):continue
            perms=[(i,i+1)for i in [0,1] if a[i]==a[i+1]and span[i]==span[i+1]]
            e=[pair(a[j-2],a[j-1])for j in range(w)]
            charges0=[charges[mode][b] for b in e]
            limit=max([0]+[max(curv[mode][b])for b in e])
            curve=12+trbound+opp+w*limit
            def bound(D):
                return curve+angular([beta[i]for i in a],T(z if w else v),D)
            states=[]
            for b in product(range(3),repeat=3):
                x,y,l=(3*i+j for i,j in zip(a,b))
                tag=index(m,(x,y,l))
                states.append((x,y,l,tag))
            @lru_cache(None)
            def floor(i,j,k):
                xx=(i,j,k)
                b=val(i)+val(j)+val(k)+extra
                b+=angle(a[0],i,j,k)+angle(a[1],j,k,i)+angle(a[2],k,i,j)
                for l in range(w):
                    p,q,r=xx[l],xx[l-2],xx[l-1]
                    b+=charges0[l](p,q,r)+square(p)[0]-square(q)[1]-square(r)[1]
                X0=trans(md[0],i);Y0=trans(md[1],j);Z0=trans(md[2],k)
                return b-max(X0[x]+Y0[y]+Z0[z]+1000*prices[t]for x,y,z,t in states)
            def sym(*xx):
                return all(xx[i]>=xx[j] for i,j in perms) and all(chord(xx[l])*1000<1078*G for l in range(w))
            while True:
                try:
                    n=boxes(span,floor,bound,sym)
                    break
                except AssertionError as ex:
                    if not repair:raise ArithmeticError((m,a,ex.args))
                    _,i,j,k,_,gap,loss=ex.args[0]
                    extra0=max(500000,(loss-gap)//1000+300000)
                    # Identify all offending states at the failed leaf's corners.
                    for pp in product(range(2),repeat=3):
                        x,y,l=(r+s for r,s in zip((i,j,k),pp))
                        X0=trans(md[0],x);Y0=trans(md[1],y);Z0=trans(md[2],l)
                        hi=max((X0[a1]+Y0[a2]+Z0[a3]+1000*prices[t],t)for a1,a2,a3,t in states)
                        if floor(x,y,l)<loss:
                            prices[hi[1]]-=extra0
                            adjustments+=1
                    floor.cache_clear()
                    if adjustments>400:raise
            floor.cache_clear()
            cnt+=n
            if verbose:print('checked',m,a,n,'changes',adjustments,'s',round(time.monotonic()-start,2),flush=True)
        total+=cnt
        print(file,'mode',m,'leaves',cnt,'sec',round(time.monotonic()-start,2),flush=True)
        if repair:Path(file).write_text(json.dumps(data,separators=(',',':'))+'\n')
    base=(300*data['c']-14*sum(data['h']))//1000-3104915430000
    vertex=[int((2*arb.pi()*arb(t)*10**10).lower().floor().unique_fmpz())for t in beta]
    assert max(abs(value)for value in [base,*prices,*vertex])<2**52
    extra=[]
    for m in (() if ordinary else (2,3)):
        q=[prices[index(m,t)]-prices[index(0,t)] for t in product(range(9),repeat=3)]
        assert max(abs(v)for v in q)<2**40
        extra.extend(q)
    print('PASS',file,'leaves',total,'changes',adjustments,flush=True)
    return [base,*vertex,*prices[:165]],extra
if __name__=='__main__':
    check(sys.argv[1],'--repair' in sys.argv,'--verbose' in sys.argv)
