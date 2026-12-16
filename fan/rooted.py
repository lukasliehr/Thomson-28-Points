from itertools import combinations
from functools import lru_cache

@lru_cache(None)
def mapdata(g):
    adj=[]
    i=0
    while i<len(g):
        d=ord(g[i])-65
        adj.append(set(ord(t)-97 for t in g[i+1:i+d+1]))
        i+=d+1
    assert len(adj)==28
    tri=[(a,b,c)for a,b,c in combinations(range(28),3)if b in adj[a] and c in adj[a]&adj[b]]
    assert len(tri)==52
    return adj,tri

def key(g,k,p):
    adj,tri=mapdata(g)
    a=tri[k][p];b=tri[k][(p+1)%3];c=tri[k][(p+2)%3]
    def walk(b,c):
        V=[a,b,c]
        Q=[(a,b,c)]
        for x,y,z in Q:
            for j,h,t in [(x,y,z),(y,z,x),(z,x,y)]:
                u,=adj[j]&adj[h]-{t}
                if u not in V:
                    V.append(u);Q.append((j,h,u))
        # Where two old endpoints border a still unvisited region, scan all known edges.
        while len(V)<28:
            old=len(V)
            for x,y in combinations(V,2):
                if y not in adj[x]:continue
                for u in sorted(adj[x]&adj[y]):
                    if u not in V:V.append(u)
            assert len(V)>old
        assert len(set(V))==28 and V[0]==a and set(V[:3])==set(tri[k])
        return tuple(sum(1<<V.index(u)for u in adj[v])for v in V)
    return min(walk(b,c),walk(c,b))
def catalog(gs,d):
    rep={}
    for i,pl in d.items():
        for k,p in pl:
            w=key(gs[i],k,p)
            rep.setdefault(w,[]).append((i,k,p))
    return list(rep.values())
