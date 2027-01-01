"""Construct and develop both cube-based and dodecahedral extremal covers."""
from itertools import combinations, product
from collections import Counter, defaultdict
def edges(f):
    return [frozenset(e) for e in combinations(f,2)]
p,q=10,11
u=lambda i: i%5
v=lambda i: 5+i%5
I=[frozenset(x) for i in range(5) for x in
   [(p,u(i),u(i+1)),(q,v(i),v(i+1)),(u(i),u(i+1),v(i)),(v(i),v(i+1),u(i+1))]]
O=[frozenset(i+3*t[i] for i in range(3)) for t in product((0,1),repeat=3)]
def incident(F):
    ip=defaultdict(list)
    for k,f in enumerate(F):
        for e in edges(f):ip[e].append(k)
    assert all(len(z)==2 for z in ip.values())
    return ip
def construct(B,S):
    # Dual vertices are base triangles k. A truncated corner
    # is ('a', k, e), e an edge of base triangle k.
    out=[]
    for e,(k,l) in incident(B).items():
        for x in e:
            out.append((x,('a',k,e),('a',l,e)))
    for k,f in enumerate(B):
        inside=[]
        for x in f:
            a,b=[('a',k,e) for e in edges(f) if x in e]
            if k in S:
                m=('m',k,x)
                out.extend(((x,a,m),(x,m,b)))
                inside.append(m)
            else:
                out.append((x,a,b))
        if k not in S:
            inside=[('a',k,e) for e in edges(f)]
        else:
            for e in edges(f):
                out.append((('a',k,e),*(('m',k,x) for x in e)))
        out.append(tuple(inside))
    return [frozenset(f) for f in out]
def surface(F):
    assert all(len(f)==3 for f in F)
    E=incident(F)
    V=set().union(*F)
    assert len(V)-len(E)+len(F)==2
    deg={}
    for v in V:
        lk=defaultdict(list)
        for f in F:
            if v in f:
                a,b=f-{v}
                lk[a].append(b);lk[b].append(a)
        hit=set(); queue=[a]
        for b in queue:
            if b in hit:continue
            hit.add(b);queue.extend(lk[b])
        assert hit==set(lk) and all(len(z)==2 for z in lk.values())
        deg[v]=len(lk)
    assert all(sum(deg[v]>5 for v in f)<=1 for f in F)
    return E,deg
def develop(F):
    E,deg=surface(F)
    assert set(deg.values())=={5,10}
    IE=incident(I)
    lab=dict(zip(F[0],I[0]))
    visited={0};queue=[0]
    for k in queue:
        f=F[k]
        for e in edges(f):
            l,=set(E[e])-{k}
            j,=set(IE[frozenset(lab[x] for x in e)])-{I.index(frozenset(lab[x] for x in f))}
            a,=F[l]-e
            b,=I[j]-{lab[x] for x in e}
            assert lab.setdefault(a,b)==b
            if l not in visited:
                visited.add(l);queue.append(l)
    assert len(visited)==len(F)
    d=len(F)//20
    assert all(z==d for z in Counter(frozenset(lab[x] for x in f) for f in F).values())
    X=Counter(lab[v] for v in deg if deg[v]==10)
    Y=Counter()
    R=[]
    for v in deg:
        if deg[v]==5:
            Y[lab[v]]+=2-sum(any(deg[w]==10 for w in e) for e in E if v in e)
    assert all(y%2==0 for y in Y.values()) and sum(Y.values())==4*(7-d)
    for e,z in E.items():
        if all(deg[w]==5 for k in z for w in F[k]):R.append(e)
    graph={v:set() for v in deg}
    for a,b in E:
        graph[a].add(b)
        graph[b].add(a)
    def eccentricity(v):
        region={v}
        for radius in range(20):
            if len(region)==len(graph):
                return radius
            region=region.union(*(graph[a] for a in region))
        raise AssertionError
    rad=max(eccentricity(v) for v in deg if deg[v]==10)
    diam=max(eccentricity(v) for v in deg)
    return (rad,diam),d,len(deg),tuple(sorted(X.values())),tuple(sorted(y//2 for y in Y.values() if y)),len(R)
def packs(B,n):
    return [S for S in combinations(range(len(B)),4) if all(sum(x in B[k] for k in S)==n for x in set().union(*B))]
if __name__=='__main__':
    cube=packs(O,2)
    dod=packs(I,1)
    assert (len(cube),len(dod))==(8,10)
    print('cube',Counter(develop(construct(O,S)) for S in cube))
    print('dodecahedron',develop(construct(I,())))
    print('11-centers',Counter(tuple(sorted(Counter(surface(construct(I,S))[1].values()).items())) for S in dod))
    E=incident(I)
    A=[[int(frozenset((i,j)) in E) for j in range(12)] for i in range(12)]
    antipodes=[next(j for j in range(12) if i!=j and not A[i][j] and not any(A[i][k]*A[k][j] for k in range(12))) for i in range(12)]
    for i,j in product(range(12),repeat=2):
        assert sum((A[i][k]+2*(i==k))*(A[k][j]+2*(antipodes[k]==j)) for k in range(12)) == 4+(i==j)
    for f in I:
        for a,b in product(f,f):
            if a==b: continue
            c,=f-{a,b}; walk=[a,b,c]
            for _ in range(10):
                x,y,z=walk[-3:]
                g,=[I[k] for k in E[frozenset([y,z])] if x not in I[k]]
                w,=g-{y,z}
                walk.append(w)
            assert len(set(walk[:10]))==10 and walk[:3]==walk[-3:]
    print('verified (A+2I)(A+2P)=I+4J and all 120 directed Petrie starts')
