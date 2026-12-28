import itertools,sys
class R:
    def __init__(s,x): s.x=x
    def n(s,k):
        s.x=(s.x*6364136223846793005+1442695040888963407)%2**64
        return (s.x>>33)%k
def grid(n,m):
    # n x m torus with twist on one direction
    T=set()
    def v(i,j):
        if i>=n: i-=n; j=(-j)%m
        return i*m+(j%m)
    for i in range(n):
        for j in range(m):
            a,b,c,d=v(i,j),v(i+1,j),v(i,j+1),v(i+1,j+1)
            T.add(frozenset((a,b,d)));T.add(frozenset((a,c,d)))
    return T
def ok(T,n):
    from collections import Counter
    C=Counter(frozenset(e) for t in T for e in itertools.combinations(sorted(t),2))
    if any(len(t)!=3 for t in T) or any(c!=2 for c in C.values()): return False
    return True
T0=grid(4,4); print(len(T0),ok(T0,16))
def reduce(T,r,target):
    T=set(T); best=None
    for step in range(200000):
        V=sorted(set().union(*T))
        if len(V)<=target: return T
        E={}
        for t in T:
            for e in itertools.combinations(sorted(t),2): E.setdefault(e,[]).append(t)
        deg={v:sum(v in t for t in T) for v in V}
        d3=[v for v in V if deg[v]==3]
        if d3:
            v=d3[0]; st=[t for t in T if v in t]; nt=frozenset(set().union(*st)-{v})
            if nt not in T:
                T-=set(st);T.add(nt);continue
        es=sorted(E); e=es[r.n(len(es))]
        a,b=E[e]; c,=a-set(e); d,=b-set(e)
        if tuple(sorted((c,d))) in E: continue
        # bias: reduce degree of min vertex
        T-={a,b};T|={frozenset((e[0],c,d)),frozenset((e[1],c,d))}
    return None
for s in range(1,60):
    X=reduce(T0,R(s),8)
    if X:
        V=sorted(set().union(*X)); m={v:i for i,v in enumerate(V)}
        print(s,ok(X,8),sorted(tuple(sorted(m[v] for v in t)) for t in X)); break
