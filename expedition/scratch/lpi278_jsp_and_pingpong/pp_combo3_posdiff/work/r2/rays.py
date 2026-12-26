import sys
from itertools import combinations, product
from math import gcd
def rays(k):
    rows=[]
    for a in range(k):
        for b in range(a+1,k+1):
            for c in range(b,k):
                for d in range(c+1,k+1):
                    rows.append(tuple((a<=i<b)-(c<=i<d) for i in range(k)))
    # breadth-first over independent row sets with integer nullspace bases (flats)
    out=set()
    def ref(rs):
        return rs
    # flats: canonical reduced echelon as key
    from fractions import Fraction as F
    level={()}
    def reduce(basis,r):
        r=list(r)
        for p,b in basis:
            if r[p]:
                f=r[p]; r=[x-f*y for x,y in zip(r,b)]
        for p,x in enumerate(r):
            if x:
                r=tuple(F(y)/x for y in r)
                nb=[]
                for q,b in basis:
                    f=b[p]; nb.append((q,tuple(u-f*v for u,v in zip(b,r)) if f else b))
                nb.append((p,r)); return tuple(sorted(nb))
        return None
    for _ in range(k-1):
        nl=set()
        for b in level:
            for r in rows:
                t=reduce(b,r)
                if t is not None: nl.add(t)
        level=nl
    for b in level:
        piv={p for p,_ in b}; free=[i for i in range(k) if i not in piv][0]
        g=[F(0)]*k; g[free]=F(1)
        for p,r in b: g[p]=-r[free]
        if all(x>0 for x in g):
            l=1
            for x in g: l=l*x.denominator//gcd(l,x.denominator)
            v=[int(x*l) for x in g]; d=0
            for x in v:d=gcd(d,x)
            out.add(tuple(x//d for x in v))
    return sorted(out)
n=int(sys.argv[1]); 
for k in range(1,n):
    R=rays(k); print(k,len(R),max(map(sum,R)),file=sys.stderr)
    P=[]
    for g in R:
        s=[0]
        for x in g:s.append(s[-1]+x)
        P.append(s)
    for f in product(range(k+1),repeat=n):
        if len(set(f))==k+1:
            for s in P: print(*[s[i] for i in f])
