from math import gcd
def cn(a,n):
    r=a%n
    return min(r,n-r)
def mu_all(n,R,primitives_only=False):
    d=R+1
    best=-1; arg=None
    # iterate all c in Z_n^d except zero
    import itertools
    for c in itertools.product(range(n), repeat=d):
        if all(x==0 for x in c): continue
        if primitives_only:
            g=n
            for x in c: g=gcd(g,x)
            if g!=1: continue
        # min over t=1..n-1 (and t=0 gives n)
        mn=n
        for t in range(1,n):
            v=max(cn(t*x,n) for x in c)
            if v<mn: mn=v
        if mn>best:
            best=mn; arg=c
    return best,arg
for (n,R) in [(9,2),(17,2),(28,2),(65,2)]:
    print("n,R",n,R,"all:",mu_all(n,R,False))
    print("   prim:",mu_all(n,R,True))
