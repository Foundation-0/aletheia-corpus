exec(open('explore.py').read().split("K=int")[0])
import math
W=16; N=1<<W
R=comp(W)
# complement form: z.w = comp( comp(z) o comp(w) )
def dot(z,w):
    r=R[N-1-z]; return N-1-r[(N-1-w)%len(r)]
def lp(z): return int(math.log2(len(R[N-1-z])))
print('period', [lp(z) for z in range(16)])
for k in range(0,3):
    n=1<<k
    # D1
    F=(1<<n)-1
    print('n',n,'D1',all(lp(y)<=n for y in range(1<<(2*n)) if y&F!=F))
    for c in range(n,W-2*n+1,n):
        C=1<<c
        ok=True; mx=0; b2=True
        import random
        rng=random.Random(1)
        ys=range(1<<(2*n))
        for y in ys:
            P=y*C+C-1
            for x in ([rng.randrange(N) for _ in range(300)]):
                if dot(P,x)!=dot(y,x>>c)*C+x%C if False else dot(P,x)!=(dot(y,(x>>c)|(N-(N>>c)) if 0 else (x>>c)))*C+x%C: ok=False
            for rho in range(C-1):
                D=y*C+rho
                if dot(D,P)!=D: b2=False
                mx=max(mx,lp(D))
        print('  c',c,'D2',ok,'D2b',b2,'maxlogper',mx)
