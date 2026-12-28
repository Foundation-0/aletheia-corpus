from itertools import combinations, product
# rank criterion for n=4 : is transversal criterion exact?
def model(nR,sig,nX,rho,steps):
    st=[(r,x) for r in range(nR) for x in range(nX)]
    prof={}
    for bits in range(1<<len(st)):
        f={s:bits>>i&1 for i,s in enumerate(st)}
        D=all(f[(r,x)]==f[(r,0)] for r,x in st)
        C=all(f[s]==f[(sig[s[0]],rho[s[1]])] for s in st)
        F=all(not f[a] or f[b] for a,b in steps if a[1]==b[1])
        T=all(not f[a] or f[b] for a,b in steps if a[1]!=b[1])
        prof.setdefault((D,C,F,T),bits)
    return prof
for nR,sig,nX,rho in [(2,(1,0),2,(0,1)),(2,(1,0),2,(1,0)),(2,(0,1),2,(1,0)),(3,(0,2,1),2,(0,1)),(3,(0,2,1),2,(1,0))]:
    st=[(r,x) for r in range(nR) for x in range(nX)]
    pairs=[(a,b) for a in st for b in st if a!=b]
    best=(0,None); found=None
    for k in range(1,5):
        for steps in combinations(pairs,k):
            if not any(a[1]==b[1] for a,b in steps) or not any(a[1]!=b[1] for a,b in steps): continue
            p=model(nR,sig,nX,rho,steps)
            if len(p)>best[0]: best=(len(p),steps)
            if len(p)==16: found=(steps,p);break
        if found: break
    print(nR,sig,nX,rho,best, found and {k:v for k,v in found[1].items()})
