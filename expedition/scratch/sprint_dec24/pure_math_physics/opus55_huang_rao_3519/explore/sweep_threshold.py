# Threshold families F_r(W) = {A : |A∩W| >= r}, 2r > w, w >= k+2: degree of a W-point vs C(n-2,k-2)
from math import comb
best={}
for k in range(2,41):
    for m in range(0,3*k):
        n=2*k+m; base=comb(n-2,k-2)
        for w in range(k+2,n+1):
            for r in range(w//2+1,min(w,k)+1):
                d=sum(comb(w-1,t-1)*comb(n-w,k-t) for t in range(r,min(w,k)+1))
                if d>base:
                    key=(k,m)
                    if key not in best or d-base>best[key][0]: best[key]=(d-base,w,r)
ms={}
for (k,m),v in sorted(best.items()):
    ms[k]=max(ms.get(k,-1),m)
print({k:ms[k] for k in sorted(ms)})
for (k,m),v in sorted(best.items()):
    if m>=2: print(k,m,v)
