from math import comb
from itertools import combinations
from designs import DESIGNS
def degs(blocks, v, k, n, add_large=True):
    """F = {A in C([n],k): A∩S contains a block, or (|A∩S|>v/2 and A∩S meets all blocks)}; S=[v]. return degree of each S-point"""
    bm=[sum(1<<x for x in B) for B in blocks]
    out=[]
    for i in range(v):
        others=[x for x in range(v) if x!=i]
        d=0
        for t in range(1,min(k,v)+1):
            if k-t>n-v: continue
            w=comb(n-v,k-t); cnt=0
            for c in combinations(others,t-1):
                m=(1<<i)|sum(1<<x for x in c)
                if any(b&m==b for b in bm): cnt+=1
                elif add_large and 2*t>v and all(b&m for b in bm): cnt+=1
            d+=cnt*w
        out.append(d)
    return out
if __name__=='__main__':
    import sys
    res=[]
    for name,f in DESIGNS.items():
        B=f(); v=len(set().union(*B))
        for k in range(2,13):
            if v<k+2: continue
            if comb(v-1,k-1)>3e5: continue
            for m in range(0,6):
                n=2*k+m
                if n<v: continue
                D=comb(n-2,k-2)
                ds=degs(B,v,k,n); mn=min(ds)
                if mn>D: res.append((name,k,m,mn,D)); print(name,k,m,n,mn,D,'COUNTEREX' if m>=3 else '',flush=True)
