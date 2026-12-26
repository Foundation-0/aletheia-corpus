from itertools import combinations
from math import comb
import json
from r2_audit import hist,cost,check
def solve(n):
    mass=10*(comb(n//2,2)+comb(n-n//2,2))
    q,s=divmod(mass,n*(n-1))
    minimum=n*(n-1)*comb(q,2)+s*q
    def rec(xs,groups,loads,high):
        left=n-len(xs)
        if high>s//2 or high+comb(n,2)-comb(len(xs),2)<s//2: return
        if not left:
            h=hist(5,xs)
            check(cost(h,2)==minimum,(n,h))
            if cost(h,3)==(12 if n==9 else 0):
                return xs
            return
        def extend(rem,g,y):
            if g==len(groups):
                if rem or (xs and y<=xs[-1]): return
                pairs=[(y&x).bit_count()-q for x in xs]
                if any(v not in [0,1] for v in pairs): return
                new_loads=[w+(y>>i&1) for i,w in enumerate(loads)]
                if max(new_loads)>(n+1)//2 or min(new_loads)+left-1<n//2: return
                blocks=[b for z in groups for b in (z&y,z&~y) if b]
                return rec(xs+[y],blocks,new_loads,high+sum(pairs))
            z=groups[g]
            sub=0
            for a in range(min(rem,z.bit_count())+1):
                res=extend(rem-a,g+1,y|sub)
                if res: return res
                sub|=z&(-z)
                z&=z-1
        return extend(5,0,0)
    return rec([],[1023],[0]*10,0)
if __name__=='__main__':
    db={0:[],1:[31]}
    for n in range(2,10):
        db[n]=solve(n)
        print(n,db[n],hist(5,db[n]) if db[n] else None,flush=True)
    with open('r2_short.json','w') as out: json.dump(db,out)
