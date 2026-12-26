"""Exact check of the fourteen-row constructions against the closed form (integers only)."""
import json
from math import comb
from itertools import combinations
from collections import Counter
def C(a,b): return comb(a,b) if a>=0 and b>=0 else 0
seeds={int(a):b for a,b in json.load(open('r3_k7_seeds.json')).items()}
start=[min(n for n in seeds if n%26==r) for r in range(26)]
block=seeds[26]
def hist(cols):
    h=Counter()
    for i,j in combinations(range(14),2):
        r=sum(1 for c in cols if (c>>i)&1 and (c>>j)&1)
        b=sum(1 for c in cols if not (c>>i)&1 and not (c>>j)&1)
        h[r]+=1; h[b]+=1
    return h
def F(n,t):
    q,r=divmod(3*n,13)
    return 182*C(q,t)+14*r*C(q,t-1)+{5:8*C(q-1,t-2),9:14*C(q-1,t-2),13:22*C(q-1,t-2),17:14*C(q,t-2),21:8*C(q,t-2)}.get(n%26,0)
bad=0; cases=0
if hist(block)!={6:182}: bad+=1
for n in range(20,start[1]+26*3):
    r=n%26
    if n<start[r]: continue
    cols=seeds[start[r]]+block*((n-start[r])//26)
    if len(cols)!=n or any(bin(c).count('1')!=7 for c in cols): bad+=1
    h=hist(cols)
    for t in range(2,n+3):
        cases+=1
        if sum(m*C(x,t) for x,m in h.items())!=F(n,t): bad+=1
print('start',start); print('cases',cases,'failures',bad)
