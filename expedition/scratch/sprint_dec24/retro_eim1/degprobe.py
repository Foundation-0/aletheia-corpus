from functools import lru_cache
from math import comb
from itertools import combinations
from collections import Counter
import json
P=[x for x in json.load(open('../eim1_opus56_analysis/eim1_page_payload_extract.json'))['ring_pairs'] if 'Voice' not in x]
d=Counter(i for x in P if x[3] for i in x[:2])
R={frozenset([i,j]) for i,j,r,k in P if r}
names=sorted(d,key=lambda v:-d[v])
M={(i,j) for i in range(15) for j in range(i+1,15) if frozenset([names[i],names[j]]) in R}
b=1<<60
@lru_cache(None)
def rec(ds):
 if not ds:return 1
 a,*r=ds
 if a==0:return rec(ds[1:])
 j=15-len(ds)
 A=[i for i,v in enumerate(r) if v]
 if len(A)<a:return 0
 tot=0
 for s in combinations(A,a):
  t=r.copy()
  for i in s:t[i]-=1
  tot+=rec(tuple(t))<<(60*sum((j,j+i+1) in M for i in s))
 return tot
z=rec(tuple(d[v] for v in names))
print(rec.cache_info())
h=[(z>>(60*i))%b for i in range(18)]
from fractions import Fraction as F
print(h,sum(h),F(sum(h[15:]),sum(h)))
