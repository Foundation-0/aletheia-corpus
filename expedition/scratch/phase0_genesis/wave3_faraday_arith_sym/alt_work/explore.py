from itertools import permutations
from collections import Counter
import functools
@functools.cache
def canon(g):
 r=tuple(int(c,16) for c in g)
 def perm(p):
  u=tuple(sum((1<<l) for l,k in enumerate(p) if r[i+j]>>k&1) for j in (0,4) for i in p)
  return min((u,False,p),(u[4:]+u[:4], True,p))
 return min(perm(p) for p in permutations(range(4)))
shapes={}
for line in open("grlog"):
 if ',' not in line or ':' in line:continue
 a,t,x,y,g=line.split()
 if x==y:continue
 G,swap,p=canon(g)
 if swap:x,y=y,x
 q=list(map(int,a.split(','))); aa=[q[j] for j in p]
 shapes.setdefault(G,[]).append((aa,int(x),int(y)))
for k,v in shapes.items():
 print(''.join(format(b,'x') for b in k), len(v),v[-1])
maxs=[k for k in shapes if sum(b.bit_count() for b in k)==12]
for g in shapes:
 poss=[]
 for h in maxs:
  for p in permutations(range(4)):
   if any(all(g[i+j]&(1<<l)==0 or h[p[i]+(j^swap)]&(1<<p[l]) for j in (0,4) for i in range(4) for l in range(4)) for swap in (0,4)):
    poss.append(''.join(format(b,'x') for b in h));break
 print(''.join(format(b,'x') for b in g),poss)
