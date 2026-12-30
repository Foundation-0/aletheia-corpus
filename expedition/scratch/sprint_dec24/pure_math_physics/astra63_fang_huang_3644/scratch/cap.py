import itertools as it
from explore_fh3644 import seek
def part(n,lo=1):
 if n==0:yield ()
 for i in range(lo,n+1):
  for r in part(n-i,i):yield (i,)+r
for d in range(2,6):
 for r in [0,3,4,5]:
  if r>d: continue
  for b in part(2*d-r):
   if max(b)>d:continue
   q=len(b)
   if r:b=b+(0,)
   e=list(it.combinations(range(len(b)),2))
   masks=[]
   for k in range(1,d+1):
    for take in it.combinations(range(len(e)),k):
     deg=[0]*len(b)
     for i in take:
      x,y=e[i]
      deg[x]+=1
      deg[y]+=1
     if sum(t>w for t,w in zip(deg,b))>int(bool(r)):continue
     if any(t>w and w+r>d for t,w in zip(deg,b)):continue
     if any(t>w+r for t,w in zip(deg,b)):continue
     if not r and k!=d:continue
     if r and k<d and any(t>w for t,w in zip(deg,b)):continue
     masks.append(sum(1<<i for i in take))
   # pad short facets? missing masks with no exceptional vertex can have <=d-r high-high edges. 
   more=[m for m in masks if m.bit_count()==d]
   rest=[m for m in masks if m.bit_count()<d and not any(m&~u==0 for u in more)]
   sol=seek(more,d) if more else None
   if sol or rest:print(d,r,b,len(more),len(rest),sol,flush=True)
