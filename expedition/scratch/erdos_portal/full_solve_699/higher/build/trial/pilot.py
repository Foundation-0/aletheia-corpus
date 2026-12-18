from math import comb
from itertools import combinations
from collections import Counter
pr=[2,3,5,7]
params={4:(6,5,17),5:(5,6,18),6:(7,10,30),8:(8,15,45)}
def rough(n,i):
 x=comb(n,i)
 for p in pr:
  if p>=i: break
  while x%p==0:x//=p
 return x
c=Counter()
for L in range(16,172):
 lo=2**L
 hi=lo*2
 k=8*L//7-5
 rows=set()
 for p,q in combinations(pr,2):
  P=p
  Q=q
  while P*Q<2**k:Q*=q
  while P<hi:
   Q=max(q,Q)
   while Q>q and P*(Q//q)>=2**k:Q//=q
   if Q<hi:
    x=pow(P,-1,Q)
    for r in range(8):
     for s in range(8):
      a=P*(((s-r)*x)%Q)+r
      start=a+((lo-a+P*Q-1)//(P*Q))*P*Q
      for n in range(start,hi,P*Q):
       rows.add(n)
   P*=p
 hits=[]
 for n in rows:
  for i,(m,A,d) in params.items():
   V=rough(n,i)
   if (V**m)*4**A < n**d:
    c[i]+=1
    hits.append((n,i))
 if rows: print(L,len(rows),len(hits),max(hits,default=None),c,flush=True)
