from itertools import combinations
from math import isqrt
ps=[q for q in range(2,25001) if all(q%a for a in range(2,isqrt(q)+1))]
def good(m,k,s):
 while k:
  if k%s > m%s:return False
  m//=s;k//=s
 return True
def pair(a,b,c):
 return any(good(b*c,b*t,a) and good(a*c,a*t,b) for t in range(1,c//2+1))
counts={}
for i,p in enumerate(ps):
 for j in range(i+1,len(ps)):
  q=ps[j]
  if (q-p)**2>=p:break
  for r in ps[j+1:]:
   d=q-p;h=r-q;e=r-p
   if e*e>=p:break
   qr=(h<=d or r<=h*(2*h-1))
   pr=(p<=e*(e+d-1))
   outcome=1 if h<=d else 2 if qr else 3 if pr else 4
   if outcome not in counts:print(outcome,p,q,r,flush=True)
   counts[outcome]=counts.get(outcome,0)+1
   if p<=1200:
    if pair(q,r,p)!=qr or (h>d and (pair(p,r,q)!=pr or pair(p,q,r))):
     raise ValueError((p,q,r,qr,pr,pair(q,r,p),pair(p,r,q),pair(p,q,r)))
print(counts)
