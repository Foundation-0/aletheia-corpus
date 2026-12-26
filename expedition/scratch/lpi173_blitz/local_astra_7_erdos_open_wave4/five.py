from itertools import combinations
from math import prod
def first(fs,n):
 for j in range(2,len(fs)):
  for s in combinations(fs,j):
   d=prod(s)
   if d <=fs[-1] or d//s[0]>fs[-1]:continue
   req=[]
   for b in s:
    q=b*b
    while q<=n:
     req.append((q,n%q))
     q*=b
   for x in range(d,n//2+1,d):
    if all(x%q<=r for q,r in req):return x,s
if __name__=='__main__':
 g=[]
 for q in range(2,201):
  if any(q%p==0 for p in g):continue
  if len(g)>=4:
   hits=[]
   for s in combinations(g,4):
    fs=(*s,q)
    n=prod(fs)
    x=first(fs,n)
    if x is None:hits.append((n,fs))
   print(q,len(hits),sorted(hits)[:4],flush=True)
   if hits:break
  g.append(q)
