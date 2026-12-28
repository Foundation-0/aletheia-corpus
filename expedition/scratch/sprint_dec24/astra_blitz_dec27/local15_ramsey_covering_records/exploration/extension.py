from itertools import combinations
import sys
W=open(sys.argv[1]).read().splitlines()
N=len(W)
V=set(range(N))
B=[{j for j,c in enumerate(row) if c=='3'} for row in W]
T=[(1<<i)|(1<<j)|(1<<k) for i,j,k in combinations(V,3) if j in B[i] and k in B[j]&B[i]]
def maxsets(k):
 M=[{i for i,c in enumerate(row) if c==str(k)} for row in W]
 A=[{i for i,Y in enumerate(M) if not X&Y} for X in M]
 def f(r,p,x):
  if not p and not x:yield r
  if not p:return
  pivot=max(p|x,key=lambda i:len(p&A[i]))
  for i in p-A[pivot]:
   yield from f(r|1<<i,p&A[i],x&A[i])
   p.remove(i);x.add(i)
 return list(f(0,V.copy(),set()))
from collections import Counter
M=[maxsets(k) for k in range(3)]
print([Counter(i.bit_count() for i in l) for l in M])
hit=[[sum(1<<j for j,t in enumerate(T) if not (m&t)) for m in l] for l in M]
lo=len(T)
for i,x in enumerate(hit[0]):
 for j,y in enumerate(hit[1]):
  z=x&y
  for k,w in enumerate(hit[2]):
   u=(z&w).bit_count()
   if u<lo:
    lo=u
    print(lo,i,j,k,flush=True)
    if not lo:sys.exit()
