exec(open('grow.py').read().split('g=quotient(tri')[0])
from collections import Counter
def good(g,n=37,b=10):
 C=cliques(g)
 z=len(g)
 C=[tuple(j for j,p in enumerate(C) if i in p) for i in range(z)], [b-len(p) for p in C]
 def rec(i,k,t):
  if i==z:
   if k==0:yield tuple(t)
   return
  u=min([C[1][j] for j in C[0][i]]+[k])
  if sum(min(C[1][j] for j in C[0][h]) for h in range(i+1,z))+u<k:return
  for s in range(u+1):
   for j in C[0][i]:C[1][j]-=s
   yield from rec(i+1,k-s,t+[s+1])
   for j in C[0][i]:C[1][j]+=s
 return rec(0,n-z,[])
g=quotient(tri('r2'))
cand={}
for w in good(g):
 s=score(g,w)
 cand[s]=w
print(len(cand),sorted(cand.items())[:20])
with open('all37','w') as fp:
 for s,w in sorted(cand.items())[:50]:write(g,w,fp)
