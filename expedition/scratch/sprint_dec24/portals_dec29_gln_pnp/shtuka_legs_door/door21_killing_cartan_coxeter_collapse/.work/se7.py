from collections import Counter,defaultdict
import sys
from itertools import combinations
def solve(g):
 R={}
 C={t:1<<i for i,t in enumerate(g)}
 def add(z):
  while z:
   i=z.bit_length()-1
   if i not in R:
    R[i]=z;return
   z^=R[i]
 def row(u,e):
  # move bits of some u_i to z
  def rec(x,b):
   if b==0:return C.get(tuple(sorted(x+[e0-sum(x)])),0)
   r=b&-b
   y=rec(x,b-r)
   for i,j in enumerate(x):
    if j&r:
     x[i]-=r
     y^=rec(x,b-r)
     x[i]+=r
   return y
  e0=sum(u)+e
  return rec(list(u),mask^e)^C.get(tuple(sorted(u+(e,))),0)
 mask=0
 for x in g[0]:mask|=x
 for k in (3,6):
  for a in g:
   if len(R)==len(g):break
   for I in combinations(range(7),k):
    x=[a[i] for i in I]+[a[i] for i in range(7) if i not in I]
    moves=[]
    size=1
    for r in (1,2,4,8,16,32,64):
     m=[(i,j,r) for i in range(0 if k==6 else k,7 if k!=6 else k) if x[i]&r for j in range(k) if i==j or not x[j]&r]
     if m:
      moves.append(m)
      size*=1+len(m)
    if size>300:continue
    def nxt(b):
     if b==len(moves):return C.get(tuple(sorted(x)),0)
     z=nxt(b+1)
     for i,j,r in moves[b]:
      x[i]-=r;x[j]+=r
      z^=nxt(b+1)
      x[i]+=r;x[j]-=r
     return z
    add(nxt(0)^C[a])
 basis=[i for i in range(len(C)) if i not in R]
 return [g[i] for i in basis]
def key(t):
 d=Counter(t)
 l=sum(x-x.bit_count() for x in d.values())+int(any(i%2 and x%2 for i,x in d.items()))
 return -l,-max(d.values()),-prod(factorial(x) for x in d.values()),-sum(x.bit_count() for x in t)
from math import factorial,prod
def groups(cap):
 d=defaultdict(list)
 for line in open('c7'):
  v,*a=map(int,line.split())
  if v<=cap:d[tuple(sum(x>>i&1 for x in a) for i in range(7))].append(tuple(a))
 for sh,g in sorted(d.items(),key=lambda z:len(z[1])):
  if False:continue
  g.sort(key=key)
  h=solve(g)
  print(sh,len(g),len(h),h,flush=True)
if __name__=='__main__':groups(int(sys.argv[1]))
