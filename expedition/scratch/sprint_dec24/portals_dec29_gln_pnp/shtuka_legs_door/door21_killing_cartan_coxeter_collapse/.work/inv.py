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
 # target e0 has at most two missing
 for a in g:
  for i,e in enumerate(a):
   u=a[:i]+a[i+1:]
   if (mask^e).bit_count()<=2:add(row(u,e))
   if (mask^e).bit_count()<=1:
    b=e
    while b:
     r=b&-b
     for j,x in enumerate(u):
      if not x&r:add(row(u[:j]+(x+r,)+u[j+1:],e-r))
     b-=r
 basis=[i for i in range(len(C)) if i not in R]
 return [g[i] for i in basis]
def groups(cap):
 d=defaultdict(list)
 for line in open('out210'):
  v,*a=map(int,line.split())
  if v<=cap:d[tuple(sum(x>>i&1 for x in a) for i in range(7))].append(tuple(a))
 for sh,g in sorted(d.items(),key=lambda z:sum(z[0])):
  h=solve(g)
  print(sh,len(g),len(h),h[:2],flush=True)
if __name__=='__main__':groups(int(sys.argv[1]))
