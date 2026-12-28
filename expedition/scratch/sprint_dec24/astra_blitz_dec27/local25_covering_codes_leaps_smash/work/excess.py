from parse import *
def calc(terms,r):
 from itertools import combinations
 D=sum(terms)
 V=[0]*(D+1)
 U=0
 for h in range(r+1):
  for c in combinations(terms,h):
   v=math.prod(c);U+=v
   if h==r:V[sum(c)]+=v
 N=math.prod(v+1 for v in terms);opt=0;cert=[]
 for j in range(1,r+1):
  W=sum(v*min(j,(i-D)%(r+1)) for i,v in enumerate(V))
  C=D-(r+1)+2*j
  z=(C*N+C*U-W-1)//(C*U-W)
  if z>opt:opt=z;cert=[j,C,U,W]
 return opt,cert
if __name__=='__main__':
 for (t,b,r),(lo,hi) in M.items():
  z,c=calc([2]*t+[1]*b,r)
  if z>lo:print(t,b,r,lo,z,c)
 print('pure')
 for (q,n,r),(lo,hi) in P.items():
  if n>18:continue
  z,c=calc([q-1]*n,r)
  if z>lo:print(q,n,r,lo,z,c)
