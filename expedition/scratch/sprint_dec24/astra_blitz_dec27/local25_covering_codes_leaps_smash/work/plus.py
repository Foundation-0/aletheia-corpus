from parse import *
from math import comb
def solve(q,t,b,r,mode=1):
 D=(q-1)*t+b
 V=[comb(t,i)*(q-1)**i*comb(b,r-i) for i in range(r+1)]
 U=sum(comb(t,i)*(q-1)**i*comb(b,j) for i in range(r+1) for j in range(r+1-i))
 N=q**t*2**b
 z=0;info=None
 for k in range(0,2*r+1):
  w=[min(2*((r+i*(q-2)-D)%(r+1)),k+max(1,(q-2)*i if q<=3 else min(2*r,(q-2)*i))) for i in range(r+1)]
  C=2*(D-r+k)
  W=sum(a*v for a,v in zip(w,V))
  h=(N*C-1)//(U*C-W)+1
  if h>z:z=h;info=[k,w,W,U]
 return z,info
if __name__=='__main__':
 for (t,b,r),(lo,hi) in M.items():
  z,c=solve(3,t,b,r)
  if z>lo and t+b<14 and r<=3:print(t,b,r,lo,z,c)
 print('pure')
 for (q,n,r),(lo,hi) in P.items():
  if q>3:continue
  z,c=solve(3,n if q==3 else 0,n if q==2 else 0,r)
  if z>lo:print(q,n,r,lo,z,c)
