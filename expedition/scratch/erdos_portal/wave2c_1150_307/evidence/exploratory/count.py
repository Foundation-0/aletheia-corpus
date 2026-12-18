from fractions import Fraction as F
from math import isqrt
qs=[i for i in range(2,14000) if all(i%j for j in range(2,isqrt(i)+1))]
def scan(r,k,T):
 d=6*r
 u=5*r+6
 q=[x for x in qs if d*u%x][:150]
 L=10**18
 s=[0]
 for x in q:s.append(s[-1]+L//x)
 a=d*L//u-100-(64-k)*L//T
 def dfs(i,left,need):
  if i+left>=len(s):raise ValueError(i,left)
  if left==1:
   return int(need<=L//q[i]),L//need
  n,b=0,0
  while s[i+left]-s[i]>=need:
   m,z=dfs(i+1,left-1,need-L//q[i])
   n+=m
   b=max(b,z)
   i+=1
  return n,b
 print(r,k,T,dfs(0,k,a),flush=True)
for r in (7,11,13,19,29,37,41):
 scan(r,62 if r<29 else 63,10**10)
