from math import isqrt, prod
from fractions import Fraction as F
import bisect
qs=[i for i in range(2,22000) if all(i%j for j in range(2,isqrt(i)+1))]
r=11
L=10**24
for r in (11,13,7,19):
 d=6*r
 u=5*r+6
 q=[x for x in qs if d*u%x]
 s=[0]
 for x in q:s.append(s[-1]+L//x)
 a=d*L//u-100
 for h in range(0,10):
  if s[62-h]+s[63+h]-s[62]<a:continue
  def count(vals,l,b):
   t=0
   def dfs(i,l,b):
    nonlocal t
    if l==1 and vals[0]<0:
     t+=max(0,bisect.bisect_right(vals,b//2)-i)
     return
    if l==1:
     t+=max(0,bisect.bisect_right(vals,b)-i)
     return
    while i+l<=len(vals) and sum(vals[i:i+l])+(vals[i+l-1] if vals[0]<0 else 0)<=b:
     dfs(i+1,l-1,b-vals[i])
     i+=1
   dfs(0,l,b)
   return t
  f=count([L//v for v in q[:62][::-1]],h,s[63+h]-a) if h else 1
  print('r h F',r,h,f, 'Y max',L//max(1,a-s[62-h]-s[62+h]+s[62]),'Y-1 max', 2*L//max(1,a-s[62-h]-s[61+h]+s[62]),flush=True)
  if h>0:
   y=count([-L//v for v in q[62:]],h,s[62-h]-a)
   print('  Y',y,flush=True)
