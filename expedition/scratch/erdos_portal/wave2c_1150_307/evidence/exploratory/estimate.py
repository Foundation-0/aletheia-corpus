from math import isqrt, prod
from fractions import Fraction as F
import bisect
qs=[i for i in range(2,22000) if all(i%j for j in range(2,isqrt(i)+1))]
r=11
L=10**24
for r in (11,13,7,19,29,37,41,47,53,61,79,83):
 d=6*r
 u=5*r+6
 q=[x for x in qs if d*u%x]
 s=[0]
 for x in q:s.append(s[-1]+L//x)
 a=d*L//u-100
 n=next(i for i in range(60,65) if s[i]>a)
 print('r',r,'n',n)
 for h in range(0,14):
  e=64-n+h
  if s[n-h]+s[n+e]-s[n]<a:continue
  H=prod(q[n-h:n])
  mx=[min(10**15,(e-i)*L//max(1,a-s[n-h]-s[n+i]+s[n])) for i in range(e)]
  X=prod(mx[:-1])
  M=prod(q[:n])
  y=(10**6*u*H*X)**3*H**2*d*d
  print('h',h,'X',mx, 'log quotient for 1 tail',len(str(y))-len(str(M)), '0',len(str(10**6*d*d*u*H**3*prod(mx)))-len(str(M)))
