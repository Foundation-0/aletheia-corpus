from math import isqrt,prod
from fractions import Fraction as Q
q=[i for i in range(7,6000) if all(i%j for j in range(2,isqrt(i)+1))]
s=[Q(0)]
for i in q:s.append(s[-1]+1/Q(i))
n=205
M=prod(q[:205])
for j in range(4):
 print('j',j,flush=True)
 for h in range(31):
  e=3-j+h
  T=10**5
  a=Q(6,5)-Q(1,10**20)-Q(j,T)
  if s[n-h]+s[n+e]-s[n]<a:break
  cap=[(e-i)//(a-s[n-h]-s[n+i]+s[n]) if a>s[n-h]+s[n+i]-s[n] else T for i in range(e)]
  X=prod(min(v,T) for v in cap)
  D=M
  for m in range(h+1):
   H=prod(q[n-h+m:n])
   f=H*X
   for t in range(j): f=10**7*f**3
   if D>10**9*H**2*f:break
   D//=q[n-1-m]
  print(h, m, 'final margin',len(str(D))-len(str(10**9*H**2*f)), 'last',cap[-3:], flush=True)
