from math import isqrt, prod, gcd
from fractions import Fraction as F
primes=[i for i in range(2,30000) if all(i%j for j in range(2,isqrt(i)+1))]
from itertools import combinations
for r in [7,11,13,19,29,37,41,47,53,61,79,83]:
 d=6*r
 u=5*r+6
 qs=[q for q in primes[:120] if d*u%q]
 a=F(d,u)
 s=[sum(F(1,x) for x in qs[:k]) for k in range(100)]
 k=next(j for j in range(57,65) if s[j]>=a)
 c=0
 x,y=s[k].as_integer_ratio()
 while y:
  c=max(c,x//y)
  x,y=y,x%y
 print(r,k,'c',c, 'max',1//(a-s[k-1]-F(1,10**11)))
 for j in range(65-k):
  for T in [1000,5000,50000,10**6,10**12][:1 if not j else 5]:
   h=max(i for i in range(22) if s[k-i]+s[64-j+i]-s[k]+F(j,T)>a-F(1,10**11))
   print(j,T,h,end='; ')
  print()
