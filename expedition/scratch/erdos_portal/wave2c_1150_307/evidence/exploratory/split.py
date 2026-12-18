from math import isqrt, prod, gcd
from fractions import Fraction as F
primes=[i for i in range(2,30000) if all(i%j for j in range(2,isqrt(i)+1))]
from itertools import combinations
for p,r in combinations(primes[1:430],2):
 if p>60:break
 h=2*p*r
 u=h//2+2*p+2*r
 qs=[q for q in primes[:85] if (h*u)%q]
 a=F(h,u)
 sm=sum((F(1,x) for x in qs[:62]))
 if sm+F(1,10**11)>=a:
  k=next(j for j in range(57,63) if sum((F(1,x) for x in qs[:j]))>=a)
  print(p,r,h,u,k,((sm-a)*10**6)//1,qs[61],len(str(prod(qs[:k]))))
for r in [7,11,13,19]:
 h=6*r
 u=5*r+6
 qs=[q for q in primes[:100] if h*u%q]
 a=F(h,u)
 s=[sum(F(1,x) for x in qs[:k]) for k in range(90)]
 c=0
 x,y=s[62].as_integer_ratio()
 while y:
  c=max(c,x//y)
  x,y=y,x%y
 print('r=',r,'c=',c,'maxq=',1//(a-s[61]-F(1,10**11)))
 print([(j,((s[62-j]+s[62+j]-s[62]*1*2+s[62]-a)*10**6)//1) for j in range(1,12)])
