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
 sm=sum((F(1,x) for x in qs[:64]))
 if sm+F(1,10**11)>=a:
  k=next(j for j in range(57,65) if sum((F(1,x) for x in qs[:j]))>=a)
  print(p,r,h,u,k,((sm-a)*10**6)//1,qs[63],len(str(prod(qs[:k]))))
