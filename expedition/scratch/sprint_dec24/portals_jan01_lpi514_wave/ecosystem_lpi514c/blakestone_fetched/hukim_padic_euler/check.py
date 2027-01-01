from fractions import Fraction as F
from math import factorial,comb

def vp(n,p):
    assert n
    n=abs(n);v=0
    while n%p==0:n//=p;v+=1
    return v
def digitsum(n,p):
    s=0
    while n:s+=n%p;n//=p
    return s
def W(t,p):
    if t<=0:return t
    k=t.numerator//t.denominator
    return sum(F(1,p**j)for j in range(1,k+1))+(t-k)/p**(k+1)
def trunc(y,j,t,p):
    return t if y==j else min(t,F(vp(y-j,p)))

disc_checks=0;strong_checks=0
for p in [2,3,5,7]:
 for t in [F(-1),F(0),F(1,3),F(1),F(5,2),F(4)]:
  for y in range(12):
   for l in range(7):
    for k in range(1,13):
      U=sum(trunc(y,j,t,p)for j in range(l,l+k))
      Ct=max(0,-(-t.numerator//t.denominator))
      assert abs(U-k*W(t,p))<=Ct
      disc_checks+=1
      assert U-t<=vp(factorial(k-1),p)
      strong_checks+=1

digit_checks=0;lucas_checks=0
for p in [2,3,5,7]:
 for m in range(1,13):
  for e in range(m):
   for L in range(1,6):
    if p**L<=m:continue
    assert digitsum(m*p**L+e,p)==digitsum(m,p)+digitsum(e,p)
    assert digitsum(m*(p**L-1)+e,p)==L*(p-1)+digitsum(m-1,p)-digitsum(m-e-1,p)
    digit_checks+=2
 for n in range(1,150):
  L=0
  while p**L<=n:
   assert comb(n,p**L)%p==(n//p**L)%p
   lucas_checks+=1;L+=1

mult_checks=0
for p in [2,3,5,7]:
 for m in range(1,51):
  u=vp(m,p)
  for a in [F(-1),F(-1,2),F(0),F(1,2),F(1),F(2),F(5,2),F(5)]:
   r=min(u,max(0,a.numerator//a.denominator+1))
   for e0 in range(m):
    count=sum(1 for e in range(m) if e==e0 or vp(e-e0,p)>=u or vp(e-e0,p)>a)
    assert count==m//p**r
    mult_checks+=1
print(f'PASS: {disc_checks} contiguous truncated valuation bounds; {strong_checks} strong nearest-residue bounds; {digit_checks} branch digit identities; {lucas_checks} Lucas digit checks; {mult_checks} multiplicity checks.')
