from fractions import Fraction as F
def ln(x):
    q=(x-1)/(x+1)
    return sum(2*q**j/j for j in range(1,80,2))
def test(n,c):
    best=(100,)
    for i in range(n*29//100,n):
        z=F(i,n)
        t=max(F(0),c*ln(F(2))+2*ln(z+F(1,n)))
        B=2-(2+t)/sum(t**k/factorial(k) for k in range(15))
        a=1+3*sum(z**(k-1)/k for k in range(2,34))
        for l,r in zip([0,2,3,4,6,8],[2,3,4,6,8,10]):
            l,r=F(l,10),F(r,10)
            C=a+B-(a/4+B/2)*(l+r)
            q=min(r,max(l,1/C))
            val=-ln(q)-F(578,1000)+C*q+(a/4+B/2)*l*r-t
            best=min(best,(val,i,l,r))
    print(n,c,str(best[0]*1000//1),best[1:],flush=True)
from math import factorial
for n in [32,64,128]:
 for c in [F(35,10),F(355,100),F(36,10)]:
    test(n,c)
