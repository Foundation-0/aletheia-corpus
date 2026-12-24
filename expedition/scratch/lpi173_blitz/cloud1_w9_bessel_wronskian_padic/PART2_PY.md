```python
from functools import cache
from fractions import Fraction as Q

def check(ok):
    if not ok: raise ArithmeticError("failed check")
@cache
def jet(n,x,j):
    if j<0 or j>n: return 0
    if n==0: return 1
    if n==1: return 1+x if j==0 else 1
    return (2*n-1)*(x*jet(n-1,x,j)+jet(n-1,x,j-1))+jet(n-2,x,j)
@cache
def dd(n,X):
    if X[0]==X[-1]: return Q(jet(n,X[0],len(X)-1))
    return (dd(n,X[1:])-dd(n,X[:-1]))/(X[-1]-X[0])

def val(n,X):
    v=dd(n,tuple(sorted(2*x for x in X)))
    check(v.denominator==1)
    return v.numerator
for d in (2,4,8,16):
    for n in range(d,129):
        q,s=divmod(n+d,2*d)
        a=2*(q & -q)
        c=val(n,[0]*d)
        check(c%2==1 if s in (0,2*d-1) else c%a==0)
        L=[i%5-2 for i in range(1,d)]
        def f(x): return val(n,L+[x])
        z=c-3*a if c%2 else 0
        check((f(1-sum(L)-(c-z)//a)-z)%(2*a)==a)
        r=0
        for k in range(8):
            m=1<<k
            check([x for x in range(m) if (f(x)-z)%(a*m)==0]==[r])
            check(val(n,L+[r,r])%a==a//2)
            check((f(r-m)-f(r))%(2*a*m)==a*m)
            if (f(r)-z)%(2*a*m): r+=m
            check((f(r+m)-z)%(2*a*m)==a*m)
        if (d,n)==(4,13): check(r==124 and a==4)
        dd.cache_clear()
for d in range(3,32):
    if d & (d-1): check(val((2<<d.bit_length())-d,[1]*(d+1))%2==0)
check(dd(5,(1,)*5)==5670 and dd(5,(0,)*5)==945)
print("ok")
```

**Power-of-two Bessel iff dichotomy**

1. Let \(d\ge2,\ n\ge d\), and let \(y_n\) denote the classical Bessel polynomial.
2. Write \(n+d=2dq+s\), where \(0\le s<2d\), and set \(e=v_2(q)\).
3. The universal valuation law \(v_2(y_n[2u_0,\ldots,2u_d])=e\) holds **iff \(d\) is a power of two**, quantifying over all such degrees and integer nodes.
4. Repeated nodes are permitted, giving confluent divided differences.
5. For dyadic \(d\), put \(F(x)=y_n[2u_1,\ldots,2u_{d-1},2x]\) and \(a=2^{e+1}\).
6. Then \(v_2(F(x)-F(y))=e+1+v_2(x-y)\) whenever \(x\ne y\).
7. For \(s=0,2d-1\), every \(F(x)\) is odd. Otherwise the sharp universal exponent is \(e+1\).
8. Every admissible target \(z\equiv F(0)\pmod a\) admits exactly one lifting class modulo \(2^k\) at every depth.
9. The explicit sibling witness satisfies \(v_2(F(r_{k+1}+2^k)-z)=e+1+k\).
10. For non-dyadic \(d\), choose the next power of two \(D>d\) and \(n=2D-d\). Then \(q=1\), yet every order-\(d\) even-node divided difference is even.