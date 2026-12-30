#!/usr/bin/env python3
"""Small independent checks. No candidate ABC witness inferred from these tests."""
from itertools import product
from math import gcd
from collections import Counter
def check(ok, data):
    if not ok: raise RuntimeError(data)
def radical(n):
    result=1
    p=2
    while p*p<=n:
        if n%p==0:
            result*=p
            while n%p==0: n//=p
        p+=1
    return result*n
counts=Counter()
for x,y in product(range(1,33),repeat=2):
    a,b=x**3,y**2
    if gcd(x,y)>1 or a==b: continue
    c,d=max(a,b),abs(a-b)
    r=radical(a*b*d)
    check(r<=x*y*d and r**6<=c**5*d**6,(x,y,d))
    for k in (0,1,4,10,40):
        m=k+5
        K=(c**m+r**(m+1)-1)//r**(m+1)
        check(c**k<=K**6*d**(6*(k+6)),(x,y,k))
        check((K-1)*r**(m+1)<c**m,(x,y,k))
        counts['cube above' if a>b else 'square above']+=1
check(9**6>6**7,'negative control at 8+1=9, m=6, K=1')
print('Hall local minimum K per triple and k',sorted(counts.items()))
def norm_product(a,b):
    real=sum(x*u+y*v for (x,y),(u,v) in zip(a,b))
    imag=sum(y*u-x*v for (x,y),(u,v) in zip(a,b))
    return real**2+imag**2
def energy(M):
    return sum(norm_product(a,b) for a in M for b in M)
traces=0
for n,m in ((0,0),(1,1),(1,3),(2,2),(2,3),(3,2)):
    for seq in product(((0,0),(1,0),(-1,0),(0,1)),repeat=n*m):
        A=[seq[i*m:(i+1)*m] for i in range(n)]
        check(energy(A)==energy(list(zip(*A))),A)
        traces+=1
print('Gram matrices (small exact Gaussian integer components)',traces)
checks=0
for n,q in product(range(8), range(5)):
    for pi in product(range(q),repeat=n):
        col=sum(pi[i]==pi[j] for i,j in product(range(n),repeat=2) if i!=j)
        check(col==sum(x*(x-1) for x in Counter(pi).values()),pi)
        check(n*n<=q*(n+col) and (n<=q or col>0),pi)
        checks+=1
print('Quotient maps with ordered off-diagonal counts',checks)

