from fractions import Fraction as F
from math import gcd,lcm,isqrt

def primes(D):
    g=gcd(pow(2,D)-1,pow(3,D)-1)
    p=5
    while g>1:
        if g%p==0:
            yield p
            while g%p==0:
                g//=p
        p+=2
        if p*p>g>1:
            yield g
            break
        if p>10000000:
            raise ValueError((p,g))

def congr(p):
    s={1:0}
    x=2
    while x!=1:
        s[x]=len(s)
        x=x*2%p
    n=len(s)
    y=3
    k=1
    while y not in s:
        k+=1
        y=y*3%p
    d=n*k
    z=s[y]
    while gcd(d,k,z)>1:
        z+=n
    return d,p,k,z

def family(D):
    return sorted(congr(p) for p in primes(D))

if __name__=='__main__':
    from sys import argv
    D=int(argv[1])
    P=family(D)
    S=F(0)
    for i,(d,p,k,y) in enumerate(P):
        S+=F(1,d)
        print(i,d,p,k,y,S,int(S*1000000))
