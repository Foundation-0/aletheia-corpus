from fractions import Fraction as Q
from math import prod,isqrt
def chart(x,y,t):
    D=x*y/(1+y)
    h=(-Q(1),(x-1)*y/(4+3*y),x)
    w=[(D+h[i-2]*h[i-1])/((h[i]-h[i-2])*(h[i]-h[i-1])) for i in range(3)]
    sq=t*prod(w)
    if isqrt(sq.numerator)**2!=sq.numerator or isqrt(sq.denominator)**2!=sq.denominator:
        return
    u=Q(isqrt(sq.numerator),isqrt(sq.denominator))
    k=[u*(h[i-1]-h[i-2])/w[i] for i in range(3)]
    g=[a*a+b*b for a,b in zip(h,k)]
    l=[wi*gi/((t+1)*D) for wi,gi in zip(w,g)]
    V=[(a/G,b/G) for a,b,G in zip(h,k,g)]
    return V,l,w,h,k
def size(it):
    return max(max(abs(v.numerator),v.denominator) for p in it[0] for v in p)
for t in [Q(2),Q(3),Q(5),Q(9)]:
    hset={Q(i,j) for j in range(1,40) for i in range(1,40)}
    best=100000
    for x in hset:
        if x<=1: continue
        for y in hset:
            u=chart(x,y,t)
            if u and size(u)<best:
                best=size(u)
                print(t,x,y,best,u,flush=True)
