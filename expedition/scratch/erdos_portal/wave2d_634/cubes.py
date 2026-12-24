"""Evaluate each explicit hypothesis in the composite-cube deduction."""
from math import gcd
from collections import Counter

def need(claim):
    if not claim:
        raise ValueError("Invalid witness")


def up(a,b):
    return (a+b-1)//b


def notch(e,f,t):
    b=f*f-e*e
    n=up(e,f-e)
    j=up(n*e,b)
    M=max(up(f*n,e),n+up(e*n,f))
    need(gcd(e,f)==1 and t>=j*f+M)


def band(e,f,n,M,k,s,x,r,m):
    need(1<=e<f and 1<=n and e<=(f-e)*n and f*n<=e*M)
    need(0<k<s<M+k and e+(f-e)*k<=(f-e)*s and e*n+s*f<=(M+k)*f)
    need((M+k-s)%e==0 and e*M%f!=0)
    need(e*k*(f*f-e*e)==e*e*n*f+x*e*f+r*(f*f-e*e)+m*f*f)
    need((f*f-e*e)*(M+k)**2==30**3)


def witness(n,div):
    for p in div:
        if n%(p*p)==0:
            w=n//(p*p)
            t=n*p
            need(w*t*t==n**3)
            if w<4:
                return "classical"
            if w%2:
                need(2*t>=3*w-1)
            else:
                need(t%2==0 and t>=4*w+2)
            return "square divisor"
    if len(div)==1 or (n%2==0 and len(div)==2):
        return "outside"
    factor=1 if n%2 else 2
    x=min(d for d in div if d>2)
    y=n//(factor*x)
    need(x<y and gcd(x,y)==1 and x*y*factor==n)
    e=factor*(factor*y-x)//2
    f=factor*(factor*y+x)//2
    g=x*y
    need(gcd(e,f)==1 and (f*f-e*e)*g*g==n**3)
    if f>=2*e:
        notch(e,f,g)
        return "notch"
    if n==30:
        band(7,13,2,11,4,8,11,2,5)
        return "band"
    need(0<e<f<2*e and g>=f+2*up(e,f-e))
    return "double"

limit=10**6
factor=[0]*(limit+1)
for prime in range(2,limit+1):
    if factor[prime]==0:
        for k in range(prime,limit+1,prime):
            factor[k]=prime
tally=Counter()
for n in range(2,limit+1):
    d=set()
    k=n
    while k>1:
        d.add(factor[k])
        k//=factor[k]
    result=witness(n,d)
    if result=="outside":
        need(factor[n]==n or (n%2==0 and factor[n//2]==n//2))
    tally[result]+=1
print(sorted(tally.items()))
