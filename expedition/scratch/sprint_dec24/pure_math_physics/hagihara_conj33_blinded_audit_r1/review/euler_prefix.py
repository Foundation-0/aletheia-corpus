"""Optional check on H594-596. Exact interval propagation from f=(1,1,1).
Every endpoint is an integer multiple of 2**-320. No unbounded conclusion from prefixes.
"""
from fractions import Fraction as F
from math import isqrt, factorial

def need(b):
    if not b: raise ArithmeticError('FAIL')
def signs(a,b,d,m,end):
    # A=a/(n+m)^3, B=b/(d*(n+m)^2); state is g, Delta g, Delta^2 g.
    unit=1<<320
    x=X=unit
    y=Y=2*unit
    z=Z=4*unit
    pos=True
    flips=[]
    for n in range(end):
        need(x>0 or X<0)
        if (x>0)!=pos:
            flips.append(n)
            pos=not pos
        t=n+m
        div=d*t**3
        lo=a*d*(x if a>=0 else X)+b*t*(y if b>=0 else Y)
        hi=a*d*(X if a>=0 else x)+b*t*(Y if b>=0 else y)
        x,X,y,Y,z,Z=x+y,X+Y,y+z,Y+Z,z+lo//div,Z-((-hi)//div)
    return flips

def bounds(S,C):
    # Unique negative root of tau^3-S*tau-C. v^2=3 tau^2/4-S.
    M=10**12
    l,r=-4*M,0
    while r-l>1:
        m=(l+r)//2
        if m**3-S*m*M**2-C*M**3>=0:r=m
        else:l=m
    v0,v1=[isqrt((3*i*i-4*S*M*M)//4) for i in [r,l]]
    # Machin identity, arctan alternating bounds, and exp series tail by ratio.
    def atan(q):
        z=sum(F((-1)**j,(2*j+1)*q**(2*j+1)) for j in range(12))
        return z,z+F(1,25*q**25)
    a,b=atan(5)
    c,d=atan(239)
    pi0,pi1=16*a-4*d,16*b-4*c
    lo=F((pi0*M*M)//(v1+1),M)
    hi=F(-((-pi1*M*M)//v0),M)
    need(0<lo<=hi<8)
    def exp(x):return sum(x**j/factorial(j) for j in range(48))
    return exp(lo),exp(hi)+2*hi**48/factorial(48)

N=2_000_000
for name,A,b,d,m,S,C in [('W1',-3,1,1,1,2,-2),('W2',0,-1,1,1,0,-1),
                           ('W3',0,-1,2,1,F(1,2),F(-1,2)),
                           ('W1c',3,1,1,1,2,4),('W2c',2,-1,1,1,0,1),('W14',-4,2,1,3,3,-2)]:
    f=signs(A,b,d,m,N)
    print(name,'n <',N,'flips',f,flush=True)
    if C<0 and S!=3:
        lo,hi=bounds(S,C)
        need(len(f)>=2)
        print('last index ratio',F(f[-1],f[-2]),'exp(pi/v) x 1000 in',lo*1000//1,-((-hi*1000)//1),flush=True)
