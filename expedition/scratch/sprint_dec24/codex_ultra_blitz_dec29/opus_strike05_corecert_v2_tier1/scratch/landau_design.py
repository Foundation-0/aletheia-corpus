import json
from fractions import Fraction as F
W = json.load(open('../../meta01_universal_positivity_dual/witnesses.json'))
def mul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]+=x*y
    return r
def line(block):
    if block is None: return F(1),F(0)
    d,cap=block['d'],block['cap']
    h=[((i+1)*(d+1-i))**2 for i in range(d+1)]
    corr=mul(h,h[::-1])[d:]
    den=2**50
    mom=[0]*(d+1)
    for x,w in block['atoms']:
        a,b=w,w*x
        for i in range(d+1):
            mom[i]+=a
            a,b=b,2*x*b-(a<<100)
    for k in range(2,d+1):
        assert mom[k]*corr[k] <= (cap*corr[0])<<(50*k)
    return 1-F(mom[1]*corr[1],cap*corr[0]*den), -F(mom[0],cap)
segs=W['dual']['segments']
lines=[line(c) for _,c in segs]
L=F(W['targets']['lower'],10**11)
sw=W['targets']['switch']
act=[lines[k] for k in sw]
for i,(a,b) in enumerate(lines): print(i, float(a), float(b), 'a-L<=0', a-L<=0)
knots=[]
for (a,b),(e,f) in zip(act,act[1:]):
    knots.append((b-f)/(e-a))
print('knots', [float(k) for k in knots])
# g(x) = (a-L)x^2 + 2Lx + (b-L) ; check at sqrt(knot) both lines
import math
def g(ab,x):
    a,b=ab; return (a-L)*x*x+2*L*x+(b-L)
from decimal import Decimal, getcontext
getcontext().prec=80
def sqrtF(q, digits=40):
    # rational approx of sqrt(q) via Decimal, returned as Fraction
    d=(Decimal(q.numerator)/Decimal(q.denominator)).sqrt()
    return F(d).limit_denominator(10**digits)
for j,k in enumerate(knots):
    s=sqrtF(k)
    print(j, 'margin left', float(g(act[j],s)), 'right', float(g(act[j+1],s)))
s2=sqrtF(F(2))
print('at sqrt2 last', float(g(act[-1],s2)))
print('at 1 first', float(g(act[0],F(1))))
