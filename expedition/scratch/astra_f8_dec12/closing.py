"""Disjoint probes for the late #842, #1516 and #1721 checks."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb

def need(ok,x):
    if not ok:
        raise ArithmeticError(x)

L=7
D=120
edges=[L,D]
for i,(u,v) in enumerate(((24,96),(40,80),(72,48))):
    edges.extend((L^(1<<i))|pair for pair in (u,v))
def compatible(x,y):
    return (x&y).bit_count()!=1
def assign(chosen):
    if len(chosen)==8:
        yield chosen
        return
    e=edges[len(chosen)]
    sub=e
    while sub:
        if sub.bit_count()>=2 and all(compatible(x,sub) for x in chosen):
            yield from assign(chosen+[sub])
        sub=(sub-1)&e
found=list(assign([]))
need(found==[edges],found)
forbidden=edges[0]|edges[2]
elimination=forbidden^2
ok=[x for x in range(128) if x&elimination==x and x.bit_count()>=2 and all(compatible(x,y) for y in edges)]
need(not ok,ok)
print("eight Fano choices",len(found),"elimination candidates",len(ok))

# Delta = forward difference.  Test the twentieth-order identity on a basis.
for k in range(64):
    a=[int(j==k) for j in range(k+1)]+[0]*21
    val=0
    for m in range(20):
        val+=Q((-1)**m*a[0],2**(m+1))
        a=[b-c for c,b in zip(a,a[1:])]
    val+=Q(sum(a[::2])-sum(a[1::2]),2**20)
    need(val==(-1)**k,(val,k))
for r in range(5,501):
    u=(r+1)//2
    q=r-1
    lam=Q(q*q,q*q-1)
    rho=Q(1,4*r)
    z0=1+Q(1,r)+rho/(2*r)
    need((r-2)*lam==r-2+Q(1,r),r)
    need(r*(1+Q(1,r)-lam)/4>=rho,r)
    need(4*(r+rho)<5*r,r)
    need((20*r-Q(q,q*q-1))/(5*r)-1>Q(q*(r-2),q*q-1),r)
    need((1-Q(1,r))/(1-Q(1,u))==1+Q(1,r if r%2 else r-2),r)
    if not r%2:
        need(2+Q(2,r-3)<r-3 and (2-z0)/(r-1)<Q(1,r),r)
print("20th difference basis",64,"sparse Ulam endpoints",496)

