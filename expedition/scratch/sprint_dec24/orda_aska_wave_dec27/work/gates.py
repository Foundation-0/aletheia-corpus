"""Exact polynomial and nonswap rank checks. No floating point search."""
import json
from pathlib import Path
from math import comb, gcd
from itertools import product
from fractions import Fraction as Q

def trim(v):
    while v and v[-1]==0: v.pop()
    return v
def rem(a,b,p):
    a=trim([x%p for x in a])
    inv=pow(b[-1],-1,p)
    while len(a)>=len(b):
        d=len(a)-len(b)
        f=a[-1]*inv
        for i,x in enumerate(b): a[i+d]=(a[i+d]-f*x)%p
        trim(a)
    return a
def irred(f,p):
    f=[x%p for x in f]
    assert f[-1]!=0
    def mul(a,b):
        v=[0]*(len(a)+len(b))
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                v[i+j]+=x*y
        return rem(v,f,p)
    def frob(a):
        r=[1]
        t=p
        while t:
            if t%2: r=mul(r,a)
            a=mul(a,a)
            t//=2
        return r
    x=[0,1]
    v=x
    n=len(f)-1
    for i in range(1,n+1):
        v=frob(v)
        if (n==37 and i==1) or (n==9 and i==3):
            a,b=f[:],v[:]+[0,0]
            b[1]=(b[1]-1)%p
            trim(b)
            while b:
                a,b=b,rem(a,b,p)
            assert len(a)==1
    assert v==x

def at(f,x):
    y=0
    for a in reversed(f): y=y*x+a
    return y
def isolate(f,l,r):
    # Dominate derivative variation by the sum of absolute Taylor terms.
    mid=(l+r)/2
    c=[sum(comb(j,i)*f[j]*mid**(j-i) for j in range(i,len(f))) for i in range(len(f))]
    assert abs(c[1])>sum(i*abs(c[i])*((r-l)/2)**(i-1) for i in range(2,len(c)))
    assert at(f,l)*at(f,r)<0
    for _ in range(48):
        m=(l+r)/2
        if at(f,l)*at(f,m)<0: r=m
        else: l=m
    assert int(l*10**12)==int(r*10**12)
    return int(l*10**12)

src=Path(__file__).with_name('src')
for poly in json.loads((src/'holosphere_h2_deg37_polys.json').read_bytes())['polynomials']:
    f=poly['coefficients_ascending']
    assert len(f)==38
    p=47 if poly['triple_root']==1 else 227
    irred(f,p)
    for root in poly['roots']:
        j=root['j']
        print('degree 37 mod',p,'branch',root['d_sign'],'j',j,'root x 10^12 truncated',isolate(f,Q(j-1,32768),Q(j+1,32768)))
N=[-1,-3,28,44,-200,20,260,-124,-96,64]
irred(N,7)
print('N9 mod 7, roots x 10^12 truncated', [isolate(N,Q(j,1000),Q(j+1,1000)) for j in [-271,-184,252,608]])
# Upper closure endpoint c+; sec(theta+/2)^2=2/(1+c+)
c=Q(2*10**12,1038449**2)-1
assert 1>c>Q(1,3) and 2*(1-c)*(1+c)**2<1
assert 12*Q(1,8)**2*(1-Q(1,8)**2)==Q(189,1024)
print('closure norm lower bound and transported vector squared norm verified')
# Real W rotating 60 degrees about (1,1,1); u=exp(i theta).
# Compute multiplication matrices in Q[u]/(4u^4+2u^3-3u^2+2u+4).
def mat(A,B): return [[sum(a*b for a,b in zip(r,c)) for c in zip(*B)] for r in A]
def transpose(A): return list(map(list,zip(*A)))
W=[[Q(2,3) if (i-j)%3!=2 else -Q(1,3) for j in range(3)] for i in range(3)]
W2=mat(W,W)
assert mat(W,transpose(W))==[[int(i==j) for j in range(3)] for i in range(3)]
assert sum(W[i][i] for i in range(3))==2 and W2==[[int((i-j)%3==1) for j in range(3)] for i in range(3)]
def times_u(v):
    a,b,c,d=v
    return [-d,a-d*Q(1,2),b+d*Q(3,4),c-d*Q(1,2)]
def mon(n):
    v=[Q(1),Q(0),Q(0),Q(0)]
    for i in range(abs(n)):
        if n>0: v=times_u(v)
        else:
            a,b,c,d=v
            v=[b-a*Q(1,2),c+a*Q(3,4),d-a*Q(1,2),-a]
    return v
for i in range(-5,5): assert times_u(mon(i))==mon(i+1)
E=[1,-1,0]
# tr(a b a^-1 b^-1) with b=W^T a W
trace=[Q(0)]*4
for i,j,r,s in product(range(3),repeat=4):
    coeff=W[r][i]*W[r][j]*W[s][j]*W[s][i]
    for k,x in enumerate(mon(E[i]-E[j]+E[r]-E[s])):
        trace[k]+=coeff*x
assert trace==[sum(mon(i)[k] for i in E) for k in range(4)]
def rank(M):
    rows={}
    for v in M:
        for j in range(len(v)):
            if v[j]:
                if j not in rows:
                    rows[j]=[x/v[j] for x in v]
                    break
                v=[x-v[j]*y for x,y in zip(v,rows[j])]
    return len(rows)
# Left multiply T_a - T_b Ad W by Ad W. Act on each u^t E_ij.
M=[]
for i,j,t in product(range(3),range(3),range(4)):
    col=[]
    for r,s in product(range(3),repeat=2):
        base=mon(t)
        a=mon(t+E[j]-E[i])
        b=mon(t+E[s]-E[r])
        col.extend(W[r][i]*W[s][j]*(x-y)-W2[r][i]*W2[s][j]*(x-z) for x,y,z in zip(base,a,b))
    M.append(col)
assert rank(M)==20
print('60 degree nonswap: trace closure, rational rank 20/36, field rank 5/9, traceless rank 5/8')
# All Jordan partitions in dimension eight.
def parts(n,h):
    if n==0: yield ()
    for i in range(1,min(n,h)+1):
        for tail in parts(n-i,i): yield (i,)+tail
for r in range(4,8):
    P=[p for p in parts(8,8) if 8-len(p)==r]
    print('nilpotent rank',r,'possible indices',sorted({max(p) for p in P}))
