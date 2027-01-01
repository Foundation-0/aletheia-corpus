"""Standalone exact audit. Run without -O. Optional argument = directory of C witness output."""
from fractions import Fraction as F
from math import comb
from collections import Counter
from pathlib import Path
import sys
if not __debug__:
    raise RuntimeError('enable assertions')

def step(x,q=3,d=1):
    y=q*x+d
    assert y and not y%2
    a=(y & -y).bit_length()-1
    return y>>a,a

def raw(n):
    p=[n]
    while p[-1]!=1:
        x=p[-1]
        p.append(3*x+1 if x%2 else x//2)
        assert len(p)<100000
    return p

def audit(n,q=3,d=1,limit=5000):
    x=n
    P=1
    S=C=0
    prod=F(1)
    word=[]
    peak=n
    for i in range(1,limit+1):
        y,a=step(x,q,d)
        peak=max(peak,q*x+d)
        C,P,S=q*C+(d<<S),P*q,S+a
        prod*=F(q*x+d,x<<a)
        word.append(a)
        assert y<<S==P*n+C and prod==F(y,n)
        assert (y<n)==(((1<<S)-P)*n>C)
        if n>0 and q==3 and d==1:
            assert (a==1)==(x%4==3)
            assert (y<x)==(x>1 and x%4==1)
            if y>=n:
                assert (n**i<<S)<=(3*n+1)**i
        x=y
        if x==n or (n>0 and q==3 and d==1 and x<n):
            break
    return x,word,S,peak,C,P

for q,d,n in [(3,1,-1),(3,1,-5),(3,1,-17),(3,-1,5),(3,-1,17),
              (3,3,3),(3,5,5),(5,1,1),(5,1,13),(5,1,17)]:
    x,w,s,_,c,p=audit(n,q,d,100)
    assert x==n and ((1<<s)-p)*n==c
    print('cycle',q,d,n,w,'D,C',2**s-p,c)
for k in range(2,129):
    x=2**k-1
    for i in range(k-1):
        x,a=step(x)
        assert a==1 and x+1==3**(i+1)*2**(k-i-1)
    assert step(x)[1]>=2
    raw(2**k-1)
print('Mersenne runs and arrivals k=2..128 OK')
for n in range(1,20001,2):
    x,w,s,peak,c,p=audit(n)
    assert x<n or n==1
    assert x==n or n>F(c,2**s-p)
    assert w.count(1)==2*len(w)-s+sum(max(a-2,0) for a in w)
print('n, raw drop, total, odd drop after stripping twos, S, peak to odd drop, ones, max run')
for n in [27,9780657630,63728127,217740015,2788008987,8528817511,24655659007,
          125981831327,12235060455,14500812391,589213397487,898696369947]:
    path=raw(n)
    t=next(i for i,y in enumerate(path) if y<n)
    x,w,s,peak,c,p=audit(n//(n&-n))
    print(n,t,len(path)-1,len(w),s,peak,w.count(1),max(map(len,''.join('1' if a==1 else ' ' for a in w).split()),default=0))
    if n%2: assert path[len(w)+s]==x and max(path[:t+1])==peak
assert raw(12235060455)[8:]==raw(14500812391)[16:]
for n in [16098751,19638399]:
    x=n
    s=0
    for _ in range(100):
        x,a=step(x)
        s+=a
    print('S100',n,s)

# Exhaust all compositions with sum <=12. Test both lifts and bit loss.
for q,d in [(3,1),(3,-1),(3,3),(5,1)]:
    def visit(s,c,p,w):
        if w:
            M=2<<(s)
            r=((2**s-c)*pow(p,-1,M))%M
            def replay(x):
                for a in w:
                    x,b=step(x,q,d)
                    assert a==b
                return x
            assert replay(r+M)-replay(r)==2*p
            assert (p*(r+M//2)+c)%M==0
            if q==3 and d==1 and 2**s>p and c%(2**s-p)==0:
                assert c//(2**s-p)==1
        for a in range(1,13-s):
            visit(s+a,q*c+(d<<s),p*q,w+[a])
    visit(0,0,1,[])
print('cylinders per rule',2**12-1)
def cut(m): return (3**m).bit_length()-1
assert sum(comb(s-1,m-1) for m in range(1,16) for s in range(cut(m)+1,2*m+1))==208338934
for m in (1,2,3,5,10,20,30,50,100,200,500,1000):
    h=cut(m)
    f=sum(F(comb(s-1,m-1),2**s) for s in range(m,h+1))
    assert f==F(sum(comb(h,j) for j in range(m,h+1)),2**h)
    print('density',m,h,'floor(10^32 p)',f*10**32//1)

# Outward bounds for ln x at 1<=x<=3 by the atanh series.
def logbox(x):
    z=(F(x)-1)/(x+1)
    assert 0<=z<=F(1,2)
    y=sum(2*z**j/j for j in range(1,133,2))
    return y,y+2*z**133/(133*(1-z*z))
l,L=logbox(2)
g,G=logbox(3)
A,a=g/L,G/l
def floors(n,x):
    # sum floor(k*x), 1<=k<=n, by counting lattice points
    p,r=x.numerator,x.denominator
    b=p
    out=0
    while n:
        out+=n*(n-1)//2*(p//r)+n*(b//r)
        p,b=p%r,b%r
        n,b=divmod(p*n+b,r)
        r,p=p,r
    return out
def count(n,B,harm=True):
    if harm: u,v=F(5,18*B),F(5,18*B)
    else: u,v=logbox(1+F(1,3*B))
    lo=floors(n,(g+u)/L)-floors(n,a)
    assert lo==floors(n,(G+v)/l)-floors(n,A)
    return lo
for B,h in [(10**9,False),(10**10,False),(10**10,True),(10**11,True),
            (150*10**9,True),(850*10**9,True),(2*10**12,True),(2**71,False),(2**71,True)]:
    left,right=0,10**12
    while right-left>1:
        m=(left+right)//2
        if count(m,B,h): right=m
        else: left=m
    print('window',B,h,'first m,S',right,1+right*A//1,'counts 2M,10M,50M',
          *(count(j*10**6,B,h) for j in [2,10,50]))
for m in [190537,18212217,507877,10781274,36233897]:
    s=1+m*A//1
    print('price',m,s,'floor H*',F(m,3)/(s*L-m*g)//1)
# Lower bound one mass via mode of Binomial(s,m/s). Disprove rounding up.
m=10**9
s=m*A//1
assert s==m*a//1
lb=m*logbox(F(s,m))[0]+(s-m)*logbox(F(s,s-m))[0]-s*L-31*L-L
assert s+1<2**31 and 2*m>s and lb > -m*F('0.0549795')
print('log mass above rounded exponent by at least', (lb+m*F('0.0549795'))//1)
# Independent enumeration with one unimodular basis for (m,S).
# For P=(190537,301994), |det(P,(m,S))| <= P.m*gap + m*P.gap.
def field(N,B,h):
    u=F(5,18*B) if h else F(1,3*B)
    r,t=190537,301994
    K=(N*(r*u/l+t-r*A))//1+1
    out=[]
    for k in range(-K,K+1):
        first=(-k*pow(t,-1,r))%r or r
        for m in range(first,N+1,r):
            s=(k+m*t)//r
            if 0<s*L-m*g<=m*u and s*l>m*G:
                out.append((m,s))
    assert len(out)==count(N,B,h)
    return sorted(out)
f=field(50_000_000,2*10**12,True)
print('cheapest',sorted(f,key=lambda pair:F(pair[1],pair[0]),reverse=True)[:6])
print('first crude',field(2000000,10**10,False)[:6])
print('record steps 896..898',raw(898696369947)[896:899])
# Moment optimizer, entropy and rate. Quantize inputs outward before taking logs.
def bounds(x):
    return x*10**21//1,1+x*10**21//1
def ln(x):
    i,j=bounds(x)
    return logbox(F(i,10**21))[0],logbox(F(j,10**21))[1]
t=ln(a/(2*(a-1)))[0]
T=ln(A/(2*(A-1)))[1]
b=ln(1/(a-1))[0]-a*T
B=ln(1/(A-1))[1]-A*t
assert F('.05497947281081')<b<B<F('.05497947281083')
assert F('.43803265')<t/L<T/l<F('.43803267')
assert F('.94995552')<1-B/g<1-b/G<F('.94995553')
assert ln(1/F('.94650457'))[0]>B and ln(1/F('.94650458'))[1]<b
print('rate, minimizer, entropy, moment intervals OK')
# Optional data from rivers.c and rivers_deep.c (redirect stdout).
if len(sys.argv)>1:
    root=Path(sys.argv[1])
    def rows(name):
        return [list(map(int,r.split())) for r in (root/name).read_text().splitlines()]
    deep=rows('deep')
    for i in range(2,10):
        assert Counter(Counter(r[i] for r in deep).values())=={1:221,2:63}
    data=rows('rivers.txt')
    for i in (3,4):
        h=Counter(r[i] for r in data if r[i])
        print('basins',i,len(h),Counter(h.values()))
    # Nonempty intersection of two truncated odd paths is detected at
    # the last included state of the path whose threshold is higher.
    for include in (False,True):
        parent={}
        def find(x):
            while x!=parent[x]:
                parent[x]=parent[parent[x]]
                x=parent[x]
            return x
        paths=[]
        for n,t,*_ in data:
            x=n
            seq=[]
            for _ in range(t):
                seq.append(x)
                x=step(x)[0]
            if include: seq.append(x)
            parent[n]=n
            paths.append(seq)
        last={p[-1]:p[0] for p in paths}
        for p in paths:
            for x in p:
                if x in last:
                    parent[find(p[0])]=find(last[x])
        sizes=Counter(find(x) for x in parent).values()
        print('components include landing?',include,len(sizes),max(sizes),sum(z==1 for z in sizes),sum(z for z in sizes if z>=10))

# Sparse deterministic matrix powers, keeping the valuation exponent.
def trace(q,d,R,m):
    edges={i:step(i,q,d) for i in range(1,R+1,2)}
    coeff=Counter()
    for i in edges:
        x,s=i,0
        for _ in range(m):
            if x not in edges: break
            x,a=edges[x]
            s+=a
        else:
            if x==i: coeff[s]+=1
    return coeff
assert all(trace(3,1,255,m)=={2*m:1} for m in range(1,16))
assert trace(3,-1,7,2)=={2:1,3:2}
assert trace(5,1,83,3)=={7:6}
print('bounded trace tests passed')
