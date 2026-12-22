"""Exact checks for PINGPONG_R1_PEER1.md. Run with assertions enabled.
Sample (graph mask, weight) uses bit j*(j-1)//2+i for i<j.
All permutation sums omit a common positive normalizing factor.
"""
if not __debug__:
    raise RuntimeError("Enable assertions")
samples = [
(0,229913564), (1024,456030683), (3072,761502560), (7168,464559640),
(15360,245780580), (31744,132640613), (3136,591338722), (7232,926572676),
(7616,146775449), (15808,204097618), (15424,501071546), (11712,180446333),
(12480,42669937), (28864,273013087), (16320,68028968), (2112,227039891),
(3264,182668655), (7360,473727727), (15552,430207340), (7368,374424185),
(5312,488977790), (7624,260128314), (13504,280786133), (5320,406614235),
(6208,307234019), (10440,80793019), (14536,358103562), (6344,75712099),
(6600,207841286), (3576,98428066), (14400,44069335), (4296,49765541),
(14792,247386070), (4232,19889388), (4312,19147664), (5592,87486215),
(6488,30585978), (7672,24541512), ]
from itertools import permutations
from collections import Counter, defaultdict
from fractions import Fraction as Q

def audit():
    flags = defaultdict(Counter)
    trees = defaultdict(Counter)
    degrees = defaultdict(Counter)
    for mask,w in samples:
        g = [[0]*6 for _ in range(6)]
        for j in range(6):
            for i in range(j):
                g[i][j]=g[j][i]=mask>>(j*(j-1)//2+i)&1
        for v in permutations(range(6)):
            def code(a):
                return sum(g[i][j]<<(k*(k-1)//2+l) for k,j in enumerate(a) for l,i in enumerate(a[:k]))
            assert code(v[:3]) != 7
            degrees[code(v[:5])][g[v[0]][v[5]]]+=w
            for s in (0,2,4):
                r=v[:s]
                def extension(t):
                    return max(code(r+p) for p in permutations(t))
                flags[s,code(r)][extension(v[s:3+s//2]),extension(v[3+s//2:])]+=w
            trees[code(v[:4])][code(v[:5])>>6,code(v[:4]+v[5:])>>6,g[v[4]][v[5]]]+=w
    low=min(Q(d[1],sum(d.values())) for d in degrees.values())
    assert low==Q(1825023597,6493376905)>4*Q(93,2000)
    print('minimum conditional degree',low)
    for k,C in flags.items():
        ids=sorted(set(i for i,j in C))
        a=[[Q(C[i,j]) for i in ids] for j in ids]
        assert all(a[i][j]==a[j][i] for i in range(len(a)) for j in range(len(a)))
        while a:
            assert a[0][0]>0,(k,a[0][0])
            a=[[r[j]-r[0]*a[0][j]/a[0][0] for j in range(1,len(a))] for r in a[1:]]
    print('all PSD')
    seen=set()
    for k,C in sorted(trees.items()):

        # only one labelling per type needed
        orbit=min(sum(((k>>(max(i,j)*(max(i,j)-1)//2+min(i,j)))&1)<<(b*(b-1)//2+a)
                      for b,j in enumerate(p) for a,i in enumerate(p[:b])) for p in permutations(range(4)))
        if orbit in seen:continue
        seen.add(orbit)
        checkcuts(k,C)

def checkcuts(k,C):
    ids=sorted(set(i for i,j,h in C))
    n=len(ids)
    t=1<<n
    m=[sum(w for (i,j,h),w in C.items() if i==a) for a in ids]
    W=[[C[a,b,1] for b in ids] for a in ids]
    adj=[sum(1<<j for j,b in enumerate(ids) if not a&b) for a in ids]
    assert all(bool(W[i][j])==(not (ids[i]&ids[j])) for i in range(n) for j in range(n))
    B=[0]*t
    E=[0]*t
    f=Q(93,2000)
    for S in range(1,t):
        i=(S&-S).bit_length()-1
        T=S&(S-1)
        E[S]=E[T]+W[i][i]+2*sum(W[i][j] for j in range(n) if T>>j&1)
        B[S]=max([sum(m[j] for j in range(n) if S>>j&1)]+
                 [2*m[j]+B[S&~adj[j]&~(1<<j)] for j in range(1,n) if S>>j&1])
    ratio=Q(1)
    for S in range(1,t):
        # twice mono ordered weight, touching S. try both deterministic colours or a fair coin at pattern 0
        ext=E[-1]-E[t-1-S]-E[S]
        if (ext+W[0][0]*(S&1))*ratio.denominator>=4*B[S]*ratio.numerator:continue
        best=2*E[S]
        for H in (S,S&~1) if S&1 else (S,):
            A=H
            while A>H//2:
                cost=2*(E[A]+E[H^A])+E[S]-E[H]
                if cost<best:best=cost
                A=(A-1)&H
            if H==0:best=E[S]
        ratio=min(ratio,Q(ext+best,4*B[S]))
    density=Q(E[-1],sum(C.values()))
    if k==0:assert density==Q(7311036139,25531037706)
    if k==30:assert density==Q(1524061636,5245013579)
    if k==3:assert ratio==Q(3728561333,80150983996)
    print('root, minimum flip ratio, conditional density',k,ratio,density)
    assert ratio>=Q(3728561333,80150983996)>f

audit()
from math import comb

def bernstein(fn,n):
    """Exact degree <= n on [0,1]. Invert the Bernstein evaluation matrix."""
    rows=[]
    for j in range(n+1):
        u=Q(j,n)
        rows.append([comb(n,i)*u**i*(1-u)**(n-i) for i in range(n+1)]+[fn(u)])
    for j in range(n+1):
        rows[j]=[x/rows[j][j] for x in rows[j]]
        for i in range(n+1):
            if i!=j: rows[i]=[x-rows[i][j]*y for x,y in zip(rows[i],rows[j])]
    return [r[-1] for r in rows]

def q(u):return (18-14*u+7*u*u)/63

def endpoints(u):
    x=Q(2,7)+2*u/21
    y=q(u)
    k=7*y*(1-u)/6
    t=u*(1+u)/12
    s=Q(1,2)-2*x-y-t
    H=1+4*k
    z=(y*y+4*k*x)/H
    return (y*y/4+x*(Q(1,2)-x-y)+t*t/4,
            H*H*(Q(1,4)-3*z/2+2*z*z+s*(x-z)))
for j,n in enumerate([4,9]):
    for l,h in [(Q(0),Q(1,2)),(Q(1,2),Q(1))] if j==0 else [(Q(0),Q(1))]:
        coeff=bernstein(lambda v:endpoints(l+(h-l)*v)[j],n)
        print('Bernstein',j,l,h,[a*10**6//1 for a in coeff])
        assert all(a<0 or (j==0 and i==0 and l==0 and a==0) for i,a in enumerate(coeff))

f=Q(1,44)
c=Q(18,25)
b=1-c
z=4*f
def U(r,g):
    return (c/2+b*(1-r))**2/(4*(1+b))-(2+c)*f+2*g*r*r
r0=Q('0.3015')
assert r0**2<4*f
for hi,g in [(Q('0.345'),Q(1,125)),(Q('0.37'),Q(1,90)),(Q('0.3988'),Q(1,49))]:
    x=2*f/hi**2
    assert x>=Q(2,7) and q(min(Q(1),(x-Q(2,7))*21/2))**2/4<=g
    assert max(U(r0,g),U(hi,g))<0
    r0=hi
assert U(r0,f)<0
assert (c/2+b*z-4*f*(1-z))**2/(4*(1-2*f))+2*f*(1-z)**2-(2+c)*f<0
print('residual bound verified')

# Triangle-free graphs with small fifth moment
m=Q(13,500)
z=4*m
c=Q(17,20)
L=Q(1)
h=Q(3,2)
rho=Q(9,10)
assert h*(Q(1,16)-m)/L<z
assert (1-2*z)*(1-z)<rho**3
assert (1-z)*h/2+c/(h*h)<(2+c-2*rho)*L
# a=z and a=1-d, maximize the concave quadratic over all real d
assert ((1-c)*z+c/2-4*m*(1-z))**2/(4*(1-2*m))+2*m*(1-z)**2<(2+c)*m
assert (1-c/2)**2/(4*(2-c))<(2+c)*m
assert m+L*Q(7,500)==Q(1,25)
print('fifth moment bound verified')
