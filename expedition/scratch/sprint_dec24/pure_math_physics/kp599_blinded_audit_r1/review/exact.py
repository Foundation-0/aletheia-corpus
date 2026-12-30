"""Stand-alone rational checks. All coordinates and tests are defined here or in the companion search."""
from fractions import Fraction as F
from itertools import combinations, product
from math import factorial, comb, gcd, lcm, prod, isqrt
from collections import Counter

counts = Counter()
def check(x, name, *context):
    if type(x) is not bool or not x:
        raise ValueError(name, context, x)
    counts[name] += 1

def plus(a,b): return tuple(x+y for x,y in zip(a,b,strict=True))
def scale(t,a): return tuple(t*x for x in a)
def diff(a,b): return plus(a,scale(-1,b))
def dot(a,b): return sum(x*y for x,y in zip(a,b,strict=True))
def d2(a,b): return dot(diff(a,b),diff(a,b))
def zero(d): return (0,)*d
def vec(d,i): return tuple(1 if j==i else 0 for j in range(d))
def vsum(v): return tuple(map(sum,zip(*v,strict=True)))
def pairs(p): return combinations(range(len(p)),2)
def ds(p): return [[d2(x,y) for y in p] for x in p]
def power(x,p,r): return d2(x,p)-r

def primitive(row):
    z=scale(lcm(*(x.denominator for x in row)),row)
    z=tuple(x.numerator for x in z)
    g=gcd(*z) or 1
    return tuple(x//g for x in z)

def rank(rows):
    base={}
    for row in rows:
        v=primitive(row)
        for j in range(len(v)):
            if v[j]:
                if j not in base:
                    base[j]=v
                    break
                w=base[j]
                v=primitive(diff(scale(w[j],v),scale(v[j],w)))
    return len(base)
def ar(p): return rank(diff(x,p[0]) for x in p[1:])
def joint(p,q,S=None):
    return ar([p[i]+q[i] for i in (range(len(p)) if S is None else sorted(S))])

def solve(rows,rhs):
    mat=[list(row)+[y] for row,y in zip(rows,rhs,strict=True)]
    for i in range(len(mat)):
        h=next((j for j in range(i,len(mat)) if mat[j][i]),None)
        if h is None: return None
        mat[i],mat[h]=mat[h],mat[i]
        mat[i]=scale(F(1,mat[i][i]),mat[i])
        for j,w in enumerate(mat):
            if j!=i: mat[j]=diff(w,scale(w[i],mat[i]))
    return tuple(w[-1] for w in mat)

def inertia(A):
    # Orthogonalize rational vectors for the given bilinear form.
    n=len(A)
    def bil(x,y): return dot(x,tuple(dot(row,y) for row in A))
    V=[vec(n,i) for i in range(n)]
    pos=neg=0
    while V:
        B=[[bil(x,y) for y in V] for x in V]
        t=next((i for i in range(len(V)) if B[i][i]),None)
        if t is None:
            h=next(((i,j) for i,j in pairs(V) if B[i][j]),None)
            if h is None: break
            t,j=h
            V[t]=plus(V[t],V[j])
        w=V.pop(t)
        z=bil(w,w)
        if z>0: pos+=1
        else: neg+=1
        V=[primitive(diff(scale(z,v),scale(bil(v,w),w))) for v in V]
    return pos,neg,len(V)

def gram(p):
    m=len(p)
    y=[diff(x,scale(F(1,m),vsum(p))) for x in p]
    G=[[dot(x,z) for z in y] for x in y]
    D=ds(p)
    av=[F(sum(r),m) for r in D]
    mu=F(sum(av),m)
    check(G==[[F(av[i]+av[j]-mu-w,2) for j,w in enumerate(row)]
              for i,row in enumerate(D)],'double centering')
    check(rank(G)==ar(p),'gram rank')
    return G

def linear(p,q):
    g,h=gram(p),gram(q)
    r=joint(p,q)
    a=[plus(x,y) for x,y in zip(g,h)]
    b=[diff(y,x) for x,y in zip(g,h)]
    check(rank(a)==r==rank(g+h),'joint sum')
    I=inertia(b)
    check(I[0]+I[1]==rank(b) and sum(I)==len(p),'inertia rank')
    check(I[0]>=r-ar(p) and I[1]>=r-ar(q),'inertia bounds')
    return ar(p),ar(q),r,I

def motion(p,q,m):
    w=F(1,1+m*m)
    return [scale(w,plus(x,scale(m*m,y))+scale(m,diff(x,y))) for x,y in zip(p,q)]
def lift(p,q,m):
    v=motion(p,q,m)
    for i,j in pairs(p):
        check((1+m*m)*d2(v[i],v[j])==d2(p[i],p[j])+m*m*d2(q[i],q[j]),'lift length')
    check(ar(v)==joint(p,q),'lift span')
    return v

def radical(p,R,S):
    # Unique equal-power point in the affine hull for affinely independent S.
    i,*T=S
    X=[diff(p[j],p[i]) for j in T]
    if not T: return p[i]
    c=solve([[2*dot(u,v) for u in X] for v in X],
            [dot(v,v)+R[i]-R[j] for j,v in zip(T,X)])
    if c is None: return None
    return plus(p[i],vsum([scale(w,v) for w,v in zip(c,X)]))
def threshold(p,R,S):
    # min_x max_{i in S} power_i(x), attained in the convex hull of active centers.
    cand=(radical(p,R,T) for t in range(1,len(S)+1) for T in combinations(S,t))
    return min(max(power(x,p[i],R[i]) for i in S) for x in cand if x is not None)

def neighborhoods(p,R):
    N={}
    for i,j in pairs(p):
        t=d2(p[i],p[j])-R[i]-R[j]
        meet=t<=0 or t*t<=4*R[i]*R[j]
        check(meet==(threshold(p,R,(i,j))<=0),'disjoint')
        if meet: N[i,j]={i,j}
    for S in combinations(range(len(p)),3):
        E=list(combinations(S,2))
        if all(e in N for e in E) and threshold(p,R,S)<=0:
            for e in E: N[e].update(S)
    return N

def phi(a,b,c,x,y,z): return 2*a*(z-x-b)-(a+x-y)*(c-b-a)
def cm(a,b,c): return 4*a*b-(a+b-c)**2
def footcheck(p,R):
    a,b,c=(d2(p[i],p[j]) for i,j in pairs(p))
    if a==0: return
    x=radical(p,R,[0,1])
    P=[power(x,y,w) for y,w in zip(p,R)]
    check(P[0]==P[1] and phi(a,b,c,*R)==2*a*(P[0]-P[2]),'foot')
    u,v=diff(p[1],p[0]),diff(p[2],p[0])
    check(cm(a,b,c)==4*(dot(u,u)*dot(v,v)-dot(u,v)**2)>=0,'area')
    if cm(a,b,c):
        center=radical(p,R,[0,1,2])
        h=diff(v,scale(F(dot(u,v),a),u))
        lam=F(dot(diff(center,p[0]),h),dot(h,h))
        check(phi(a,b,c,*R)==-lam*cm(a,b,c),'barycentric')
    else: counts['collinear']+=1

def poly():
    # A degree <=2 polynomial vanishing at 0, e_i, 2e_i and e_i+e_j vanishes identically.
    E=[vec(6,i) for i in range(6)]
    for a,b,c,x,y,z in [zero(6)]+E+[plus(u,v) for i,u in enumerate(E) for v in E[i:]]:
        f=phi(a,b,c,x,y,z)
        check(f==phi(a,c,b,y,x,z),'quadratic symmetry')
        check(f+phi(c,a,b,y,z,x)+phi(b,c,a,z,x,y)==-cm(a,b,c),'quadratic cyclic')
    # Scalar motion identity after clearing denominators, degree <=4 in m.
    for t in range(5):
        for u,v in [(1,0),(0,1),(1,1)]:
            check((u+t*t*v)**2+t*t*(u-v)**2==(1+t*t)*(u*u+t*t*v*v),'quadratic lift')
    state=2026
    def get(n):
        nonlocal state
        state=(1103515245*state+12345)%(1<<31)
        return state%n
    for d,total in ((3,40),(2,30)):
        for _ in range(total):
            p=[tuple(get(19)-9 for j in range(d)) for i in range(3)]
            R=[1+get(37) for i in range(3)]
            footcheck(p,R)
        print('C5 stream',d,total,'end',state,'cumulative',counts['foot'],counts['barycentric'])
    footcheck([(0,0),(1,0),(2,0)],[1,1,1])
    footcheck([(0,0),(1,0),(2,0)],[2,1,2])
    for k in range(1,11):
        w=prod(F(2,n) for n in range(2,2*k+1,2))
        check(k*w*factorial(k-1)==1,'polar')
    for k in range(1,7):
        V=(3,-2,5,-1,F(1,7))
        # Substitute w=u-v. Expand powers of u and (u+2) in the antiderivative.
        I=[F(0)]*(k+len(V))
        for j,v in enumerate(V):
            for h in range(j+1):
                coeff=F(v*(-1)**h*comb(j,h),k+h)
                for r in range(k+h+1):
                    I[j-h+r]+=coeff*comb(k+h,r)*2**(k+h-r)
        for _ in range(k): I=[j*I[j] for j in range(1,len(I))]
        check(tuple(I)==scale(factorial(k-1),V),'endpoint derivative')
    for k in range(1,13):
        for r in {k,k-1}-{0}:
            for b in range(2*k+7):
                P=prod(F(b-2*j,2) for j in range(r))
                if b>=2*r-1: check(P>0,'kernel positive')
                elif b==2*r-2:
                    check(P==0 and prod(F(b-2*j,2) for j in range(r-1))==factorial(r-1),'kernel delta')
                elif b==2*r-3: check(P<0,'kernel negative')
                else:
                    check(P==0 if b%2==0 else P*(-1)**(r-1-b//2)>0,'lower kernel')

def quad(p,q,R,i,j,l):
    # Recover the polynomial from the two ends and midpoint, then minimize exactly.
    def val(s):
        def D(a,b): return (1-s)*d2(p[a],p[b])+s*d2(q[a],q[b])
        return phi(D(i,j),D(i,l),D(j,l),R[i],R[j],R[l])
    c,z,y=map(val,(0,F(1,2),1))
    A=2*(y+c-2*z)
    B=y-c-A
    check(val(F(2,3))==F(4*A+6*B+9*c,9),'quadratic recovery')
    ans=min(c,y)
    if A>0:
        t=F(-B,2*A)
        if 0<t<1: ans=min(ans,val(t))
    return ans

def classify(p,q,R):
    N=neighborhoods(p,R)
    d=len(p[0])
    hard={}
    for (i,j),S in N.items():
        if d2(p[i],p[j])==d2(q[i],q[j]): continue
        r=joint(p,q,S)
        if r>d+2:
            hard[i,j]=(r,min(quad(p,q,R,i,j,l) for l in S-{i,j}))
    return hard

def fixtures():
    O=zero(3)
    E=[vec(3,i) for i in range(3)]
    e,f,g=E
    p=[O]+E+[plus(x,y) for x,y in combinations(E,2)]+[scale(t,x) for x in E for t in (2,3,4) if t!=4]+[scale(4,x) for x in E]
    q=[scale(2,x) for x in p[:13]]+[plus(scale(8,x),scale(F(1,2),y)) for x,y in zip(E,[f,g,e])]
    yield 'E1',p,q,[1]*16
    p=[scale(2,x) for x in E]+[O]+E
    q=p.copy()
    for a in range(3):
        for j,y in enumerate(q):
            if a!=j: check(dot(diff(q[a],y),E[a])>=0,'phase speed')
        q[a]=plus(q[a],E[a])
        if a: yield ('E3b' if a==1 else 'E3'),p,q.copy(),[1]*7
    p=[scale(-1,e),e]+[scale(F(1,5),x) for x in [f,g,plus(e,f),plus(f,g),plus(e,g)]]
    q=[scale(F(6,5),x) for x in p[:2]]+[plus(scale(F(11,10),x),scale(F(1,100),w)) for x,w in zip(p[2:],[e,f,g,diff(e,f),O])]
    yield 'E4',p,q,[2]*7

def certificates():
    for name,p,q,R in fixtures():
        d=ds(p)
        D=ds(q)
        c=sum(1 for i,j in pairs(p) if d[i][j]<D[i][j])
        check(all(0<d[i][j]<=D[i][j] for i,j in pairs(p)),'expansion')
        L=linear(p,q)
        print(name,'changed',c,'ranks/inertia',L)
        check(L[:3]==(3,3,5 if name=='E3b' else 6),'fixture ranks')
        for m in (F(1,3),1,2,F(5,7)):
            lift(p,q,m)
        if name=='E1':
            check(c==120,'strict expansion')
            M=min(dot(diff(p[i],p[j]),diff(diff(q[i],p[i]),diff(q[j],p[j]))) for i,j in pairs(p))
            check(M>0,'E1 straight expansion')
            N=neighborhoods(p,R)
            check(len(N)==45 and all(d2(x,(F(3,7),)*3)<=1 for x in p[:7]),'cluster')
            H={(i,j):{l for l in range(16) if max(d[i][l],d[j][l])<=4} for i,j in N}
            check(all(N[t]<=H[t] for t in N) and max(joint(p,q,S) for S in H.values())==3,'Nhat')
            print('E1 exact N ranks',sorted(Counter(joint(p,q,S) for S in N.values()).items()),
                  'strict straight min',M,'N01',sorted(N[0,1]))
        if name.startswith('E3'):
            check(L[-1]==((3,3,1) if name=='E3' else (2,2,3)),'phase inertia')
        if name=='E4':
            check(all(dot(x,x)<=2 for x in p+q) and D[0][1]>d[0][1],'common point')
            mins=[quad(p,q,R,0,1,l) for l in range(2,7)]
            check(min(mins)>0,'E4 local')
            hard=classify(p,q,R)
            check(any(z<=0 for r,z in hard.values()),'E4 global fails')
            print('E4 minima',*mins,'hard/pass',len(hard),sum(1 for r,z in hard.values() if z>0))
    for k in (F(198,25),F(15129,2500)):
        R=[4,2,k]
        for j,x,sg in [(1,F(3,2),F(-2,25)),(F(5,4),F(57,40),F(7,100))]:
            p=[(0,),(j,),(-1,)]
            check(radical(p,R,[0,1])==(x,) and 4>x*x and [d2(p[i],p[l]) for i,l in pairs(p)]==[j*j,1,(1+j)**2],'E2 disk')
            check(all(power((1,),v,r)<=0 for v,r in zip(p,R)) and threshold(p,R,[0,1,2])<=0,'E2 triple')
            pk=power((x,),p[-1],k)
            if k==F(198,25): check(x*x-4-pk==sg,'E2 cut')
            else: check(pk==(F(124,625) if j==1 else F(97**2,1600)-k) and (pk<0)==(j!=1),'E2 ball')
            print('E2',k,j,'foot',x,'disk squared',4-x*x,'gap',x*x-4-pk,'power',pk)

if __name__=='__main__':
    poly()
    certificates()
    print('PASS',sum(counts.values()),dict(sorted(counts.items())))
