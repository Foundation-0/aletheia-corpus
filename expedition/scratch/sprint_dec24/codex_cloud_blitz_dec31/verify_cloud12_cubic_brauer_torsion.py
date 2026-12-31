# verify_cloud12_cubic_surface_brauer_and_quadratic_torsion.py
if not __debug__:
    raise RuntimeError("Use Python without -O")

from fractions import Fraction as F

def cube(x):
    return x*x*x

def gcd(a,b):
    while b:
        a,b=b,a%b
    return abs(a)

def primes(n):
    n=abs(n)
    p=2
    while p*p<=n:
        if n%p==0:
            yield p
            while n%p==0:
                n//=p
        p+=1
    if n>1:
        yield n

def val(n,p):
    assert n
    v=0
    while n%p==0:
        n//=p
        v+=1
    return v

def local(a,p):
    m=9 if p==3 else p
    for s in (1,p,p*p):
        b=[(c if c%s==0 else cube(p)*c)//s for c in a]
        options={(0,False):()}
        for c in b:
            options={((v+c*cube(i))%m,t or (c*i)%p!=0):r+(i,)
                     for (v,t),r in options.items() for i in range(p)}
        if (0,True) in options:
            r=list(options[0,True])
            j=next(i for i in range(4) if b[i]*r[i]%p)
            def form():
                return sum(c*cube(x) for c,x in zip(b,r))
            for modulus in ([27] if p==3 else [p*p,cube(p)]):
                step=modulus//m
                for _ in range(p):
                    if form()%modulus==0:
                        break
                    r[j]+=step
                assert form()%modulus==0
            return s,tuple(r)
    return None

def els(a):
    return all([local(a,p) for p in primes(3*a[0]*a[1]*a[2]*a[3])])

def point(a,H):
    b,c,d,e=a
    r=range(-H,H+1)
    table={b*cube(x)+c*cube(y):(x,y) for x in r for y in r if x or y}
    for z in r:
        for w in r:
            k=-d*cube(z)-e*cube(w)
            if k in table:
                return table[k]+(z,w)
            if k==0 and (z or w):
                return 0,0,z,w

def box(B):
    C=[n for n in range(1,B+1) if all(val(n,p)<3 for p in primes(n))]
    return [(a,b,c,d) for a in C for b in C if a<=b
            for c in C if b<=c for d in C if c<=d]

def conductor(a):
    b,c,d,e=a
    N=1
    for i,j in [(b*c,d*e),(b*d,c*e),(b*e,c*d)]:
        u=v=1
        for p in primes(i*j):
            r=(val(i,p)-val(j,p))%3
            if r==1:
                u*=p
            if r==2:
                v*=p
        N*=u*u*v*v*(3 if (u*u-v*v)%9==0 else 27)
    return N

def zero(a,P):
    return any(P) and sum(c*cube(x) for c,x in zip(a,P))==0

def census(S):
    L=list(filter(els,S))
    counts=[len(S),len(L)]
    rem=L
    for H in [3,10,30,100]:
        left=[]
        for a in rem:
            P=point(a,H)
            if P is None:
                left.append(a)
            else:
                assert zero(a,P) and max(map(abs,P))<=H
        rem=left
        counts.append(len(L)-len(rem))
    print("N1 census",counts,rem)
    return rem

def surveys():
    S=box(15)
    bad=census(S)
    assert bad==[(3,4,10,15),(5,9,10,12)]
    values=list(map(conductor,S))
    assert min(values)==27 and values.count(27)==14
    assert [conductor(a) for a in bad]==[7873200,70858800]
    print("N1 conductors",min(values),[conductor(a) for a in bad])
    for a in bad:
        print("N1 local",a,[local(a,p) for p in (2,3,5)])
    P=[2,3,5,7,11,13]
    assert not census([(1,p,q,p*q*q) for p in P for q in P if p!=q])
    assert not census([(1,2,p,2*p) for p in P[1:]])

# Cyclotomic arithmetic in the basis 1, pi, with pi=1-zeta.
def mul(x,y):
    a,b=x
    c,d=y
    return a*c-3*b*d,a*d+b*c+3*b*d

def units():
    D={}
    for a in range(3):
        for b in range(3):
            for c in range(3):
                x=(1,0)
                for y,n in [((1,-1),a),((-2,3),b),((-8,6),c)]:
                    for i in range(n):
                        x=mul(x,y)
                for s in [-1,1]:
                    D[tuple(s*t%9 for t in x)]=(a,b,c)
    assert len(D)==54
    return D

U=units()

def cls(x):
    a,b=x
    assert a or b
    v=0
    while a%3==0:
        a,b=a+b,-(a//3)
        v+=1
    return (v,)+U[a%9,b%9]

def wild(x,y):
    i,a,b,c=cls(x)
    j,d,e,f=cls(y)
    return (2*(i*f-c*j)+a*e-b*d)%3

def tame(x,y,p,r=None):
    # r is the chosen reduction of pi when p splits.
    split=p%3==1
    assert p!=3 and split==(r is not None)
    if split:
        assert (r*r-3*r+3)%p==0
    def red(u):
        a,b=u
        return ((a+b*r)%p,0) if split else (a%p,b%p)
    def lead(u):
        a,b=u
        assert a or b
        i=0
        if not split:
            while a%p==b%p==0:
                a,b,i=a//p,b//p,i+1
            return i,red((a,b))
        t,m=r,p
        while (a+b*t)%m==0:
            t=next(s for s in range(t,t+p*m,m)
                   if (s*s-3*s+3)%(m*p)==0)
            m*=p
            i+=1
        return i,((a+b*t)//(m//p)%p,0)
    i,u=lead(x)
    j,v=lead(y)
    def exp(z,n):
        a=(1,0)
        while n:
            if n%2:
                a=red(mul(a,z))
            z=red(mul(z,z))
            n//=2
        return a
    q=p if split else p*p
    t=red(mul(exp(v,i%3),exp(u,(-j)%3)))
    return [exp((1,-1),k) for k in range(3)].index(exp(t,(q-1)//3))

def surface(d):
    return (3,15,4,d) if d==10 else (5,10,9,d)

def theta(d):
    return 4 if d==10 else 3*d//2

def polynomial(d,x,y,z,t):
    if d==10:
        A,r,s,h,u=5,x,x+y,y,2*z
    else:
        A,r,s,h,u=2,-x,2*x-y,2*y,3*z
    a=cube(r-u)-cube(u)+3*A*u*s*h
    b=A*(cube(s)+theta(d)*cube(t))
    c=A*A*cube(h)
    return a+b-2*c,c-b

def residue_points(a,m):
    b,c,d,e=a
    Z={}
    for z in range(m):
        Z.setdefault((-d*cube(z)-e)%(3*m),[]).append(z)
    for x in range(m):
        for y in range(m):
            for z in Z.get((b*cube(x)+c*cube(y))%(3*m),[]):
                assert any(i%3 for i in (b*x,c*y,d*z))
                yield x,y,z

def brauer(d):
    a=surface(d)
    assert els(a)
    Y=(theta(d),0)
    if d in (4,12,36,10):
        # Mod 8 forces first two odd at d=10, x,z odd otherwise.
        b,c,e,f=a
        vals=set()
        for x in range(8):
            for y in range(8):
                for z in range(8):
                    for t in range(8):
                        if ((x|y|z|t)%2
                            and not (b*cube(x)+c*cube(y)
                                     +e*cube(z)+f*cube(t))%8):
                            assert x%2 and (y if d==10 else z)%2
                            R=polynomial(d,x,y,z,t)
                            assert R[0]%2 or R[1]%2
                            vals.add(tame(R,Y,2))
        assert vals=={int(d==10)}
    else:
        assert Y[0]%2
        vals={0}
    assert Y[0]%5

    # Prove t is a unit and check the rescaling at 36.
    b,c,e,f=a
    for x in range(9):
        for y in range(9):
            for z in range(9):
                for t in range(9):
                    if (any(i%3 for i in (x,y,z,t))
                        and not (b*cube(x)+c*cube(y)
                                 +e*cube(z)+f*cube(t))%27):
                        assert t%3
                        if d==36:
                            assert x%3==y%3==0
    counts={}
    for x,y,z in residue_points((15,30,1,4) if d==36 else a,81):
        h=3 if d==36 else 1
        R=polynomial(d,h*x,h*y,z,1)
        assert all(i%cube(h)==0 for i in R)
        R=tuple(i//cube(h) for i in R)
        v=cls(R)[0]
        assert v+4<=8
        key=v,wild(R,Y)
        counts[key]=counts.get(key,0)+1
    sums=sorted({(i+j)%3 for i in vals for v,j in counts})
    assert sums=={4:[0,1,2],6:[0,1,2],10:[1],12:[1],36:[0]}[d]
    print("N1 BM",a,sorted(vals),sorted(counts.items()),sums)

def symbols():
    assert cls((1,1))==(0,2,2,0) and cls((0,-1))==(1,0,0,0)
    assert cls((1,2))==(0,1,0,2) and cls((0,-2))==(1,0,1,1)
    for a in range(-9,10):
        for b in range(-9,10):
            if b or a not in [0,1]:
                assert not wild((a,b),(1-a,-b))
                for p,r in [(2,None),(5,None),(7,4),(7,6)]:
                    assert not tame((a,b),(1-a,-b),p,r)
    for d in [4,6,12,36,10]:
        brauer(d)
    for d,P in [(4,(1,0,-1,1)),
                (6,(1,1,-1,-1)),
                (36,(-3,-6,-1,4))]:
        assert zero(surface(d),P)
        R=polynomial(d,*P)
        assert not wild(R,(theta(d),0))

# Exact quadratic-field pairs. The current square-free radicand is D.
class Q(tuple):
    def __new__(cls,a=0,b=0):
        if isinstance(a,Q):
            return a
        return tuple.__new__(cls,(F(a),F(b)))

    def __add__(x,y):
        a,b=x
        c,d=Q(y)
        return Q(a+c,b+d)

    __radd__=__add__

    def __neg__(x):
        return Q(-x[0],-x[1])

    def __sub__(x,y):
        return x+-Q(y)

    def __rsub__(x,y):
        return -x+y

    def __mul__(x,y):
        a,b=x
        c,d=Q(y)
        return Q(a*c+D*b*d,a*d+b*c)

    __rmul__=__mul__

    def norm(x):
        a,b=x
        return a*a-D*b*b

    def __truediv__(x,y):
        y=Q(y)
        z=x*Q(y[0],-y[1])
        return Q(z[0]/y.norm(),z[1]/y.norm())

    def at(x,r):
        z=x[0]+r*x[1]
        assert z.denominator==1
        return int(z)

def inv(E):
    a,b,c,d,e=E
    u,v,w=a*a+4*b,a*c+2*d,c*c+4*e
    h=(u*w-v*v)/4
    return (u*u-24*v,-cube(u)+36*u*v-216*w,
            -u*u*h-8*cube(v)-27*w*w+9*u*v*w,w,h)

def equation(E,x,y):
    a,b,c,d,e=E
    return y*y+(a*x+c)*y-cube(x)-b*x*x-d*x-e

def slope(E,P,R):
    a,b,c,d,e=E
    x,y=P
    u,v=R
    if x==u:
        return (3*x*x+2*b*x+d-a*y)/(2*y+a*x+c)
    return (v-y)/(u-x)

def add(E,P,R):
    if P is None:
        return R
    if R is None:
        return P
    a,b,c,d,e=E
    x,y=P
    u,v=R
    if x==u and y+v+a*x+c==Q():
        return None
    m=slope(E,P,R)
    z=m*m+a*m-b-x-u
    W=z,-y-m*(z-x)-a*z-c
    assert equation(E,*W)==Q()
    return W

def times(E,k,P):
    T=None
    while k:
        if k%2:
            T=add(E,T,P)
        k//=2
        if k:
            P=add(E,P,P)
    return T

def pairing(E,P,R,n):
    def f(A,B):
        x,y=A
        u,v=B
        L=v-y-slope(E,A,A)*(u-x)
        return L if n==3 else L*L/(u-add(E,A,A)[0])
    return (-1 if n==3 else 1)*f(P,R)/f(R,P)

def size(E,p,r):
    e=[z.at(r)%p for z in E]
    return 1+sum(equation(e,x,y)%p==0
                 for x in range(p) for y in range(p))

def bad_places(E):
    c4,c6,delta,_,_=inv(E)
    assert cube(c4)-c6*c6==1728*delta
    N=abs(delta.norm())
    assert N.denominator==1 and N
    N=int(N)
    if D==-3:
        t=Q(0,1)
        L=[Q(),Q(-3),t,Q(3),Q()]
        assert delta==Q(-27) and N==729 and inv(L)[:3]==inv(E)[:3]
        for x in range(4):
            for y in range(3):
                assert (equation(E,Q(x-1),Q(y)+(t-1)/2)
                        ==equation(L,Q(x),Q(y)))
        w,h=inv(L)[3:]
        assert h==Q() and w==Q(-3)
        assert sum((i*i+i)%3==0 for i in range(3))==2
        return [(3,0,"IV",3)]
    assert gcd(int(c4.norm()),N)==1
    out=[]
    for p in primes(N):
        V=val(N,p)
        assert p!=2 or D%8==1
        def g(r):
            return r*r-r+(1-D)//4 if p==2 else r*r-D
        roots=[r for r in range(p) if g(r)%p==0]
        if not roots:
            assert V%2==0
            split=any((i*i-c6.norm())%p==0 for i in range(1,p))
            out.append((p,None,V//2,split))
        for r in roots:
            s=r
            n=V
            if len(roots)==2:
                m=p
                for _ in range(V):
                    s=next(i for i in range(s,s+m*p,m)
                           if g(i)%(m*p)==0)
                    m*=p
                n=val(delta.at(2*s-1 if p==2 else s)%m,p)
            if not n:
                continue
            split=(size(E,2,1)==2 if p==2 else
                   any((i*i+c6.at(r))%p==0 for i in range(1,p)))
            out.append((p,r,n,split))
    return [(p,r,("I"+str(n) if s else "nsI"+str(n)),
             n if s else 2-n%2) for p,r,n,s in out]

def curves():
    global D
    for D,n,good in [
        (17,13,[(19,6),(43,19)]),
        (-15,16,[(17,6),(19,2)]),
        (33,18,[(17,4),(29,2)]),
        (-3,3,[(7,2),(13,6)]),
        (-1,4,[(13,5),(17,4)])]:
        t=Q(0,1)
        assert t*t==Q(D) and all(val(D,p)==1 for p in primes(D))
        if n in [13,16,18]:
            if n==13:
                s=(1-t)/2
                r=3+2*s
            if n==16:
                s=(5+t)/2
                r=s-6
            if n==18:
                s=(7+t)/2
                r=s*s-s+1
            c=s*(r-1)
            b=r*c
            h=6+t if n==18 else Q(1)
            E=[(1-c)/h,-b/(h*h),-b/cube(h),Q(),Q()]
            P=Q(),Q()
            if n==18:
                assert E==[-7-2*t,-27-5*t,1-t,Q(),Q()]
                T=(t-17)/8,-(61+19*t)/16
                assert equation(E,*T)==Q() and times(E,2,T) is None
                assert times(E,9,P) is None
                P=add(E,P,T)
                assert P==(-14-2*t,-136-24*t)
            G=[P]
        if n==3:
            E=list(map(Q,[0,0,1,0,0]))
            G=[(Q(),Q()),(Q(-1),(t-1)/2)]
        if n==4:
            E=list(map(Q,[1,-2,0,-9,0]))
            G=[(3*t,-6+3*t),(Q(9),Q(18))]
        places=bad_places(E)
        for P in G:
            assert equation(E,*P)==Q() and times(E,n,P) is None
            assert all(times(E,n//p,P) is not None for p in primes(n))
        order=n
        if len(G)==2:
            z=pairing(E,*G,n)
            assert z==((-1-t)/2 if n==3 else t)
            assert (z*z+z+1 if n==3 else z*z+1)==Q()
            subgroup={add(E,times(E,i,G[0]),times(E,j,G[1]))
                      for i in range(n) for j in range(n)}
            order=n*n
            assert len(subgroup)==order
        bounds=[]
        for p,r in good:
            assert list(primes(p))==[p] and (r*r-D)%p==0 and 2*r%p
            assert inv(E)[2].at(r)%p
            bounds.append(size(E,p,r))
        assert gcd(*bounds)==order
        p=good[0][0]
        ell=7 if n==16 else 5
        a=p+1-bounds[0]
        assert all((i*i-a*i+p)%ell for i in range(ell))
        print("N1 torsion",D,n,len(G),bounds,places,"no edge",ell)

def identities():
    global D
    D=-3
    w=(Q(-1,1))/2
    v=w*w

    # Homogeneous degree-six identity, dehomogenized at Z=1.
    # The variables s,h here represent su and hu^2.
    for r in range(7):
        for s in range(7):
            for h in range(7):
                a=Q(r+s+h)
                b=r+w*s+v*h
                c=r+v*s+w*h
                m=-a*b*c-1
                l=a*b-b+1
                j=1+w-b
                N=cube(l)+m*cube(j)+m*m*cube(w)-3*m*l*j*w
                f=cube(r-1)-1+3*s*h+w*(cube(s)+m)+v*cube(h)
                assert N==3*a*b*b*f

    # Homogeneous degree-three norm identities at y=1.
    for d in [4,6,12,36,10]:
        a,b,c,e=surface(d)
        A=b//a
        n=2 if d==10 else 3
        assert cube(n)*a*d==theta(d)*b*c
        for x in range(4):
            r,s,h=(x,x+1,1) if d==10 else (-x,2*x-1,2)
            N=cube(r)+A*cube(s)+A*A*cube(h)-3*A*r*s*h
            assert N*c==cube(n)*(a*cube(x)+b)

def det(M):
    if not M:
        return 1
    return sum((1-2*(j%2))*x*det([r[:j]+r[j+1:] for r in M[1:]])
               for j,x in enumerate(M[0]))

def lattice():
    def gram(I):
        return [[3]+[1]*4]+[
            [1]+[-1 if i==j else int(i[0]==j[0] or i[1]==j[1])
                 for j in I] for i in I]
    for b in [0,1]:
        assert abs(det(gram([(i,j) for i in (b,b+1)
                             for j in (b,b+1)])))==3
    assert det([[-2,1],[1,-2]])==3
    assert det([[-1,-1],[1,-2]])==3
    for a in [(5,10,9,12),(3,15,4,10)]:
        M=[[val(t,p)-val(a[0],p) for t in a[1:]] for p in (2,3,5)]
        assert det(M)%3

def zeta():
    for a in [(5,9,10,12),(3,4,10,15)]:
        out=[]
        b,c,d,e=a
        for p in (7,11,13,17,19,23,31,37):
            R=range(p)
            C={cube(i)%p for i in R}
            k=sum(any((u-v*s)%p==0 for s in C)
                  for u,v in [(b*c,d*e),(b*d,c*e),(b*e,c*d)])
            t=1 if p%3==2 else 3*k-2
            L=[0]*p
            for i in R:
                for j in R:
                    L[(b*cube(i)+c*cube(j))%p]+=1
            aff=sum(L[(-d*cube(i)-e*cube(j))%p] for i in R for j in R)
            assert aff==1+(p-1)*(1+p*p+p*t)
            out.append((p,t,1+p*p+p*t))
        print("N1 diagonal",out)

    # Non-diagonal cyclic cubic over binary extension fields.
    coeff=[1]
    traces=[]
    counts=[]
    for n,M in enumerate([3,7,11,19,37,67],1):
        q=1<<n
        R=range(q)
        def product(x,y):
            a=0
            while y:
                if y&1:
                    a^=x
                x<<=1
                if x&q:
                    x^=M
                y>>=1
            return a
        assert all(len({product(i,j) for j in R})==q
                   for i in range(1,q))
        L=[[product(product(i,i),j) for j in R] for i in R]
        N=1
        for x in R:
            N+=int(L[1][x]==0)
            for y in R:
                N+=int(L[1][x]==L[x][y])
                for z in R:
                    N+=int(L[1][x]^L[x][y]^L[y][z]^L[z][1]==0)
        counts.append(N)
        assert (N-1-q*q)%q==0
        traces.append((N-1-q*q)//q-1)
        h=-sum(coeff[n-1-j]*traces[j] for j in range(n))
        assert h%n==0
        coeff.append(h//n)
    print("N1 cyclic cubic",counts,traces,coeff)

surveys()
identities()
lattice()
symbols()
zeta()
curves()
print("PASS")
