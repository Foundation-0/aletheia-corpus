```python
from fractions import Fraction as F

def check(ok):
    if not ok:
        raise ArithmeticError("check failed")

L, M = 10**14, 10**6
rho = F(1,10**12)
sites = [(L,0,M),(-L//2,L//2,M),(-L//2,-L//2,M),
         (0,0,1500),(-7*L//40,0,1),(7*L//80,7*L//80,1),
         (7*L//80,-7*L//80,1)]
A = (-19826621630718,0)
B = (-16936481735869,1214054234117)

def orbit(x,y):
    return [(2*x,2*y),(-x-3*y,x-y),(-x+3*y,-x-y)]

balls = orbit(*A)+orbit(*B)+orbit(B[0],-B[1])

def certify(ss,ps):
    if len(ps)!=9 or len(ss)!=7 or len({(i,j) for i,j,m in ss})!=7:
        return False
    if min(m for i,j,m in ss)<=0 or sum(m for i,j,m in ss)>=4*M:
        return False
    for n,(x,y) in enumerate(ps):
        if any((x-i)**2+3*(y-j)**2 <= (4*L*rho)**2 for i,j in ps[:n]):
            return False
        g=h=a=b=c=0
        D=1
        G=H=X=Y=Z=0
        for i,j,m in ss:
            u,v=x-2*i,y-2*j
            r=u*u+3*v*v
            if 10000**2*r <= (201*2*L)**2:
                return False
            w=F(m,M)
            U,V=F(u,2*L),F(v,2*L)
            R=U*U+3*V*V
            g-=w*U/R**2
            h-=w*V/R**2
            a+=w*(4*U*U-R)/R**3
            b+=w*4*U*V/R**3
            c+=w*(12*V*V-R)/R**3
            e,f=r**3,m*D
            G,H=e*G+f*u*r,e*H+f*v*r
            X,Y,Z=e*X+f*(4*u*u-r),e*Y+f*4*u*v,e*Z+f*(12*v*v-r)
            D*=e
        J=F((2*L)**3,M*D)
        K=2*L*J
        check((g,h,a,b,c)==(-J*G,-J*H,K*X,K*Y,K*Z))
        t=2*10**12*(2*L)**3
        w=(2*L)**4
        d=M*D
        ok=t*t*(G*G+3*H*H)<d*d and w*X>d and 3*(w*Y)**2<(w*X-d)*(w*Z-d)
        check(ok==(4*(g*g+3*h*h)<rho**2 and a>1 and (a-1)*(c-1)>3*b*b))
        if not ok:
            return False
    return True

check(F(201,10000)-rho>F(1,50) and 36*4*50**5*rho==F(9,200))
check(2*L*F(201,10000)==4020000000000 and 4*L*rho==400)
check(A[0]*2+2000==-39653243259436)
check(certify(sites,balls))
print("s=2: 7 sites, 9 disjoint balls, Hessian(V/2) > 191/200 I")
bad = [(sites[:-1],balls),(sites,balls[:-1]+[balls[0]]),
       (sites,[(0,0)]+balls[1:]), (sites,[(A[0]*2+2000,0)]+balls[1:]),
       (sites[:3]+[(0,0,1501)]+sites[4:],balls),
       (sites[:-1]+[(0,L,-1)],balls),
       (sites[:-1]+[sites[4]],balls)]
for ss,ps in bad:
    check(not certify(ss,ps))
print("rejected",len(bad),"bad certificates")

def pair(b,t):
    R=1-t+t*t
    return (1-3*t/R)*(1+3*t/R)**b-1

for b in range(2,10):
    check(pair(b,F(1,10))>0>pair(b,F(1,3)))
    for n in range(1,26):
        t=F(n,100)
        R=1-t+t*t
        u=1-3*t/R
        v=3*t*(2-t)/R
        rows=[(1+t,0,u),(t,0,v),(t-F(1,2),F(1,2),1),
              (t-F(1,2),-F(1,2),1)]
        check(min(u,v)>0 and sum(x*w for x,y,w in rows)==0)
        check(sum(w*(x*x-3*y*y)/(x*x+3*y*y) for x,y,w in rows)==0)
        a=F(1,2)-t
        P=u/(1+t)+(5-t)/R
        T=u/(1+t)+v/t+2*a*(F(9,4)-a*a)/R**2
        check(0<P<T and 0<(b-1)*P/((b+1)*T)<1)
        for l,m in [(1,0),(F(-1,2),F(1,2)),(F(-11,13),F(4,13))]:
            cubic=0
            for x,y,w in rows:
                h=x*l+3*y*m
                r=x*x+3*y*y
                cubic+=w*(-2*h/r+F(4*(b+1),3)*h**3/r**2)
            check(cubic==(b-1)*P*l+F(b+1,3)*T*(4*l**3-3*l))
print("planar balance, isotropy and cubic: 200 rational tests")

def radial(d,k,b,t):
    D=k+t*t
    z=2*t/D
    c=2*b-1
    h=b*(k+1)-1
    q=t**c*(k*((1-t)/(D-2*t)**b-(1+t)/(D+2*t)**b)
            -2*(d-k)*t/D**b)
    f=(c-h*z)/(1-z)**(b+1)-(c+h*z)/(1+z)**(b+1)-2*b*(d-k)*z
    return q,k*t**(c-1)*f/D**b

def det(A):
    A=[row[:] for row in A]
    v=1
    for j in range(len(A)):
        i=next((i for i in range(j,len(A)) if A[i][j]),None)
        if i is None:
            return 0
        if i!=j:
            v=-v
            A[i],A[j]=A[j],A[i]
        v*=A[j][j]
        for i in range(j+1,len(A)):
            h=A[i][j]/A[j][j]
            A[i]=[x-h*y for x,y in zip(A[i],A[j])]
    return v

def test(d,k,b,t):
    p=b-1
    q,der=radial(d,k,b,t)
    x=t/k
    h=1+t*t/k
    u=(h-2*x)**(-b)
    v=(h+2*x)**(-b)
    f=p*(u-v)/x
    la=4*p*b*(u/(h-2*x)+v/(h+2*x))-2*f
    li=2*(4*p*b/h**(b+1)-f)
    lr=2*p*k**b*t**(1-2*b)*der
    check(la>0>li)
    g=[0]*d
    H=[[0]*d for _ in range(d)]
    for j,w in [(d,q)]+[(j,m) for j in range(d) for m in (-1,1)]:
        a=[x*(i<k)-(w if i==j else 0) for i in range(d)]
        r=sum(y*y for y in a)
        z=2*p*(q if j==d else 1)/r**b
        for i in range(d):
            g[i]-=z*a[i]
            for l in range(d):
                H[i][l]+=z*(2*b*a[i]*a[l]/r-(i==l))
    check(not any(g))
    for i in range(d):
        check(sum(H[i][:k])==lr*(i<k))
        for j in range(1,k):
            check(H[i][0]-H[i][j]==la*((i==0)-(i==j)))
        for j in range(k,d):
            check(H[i][j]==li*(i==j))
    check(det(H)==lr*la**(k-1)*li**(d-k))
    z=2*t/(k+t*t)
    A,B=(1-z)**(-b),(1+z)**(-b)
    check(b*z*(A/(1-z)+B/(1+z))>A-B)
    check(A+3*B-4+2*b*z*B/(1+z)>0)
    P=F(1)
    for n in range(25):
        if n%2==0:
            a=P*((2*b-1)*F(b+n+1,n+1)-(b*(k+1)-1))
            check(a==b*P*(F(2*b-1,n+1)-(k-1)))
        P*=F(b+1+n,n+1)
    return q,lr,la

count=0
for d in range(2,7):
    for k in range(1,d+1):
        for b in (2,3,4):
            for n in (1,2,4,6,7):
                test(d,k,b,F(n,8))
                count+=1
print(count,"full Hessians, determinants and radial identities")
q,lr,la=test(3,3,2,F(1,4))
print("octahedron q, radial, tangent:",q,lr,la)
check((q,lr,la)==(F(1342,1820523),F(5860556800,472729139),F(822083584,472729139)))
check(radial(3,3,2,F(3,4))[1]<0)
check(radial(4,4,2,F(1,4))[0]<0)

m=1820523
E=123**3*171**3*27
a,b,c=171**3*27,123**3*27,123**3*171**3
g=m*(-9*123*a+15*171*b)+1342*3*c
diag=m*(123*a+171*b)+1342*c
off=m*(-84*a+108*b)+4*1342*c
check(g==0 and F(2*12**4*(diag+2*off),m*E)==lr)
check(F(2*12**4*(diag-off),m*E)==la)

onset=[0,0,0]
for d in range(3,25):
    for k in range(1,d+1):
        onset[0 if k==1 else 1 if 3*k<d+2 else 2]+=1
        if k>=2:
            signs=[F(d-1,2*j+1)-(k-1) for j in range(1,d+1)]
            check((signs[0]>0)==(3*k<d+2))
            check(all(x>y for x,y in zip(signs,signs[1:])))
            check(radial(d,k,1,F(1,5))[0]<0)
            if d%2==0:
                check((radial(d,k,d//2,F(1,100))[0]>0)==(3*k<d+2))
check(onset==[22,77,198])
print("d=3..24 vertex, interior, central:",*onset)

for n in range(1,6):
    S=set()
    for i in range(-n,n+1):
        for j in range(-n,n+1):
            S.update(orbit(F(2*i+j-1,2),F(3*j-1,6)))
    for b in (2,3):
        g=h=a=c=e=W=0
        for x,y in S:
            r=x*x+3*y*y
            w=r**(-b)
            W+=w
            g+=w*x
            h+=w*y
            a+=w*(2*b*x*x/r-1)
            e+=w*2*b*x*y/r
            c+=w*(6*b*y*y/r-1)
        check(g==h==e==0 and a==c==(b-1)*W>0)
        check(min(x*x+3*y*y for x,y in S)==F(4,3))
for x in (F(1,3),F(4,5)):
    for u,v in [(F(1,2),F(1,4)),(F(-2,3),F(1,2))]:
        D=(1+x*u)**2+(x*v)**2
        X=((u+x)*(1+x*u)+x*v*v)/D
        Y=v*(1-x*x)/D
        check(1-X*X-Y*Y==(1-x*x)*(1-u*u-v*v)/D)
        check((X-x)**2+Y*Y==(1-x*x)**2*(u*u+v*v)/D)
print("lattice and disc identities: OK")
```

```json
{
  "title": "Nine planar Riesz wells from seven charges and an asymptotic two-well bound per site",
  "tex": "M_{2,s}(7)\\ge9,\\qquad M_{2,s}(N)\\ge2N-O_s(\\sqrt N),\\qquad n_s(m)\\le\\frac m2+O_s(\\sqrt m).",
  "text": "Seven positive planar charges produce at least nine nondegenerate local minima for every positive Riesz exponent. An exact isotropy equation permits simultaneous three-way splitting of three equilibria. A separate triangular-lattice construction controls the boundary force through the equilibrium density of a disc. The unrestricted optimal site count remains open.",
  "evidence": "An analytic proof and an explicit inverse-square certificate establish nine disjoint wells. Exact rational arithmetic verifies 200 planar algebra tests, 300 full Hessian and determinant calculations and seven rejected certificates. Three Python execution modes produced identical output. Pure-Init integer certificates await independent kernel replay.",
  "problem": "Determine the minimum number of positive point charges required to produce m strict local minima of a planar Riesz potential inside an arbitrarily small ball, and establish sharp equilibrium counts for symmetric configurations."
}
```