"""Spinning asymptotics. Laurent polynomials in s=Sigma as dict{power:coef}; x=1/phi^2."""
import math
from fractions import Fraction as Fr
def add(*ps):
    r={}
    for p in ps:
        for k,v in p.items(): r[k]=r.get(k,0)+v
    return {k:v for k,v in r.items() if v!=0}
def mul(p,q):
    r={}
    for i,u in p.items():
        for j,v in q.items(): r[i+j]=r.get(i+j,0)+u*v
    return {k:v for k,v in r.items() if v!=0}
def sc(c,p): return {k:c*v for k,v in p.items()}
def der(p): return {k-1:k*v for k,v in p.items() if k}
def coeffs(rho,a2):
    """returns Laurent densities for c1,h1,A2 given rho=r_-, a2=a^2, d=1-rho"""
    d=1-rho; A=rho*rho+a2; one={0:d/d}
    S={1:d/d}
    a2c2={1:1,0:-rho*rho}; a2q={0:A,1:-1}      # a^2 c^2, a^2 q
    qSp2=sc(4,mul(a2c2,a2q))                  # q*(dSigma/dc)^2 = 4 a^4 c^2 q
    d1={-1:d/2}
    dd1=der(d1)
    # g1 = [2 rho d d1 - S d1 + (S q d1')']/S ; S q d1' = -d a^2 q c/S ; derivative wrt c:
    # (q c/S)' = (1-3c^2)/S - 2a^2c^2 q/S^2 ; times -d a^2
    der1=sc(-d,add(mul(add({0:a2},sc(-3,a2c2)),{-1:1}),sc(-2,mul(mul(a2c2,a2q),{-2:1}))))
    g1=mul(add(sc(2*rho*d,d1),sc(-1,mul(S,d1)),der1),{-1:1})
    q11=mul(qSp2,mul(dd1,dd1))                # q d1'^2
    d2=sc(1/(2*d),mul({-1:1},add(sc(2*d,g1),sc(-1,mul(mul(d1,d1),{0:4*d*rho,1:-1})),mul(S,q11))))
    dd2=der(d2); q12=mul(qSp2,mul(dd1,dd2))
    inv_d1={1:2/d}
    t1=sc(1/(A*A),add(sc(4*A*rho,d1),sc(2*d,mul(a2q,d1))))
    t2=sc(1/(A*A),add(sc(4*A*rho,d2),sc(4*rho*rho+2*A,mul(d1,d1)),mul(a2q,add(sc(2*d,d2),sc(-1,mul(d1,d1))))))
    T1=sc(1/(2*d),mul(q11,inv_d1))
    T2=add(sc(1/(2*d),mul(inv_d1,add(sc(2,q12),sc(-1,mul(mul(q11,d2),inv_d1))))),sc(1/(4*d*d),q11))
    e1=add(t1,sc(-1,T1)); e2=add(t2,sc(-1,T2),sc(-1,mul(t1,T1)))
    c1=sc(Fr(1,2) if isinstance(d,Fr) else .5,e1)
    A2=add(sc(Fr(1,2) if isinstance(d,Fr) else .5,e2),sc(Fr(-1,8) if isinstance(d,Fr) else -.125,mul(e1,e1)))
    return c1,g1,A2
def averages(rho,a,kmin,kmax):
    """<Sigma^k> over cos theta"""
    A=rho*rho+a*a; I={0:1.}
    I[-1]=math.atan2(a,rho)/(a*rho) if a else 1/rho**2
    for k in range(1,-kmin): I[-k-1]=(1/A**k+(2*k-1)*I[-k])/(2*k*rho*rho)
    for k in range(1,kmax+1): I[k]=(A**k+2*k*rho*rho*I[k-1])/(2*k+1)
    return I
def avg(p,I): return math.fsum(v*I[k] for k,v in p.items())
def closed(a,Q):
    d=math.sqrt(1-a*a-Q*Q); rho=1-d
    if d>.5: rho=(a*a+Q*Q)/(1+d)
    c1,h1,A2=coeffs(rho,a*a)
    ks=[k for p in (c1,h1,A2) for k in p]
    I=averages(rho,a,min(ks),max(max(ks),1))
    C1,H1,AA=avg(c1,I),avg(h1,I),avg(A2,I)
    return dict(d=d,rho=rho,c1=C1,h1=H1,c2=AA-C1*C1/2)
def gauss(n):
    xs=[];ws=[]
    for i in range(n):
        x=math.cos(math.pi*(i+.75)/(n+.5))
        for _ in range(100):
            p0,p1=1.,x
            for k in range(2,n+1): p0,p1=p1,((2*k-1)*x*p1-(k-1)*p0)/k
            dp=n*(x*p1-p0)/(x*x-1); dx=p1/dp; x-=dx
            if abs(dx)<1e-16: break
        xs.append(x);ws.append(2/((1-x*x)*dp*dp))
    return xs[::-1],ws[::-1]
def solve(M,b):
    n=len(b);M=[r[:]+[v] for r,v in zip(M,b)]
    for i in range(n):
        p=max(range(i,n),key=lambda k:abs(M[k][i])); M[i],M[p]=M[p],M[i]; Mi=M[i]; iv=1/Mi[i]
        for k in range(i+1,n):
            f=M[k][i]*iv
            if f:
                Mk=M[k]
                for j in range(i+1,n+1): Mk[j]-=f*Mi[j]
    x=[0.]*n
    for i in range(n-1,-1,-1): x[i]=(M[i][n]-sum(M[i][j]*x[j] for j in range(i+1,n)))/M[i][i]
    return x
class Grid:
    """half grid of m points for even functions of c; c=sinh(k y)/sinh(k)"""
    def __init__(s,m,k):
        n=2*m; y,w=gauss(n); lam=[]
        for i in range(n):
            lam.append((-1)**i*math.sqrt((1-y[i]**2)*w[i]))
        D=[[0.]*n for _ in range(n)]
        for i in range(n):
            for j in range(n):
                if i!=j: D[i][j]=lam[j]/lam[i]/(y[i]-y[j])
            D[i][i]=-math.fsum(D[i])
        c=[math.sinh(k*t)/math.sinh(k) for t in y]; J=[k*math.cosh(k*t)/math.sinh(k) for t in y]
        s.m=m; s.c=c[m:]; s.w=[J[i]*w[i] for i in range(m,n)]   # int_0^1 dc
        s.De=[[(D[i][j]+D[i][n-1-j])/J[i] for j in range(m,n)] for i in range(m,n)]
        s.Do=[[(D[i][j]-D[i][n-1-j])/J[i] for j in range(m,n)] for i in range(m,n)]
        s.q=[1-v*v for v in s.c]
def mv(M,v): return [sum(a*b for a,b in zip(r,v)) for r in M]
def cmc(g,a,Q,phi,R):
    """slice of constant K=-phi by Newton; returns R, <sqrt G>"""
    m=g.m; e=a*a+Q*Q; last=1.
    for it in range(60):
        dR=mv(g.De,R); S=[r*r+a*a*c*c for r,c in zip(R,g.c)]; D=[2*r-r*r-e for r in R]
        U=[D[i]-g.q[i]*dR[i]**2 for i in range(m)]; rt=[math.sqrt(S[i]*U[i]) for i in range(m)]
        GR=[2*R[i]*U[i]+S[i]*2*(1-R[i]) for i in range(m)]
        P=[S[i]*g.q[i]*dR[i]/rt[i] for i in range(m)]; dP=mv(g.Do,P)
        res=[GR[i]/(2*rt[i])+dP[i]-phi*S[i] for i in range(m)]
        # Jacobian
        M=[[0.]*m for _ in range(m)]
        Gp=[-2*S[i]*g.q[i]*dR[i] for i in range(m)]
        dPdR=[2*R[i]*g.q[i]*dR[i]/rt[i]-P[i]*GR[i]/(2*rt[i]**2) for i in range(m)]
        dPdp=[S[i]*g.q[i]/rt[i]-P[i]*Gp[i]/(2*rt[i]**2) for i in range(m)]
        t1=[(2*U[i]+4*R[i]*(1-R[i])*2-2*S[i])/(2*rt[i])-GR[i]**2/(4*rt[i]**3)-2*R[i]*phi for i in range(m)]
        t2=[-4*R[i]*g.q[i]*dR[i]/(2*rt[i])-GR[i]*Gp[i]/(4*rt[i]**3) for i in range(m)]
        for i in range(m):
            Mi=M[i];De=g.De[i];Do=g.Do[i]
            for j in range(m): Mi[j]=t2[i]*De[j]+Do[j]*dPdR[j]
            for k in range(m):
                f=Do[k]*dPdp[k]; Dk=g.De[k]
                for j in range(m): Mi[j]+=f*Dk[j]
            Mi[i]+=t1[i]
        dx=solve(M,[-v for v in res])
        lam=1.; rm=1-math.sqrt(1-e); rp=2-rm
        for i in range(m):
            if dx[i]<0: lam=min(lam,.6*(R[i]-rm)/-dx[i])
            if dx[i]>0: lam=min(lam,.6*(rp-R[i])/dx[i])
        for _ in range(60):
            T=[r+lam*v for r,v in zip(R,dx)]; dT=mv(g.De,T)
            if min(2*r-r*r-e-q*p*p for r,q,p in zip(T,g.q,dT))>0: break
            lam*=.6
        R=T
        e2=max(abs(v)/(r-rm) for v,r in zip(dx,R))
        if e2<1e-13 or (e2<1e-8 and e2>.3*last): break
        last=e2
    dR=mv(g.De,R)
    V=math.fsum(w*math.sqrt((r*r+a*a*c*c)*(2*r-r*r-e-q*p*p)) for w,r,c,q,p in zip(g.w,R,g.c,g.q,dR))
    return R,V,it
