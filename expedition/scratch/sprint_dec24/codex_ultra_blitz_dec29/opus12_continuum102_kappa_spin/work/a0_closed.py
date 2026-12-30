"""partial fractions of the a=0 integrand G(r)dr = -phi^2 V dphi, symmetric in r-,r+ : exact rationals"""
from fractions import Fraction as F
def pmul(a,b):
    r=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]+=x*y
    return r
def padd(a,b,s=1):
    n=max(len(a),len(b)); return [(a[i] if i<len(a) else F(0))+s*(b[i] if i<len(b) else F(0)) for i in range(n)]
def num(q):   # q=Q^2 ; G = -N/(r^6 D^2)
    P=[-q,F(3),F(-2)]; D=[-q,F(2),F(-1)]; dP=[F(3),F(-4)]; r=[F(0),F(1)]
    t=padd(padd(pmul(pmul(r,dP),D),pmul(P,D),-2),pmul(pmul(r,P),[F(1),F(-1)]),-1)
    return [-x for x in pmul(pmul(P,P),t)],D
def e(q):
    N,D=num(q); D2=pmul(D,D); s=[]            # series N/D2 at r=0 to r^5
    for k in range(6):
        v=(N[k] if k<len(N) else F(0))-sum(D2[j]*s[k-j] for j in range(1,k+1) if j<len(D2)); s.append(v/D2[0])
    return [s[6-k] for k in range(1,7)]        # coefficient of r^-k, k=1..6
def ends(rho):
    q=rho*(2-rho); d=1-rho; N,D=num(q); ev=lambda p,x:sum(c*x**i for i,c in enumerate(p)); dN=[i*c for i,c in enumerate(N)][1:]
    out=[]
    for x,o in ((rho,2-rho),(2-rho,rho)):       # G = M/(r-x)^2, M=N/(r^6 (r-o)^2)
        M=ev(N,x)/(x**6*(x-o)**2); L=ev(dN,x)/ev(N,x)-6/x-2/(x-o); out+= [M,M*L]
    return out   # g2,g1 at r-, then at r+
if __name__=="__main__":
    for q in (F(1,4),F(9,25),F(1,2),F(3,4)): print(q,[str(x) for x in e(q)])
    for rho in (F(1,5),F(1,2),F(1,3)):
        d=1-rho;R=2-rho; g=ends(rho); print(rho,[str(x) for x in g],"g2/(d^2/rho^3)=",g[0]/(d*d/rho**3),"g1/(h1/2)=",g[1]/(d*(3*d-1)/(4*rho**3)), "R:",g[2]/(d*d/R**3),g[3]/(d*(3*d+1)/R**3))
