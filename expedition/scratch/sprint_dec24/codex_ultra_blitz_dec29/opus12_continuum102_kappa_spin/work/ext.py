import math,sys,json
from pde import *
from cmp import semi
from multiprocessing import Pool
AC=0.9962167745
def garea(g,a,Q,p,R):
    e=a*a+Q*Q; R,_,_=cmc(g,a,Q,p,R); dR=mv(g.De,R)
    return math.fsum(w*math.sqrt(((r*r+a*a)**2+(2*r-r*r-e)*a*a*q)*(1-q*v*v/(2*r-r*r-e))) for w,r,q,v in zip(g.w,R,g.q,dR)),R
def job(t):
    a,Ec,m=t; P=closed(a,0.); r=bounce(a,0.,Ec,m,1.6,3e-12); g=Grid(m,1.6); A0=P['rho']**2+a*a; R=[(3+math.sqrt(9-8*a*a))/4-.05*a*a*math.sqrt(1-a*a)]*m
    # GR minimum of area over the slices
    best=None
    for j in range(1,400):
        p=.25*1.02**j-.25; A,R=garea(g,a,0.,p,R); u=math.log(A/A0)
        if best is None or u<best[0]: best=(u,p)
    c2,c1=P['c2'],P['c1']
    return t,r['lnA'],r['phi'],r['ham'],r['n'],best,(18*c2)**(1/3)/6*Ec**(-2/3),c1,c2
if __name__=="__main__":
    J=[(.999,Ec,16) for Ec in(1e3,1e4,1e5,1e6)]+[(AC,Ec,16) for Ec in(1e4,1e5,1e6,1e7)]
    with Pool(4) as p:
        for t,u,phi,ham,n,b,s,c1,c2 in p.imap(job,J):
            print("a=%.7f Ec=%.0e: ln(Amin/A-)=%.5e phi=%.2f ham=%.0e n=%d | GR min %.5e at phi=%.2f, + phi^2/9Ec = %.5e | E^(-2/3) law %.5e | c1=%.3g c2=%.3g"%(t[0],t[1],u,phi,ham,n,b[0],b[1],b[0]+b[1]**2/9/t[1],s,c1,c2),flush=True)
