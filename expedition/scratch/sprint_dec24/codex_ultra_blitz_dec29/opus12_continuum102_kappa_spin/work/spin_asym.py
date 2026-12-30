import math,sys
from multiprocessing import Pool
from asym import *
def job(t):
    a,Q,m,k,ng=t
    P=closed(a,Q); d,rho,h1=P['d'],P['rho'],P['h1']; g=Grid(m,k)
    X,W=gauss(ng); X=[(x+1)/2 for x in X]; W=[w/2 for w in W]
    R=[(3+math.sqrt(9-8*(Q*Q+a*a)))/4-.05*a*a]*m
    # panels in z=asinh(phi) up to Phi, then y=1/phi
    PhiS=max(30.,3*math.sqrt(d/(2*rho*rho)/rho)); zm=math.asinh(PhiS); np=max(4,int(zm/1.2)+1)
    I=0.; its=0
    for p in range(np):
        for x,w in zip(X,W):
            z=(p+x)*zm/np; phi=math.sinh(z); R,V,it=cmc(g,a,Q,phi,R); its=max(its,it); I+=w*zm/np*math.cosh(z)*phi*phi*V
    I-=d*PhiS**2/2+h1*math.log(PhiS); tail=0.
    for x,w in zip(X[::-1],W[::-1]):
        y=x/PhiS; phi=1/y; R=[rho+(r-rho)*1. for r in R]; R,V,it=cmc(g,a,Q,phi,R); its=max(its,it); tail+=w/PhiS*(phi*phi*V-d*phi-h1*y)/y**2
    I0=I+tail; c1=P['c1']
    S=h1/(12*d*c1); C=-1/8+P['c2']/(6*c1*c1)+h1/(6*d*c1)*(1+math.log(3*c1))+I0/(3*d*c1)
    return a,Q,m,P,I0,S,C,its
if __name__=="__main__":
    pts=[(.001,.5),(.3,0.),(.6,0.),(.9,0.),(.3,.5),(.6,.5)]
    jobs=[(a,Q,m,k,ng) for a,Q in pts for m,k,ng in ((14,2.5 if a<.5 else 1.5,10),(20,2.5 if a<.5 else 1.5,14))]
    with Pool(12) as p:
        for r in p.imap(job,jobs):
            P=r[3]; print("a=%g Q=%g m=%d c1=%.6g h1/d=%.6g c2=%.6g I0=%.9g S=%.6f C=%.8f it=%d"%(r[0],r[1],r[2],P['c1'],P['h1']/P['d'],P['c2'],r[4],r[5],r[6],r[7]))
