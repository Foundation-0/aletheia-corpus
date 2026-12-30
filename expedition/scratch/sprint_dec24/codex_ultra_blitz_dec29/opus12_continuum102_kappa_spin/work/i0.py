"""I0 = lim int_0^phi phi^2 v dphi - d phi^2/2 - h ln phi, v=<sqrt h> on slices of constant K in Kerr-Newman"""
import math,sys
from multiprocessing import Pool
from asym import *
def I0(a,Q,m,k,ng,fac=1.):
    P=closed(a,Q); d,rho,h1=P['d'],P['rho'],P['h1']; g=Grid(m,k); X,W=gauss(ng); X=[(x+1)/2 for x in X]; W=[w/2 for w in W]
    Phi=fac*max(12.,6*math.sqrt(d/(2*rho**3))); zm=math.asinh(Phi); n=max(4,int(zm/1.0)+1); R=[(3+math.sqrt(9-8*(Q*Q+a*a)))/4-.05*a*a*math.sqrt(1-a*a-Q*Q)]*m; I=[]; its=0
    for p in range(n):
        for x,w in zip(X,W):
            z=(p+x)*zm/n; phi=math.sinh(z); R,V,it=cmc(g,a,Q,phi,R); its=max(its,it); I.append(w*zm/n*math.cosh(z)*phi*phi*V)
    I.append(-d*Phi**2/2-h1*math.log(Phi))
    # tail: phi^2 v - d phi - h/phi = y^3 (t0+t1 y^2+...), y=1/phi, fitted on y in [.45,1]/Phi
    ts=[.45+.55*(1-math.cos(math.pi*(j+.5)/6))/2 for j in range(6)][::-1]; val=[]
    for t in ts:
        y=t/Phi; phi=1/y; R,V,it=cmc(g,a,Q,phi,R); its=max(its,it); val.append((phi*phi*V-d*phi-h1*y)/y**3)
    co=solve([[t**(2*j) for j in range(6)] for t in ts],val)
    I+= [c/Phi**2/(2*j+2) for j,c in enumerate(co)]
    return math.fsum(I),its,P
def full(P,I0):
    c1,d,h=P['c1'],P['d'],P['h1']; return h/(12*d*c1), -1/8+P['c2']/(6*c1*c1)+h/(6*d*c1)*(1+math.log(3*c1))+I0/(3*d*c1)
def job(t):
    I,its,P=I0(*t); return t,I,its,P,full(P,I)
KG={.001:(.5,12),.3:(3.8,26),.6:(2.5,22),.9:(1.7,18),.1:(.5,12),.5:(1.8,20)}
if __name__=="__main__":
    pts=[(.001,.5),(.3,0.),(.6,0.),(.9,0.),(.3,.5),(.6,.5),(.1,.9),(.3,.7),(.5,.5),(.9,.2)]; J=[]
    for a,Q in pts:
        k,m=KG[a]
        if (a,Q) in((.3,.5),(.3,.7)): k,m=1.6,18
        J+=[(a,Q,m,k,12,1.),(a,Q,m+8,k*1.15,16,1.4)]
    with Pool(6) as p:
        for t,I,its,P,(S,C) in p.imap(job,J): print("a=%g Q=%g m=%d c1=%.8g h/d=%.8g c2=%.8g I0=%.11g it=%d S=%.8f C=%.9f"%(*t[:3],P['c1'],P['h1']/P['d'],P['c2'],I,its,S,C),flush=True)
