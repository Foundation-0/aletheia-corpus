# supporting numbers for the text: share of c2 from the equatorial band, sign-flip locus with spin
import math
from asym import *
for a,Q in ((.6,0.),(.3,0.),(.9,0.)):
    P=closed(a,Q); r=P['rho']; c1d,_,A2=coeffs(r,a*a); xs,ws=gauss(400)
    f=lambda c: sum(v*(r*r+a*a*c*c)**k for k,v in A2.items())
    tot=sum(w*f(x) for x,w in zip(xs,ws))/2
    band=min(1,r/a); inn=band*sum(w*f(x*band) for x,w in zip(xs,ws))/2
    print(a,Q,"A2 total",tot,P['c2']+P['c1']**2/2,"share |cos|<r/a=%.3f: %.4f"%(band,inn/tot),"c2/(6c1^2)=%.3f"%(P['c2']/6/P['c1']**2), "r-crit phi^2=d/r^3=%.4g"%(P['d']/r**3))
def flip(a):
    lo,hi=.05,math.sqrt(1-a*a)*.999999
    f=lambda Q: closed(a,Q)['h1']
    # S>0 between two roots? scan
    out=[];p=None
    n=4000
    for i in range(1,n):
        Q=math.sqrt(1-a*a)*i/n; v=f(Q)
        if p is not None and p[1]*v<0:
            l,h=p[0],Q
            for _ in range(80):
                m=(l+h)/2
                if f(l)*f(m)<=0: h=m
                else: l=m
            out.append(round(l,7))
        p=(Q,v)
    return out
for a in (0.0,.01,.1,.2,.3,.4,.5,.6,.7,.8,.9): print("S=0 at a=%.2f: Q="%a,flip(a))
