import math
from asym import closed,Grid,cmc,mv
def c1(a,Q): return closed(a,Q)['c1']
for Q in (0,.1,.2,.3,.4,.5,.6,.8):
    amax=math.sqrt(1-Q*Q); lo,hi=amax*.3,amax*(1-1e-12)
    if c1(hi,Q)>0: print("Q=%.1f no sign change; c1(ext)=%.4g"%(Q,c1(hi,Q))); continue
    for _ in range(200):
        m=(lo+hi)/2
        if c1(m,Q)>0: lo=m
        else: hi=m
    P=closed(lo,Q); print("Q=%.1f a_c=%.10f a_c/amax=%.8f d=%.6f c2=%.6g h/d=%.4g"%(Q,lo,lo/amax,P['d'],P['c2'],P['h1']/P['d']))
for a in (.9,.95,.98,.99,.995,.999): P=closed(a,0.); print(a,{k:round(v,6) for k,v in P.items()})
# GR area along the CMC foliation at a=.99
def area(g,a,Q,R):
    e=a*a+Q*Q; dR=mv(g.De,R)
    return math.fsum(w*math.sqrt(((r*r+a*a)**2+(2*r-r*r-e)*a*a*q)*(1-q*v*v/(2*r-r*r-e))) for w,r,q,v in zip(g.w,R,g.q,dR))
for a in (.9,.98,.99,.995):
    P=closed(a,0.); g=Grid(20,1.7); R=[(3+math.sqrt(9-8*a*a))/4-.05*a*a*math.sqrt(1-a*a)]*20; A0=P['rho']**2+a*a; s=[]
    for j in range(0,60):
        p=.5*1.12**j-.5
        R,_,_=cmc(g,a,0.,p,R)
        if j%5==0: s.append("%.1f:%.3e"%(p,math.log(area(g,a,0.,R)/A0)))
    print("a=",a,"phi:ln(A_GR/A-)"," ".join(s))
