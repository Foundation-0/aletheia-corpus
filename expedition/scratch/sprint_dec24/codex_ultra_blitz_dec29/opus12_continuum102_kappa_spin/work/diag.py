import sys,math
from pde import *
a,Q,X,m,k=map(float,sys.argv[1:6]); m=int(m); P=closed(a,Q); Ec=X*P['c1']; g=Grid(m,k); F=Flow(g,a,Q,Ec); Y=initial(g,a,Q)
z=0;H=.02;nx=0.5
def leg(v):
    # spectral decay proxy: ratio of last to max of even-Chebyshev-like coefs through discrete projection
    n=2*m; y,w=gauss(n); f=v[::-1]+v; out=[]
    for l in range(0,n,2):
        s=0
        for t,u,q in zip(y,w,f):
            p0,p1=1.,t
            for j in range(2,l+1): p0,p1=p1,((2*j-1)*t*p1-(j-1)*p0)/j
            s+=u*q*(p1 if l else 1.)
        out.append(abs(s)*(l+.5))
    M=max(out); return "%.0e/%.0e"%(out[len(out)//2]/M,max(out[-2:])/M)
from asym import gauss
res=[]
while z<math.asinh((9*Ec*P['c1'])**.25):
    h=min(H,nx-z); Y1,e=gbs(F,z,Y,h)
    if e>1e-11 and h>1e-3: H=h*max(.3,.8*(1e-11/e)**(1/13)); continue
    Y=Y1; z+=h
    if h==H: H*=min(2,.85*(1e-11/max(e,1e-16))**(1/13))
    if abs(z-nx)<1e-12:
        N=None; mu=Y[7]
        res.append("phi=%8.2f ham=%.1e mu:%s s2:%s b:%s mu0/mu1=%.3g"%(math.sinh(z),F.ham(math.sinh(z),Y),leg(mu),leg(Y[6]),leg(Y[4]),mu[0]/mu[-1])); nx+=.5
print(sys.argv[1:],*res,sep="\n",flush=True)
