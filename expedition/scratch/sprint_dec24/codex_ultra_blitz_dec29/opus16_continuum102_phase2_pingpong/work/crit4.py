from crit2 import *
from crit1 import c1d,c2d,D
from decimal import Decimal
def point(lam,Ec,Qr):   # solve c1(a,d)=lam c2^(2/3) Ec^(-1/3) along a^2+Q^2=1-d^2 with fixed Q
    lo,hi=D('1e-6'),D('0.3'); Qr=D(Qr)
    for _ in range(120):
        d=(lo+hi)/2; a=(1-d*d-Qr*Qr).sqrt(); f=float(c1d(a,d))-lam*float(c2d(a,d))**(2/3)*Ec**(-1/3)
        if f<0: lo=d
        else: hi=d
    return float(a),float(c1d(a,d)),float(c2d(a,d))
if sys.argv[1]=='cross':
    lam,Ec=float(sys.argv[2]),float(sys.argv[3]); a,c1,c2=point(lam,Ec,sys.argv[4]); Q=float(sys.argv[4])
    g=np.exp(np.linspace(-1.5,8,40001)); F=lam/g+1/g**2+g/9; i=np.argmin(F); f,u,R,I=bounce(a,Q,Ec,48,math.sqrt(g[i]*(c2*Ec)**(1/3)),1e-11)
    print('lam=%g Q=%g Ec=%g a=%.9f c1=%.4e phi*=%.3f scaled u=%.5f F=%.5f ham %.0e'%(lam,Q,Ec,a,c1,f,u*Ec**(2/3)/c2**(1/3),F[i],diag(I,R.t,R.Y)['ham']))
else:   # GR minimum of the slice area and approach in 1/Ec
    a,Q=float(sys.argv[2]),float(sys.argv[3]); r=1-math.sqrt(1-a*a-Q*Q); A0=math.log(r*r+a*a); I=Interior(64,a,Q,0.); R=Run(I,1e-11,remap=False); R.cfl=1.; last=0; ph=np.exp(np.linspace(math.log(2),math.log(60),70)); u=[]
    for x in ph: R.go('gr',last,x); last=x; u.append(lnarea(I,R.Y)-A0)
    i=int(np.argmin(u)); co=np.polyfit(np.log(ph[i-3:i+4]/ph[i]),u[i-3:i+4],6); g=np.linspace(-.1,.1,20001); v=np.polyval(co,g); k=v.argmin(); um,pm=v[k],ph[i]*math.exp(g[k]); d=math.sqrt(1-a*a-Q*Q)
    c1,c2=float(c1d(D(a),1-D(1-d))),float(c2d(D(a),D(d))); s='GR a=%g Q=%g c1=%.5e c2=%.5f min %.6e at phi=%.3f; -c1^2/4c2=%.4e phi0=%.3f; u*phi^4 at 60: %.4f'%(a,Q,c1,c2,um,pm,-c1*c1/4/c2,math.sqrt(-2*c2/c1) if c1<0 else 0,u[-1]*ph[-1]**4)
    for Ec in (1e5,1e6,1e7,1e8): f,uu,R,I=bounce(a,Q,Ec,48,pm,1e-11); s+=' | %g: u=%.5e (u-min)Ec=%.3f'%(Ec,uu,(uu-um)*Ec)
    print(s)
