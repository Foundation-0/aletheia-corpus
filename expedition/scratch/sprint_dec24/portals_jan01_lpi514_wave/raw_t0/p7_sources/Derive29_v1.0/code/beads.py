"""The factor C in rho = C k exp(-1/k) M_Pl^4 if the logarithm comes from waves on a line (Sec. 8).
A wave with the mass mu on a line has the zero-point energy per length const + mu^2/(8 pi) [ln(L^2/mu^2) + 1]; then C = (L w/(mu M_Pl))^2. L depends on how the line ends at short distance.
1 L for a line of beads (spacing a, neighbours joined by springs), for a smooth line with the same range of wave numbers, and for two soft cuts, by direct integration   2 C for each   3 what 1/delta^2 the measured dark energy asks for with each C"""
import numpy as np, math
from scipy.integrate import quad
from scipy.optimize import brentq
PI=math.pi
def E(mu,disp,pmax): return 2*quad(lambda p:.5*math.sqrt(mu*mu+disp(p)**2)/(2*PI),0,pmax,limit=4000,points=[mu,10*mu,100*mu],epsabs=1e-15,epsrel=1e-13)[0]
def Lof(f):     # from the derivative with respect to mu^2: dE/dmu^2 = ln(L^2/mu^2)/(8 pi)
    mu=1e-5; return mu*math.exp(4*PI*f(mu))
def dE(mu,disp,pmax): return 2*quad(lambda p:.25/math.sqrt(mu*mu+disp(p)**2)/(2*PI),0,pmax,limit=4000,points=[mu,10*mu,100*mu,1e3*mu],epsabs=1e-15,epsrel=1e-13)[0]
MPL=2.435323e18*1e12     # meV
def rho4(N,C): k=1/(math.sqrt(8)*N); return (C*k*math.exp(-1/k))**.25*MPL
def Nof(C,r4=2.24): return brentq(lambda N:rho4(N,C)-r4,80,120)
if __name__=='__main__':
    a=1.; bead=Lof(lambda m:dE(m,lambda p:2/a*math.sin(p*a/2),PI/a)); smooth=Lof(lambda m:dE(m,lambda p:p,PI/a)); print('1 scale L of the logarithm times the spacing a: beads %.4f (exactly 8), smooth line with the same wave numbers %.4f (2 pi)'%(bead,smooth))
    mu=.01; f=lambda m:E(m,lambda p:2/a*math.sin(p*a/2),PI/a)-E(0.,lambda p:2/a*math.sin(p*a/2),PI/a) if m>0 else 0
    e0=quad(lambda p:math.sin(p/2)*2/(2*PI),0,PI)[0]; e1=E(mu,lambda p:2*math.sin(p/2),PI); print('   energy of the beads at mu = 0.01: %.8e, formula %.8e'%(e1-e0,mu**2/(8*PI)*(math.log(64/mu**2)+1)))
    soft=Lof(lambda m:2*quad(lambda p:.25/math.sqrt(m*m+p*p)*math.exp(-p*p)/(2*PI),0,8,limit=4000,points=[m,10*m,100*m,1e3*m],epsrel=1e-12)[0]); prop=math.exp(-.5772156649/2); print('   soft cuts at 1: exp(-p^2) %.4f, shortest proper time %.4f'%(soft,prop))
    nn=[Lof(lambda m:dE(m,lambda p:math.sqrt((4*math.sin(p/2)**2+4*r*math.sin(p)**2)/(1+4*r)),PI)) for r in(0.,.01,.05)]; print('   next neighbours with 1 and 5 per cent of the strength: C grows by the factors %.4f and %.4f (1 + 4 r = 1.04, 1.20)'%((nn[1]/nn[0])**2,(nn[2]/nn[0])**2))
    rows=[('beads, one per full Planck wavelength 2 pi/M',(8/(2*PI))**2),('smooth line with the same wave numbers',1.),('sharp cut at the Planck mass',4.),('beads, one per Planck length',64.),('soft cut exp(-p^2/M^2)',soft**2),('shortest proper time 1/M^2',prop**2),('spinor, cut at the heavy vectors (Sec. 7)',1.04)]
    print('2, 3 factor C, and 1/delta^2 from the dark energy 2.24(2) meV:')
    for n,C in rows: N=Nof(C); print('   %-46s C = %7.4f   1/delta^2 = %.3f(%.0f)'%(n,C,N,1e3*abs(Nof(C,2.26)-Nof(C,2.22))/2))
    print('   needed for 96: C = %.3f (%.3f to %.3f) ; (4/pi)^2 = %.4f ; the other 22 numbers ask for 95.92(16)'%(*[brentq(lambda C:rho4(96,C)-x,.1,10) for x in(2.24,2.22,2.26)],(4/PI)**2)); print('   with 96 and (4/pi)^2: %.4f meV'%rho4(96,(4/PI)**2))
