"""Three lengths from two equal fluxes (proposal of Astra, checked anew).  G: symmetric 3 x 3, eigenvalues = squared lengths.  Energy tr(A G + B G^-1) with A = 1 + q^2 n n^T, B = 1 + q^2 w w^T, directions n and w free.
Minimum: n and w at right angles, lengths 1/delta, 1, delta with delta^-4 = 1 + q^2.  Then q from the data, and q = 96.
Also: two turned states of spin 1 with the boost exp(pi/3) against K + 1/2."""
import io,contextlib
with contextlib.redirect_stdout(io.StringIO()): from eon import *
from scipy.optimize import minimize
def energy(p,q):
    L=np.zeros((3,3)); L[np.tril_indices(3)]=p[:6]; L[np.diag_indices(3)]=np.exp(np.diag(L)); G=L@L.T; n=p[6:9]/np.linalg.norm(p[6:9]); w=p[9:12]/np.linalg.norm(p[9:12]); I=np.eye(3)
    return np.trace((I+q*q*np.outer(n,n))@G)+np.trace((I+q*q*np.outer(w,w))@np.linalg.inv(G)),G,n,w
if __name__=='__main__':
    rng=np.random.default_rng(3)
    for q in(1.,3.,8.):
        B=min((minimize(lambda p:energy(p,q)[0],rng.normal(size=12)*.5,method='BFGS',options=dict(gtol=1e-10,maxiter=4000)) for _ in range(6)),key=lambda m:m.fun); E_,G,n,w=energy(B.x,q); l=np.sqrt(np.linalg.eigvalsh(G)); d=(1+q*q)**-.25
        print('q = %.0f: lengths %s (expected %.5f 1 %.5f) ; product %.6f ; n.w = %.1e ; energy %.6f (expected %.6f)'%(q,np.round(l,5),d,1/d,l.prod(),abs(n@w),E_,2+4*math.sqrt(1+q*q)))
    Q=lambda r:math.sqrt(r**4-1); print('from the other 22 numbers, 1/delta = 9.794(8): q = %.2f(%.0f) ; from the dark energy with factor 1: %.2f'%(Q(9.794),100*(Q(9.802)-Q(9.786))/2,Q(9.7892))); print('   distance to the next whole number %.2f ; by chance as close: %.2f'%(abs(Q(9.794)-96),2*abs(Q(9.794)-96)))
    R=(1+96**2)**.25; C=(2.24/rho4(R))**4; print('q = 96: 1/delta = %.4f ; chi2 of the other 22 %.1f ; dark energy %.2f meV, factor wanted %.2f'%(R,X22(R),rho4(R),C)); print('   with that factor: v = %.0f GeV'%vof(R,C))
    P_=1-3/R0; b=math.exp(math.pi/3); za,zb=math.sqrt(P_/b),math.sqrt(P_*b); h=3/math.sqrt(2)*math.sqrt(P_)*math.cosh(math.pi/6); t=(1+1/R0)/2; V=lambda z:np.array([1,h*math.sqrt(2)*z,z*z]); a,c=V(za),V(zb); n2=(1+R0+9/8)/(1+t*t); a=a/a[1]*math.sqrt(n2); c=c/c[1]*t*math.sqrt(n2); Ks=np.outer(a,a)+np.outer(c,c)-.5*np.eye(3)
    P2=out(R0,Ks); print('two turned states of spin 1 with a boost: distance from K + 1/2 %.3f %% ; chi2 of 23 %.1f (Eq. 6: %.1f) ; sin^2 %s'%(100*np.linalg.norm(Ks-Kof(R0))/np.linalg.norm(Kof(R0)+.5*np.eye(3)),sum(parts(R0,P2).values()),X22(R0),np.round(P2['p'],4)))
