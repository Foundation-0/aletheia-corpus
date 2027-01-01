"""Waves on a line under a twist (proposal of Astra, calculated anew): if the twist of rate w gives them the mass m = g w, their zero-point energy changes the pressure by a logarithm of the wanted form.
Two dimensions, sharp cut L in the Euclidean momentum:  P(m) - P(0) = -s/2 int d^2p/(2 pi)^2 ln(1 + m^2/p^2) = s m^2 [ln(m^2/L^2) - 1]/(8 pi) for m << L ; four dimensions: m^2 L^2 and m^4 ln m^2.
So P = M^2 w^2 [1 + 2k ln(w/M) - k] needs s g^2 = 8 pi k M^2 and L/g = M. With g = k (what a spinor sees of the twist) and L = the mass of the heavy vectors, L/g = sqrt(2) g_U M and the factor in front of the dark energy is 2 g_U^2 = 8 pi alpha_U."""
import io,contextlib
with contextlib.redirect_stdout(io.StringIO()): from eon import *
from scipy.integrate import quad
if __name__=='__main__':
    for m in(1e-2,1e-3): I=-quad(lambda p:p*math.log1p(m*m/p/p),0,1,limit=400,points=[m])[0]/(4*PI); print('mass %.0e of the cut: integral %.6e, closed form %.6e, ratio %.5f'%(m,I,m*m*(math.log(m*m)-1)/(8*PI),I/(m*m*(math.log(m*m)-1)/(8*PI))))
    z=lengths(R0); gU=math.sqrt(4*PI/z['aUi']); M=.5*gU/R0**2; print('L/g over the Planck mass: %.4f = sqrt2 g_U = %.4f ; factor 2 g_U^2 = 8 pi alpha_U = %.4f'%(M/z['k'],math.sqrt(2)*gU,8*PI/z['aUi']))
    C=8*PI/z['aUi']; r=rgap(2.24,C); dr=abs(rgap(2.26,C)-rgap(2.22,C))/2; print('with this factor the dark energy gives 1/delta = %.4f(%.0f), 1/delta^2 = %.3f(%.0f) ; v = %.0f GeV ; chi2 of the other 22: %.1f'%(r,1e4*dr,r*r,1e3*2*r*dr,vof(r,C),X22(r)))
    print('other cuts (Astra): proper time %.2f ; stiffness M^2 held at the cut itself %.2f'%(C*math.exp(-.5772156649),C/2)); k=z['k']; x=3*k; print('mass of the waves: %.3f H_Lambda, smaller than the curvature of space'%math.sqrt(x))
    x1=3/k; from scipy.special import digamma as dg; a1=complex(.5,math.sqrt(x1-.25)); f1=math.log(x1)-2*dg(a1).real; print('whole twist, cut at the Planck mass: factor 1 ; mass of the waves %.1f H_Lambda, on a sphere the factor changes by %.1e'%(math.sqrt(x1),math.exp(f1)-1))
    # the same waves on a sphere of the curvature H^2 (eigenvalues l(l+1) H^2, 2l+1 each): what comes on top of ln(L^2/m^2) in the derivative
    from scipy.special import digamma; a_=.5-math.sqrt(.25-x); f=math.log(x)-digamma(a_)-digamma(1-a_); n=np.arange(0,4000001.); S=((2*n+1)/(n*(n+1)+x)); L2=(n[-1]+1)**2; d=S.sum()-math.log(L2/x); d1=S[1:].sum()-math.log(L2/x)
    print('on a sphere: %.3f (formula %.3f) ; without the constant wave %.3f ; then the factor in front is %.4f and 1/delta^2 = %.2f'%(d,f,d1,C*math.exp(d1),rgap(2.24,C*math.exp(d1))**2))
