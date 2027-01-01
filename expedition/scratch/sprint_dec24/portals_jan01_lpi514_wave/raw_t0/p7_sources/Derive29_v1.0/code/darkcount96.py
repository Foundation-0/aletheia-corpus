"""The ratio of the two sums (8 in the article) if 1/delta^2 = 96 is taken: k free, everything else from the rules."""
from darkcount import *
use(1); r=96**.5
q=lambda kf:F.chi2(F.predict(r,k=kf*r**-2/8**.5))[0]
m=minimize_scalar(q,bracket=(.998,1.002),tol=1e-5); h=.002; e=math.sqrt(2/((q(m.x+h)+q(m.x-h)-2*m.fun)/h**2)); R=8/m.x**2; eR=2*R*e/m.x
print('1/delta^2 = 96, k free: k = %.4f(%.0f) delta^2/sqrt 8, chi2 %.2f (%.2f at the rule) ; ratio of the sums %.3f(%.0f), dark tens %.2f(%.0f)'%(m.x,1e4*e,m.fun,q(1.),R,1e3*eR,6*(R-47/6),100*6*eR))
for n in(0,1,2): kf=math.sqrt(8/(47/6+n/6)); print('   %d dark tens in the sum: factor %.4f, chi2 %.1f'%(n,kf,q(kf)))
