"""Which data fix the five numbers of K, and what is then a prediction?  e, mu, tau, theta12, theta13 fix them (five equations, five unknowns); theta23, the ratio of the two splittings and everything about quarks follow.  Asked for by the review of 1.0-rc1 (half circles on page 1)."""
from fast import *
from scipy.optimize import fsolve
r=9.7892; E=env(r); x0=simple5(r); NMS=('m_e','m_mu','m_tau','s12','s13')
dat=np.array([E['ly'][IX['e']],E['ly'][IX['mu']],E['ly'][IX['tau']],math.log(D.NU['s12'][0]),math.log(D.NU['s13'][0])])
err=np.array([.006,.006,.006,D.NU['s12'][1]/D.NU['s12'][0],D.NU['s13'][1]/D.NU['s13'][0]])
def f(x): P=out(r,K5(x)); return np.array([math.log(P['m'][IX['e']]),math.log(P['m'][IX['mu']]),math.log(P['m'][IX['tau']]),math.log(P['p'][0]),math.log(P['p'][1])])
def rest(x):
    P=out(r,K5(x)); w=P['w']; L=lambda n:P['m'][IX[n]]/math.exp(E['ly'][IX[n]]); return np.array([P['p'][2],(w[1]**2-w[0]**2)/(w[2]**2-w[0]**2),*P['V'],L('b'),L('s'),L('d')])
if __name__=='__main__':
    x=fsolve(lambda x:f(x)-dat,x0,xtol=1e-12); J=np.array([(f(x+h)-f(x-h))/(2*abs(h).max()) for h in np.diag(np.abs(x)*1e-4)]).T; Ji=np.linalg.inv(J); Cx=Ji@np.diag(err**2)@Ji.T
    print('five numbers from e, mu, tau, theta12, theta13:',' '.join('%s %.3f(%.3f)'%(n,a,b) for n,a,b in zip(('W','H','c1','c3','s2'),x,np.sqrt(np.diag(Cx))))); print('simple numbers:                                ',np.round(x0,3)); print('singular values of the five equations',np.round(np.linalg.svd(J,compute_uv=False),3))
    R=np.array([(rest(x+h)-rest(x-h))/(2*abs(h).max()) for h in np.diag(np.abs(x)*1e-4)]).T; e=np.sqrt(np.diag(R@Cx@R.T)); m=(.480,D.NU['dm21'][0]/D.NU['dm31'][0],*[D.CKM[n][0] for n in('Vus','Vcb','Vub','gamma')],1,1,1)
    for n,a,b,c in zip(('sin2 th23','splittings','Vus','Vcb','Vub','gamma','m_b/meas','m_s/meas','m_d/meas'),rest(x),e,m): print('  %-10s %.4f(%.4f)  measured %.4f'%(n,a,b,c))
