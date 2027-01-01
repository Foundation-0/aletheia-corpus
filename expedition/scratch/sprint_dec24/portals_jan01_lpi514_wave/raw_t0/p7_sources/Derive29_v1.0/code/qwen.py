"""Points of Qwen's review of 1.0-rc1, checked.
1 three orthonormal polynomials of degree <= 2: l * sum psi(l)^2 <= 1 + 3 + 5 = 9, exact (Christoffel-Darboux)   2 T H_Lambda from the electron's clock and Eq. (10), exact   3 spread of gamma if K moves by 15 per cent
4 is a line of half a turn its own opposite? every class of Q8 (biaxial) and of Z2 (uniaxial) holds its inverses   5 short forms at v_R   6 G in Eq. (10)"""
from fast import *
import itertools
from numpy.polynomial import legendre as Lg
if __name__=='__main__':
    rng=np.random.default_rng(0); x,w=Lg.leggauss(40); x=(x+1)/2; w=w/2; best_=0
    for t in range(300):
        a=rng.uniform(0,.9); X=x*(1+a)-a; F=rng.normal(size=(3,3))@np.array([X**0,X,X*X]); G=(F*w*(1+a))@F.T; L_=np.linalg.inv(np.linalg.cholesky(G)); C=np.linalg.lstsq(np.array([X**0,X,X*X]).T,(L_@F).T,rcond=None)[0].T; best_=max(best_,(C.sum(1)**2).sum())
    a=0.; X=x; G=(np.array([X**0,X,X*X])*w)@np.array([X**0,X,X*X]).T; L_=np.linalg.inv(np.linalg.cholesky(G)); print('1 largest sum of squares at the end: random %.4f ; line from 0 to 1: %.6f = 1 + 3 + 5'%(best_,((L_@np.ones(3))**2).sum()))
    al=1/137.035999; me,mp=.51099895e-3,.93827209; GN=1/(8*PI*MPL**2); rho=GN*(me*mp)**3/(4*al); H=math.sqrt(rho/3)/MPL; T=al/(GN*me*mp)/me
    print('2 T H_Lambda = %.5f, sqrt(2 pi alpha m_p/3 m_e) = %.5f'%(T*H,math.sqrt(2*PI*al*mp/3/me))); print('6 Eq. (10) with G = 1/8 pi M_Pl^2: %.3f meV ; with G = 1/M_Pl^2 (reduced): %.2f meV'%(rho**.25*1e12,(8*PI)**.25*rho**.25*1e12))
    r=9.7892; E=env(r); x0=simple5(r); g=[]
    for t in range(4000):
        try: g.append(out(r,K5(x0*rng.uniform(.85,1.15,5)),E)['V'][3])
        except Exception: pass
    g=np.array(g); print('3 gamma for 4000 matrices with numbers moved by up to 15 %%: %.1f +- %.1f, all between %.1f and %.1f'%(g.mean(),g.std(),g.min(),g.max()))
    q={'1':np.eye(2),'i':np.array([[1j,0],[0,-1j]]),'j':np.array([[0,1],[-1,0]]),'k':np.array([[0,1j],[1j,0]])}; El=[s*m for m in q.values() for s in(1,-1)]; ix=lambda m:next(n for n,e in enumerate(El) if np.allclose(e,m)); cl={frozenset(ix(h@e@np.linalg.inv(h)) for h in El) for e in El}
    print('4 Q8: %d classes, every one holds its inverses: %s'%(len(cl),all(frozenset(ix(np.linalg.inv(El[n])) for n in c)==c for c in cl)))
    P=out(r,Kof(r),E); d=1/r; m=dict(zip(RN.NM,P['m'])); print('5 at v_R: m_b = %.2f GeV (short form %.2f), |V_cb| = %.4f, |V_ub| = %.5f (short form %.5f)'%(m['b']*VF,3**.5/8*d**1.5*VF,P['V'][1]*E['fV'],P['V'][2]*E['fV'],4*d**3))
