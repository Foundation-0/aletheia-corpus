"""Why could 1/delta^2 be a count?  Four small calculations.
1  balance: a line with one unit of tension and N quanta of motion, E = l + N/l, rests at l = sqrt(N) ; three axes with (N,1), (1,1), (1,N): lengths (sqrt N, 1, 1/sqrt N), also if the directions are free
2  counts of 96: one quantum for each state, or the turns m = 2, 1, 0 of three waves ; equal for three families only
3  overlap: a sharp place and a sharp wave among N states overlap by 1/sqrt(N) ; two random states by the same in the mean square
4  short forms with whole numbers only, against data at v_R"""
import numpy as np, math
from scipy.optimize import minimize
def energy(p,N):      # G = A A^T ; quanta of motion cost sqrt(w G^-1 w), windings sqrt(n G n) ; one unit of each along every axis of G
    A=p[:9].reshape(3,3); G=A@A.T; e=np.linalg.eigvalsh(G); n=p[9:12]/np.linalg.norm(p[9:12]); w=p[12:15]/np.linalg.norm(p[12:15])
    if e[0]<1e-9: return 1e9
    return np.sqrt(e).sum()+(1/np.sqrt(e)).sum()+(N-1)*(math.sqrt(n@G@n)+math.sqrt(w@np.linalg.solve(G,w)))
if __name__=='__main__':
    rng=np.random.default_rng(3); print('1 balance')
    for N in(4,20,96):
        R=[]
        for t in range(12):
            x=np.r_[(np.eye(3)+.4*rng.normal(size=(3,3))).ravel(),rng.normal(size=6)]
            for _ in range(6): q=minimize(energy,x,args=(N,),method='BFGS',options=dict(gtol=1e-9,maxiter=4000)); x=q.x
            R.append((q.fun,x))
        f,x=min(R,key=lambda z:z[0]); A=x[:9].reshape(3,3); l=np.sqrt(np.linalg.eigvalsh(A@A.T)); n=x[9:12]/np.linalg.norm(x[9:12]); w=x[12:15]/np.linalg.norm(x[12:15]); print('   N = %2d: lowest E %.6f (4 sqrt N + 2 = %.6f), lengths %s, wanted (%.5f, 1, %.5f), n.w = %.1e ; best of 12 starts'%(N,f,4*math.sqrt(N)+2,np.round(l,5),1/math.sqrt(N),math.sqrt(N),abs(n@w)))
    print('2 counts'); print('   families: states / turns: '+' ; '.join('%d: %d / %d'%(n,32*n,32*n*(n-1)//2) for n in(1,2,3,4,5)))
    N=96; F=np.exp(2j*math.pi*np.outer(np.arange(N),np.arange(N))/N)/math.sqrt(N); a=rng.normal(size=(4000,N))+1j*rng.normal(size=(4000,N)); b=rng.normal(size=(4000,N))+1j*rng.normal(size=(4000,N)); o=abs((a.conj()*b).sum(1))**2/(abs(a)**2).sum(1)/(abs(b)**2).sum(1)
    print('3 overlap of a place and a wave: %.5f to %.5f, 1/sqrt(96) = %.5f ; random states, mean square %.5f, 1/96 = %.5f'%(abs(F).min(),abs(F).max(),1/math.sqrt(96),o.mean(),1/96))
    import io,contextlib
    with contextlib.redirect_stdout(io.StringIO()): from fit import *; from fast import env,IX; import running as RN
    E=env(math.sqrt(96)); y=np.exp(E['ly']); er=lambda n,m=None: math.sqrt(E['C'][IX[n],IX[n]]+(0 if m is None else E['C'][IX[m],IX[m]]-2*E['C'][IX[n],IX[m]])); print('4 short forms, whole numbers only ; measured at v_R (error of the data)')
    T=[('m_t/v',.5,y[IX['t']],er('t')),('m_t/m_c = 96^(5/4)',96**1.25,y[IX['t']]/y[IX['c']],er('t','c')),('m_c/m_u = sqrt3 96^(5/4)',3**.5*96**1.25,y[IX['c']]/y[IX['u']],er('c','u')),('v/m_mu = 384^(5/4)',384**1.25,1/y[IX['mu']],er('mu')),('m_tau/m_mu = sqrt(288)',288**.5,y[IX['tau']]/y[IX['mu']],er('tau','mu')),('m_mu/m_e = 384^(5/4)/8',384**1.25/8,y[IX['mu']]/y[IX['e']],er('mu','e')),('m_b/m_mu = 12',12.,y[IX['b']]/y[IX['mu']],er('b','mu')),('m_mu/m_s = 4',4.,y[IX['mu']]/y[IX['s']],er('mu','s')),('m_d/m_e = 8/3',8/3,y[IX['d']]/y[IX['e']],er('d','e'))]
    for n,a,b,e in T: print('   %-26s %.4g  measured %.4g(%.2g) ; ratio %.3f'%(n,a,b,b*e,a/b))
    d=1/math.sqrt(96); print('   tan(2 theta_C) = 4/9 (1 + 1/sqrt 96) = %.4f (.488(2)) ; sin theta_13 = 4/3 (1/sqrt 96 + 1/96) = %.4f (.150(2)) ; 1/alpha_U = 97/4 + 1/384 = %.4f ; muon %.2f MeV against %.2f'%(4/9*(1+d),4/3*d*(1+d),97/4+1/384,VF*1e3/384**1.25,y[IX['mu']]*VF*1e3))
