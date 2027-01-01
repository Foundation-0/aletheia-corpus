"""Which rule is in trouble with the data of 2026?  One rule at a time is set free (and the step), the rest holds."""
from fit import *; from scipy.optimize import minimize
Z=scales(RSTAR); EX=extra(Z); L=math.log10(Z['vR']); Y9,C9=RN.withcov(L,**EX); _,O=RN.measured(L,True,**EX); CC=C9+np.diag([D.TH['mass']]*9)**2; CI=np.linalg.inv(CC)
def fam(r,p):
    """p: dict of changes; names K11 K22 K33 K12 K13 K23 (factors), D1 D2 D3 (added), c (factor of i/2), k (factor)"""
    K=Kof(r).copy(); g=lambda n:p.get(n,0.)
    for n,(i,j) in dict(K11=(0,0),K22=(1,1),K33=(2,2),K12=(0,1),K13=(0,2),K23=(1,2)).items():
        K[i,j]*=1+g(n); K[j,i]=K[i,j]
    k=r**-2/math.sqrt(8)*(1+g('k')); y2=k/math.sqrt(r); Yy=y2*np.array([1/r,1,r]); Dd=np.diag([1.5+g('D1'),.5+g('D2'),r+.5+g('D3')])
    Ml=-y2*K; Mq=-y2*(Dd+.5j*(1+g('c'))*(nn@K-K@nn)); Yq=Yy*np.array([1+g('Y1'),1+g('Y2'),1+g('Y3')])
    ml,Ul,Nl=light(Ml,Yy); mq,Uq,Nq=light(Mq,Yq)
    A=np.diag([1,1,math.sqrt(1-Z['shQ'])])@Uq@np.diag(mq); u,s,_=np.linalg.svd(A); i=np.argsort(s); mq,Uq=s[i],u[:,i]; Ci=np.diag([1,1,1/math.sqrt(1-Z['shT'])]); H=np.diag(Yy**-2.)+Nl.T@Nl; w,Ul=np.linalg.eigh(Ci@H@Ci); i=np.argsort(-w); ml=w[i]**-.5; Ul=Ul[:,i]; B=(Nl@Ci@Ul)*ml
    return dict(k=k,K=K,ml=ml,Ul=Ul,Nl=Nl,mq=mq,Uq=Uq,B=B)
def chi(r,p,parts=False,data=D):
    F=fam(r,p); u=upq(r); m=np.array([.5,F['mq'][2],F['ml'][2],u[1],F['mq'][1],F['ml'][1],u[0],F['mq'][0],F['ml'][0]]); d=np.log(m/Y9); X=[float(d@CI@d)]
    V=mixing(F['Uq']); q=[(V[0]-D.CKM['Vus'][0])/D.CKM['Vus'][1],(V[1]/O['fV']-D.CKM['Vcb'][0])/D.CKM['Vcb'][1],(V[2]/O['fV']-D.CKM['Vub'][0])/D.CKM['Vub'][1],(V[3]-D.CKM['gamma'][0])/D.CKM['gamma'][1]]
    w,P,mbb,sw,Q=neutrinos(F,u,(Z['f1'],Z['f2'],Z['f3']),Z['vR'],VF,O['fK']); q+=[(P[0]-D.NU['s12'][0])/D.NU['s12'][1],(P[1]-D.NU['s13'][0])/D.NU['s13'][1],s23pull(P[2]) if USE23 else 0.]
    dm=np.array([w[1]**2-w[0]**2,w[2]**2-w[0]**2]); c=np.array([D.NU['dm21'][0],D.NU['dm31'][0]]); e=np.array([D.NU['dm21'][1],D.NU['dm31'][1]])/c; R=np.log(dm/c); Cn=np.diag(e**2)+(2*D.TH['nu'])**2*np.ones((2,2)); X.append(sum(t*t for t in q)); X.append(float(R@np.linalg.solve(Cn,R)))
    return (sum(X),d,q,R,P) if parts else sum(X)
USE23=True
if __name__=='__main__':
    for USE23 in(True,False):
        x0=chi(RSTAR,{}); f=minimize(lambda x:chi(x[0],{}),[RSTAR],method='Nelder-Mead',options=dict(xatol=1e-6,fatol=1e-5)); print('\nwith' if USE23 else '\nwithout','theta23 of NuFIT 7.0 : 18 masses and mixings, r*: %.1f ; r free %.1f at %.4f'%(x0,f.fun,f.x[0]))
        for n in('K11','K22','K33','K12','K13','K23','D1','D2','D3','c','k','Y1','Y2','Y3'):
            g=minimize(lambda x:chi(x[0],{n:x[1]}),[f.x[0],0.],method='Nelder-Mead',options=dict(xatol=1e-6,fatol=1e-5,initial_simplex=[[f.x[0],0],[f.x[0]+.01,0],[f.x[0],.02]])); _,d,q,R,P=chi(g.x[0],{n:g.x[1]},True)
            print('  free %-4s chi2 %.1f  r %.4f  change %+.4f | m_d %+.1f%% m_s %+.1f%% m_e %+.2f%% Vus %+.1f Vcb %+.1f Vub %+.1f g %+.1f s12 %+.1f s13 %+.1f s23 %.3f'%(n,g.fun,g.x[0],g.x[1],100*d[7],100*d[4],100*d[8],*q[:6],P[2]))
