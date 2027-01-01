"""Which single change of the quarks' rule does the data ask for?  One factor on the masses of d, s, b (idea: the session of the main paper), on the whole matrix Q, or on its twist part m + (i/2)[m,K] alone.
Also: the nine masses with and without the common error of alpha_s, and Koide's ratio with and without the share of the top's partner in tau_R."""
from fast import *; from scipy.optimize import minimize_scalar; import low
r=9.7892; E=env(r); K=Kof(r); C=E['C']+np.diag([D.TH['mass']]*9)**2; ix=[IX[n] for n in 'dsb']; rho2=(math.log(lengths(r)['rho']/2.24)/(.02/2.24))**2; LEPT=dict(low.LEP,tau=RN.INP['mtau'])
ETA=np.diag([1.5,.5,-.5]); M0=np.diag([2.,1,0]); E3=np.diag([0,0,1.])
def tot(f=1.,how='',shT=None,shQ=None,data=False):
    e=dict(E); e['shT']=E['shT'] if shT is None else shT; e['shQ']=E['shQ'] if shQ is None else shQ
    q,t=(f,f) if how=='Q' else (1.,f) if how=='twist' else (1.,1.)
    P=out(r,K,e,q*(-.5*np.eye(3)+(1+r)*E3)+t*M0,.5*t); P['m']=P['m'].copy()
    if how=='masses': P['m'][ix]*=f
    x=sum(parts(r,P).values())+rho2; return (x,P) if data else x
def best(**k):
    g=minimize_scalar(lambda f:tot(f,**k),bracket=(.99,1.01),tol=1e-7); f0=g.x; h=.002; s=(2/((tot(f0+h,**k)+tot(f0-h,**k)-2*g.fun)/h**2))**.5; return f0,s,g.fun
if __name__=='__main__':
    yl=np.exp(E['ly']); print('as in the article: chi2 %.1f'%tot())
    for nm,k in (('masses of d, s, b',dict(how='masses')),('whole matrix Q',dict(how='Q')),('twist part of Q',dict(how='twist')),('twist part, no shares',dict(how='twist',shT=0.,shQ=0.)),('masses, no shares',dict(how='masses',shT=0.,shQ=0.)),('twist part, no share in tau_R',dict(how='twist',shT=0.))):
        f0,s,x=best(**k); P=tot(f0,data=True,**k)[1]; l=P['m']/yl; V=P['V']; print('one factor on the %-30s %.4f(%.4f) : chi2 %.1f ; then d %+.1f %% s %+.1f %% b %+.1f %% tau %+.1f %% | Vus %.4f Vcb %.4f Vub %.5f gamma %.1f'%(nm,f0,s,x,*[100*(l[IX[n]]-1) for n in('d','s','b','tau')],*V))
    # the twist set at m0, where the top's partner sits, and not at v_R: a mass of coloured lines grows by 2 alpha_s/pi for each e-fold on the way down
    z=scales(r); a0=30.64; b=(11-4-5*2/3)/(2*PI); n=400; L=math.log(z['x']); k0=math.exp(sum(2/PI/(a0+b*(i+.5)/n*L) for i in range(n))*L/n); x0,P=tot(k0,how='twist',data=True); l=P['m']/yl; V=P['V']
    from scipy.stats import chi2 as ch2; print('twist set at m0 = %.2f v_R: factor %.4f from running, no new number : chi2 %.1f for 22 (p = %.2f) ; d %+.1f %% s %+.1f %% b %+.1f %% | Vus %.4f Vcb %.4f Vub %.5f gamma %.1f ; 2 alpha_s/pi at v_R %.4f'%(z['x'],k0,x0,ch2.sf(x0,22),*[100*(l[IX[n]]-1) for n in('d','s','b')],*V,2/PI/a0))
    x0,P=tot(k0,how='Q',data=True); print('the whole of Q set at m0: chi2 %.1f'%x0); x0,P=tot(1/k0,how='masses',data=True); print('all rules of the quarks d, s, b hold at v_R/2.58 instead of v_R: chi2 %.1f'%x0)
    d=np.log(tot(1.,data=True)[1]['m'])-E['ly']; C0=np.diag(np.diag(C)); print('nine masses: one by one %.1f, with the common error of alpha_s %.1f'%(d@np.linalg.solve(C0,d),d@np.linalg.solve(C,d)))
    for nm,k in(('with the share',{}),('without',dict(shT=0.))):
        P=tot(1.,data=True,**k)[1]; m=[P['m'][IX[n]]/yl[IX[n]]*LEPT[n] for n in('e','mu','tau')]; Q=sum(m)/sum(math.sqrt(a) for a in m)**2; print('Koide, masses at rest, %s: %.5f ; e %.5f mu %.3f tau %.1f MeV ; chi2 %.1f'%(nm,Q,*[1e3*a for a in m],tot(1.,**k)))
    m=[LEPT[n] for n in('e','mu','tau')]; S=sum(map(math.sqrt,m)); g=[a/S**2-sum(m)/S**2*math.sqrt(a)/S for a in m]; print('measured %.6f ; 0.5 %% in each mass moves it by %.4f'%(sum(m)/S**2,.005*math.sqrt(sum(x*x for x in g)))); print('fV %.4f (V_cb, V_ub at v_R over those measured), fK %.4f'%(E['fV'],E['fK'])); print('C_F alpha_s/pi at v_R: %.4f'%(4/3/30.64/PI))
    print('masses at v_R over v, from the data:',' '.join('%s %.4g'%(n,math.exp(E['ly'][IX[n]])) for n in('t','b','tau','c','s','mu','u','d','e')))
