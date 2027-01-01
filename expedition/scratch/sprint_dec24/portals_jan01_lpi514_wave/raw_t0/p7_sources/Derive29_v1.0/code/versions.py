"""How many numbers are put in?  chi^2 of the measured numbers for 7, 5, 3, 2 and 1 number (Table 2 of the article, version 0.2).
7: delta, 1/alpha_U, k, m0, v_R, v, Lambda ; 5: coupling and twist from the lengths ; 3: m0 and v_R from the rules ; 2: Lambda from the twist ; 1: v from the clock (vclock.py)"""
from fit import *; from scipy.optimize import minimize
R0=9.7892; L0=lengths(R0); base=predict(R0); x0=base['z']['x']
def c(r,**kw):
    try: return chi2(predict(r,**kw))[0]
    except Exception as e: return 1e4
def nm(f,x,st,n=400):
    s=[x]+[[a+(st[j] if i==j else 0) for j,a in enumerate(x)] for i in range(len(x))]; return minimize(f,x,method='Nelder-Mead',options=dict(initial_simplex=s,xatol=2e-4,fatol=.005,maxfev=n))
def rho2(r): return (math.log(lengths(r)['rho']/D.RHO[0])/(D.RHO[1]/D.RHO[0]))**2
if __name__=='__main__':
    t=nm(lambda q:c(q[0])+rho2(q[0]),[R0],[.002]); print('two (delta, v), 23 data: %.1f for 22 at r = %.4f'%(t.fun,t.x[0]),flush=True)
    th=nm(lambda q:c(q[0]),[R0],[.01]); h=.01; cc=[c(th.x[0]+q) for q in(-h,0,h)]; print('three (delta, v, Lambda), 22 data: %.1f for 21 at r = %.4f +- %.4f'%(th.fun,th.x[0],h/math.sqrt((cc[0]+cc[2]-2*cc[1])/2)),flush=True)
    f=nm(lambda q:c(q[0],m0=L0['m0']*math.exp(q[1]),x=q[2]),[th.x[0],0.,x0],[.01,.05,.05]); a=f.x; print('five: %.1f for 19: r %.4f m0/vR %.3f log vR %.3f'%(f.fun,a[0],a[2],math.log10(L0['m0']*math.exp(a[1])/a[2])),flush=True)
    s=nm(lambda q:c(q[0],aUi=q[1],k=L0['k']*(1+q[2]/100),m0=L0['m0']*math.exp(q[3]),x=q[4]),[a[0],L0['aUi'],0.,a[1],a[2]],[.01,.1,.2,.05,.05],700); a=s.x; print('seven: %.1f for 17: r %.4f 1/alpha_U %.3f k %.4e (from r: %.4e, %.3f) m0/vR %.3f log vR %.3f ; %d steps'%(s.fun,a[0],a[1],L0['k']*(1+a[2]/100),lengths(a[0])['k'],lengths(a[0])['aUi'],a[4],math.log10(L0['m0']*math.exp(a[3])/a[4]),s.nfev),flush=True)
    for nme,r,K in(('new K, 60 degrees',R60,Kof(R60)),('six statements and the seventh',RSTAR,Kold(RSTAR))): X=chi2(predict(r,K=K))[0]; print('%-32s r %.5f : %.1f for 22 ; dark energy %.3f meV (with it %.1f)'%(nme,r,X,lengths(r)['rho'],X+rho2(r)))
    print('old K at 9.7892 (version 0.1): %.1f'%c(R0,K=Kold(R0)))
