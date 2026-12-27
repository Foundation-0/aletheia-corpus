import sys,math,time; sys.path.insert(0,'deliverable')
import numpy as np, coupled_ccd_solver as S, faulthandler
faulthandler.dump_traceback_later(55,exit=True)
F,V,R=S.F,S.VLI,S.RG
def cert(r,c,op):
    """lithium alone against the undisturbed field psi, at the solved width"""
    N=op.N; a=c['a']; j=r['j']; RT=R*c['T']; fs=RT/F
    psi=(V*c['sigma']/F+S.eta_bv(j,c)+c['R_surf']*j+j*r['x']/c['kappa'])/fs
    fg=S.free_gradient(j,c); we=r['we']
    k1=(we/c['w0'])**(S.NCR+2); k2=c['D']*F/(RT*j*a)*fg*we*op.tlin
    k0=2*c['i0']/j; Rw=c['R_wall']*j/fs
    X=np.exp(r['z'][0][:N]); J=r['jn']/j
    def res(X,J):
        p=c['sigma']+a*fg*(op.P@X); d=0.5*(psi-V*p/RT-Rw*J)
        return np.r_[op.Ihat@J-np.sign(X)*np.abs(X)**S.NCR*k1-k2*X, J-k0*np.sinh(d)],p,d
    for it in range(80):
        Rv,p,d=res(X,J)
        A=np.zeros((2*N,2*N)); h=0.5*k0*np.cosh(d)
        A[:N,:N]=-np.diag(S.NCR*np.abs(X)**(S.NCR-1)*k1+k2); A[:N,N:]=op.Ihat
        A[N:,:N]=h[:,None]*(V/RT*a*fg*op.P); A[N:,N:]=np.eye(N)*(1+h*Rw)
        dz=np.linalg.solve(A,-Rv); st=min(1,0.5*max(1,np.abs(X).max())/np.abs(dz[:N]).max())
        X=X+st*dz[:N]; J=J+st*dz[N:]
        if st==1 and np.abs(dz).max()<1e-10: break
    else: return None
    mh=V*(c['sigma']+a*fg*(op.P@X))/RT
    return (mh/psi).max(), (r['p']*V/RT/mh).max(), J.min()
op=S.ops(); bad=0;n=0;worst=0; w2=0; jm=0
jobs=[(d,se,T,a,sg,h) for d in S.DESIGNS for se in S.ELECTROLYTES for T in (25,60) for a in (0.5,2.,5.,10.,20.) for sg in (5e6,13e6) for h in (1.,10.)]
k,m=int(sys.argv[1]),int(sys.argv[2])
for q in jobs[k::m]:
    d,se,T,a,sg,h=q
    c=S.design(d,se,T,a*1e-6,sg); c['harden'],c['A']=h,S.creep_A(c['T'],h)
    if S.static_K(c)>=c['KIc']: continue
    j,r=S.ccd(c); t=cert(r,c,op); n+=1
    if t is None: print('noconv',q,flush=True); bad+=1; continue
    line=c['sigma']+F/V*(S.eta_bv(r['j'],c)+c['R_surf']*r['j']+r['j']*r['x']/c['kappa'])
    worst=max(worst,t[0]); w2=max(w2,t[1]); jm=min(jm,t[2])
    if t[0]>1: print('cert>1',q,'mhat/psi %.5f p/mhat %.5f p/line %.5f'%(t[0],t[1],(r['p']/line).max()),flush=True); bad+=1
print(k,'cases',n,'bad',bad,'max mhat/psi %.6f max p/mhat %.6f min J %.2e'%(worst,w2,jm))
