import numpy as np, time, sys, pickle
from nae2 import nae2
def solve(rc,zs,nfp,eta,b2c,iota=None,well=None,K=8,n=61,it=60,kap=None,verbose=0,weights=1.):
    """min-norm Gauss-Newton for B20(phi)=const, optional iota target and d2V<=well"""
    rc=np.pad(np.array(rc,float),(0,K+1-len(rc))); zs=np.pad(np.array(zs,float),(0,K+1-len(zs)))
    x=np.concatenate([rc[1:],zs[1:],[eta,b2c]]); sc=np.concatenate([np.array([4.**-(k-1) for k in range(1,K+1)])]*2+[[1,1]])
    def F(x):
        a=nae2(np.append(1,x[:K]),np.append(0,x[K:2*K]),nfp,x[-2],x[-1],n); h=np.fft.rfft(a['B20'])/n; r=list(2*np.real(h[1:K+3]))     # cosine harmonics
        if iota is not None: r.append(a['iota']-iota)
        if well is not None: r.append((a['d2V']-well)/40)
        return np.array(r),a
    r,a=F(x)
    for j in range(it):
        J=np.empty((len(r),len(x)))
        for m in range(len(x)):
            h=1e-6*sc[m]; xp=x.copy(); xp[m]+=h; J[:,m]=(F(xp)[0]-r)/h*sc[m]
        dx=np.linalg.lstsq(J,-r,rcond=1e-9)[0]*sc; t=1.
        while t>1e-3:
            try: rn,an=F(x+t*dx)
            except Exception: rn=np.array([9.])
            if np.linalg.norm(rn)<np.linalg.norm(r)*(1-.1*t) and an['kap'].min()>.02: break
            t/=2
        else: break
        x=x+t*dx; r,a=rn,an
        if verbose: print(j,'|r|=%.2e B20var=%.2e iota=%.5f kmax=%.3f d2V=%.2f'%(np.linalg.norm(r),a['B20var'],a['iota'],a['kap'].max(),a['d2V']))
        if np.linalg.norm(r)<1e-11: break
    return x,a
if __name__=='__main__':
    t0=time.time()
    for w in (None,-10.):
        x,a=solve([1,.173,.0168,.00101],[0,-.159,-.0165,-.000985],2,.632,-.158,iota=.42,well=w,K=9,verbose=0)
        print('FLAT well',w,'B20var=%.3e iota=%.10f eta=%.4f b2c=%.4f kmax=%.3f kmin=%.3f taumax=%.3f d2V=%.3f minLgB=%.3f 1/kmax=%.3f'%(a['B20var'],a['iota'],x[-2],x[-1],a['kap'].max(),a['kap'].min(),abs(a['tau']).max(),a['d2V'],a['LgB'].min(),1/a['kap'].max()),'%.0fs'%(time.time()-t0)); print(np.round(x,7).tolist())
        pickle.dump(x,open('flat_%s.pkl'%w,'wb'))
