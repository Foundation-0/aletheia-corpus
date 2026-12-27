"""multi-start hybrid search with corrected objective + barrier. args: list of (nc,mask,seed,kmax,dcs,Lmax)"""
from e6 import *
def ms(a):
    nc,mask,seed,kmax,dcs,Lmax,cap=a; t0=time.time(); out='q%d_%s_s%d_k%g_d%g'%(nc,mask,seed,kmax,dcs)
    try:
        rng=np.random.default_rng(100+seed); p,x=start(nc,seed=seed,r=.5+.12*rng.random()); 
        p.o.update(kmax=kmax,dcs=.28,Lmax=1e9); x,f=p.lm(x,300,verbose=0,tmax=3,tol=1e-3); p.o.update(dcs=dcs); x,f=p.lm(x,300,verbose=0,tmax=2,tol=1e-3)
        if '1' in mask:
            p.o['plmask']=[c=='1' for c in mask]; p.o['wpl']=3.
            for tol in (.2,.15,.1,.06,.03,.01): p.o['pltol']=tol; x,f=p.lm(x,400,verbose=0,tmax=1.2,tol=1e-3)
            p.o['pltol']=0.; p.o['wpl']=20.
        L0=max(p.info['L'])
        if L0>Lmax:
            for s in (.33,.66): p.o['Lmax']=L0+(Lmax-L0)*s; x,f=p.lm(x,300,verbose=0,tmax=1.5,tol=1e-3)
        p.o['Lmax']=Lmax; x,f=p.lm(x,4000,verbose=0,tmax=cap-(time.time()-t0),tol=3e-6); save(out,p,x,f=f); return f,report(out,p,x,f,t0)+' Lk=%s'%np.round(p.info['L'],2).tolist()
    except Exception as e: return 9e9,repr((a,e))
def runms(J,n=6):
    R=[]
    with Pool(n) as P:
        for f,r in P.imap_unordered(ms,J,chunksize=1): R.append((f,r))
    for f,r in sorted(R): print(r,flush=True)
if __name__=='__main__':
    runms([(2,'10',s,3.5,.35,8.,19.) for s in range(1,13)]+[(3,'110',s,3.5,.35,7.,19.) for s in range(1,7)])
