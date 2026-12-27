from lab import *
from multiprocessing import Pool
def job(a):
    kind,seed,kmax,dcs=a; tag='H%s_s%d_k%g_d%g'%(kind,seed,kmax,dcs); t0=time.time()
    try:
        p,x=start(2,seed=seed,r=.55+.03*(seed%3)); p.o['kmax']=kmax
        for d in (.28,.32,dcs): p.o['dcs']=min(d,dcs); x,f=p.lm(x,400,verbose=0,tmax=3.,tol=1e-4)
        if kind=='B': x,f=p.lm(x,4000,verbose=0,tmax=45-(time.time()-t0),tol=1e-6)
        else:
            p.o['plmask']=[True,False]; p.o['wpl']=3.
            for tol in (.2,.14,.09,.05,.02,0.): p.o['pltol']=tol; p.o['wpl']=3. if tol>0 else 20.; x,f=p.lm(x,400,verbose=0,tmax=2. if tol else 45-(time.time()-t0),tol=1e-4 if tol else 1e-6)
        save(tag,p,x,f=f); return report(tag,p,x,f,t0)
    except Exception as e: return repr((a,e))
if __name__=='__main__':
    J=[('P',0,5.,.35),('P',1,5.,.35),('P',2,5.,.35),('P',0,3.5,.35),('P',1,3.5,.30),('B',0,3.5,.35),('B',1,5.,.4)]
    with Pool(7) as P:
        for r in P.imap_unordered(job,J,chunksize=1): print(r,flush=True)
