from lift2 import *
from threadpoolctl import threadpool_limits
# usage: n k nc finv...
n,k,nc=map(int,sys.argv[1:4])
def freecols(l,f,m=None,stat=True):
    F=[l.cutcol(b,chi_rule(l,b),2,f) for b in l.types]
    F=np.array(F).T
    if stat:
        A,_=l.stat(m or l.n-1,f);F=np.hstack([F,A])
    # keep independent columns
    q,r=np.linalg.qr(F/np.maximum(np.abs(F).max(0),1e-300));d=np.abs(np.diag(r));
    from scipy.linalg import qr
    Q,Rr,piv=qr(F/np.maximum(np.abs(F).max(0),1e-300),mode='economic',pivoting=True);d=np.abs(np.diag(Rr));rk=int((d>1e-9*d[0]).sum())
    return F[:,sorted(piv[:rk])]
if __name__=='__main__':
    with threadpool_limits(4):
        l=Lift(n,nc,forb(k,nc),lb=1)
        for fi in map(float,sys.argv[4:]):
            t0=time.time();F=freecols(l,1/fi)
            r=run(l,1/fi,verb=False,free=F,rounds=15);print('n%d k%d nc%d'%(n,k,nc),fi,'t=%.3e'%r['t'],'cuts',len(r['cuts']),'free',F.shape[1],'it',r['it'],'pi %.0e di %.0e'%(r['pi'],r['di']),'%.1fs'%(time.time()-t0),flush=True)
