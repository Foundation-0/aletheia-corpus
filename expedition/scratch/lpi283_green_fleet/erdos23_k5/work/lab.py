from lift2 import *
from threadpoolctl import threadpool_limits
from scipy.linalg import qr
def indep(F,tol=1e-9):
    G=F/np.maximum(np.abs(F).max(0),1e-300);_,R,piv=qr(G,mode='economic',pivoting=True);d=np.abs(np.diag(R));return F[:,sorted(piv[:int((d>tol*d[0]).sum())])]
def freecols(l,f,stat=True,ms=None):
    F=np.array([l.cutcol(b,chi_rule(l,b),2,f) for b in l.types]).T
    if stat:
        for m in (ms or [l.n-1]):F=np.hstack([F,l.stat(m,f)[0]])
    return indep(F)
def kerR(l,f):
    """for e=2 blocks: the chi cost functional (1/2 mono - f) annihilates every conditional flag vector"""
    Rs=[]
    for b,(s,e,t,m) in enumerate(l.info):
        if e!=2 or not l.lb:Rs.append(None);continue
        v=np.zeros(m)
        for i,c in enumerate(l.flags[b]):
            base=l.nc
            hc=c%base # colour between ext points is the last digit (i up to j-1, last i = other ext)
            rest=c//base**(2*s+1);l2=rest&1;l1=(rest>>1)&1
            v[i]=.5*(hc==1 and l1==l2)-f
        # orthonormal complement
        q,_=np.linalg.qr(np.column_stack([v,np.eye(m)]));Rs.append(q[:,1:m])
    return Rs
if __name__=='__main__':
    n,k,nc=map(int,sys.argv[1:4])
    with threadpool_limits(4):
        l=Lift(n,nc,forb(k,nc),lb=1);c=2*k+1;col=lambda d:2 if d==0 else (d if d<nc else 0)
        cnt=l.cycle_ids(c,col);ps=cnt/cnt.sum()
        for fi in map(float,sys.argv[4:]):
            t0=time.time();F=freecols(l,1/fi);Rs=kerR(l,1/fi)
            r=run(l,1/fi,verb=False,free=F,Rs=Rs,rounds=15);print('n%d k%d nc%d'%(n,k,nc),fi,'t=%.3e'%r['t'],'cuts',len(r['cuts']),'free',F.shape[1],'it',r['it'],'pi %.0e di %.0e mu %.0e'%(r['pi'],r['di'],r['mu']),'gmax %.1e'%abs(r['g']).max(),'%.1fs'%(time.time()-t0),flush=True)
