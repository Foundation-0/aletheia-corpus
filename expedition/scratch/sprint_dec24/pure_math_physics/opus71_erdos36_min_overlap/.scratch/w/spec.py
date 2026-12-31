import sys
from ref import *
def duals(F,delta=1e-4,margin=2e-4):
    N=len(F);h=2/N;r=Mall(F);m=r.max();act=np.where(r>m-margin)[0];idx=np.arange(N);G=1-F
    A=np.zeros((len(act),N))
    for a,k in enumerate(act):
        ks=k if k<N else k-2*N
        i=idx+ks;ok=(i>=0)&(i<N);A[a,ok]+=G[i[ok]]
        i=idx-ks;ok=(i>=0)&(i<N);A[a,ok]-=F[i[ok]]
    A*=h
    res=linprog(np.r_[np.zeros(N),1],A_ub=np.c_[A,-np.ones(len(act))],b_ub=-r[act],A_eq=np.r_[np.ones(N),0][None],b_eq=[0],bounds=[(max(-delta,-a),min(delta,1-a)) for a in F]+[(None,None)],method="highs")
    l=-res.ineqlin.marginals;return act,l/l.sum(),res.fun-m
if __name__=="__main__":
  for fn in sys.argv[1:]:
    F=np.load(fn);N=len(F)
    act,l,pr=duals(F);k=np.where(act<N,act,act-2*N);X=k*2/N
    print(fn,N,Mall(F).max(),"pred",pr,"nactive",(l>1e-9).sum())
    out=[(m,round(float((l*np.cos(np.pi*m*X/2)).sum()),4)) for m in range(1,61)]
    print("pos:",[o for o in out if o[1]>0]);print("neg:",[o for o in out if o[1]<=0][:24])
    print("active |x| range",abs(X[l>1e-6]).max(),abs(X[l>1e-6]).min(),"skew",(l*X).sum())
