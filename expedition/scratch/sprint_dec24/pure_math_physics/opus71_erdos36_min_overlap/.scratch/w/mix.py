"""mixture value: min over prob. distributions on f (N-step) of max_x E M_f(x); optional moment pinning. column generation"""
from ref import *
N=int(sys.argv[1]);T=float(sys.argv[2]);pin=sys.argv[3]=="pin";seed=int(sys.argv[4])
rng=np.random.default_rng(seed);x=(np.arange(N)+.5)/N*2-1;h=2/N
C=np.array([h*np.cos(np.pi*x),h*np.sin(np.pi*x),h*x]);tgt=np.array([.39,0,0])
def Q(F,w):  # <w,M_F>, grad
    L=2*N;a=rfft(F,L);g=rfft(1-F,L);W=rfft(w)
    r=irfft(np.conj(a)*g,L)*h
    return r@w, irfft(np.conj(W)*g-W*a,L)[:N]*h
def proj_lin(gr,F):
    # Frank-Wolfe vertex: min gr.f over box, mass (and pinned moments) via LP
    if not pin:
        o=np.argsort(gr);v=np.zeros(N);v[o[:N//2]]=1;return v
    res=linprog(gr,A_eq=np.r_[np.ones((1,N)),C/1.],b_eq=np.r_[N/2,tgt],bounds=(0,1),method="highs");return res.x
def localmin(F,w,it=60):
    v,gr=Q(F,w)
    for _ in range(it):
        V=proj_lin(gr,F);d=V-F
        if gr@d>-1e-10:break
        q=Q(F+d,w)[0]-v-gr@d;s=1. if q<=0 else min(1.,-(gr@d)/(2*q))
        F=F+s*d;v,gr=Q(F,w)
    return F,v
def rnd():
    F=.5+sum(rng.normal()*np.cos(np.pi*j*x+rng.uniform(0,6.3))*.4 for j in rng.integers(1,20,3))
    F=np.clip(F,0,1)
    if pin:
        r=linprog(np.r_[np.zeros(N),np.ones(N)],A_ub=np.block([[np.eye(N),-np.eye(N)],[-np.eye(N),-np.eye(N)]]),b_ub=np.r_[F,-F],A_eq=np.c_[np.r_[np.ones((1,N)),C],np.zeros((4,N))],b_eq=np.r_[N/2,tgt],bounds=(0,1),method="highs");return r.x[:N]
    return fix(F)
cols=[rnd() for _ in range(3)];t0=time.time();lb=0
while time.time()-t0<T:
    A=np.array([Mall(F) for F in cols]).T
    k=len(cols);keep=A.max(1)>.2
    res=linprog(np.r_[np.zeros(k),1],A_ub=np.c_[A[keep],-np.ones(keep.sum())],b_ub=np.zeros(keep.sum()),A_eq=np.r_[np.ones(k),0][None],b_eq=[1],bounds=[(0,None)]*k+[(None,None)],method="highs")
    w=np.zeros(2*N);w[keep]=-res.ineqlin.marginals;val=res.fun;lam=res.x[:k]
    new=[]
    for s in range(6):
        F=rnd() if s<3 or rng.random()<.3 else cols[int(rng.choice(k,p=np.maximum(lam,0)/np.maximum(lam,0).sum()))]
        F,v=localmin(F,w)
        if v<val-1e-7:new.append((v,F))
    if not new:
        if time.time()-t0>T*.6:break
        continue
    cols=[c for c,l in zip(cols,lam) if l>1e-12 or rng.random()<.5]+[F for v,F in sorted(new,key=lambda z:z[0])[:4]]
print("pin" if pin else "free",N,"mixture value",val,"support",(lam>1e-9).sum(),"best col",min(v for v,_ in new) if new else val,round(time.time()-t0,1))
np.savez("mix_%s_%d.npz"%(sys.argv[3],N),cols=np.array([c for c,l in zip(cols+[None]*0,lam) if l>1e-9]) if len(cols)==len(lam) else np.array(cols),val=val)
