import os
os.environ.setdefault("OMP_NUM_THREADS","1"); os.environ.setdefault("OPENBLAS_NUM_THREADS","1")
import numpy as np, sys, time
sys.path.insert(0,os.path.dirname(__file__))
from laver import laver
n=int(sys.argv[1]); r=int(sys.argv[2]); trials=int(sys.argv[3]); seed=int(sys.argv[4]) if len(sys.argv)>4 else 0
N=1<<n; L=laver(n)
T=np.zeros((N,N,N))
for p in range(N):
    for q in range(N): T[p,q,L[p+1][q+1]-1]=1
rng=np.random.default_rng(seed)
I=np.eye(N)
def unpack(x): return x[:N*r].reshape(N,r),x[N*r:2*N*r].reshape(N,r),x[2*N*r:].reshape(N,r)
def F(x):
    A,B,C=unpack(x); return (np.einsum('ir,jr,kr->ijk',A,B,C)-T).ravel()
def J(x):
    A,B,C=unpack(x)
    BC=np.einsum('jr,kr->jkr',B,C); AC=np.einsum('ir,kr->ikr',A,C); AB=np.einsum('ir,jr->ijr',A,B)
    JA=np.einsum('jkr,il->ijklr',BC,I).reshape(N**3,N*r)
    JB=np.einsum('ikr,jl->ijklr',AC,I).reshape(N**3,N*r)
    JC=np.einsum('ijr,kl->ijklr',AB,I).reshape(N**3,N*r)
    return np.hstack([JA,JB,JC])
def lm(x,iters=1500,lam=1e-1,reg=1e-9):
    f=F(x); cost=f@f
    for it in range(iters):
        Jm=J(x); g=Jm.T@f+reg*x; H=Jm.T@Jm
        for _ in range(40):
            dx=np.linalg.solve(H+(lam+reg)*np.eye(len(x)),-g)
            fn=F(x+dx); cn=fn@fn
            if cn<cost: x=x+dx; f=fn; cost=cn; lam=max(lam/3,1e-12); break
            lam*=4
        else: break
        if cost<1e-26: break
    return cost,x
res=[]
for t in range(trials):
    t0=time.time()
    x=rng.standard_normal(3*N*r)
    c,x=lm(x)
    A,B,C=unpack(x)
    res.append(c)
    print(t,"cost %.3e maxentry %.2e time %.1f"%(c,np.abs(x).max(),time.time()-t0),flush=True)
    if c<1e-20: np.save(os.path.join(os.path.dirname(__file__),"sol_n%d_r%d_s%d_t%d.npy"%(n,r,seed,t)),x)
print("min",min(res))
