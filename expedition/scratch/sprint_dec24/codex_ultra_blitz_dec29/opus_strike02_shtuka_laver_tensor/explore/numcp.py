import numpy as np, sys
sys.path.insert(0,'explore')
from laver import laver
n=int(sys.argv[1]); r=int(sys.argv[2]); trials=int(sys.argv[3]); seed=int(sys.argv[4]) if len(sys.argv)>4 else 0
N=1<<n; L=laver(n)
T=np.zeros((N,N,N))
for p in range(N):
    for q in range(N): T[p,q,L[p+1][q+1]-1]=1
rng=np.random.default_rng(seed)
def resid(A,B,C): return np.einsum('ir,jr,kr->ijk',A,B,C)-T
def lm(A,B,C,iters=3000,lam=1e-2):
    x=np.concatenate([A.ravel(),B.ravel(),C.ravel()])
    def unpack(x): return x[:N*r].reshape(N,r),x[N*r:2*N*r].reshape(N,r),x[2*N*r:].reshape(N,r)
    def F(x):
        A,B,C=unpack(x); return resid(A,B,C).ravel()
    def J(x):
        A,B,C=unpack(x)
        JA=np.einsum('jr,kr,il->ijklr',B,C,np.eye(N)).reshape(N**3,N*r)
        JB=np.einsum('ir,kr,jl->ijklr',A,C,np.eye(N)).reshape(N**3,N*r)
        JC=np.einsum('ir,jr,kl->ijklr',A,B,np.eye(N)).reshape(N**3,N*r)
        return np.hstack([JA,JB,JC])
    f=F(x); cost=f@f
    for it in range(iters):
        Jm=J(x); g=Jm.T@f; H=Jm.T@Jm
        while True:
            dx=np.linalg.solve(H+lam*np.eye(len(x)),-g)
            fn=F(x+dx); cn=fn@fn
            if cn<cost:
                x=x+dx; f=fn; cost=cn; lam=max(lam/3,1e-12); break
            lam*=4
            if lam>1e10: return cost,unpack(x)
        if cost<1e-24: break
    return cost,unpack(x)
best=[]
for t in range(trials):
    A,B,C=(rng.standard_normal((N,r)) for _ in range(3))
    c,(A,B,C)=lm(A,B,C)
    nrm=max(np.abs(A).max(),np.abs(B).max(),np.abs(C).max())
    best.append(c)
    print(t,"cost %.3e maxentry %.2e"%(c,nrm),flush=True)
print("min",min(best))
