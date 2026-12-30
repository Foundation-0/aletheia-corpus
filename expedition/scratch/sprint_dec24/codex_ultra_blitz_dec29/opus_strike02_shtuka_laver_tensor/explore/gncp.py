import os
os.environ["OMP_NUM_THREADS"]="1"; os.environ["OPENBLAS_NUM_THREADS"]="1"
import numpy as np, sys, time
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from laver import laver
n=int(sys.argv[1]); r=int(sys.argv[2]); trials=int(sys.argv[3]); seed=int(sys.argv[4]); iters=int(sys.argv[5]) if len(sys.argv)>5 else 600
N=1<<n; L=laver(n)
T=np.zeros((N,N,N))
for p in range(N):
    for q in range(N): T[p,q,L[p+1][q+1]-1]=1
rng=np.random.default_rng(seed)
def full(A,B,C): return np.einsum('ir,jr,kr->ijk',A,B,C)
def grad(A,B,C,R):
    return (np.einsum('ijk,jr,kr->ir',R,B,C),np.einsum('ijk,ir,kr->jr',R,A,C),np.einsum('ijk,ir,jr->kr',R,A,B))
def JTJ(A,B,C):
    GA,GB,GC=A.T@A,B.T@B,C.T@C
    I=np.eye(N); m=N*r
    H=np.zeros((3*m,3*m))
    H[:m,:m]=np.kron(I,GB*GC)
    H[m:2*m,m:2*m]=np.kron(I,GA*GC)
    H[2*m:,2*m:]=np.kron(I,GA*GB)
    # off-diagonal: d/dA[i,r] d/dB[j,s]: A[i,s] B[j,r] GC[r,s]
    AB=np.einsum('is,jr,rs->irjs',A,B,GC).reshape(m,m)
    AC=np.einsum('is,kr,rs->irks',A,C,GB).reshape(m,m)
    BC=np.einsum('js,kr,rs->jrks',B,C,GA).reshape(m,m)
    H[:m,m:2*m]=AB; H[m:2*m,:m]=AB.T
    H[:m,2*m:]=AC; H[2*m:,:m]=AC.T
    H[m:2*m,2*m:]=BC; H[2*m:,m:2*m]=BC.T
    return H
for t in range(trials):
    t0=time.time()
    A,B,C=(rng.standard_normal((N,r))*0.5 for _ in range(3))
    R=full(A,B,C)-T; cost=(R*R).sum(); lam=1.0
    for it in range(iters):
        gA,gB,gC=grad(A,B,C,R); g=np.concatenate([gA.ravel(),gB.ravel(),gC.ravel()])
        H=JTJ(A,B,C)
        ok=False
        for _ in range(30):
            dx=np.linalg.solve(H+lam*np.eye(len(g)),-g)
            m=N*r
            A2,B2,C2=A+dx[:m].reshape(N,r),B+dx[m:2*m].reshape(N,r),C+dx[2*m:].reshape(N,r)
            R2=full(A2,B2,C2)-T; c2=(R2*R2).sum()
            if c2<cost: A,B,C,R,cost=A2,B2,C2,R2,c2; lam=max(lam/3,1e-12); ok=True; break
            lam*=4
        if not ok or cost<1e-24: break
    print("m=%d r=%d seed=%d trial=%d cost %.3e maxabs %.2e its %d time %.0f"%(n,r,seed,t,cost,max(np.abs(A).max(),np.abs(B).max(),np.abs(C).max()),it,time.time()-t0),flush=True)
