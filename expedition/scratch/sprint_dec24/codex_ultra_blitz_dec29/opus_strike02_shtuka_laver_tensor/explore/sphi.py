import os
os.environ.setdefault("OMP_NUM_THREADS","1")
import numpy as np, sys
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from laver import laver
L=laver(3); N=8
def Sphi(phi):
    # S[p][j][r], p 0..7 (labels1..8), j 0..3 (s_j), r 0..7
    S=np.zeros((8,4,8))
    for p in range(7):
        for j in range(4): S[p,j,L[p+1][j+1]-1]+=1
    for j in range(4):
        S[7,j,j]+=1
        for i in range(4):
            S[7,j,i+4]+=phi[i][j]; S[7,j,i]-=phi[i][j]
    return S
def lmfit(T,r,trials=10,seed=0,iters=800):
    rng=np.random.default_rng(seed)
    a,b,c=T.shape
    best=1e9
    for t in range(trials):
        x=rng.standard_normal((a+b+c)*r)
        lam=1e-1
        def un(x): return x[:a*r].reshape(a,r),x[a*r:(a+b)*r].reshape(b,r),x[(a+b)*r:].reshape(c,r)
        def F(x):
            A,B,C=un(x); return (np.einsum('ir,jr,kr->ijk',A,B,C)-T).ravel()
        def J(x):
            A,B,C=un(x)
            JA=np.einsum('jr,kr,il->ijklr',B,C,np.eye(a)).reshape(a*b*c,a*r)
            JB=np.einsum('ir,kr,jl->ijklr',A,C,np.eye(b)).reshape(a*b*c,b*r)
            JC=np.einsum('ir,jr,kl->ijklr',A,B,np.eye(c)).reshape(a*b*c,c*r)
            return np.hstack([JA,JB,JC])
        f=F(x); cost=f@f
        for it in range(iters):
            Jm=J(x); g=Jm.T@f; H=Jm.T@Jm
            ok=False
            for _ in range(30):
                dx=np.linalg.solve(H+lam*np.eye(len(x)),-g); fn=F(x+dx); cn=fn@fn
                if cn<cost: x=x+dx; f=fn; cost=cn; lam=max(lam/3,1e-12); ok=True; break
                lam*=4
            if not ok or cost<1e-26: break
        best=min(best,cost)
        if best<1e-20: break
    return best
if __name__=="__main__":
    Z=[[0]*4 for _ in range(4)]
    E11=[[1,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]
    for name,phi in (("zero",Z),("E11",E11)):
        S=Sphi(phi)
        print(name,"r8",lmfit(S,8,trials=8),"r9",lmfit(S,9,trials=8),flush=True)
    rng=np.random.default_rng(5)
    for t in range(3):
        phi=rng.standard_normal((4,4)); phi[0]=[1,0,0,0]
        S=Sphi(phi.tolist()); print("degenerate random r8",lmfit(S,8,trials=8),flush=True)
