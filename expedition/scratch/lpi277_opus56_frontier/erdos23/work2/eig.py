from sharp import *
import os
os.environ['OMP_NUM_THREADS']='12'
from jac import eigh
K=[((0, 2, 0), (1, 2, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 2, 2)), ((0, 1, 0), (2, 2, 2, 2, 0, 0, 2, 2, 0, 0, 2, 0, 0)), ((0, 2, 2), (0, 0, 2, 0, 0, 2, 0, 2, 0, 0, 0, 2, 2, 2, 2)), ((2, 2, 2), (2, 2, 0, 2, 2, 0, 0, 2, 2, 2, 2, 2, 0, 0, 0)), ((0, 0, 0), (0, 0, 2, 0, 2, 2, 0, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 2)), ((0, 1, 0), (1, 2, 0, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0)),((0, 0, 0), (1, 2, 0, 2, 2, 0, 2, 0, 2, 2, 2, 2, 0, 2, 0, 2, 2, 0, 2, 0))]
if __name__=='__main__':
    t=list(TL.values());bs=[b for b in t if b!=(2,2,2)]+['one']
    for mu in ('1e-5','1e-7'):
        S,RM,drop,con,sid,st,lp,Xs=run(K,t,True,mu,bs)
        print(st,lp[:len(K)],min(lp[len(K):]),sorted(lp[len(K):])[:6])
        for b,X in zip(S[8],Xs):
            n=len(b[2]);w,v=eigh([X[i*n:i*n+n] for i in range(n)]);print(b[0],n,["%.1e"%x for x in w[:5]],"%.1e"%w[-1])
            if mu=='1e-7' and w[0]<1e-5: 
                for q in range(n):
                    if w[q]<1e-5:
                        u=[sum(v[q][a]*b[2][a][i] for a in range(n)) for i in range(len(b[2][0]))];m=max(map(abs,u));print("  null",[round(x/m,4) for x in u]);print(S[1].get(b[0]) or S[3])
