import round49b as r, sharp, sys
from sharp import *
from eig import K
N3=[[1,2,0,0,0,0,0,1,-1],[0,0,0,1,-1,0,0,0,0],[4,0,0,1,1,-2,0,0,0]]
s2=sharp.setup
def s3(*a):
    S=r.base(*a);S2=s2(*a);bl=[]
    for (t,n,B),old in zip(S2[8],S[8]):
        if t==(1,2,1):
            # intersect: rows B0 span; find combos w of B0 rows with X-kernel v_i, B0^T v_i = u_i
            B0=old[2];k=len(B0);vs=[]
            for u in N3:
                R=[[Q(B0[a][i]) for a in range(k)]+[Q(u[i])] for i in range(n)]
                for c in range(k):
                    p=next(i for i in range(c,n) if R[i][c]!=0);R[c],R[p]=R[p],R[c];pv=R[c][c];R[c]=[x/pv for x in R[c]]
                    for i in range(n):
                        if i!=c and R[i][c]!=0: f=R[i][c];R[i]=[x-f*y for x,y in zip(R[i],R[c])]
                if any(x[-1]!=0 for x in R[k:]): raise RuntimeError('bad')
                vs.append([R[i][-1] for i in range(k)])
            B=[[sum(a*B0[q][i] for q,a in enumerate(w)) for i in range(n)] for w in nullspace(vs,k)]
        bl.append((t,n,B))
    return S2[:8]+(bl,)
sharp.setup=s3
t=list(TL.values());nb=[b for b in t if b!=(2,2,2)]+['one']
if __name__=='__main__': r.main(K[:int(sys.argv[2])],nb,int(sys.argv[1]),'c_small%s.pkl'%sys.argv[2])
