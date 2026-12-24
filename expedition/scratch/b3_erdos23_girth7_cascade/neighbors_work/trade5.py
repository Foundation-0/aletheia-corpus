# linear trade-off F <= 1/49 + alpha T, face-reduced on C7; rows: 279 structures + one per type (nu/alpha <= lam_b)
from lift import *
import pickle,itertools,flint
from scipy.sparse import csr_matrix,vstack
from threadpoolctl import threadpool_limits
l=Lift(5,3,F3T);k=3;c=7;kap=49;H=l.H
def cl(a,b):
    d=min((a-b)%c,(b-a)%c);return 2 if d==0 else (d if d<k else 0)
cnt=np.zeros(H,np.int64)
for v in itertools.product(range(c),repeat=4):
    v=(0,)+v;g=np.array([[cl(a,b) for b in v] for a in v],np.int32);np.fill_diagonal(g,0);cnt[L.idof(5,ip(np.ascontiguousarray(g)))]+=1
w=np.array([sum(all(l.g[h][p[i]][p[(i+1)%5]]==1 for i in range(5)) for p in itertools.permutations(range(5)))/120 for h in range(H)])
w=np.array([sum(sorted((l.g[h][x][y],l.g[h][y][z],l.g[h][x][z]))==[1,2,2] for x,y,z in itertools.combinations(range(5),3))/30 for h in range(H)])
supp=np.nonzero(cnt)[0];ps=cnt/cnt.sum()
NM=[np.rint((M.toarray()*l.fact)).astype(np.int64) for M in l.M];NE=[None if E is None else np.rint(E.toarray()*l.fact).astype(np.int64) for E in l.E];NI=[np.rint(i*l.fact).astype(np.int64) for i in l.I]
R=[]
for b in range(l.nb):
    m=l.info[b][3];K=(NM[b].T@cnt).reshape(m,m);K=K+K.T;N,r=flint.fmpz_mat(K.tolist()).nullspace()
    B=flint.fmpz_mat([[int(N[i,j]) for i in range(m)] for j in range(r)]).lll()
    rows=[[int(B[i,j]) for j in range(m)] for i in range(r)];rows=[[x//int(np.gcd.reduce([abs(y) for y in q])) for x in q] for q in rows];R.append(np.array(rows,dtype=np.int64).T)
def tight(b,kk,q=2):
    x=np.asarray(kk);C=(np.outer(x,x)+np.outer(q-x,q-x)).ravel();return int(cnt@(NE[b]@C))*kap-2*q*q*int(cnt@NI[b])
S=set();T=[]
def addc(p,sd,per):
    a=0
    for b in l.types:
        o,i=separate(l,b,p,2,128,sd);z=0
        for v,kk in o:
            kk=max(tuple(int(x) for x in kk),tuple(2-int(x) for x in kk))
            if (b,kk,2) in S or tight(b,kk)!=0:continue
            S.add((b,kk,2));T.append((b,kk,2));a+=1;z+=1
            if z>=per:break
    return a
rng=np.random.default_rng(1)
for s in range(5):
    q=rng.exponential(size=H);q/=q.sum();addc(.9*ps+.1*q if s else .97*ps+.03/H,s,2)
Ms=[];ns=[]
for b in range(l.nb):
    U=np.kron(R[b],R[b]).astype(float);M=csr_matrix(l.M[b]@U);Ms.append(vstack([M,csr_matrix((len(l.types),M.shape[1]))]).tocsr());ns.append(R[b].shape[1])
print('types in C7',[bool(cnt@NI[b]) for b in l.types],[l.typ(b)[np.triu_indices(3,1)].tolist() for b in l.types])

def orb(b):
    import itertools as I
    t=l.typ(b);return len({tuple(int(t[p[i]][p[j]]) for i,j in ((0,1),(0,2),(1,2))) for p in I.permutations(range(3))})
OR=[orb(b) for b in l.types]
al=float(sys.argv[1])
with threadpool_limits(3):
    for rd in range(14):
        lin=np.array([l.cutcol(b,kk,q,1/kap) for b,kk,q in T]).T
        tr=np.array([[-1. if cu[0]==b else 0 for cu in T] for b in l.types])
        lin=np.hstack([np.vstack([lin,tr]),np.concatenate([-w,np.array(OR)/al])[:,None]])
        t,p,lam,Q=solve(lin,Ms,ns,H+len(l.types),tol=1e-10,maxit=60)
        ph=p[:H]/p[:H].sum() if p[:H].sum()>0 else ps
        a=addc(ph,rd+50,3)
        if t>-1e-9 or not a:break
print('alpha',al,'t %.3e'%t,'rd',rd,'cuts',len(T),flush=True)
if t>-1e-9:
    T=T[:lin.shape[1]-1];tl=[sum(x for cu,x in zip(T,lam) if cu[0]==b) for b in l.types];print('nu',lam[-1],'min type',min(x/o for x,o in zip(tl,OR)),'ratio',lam[-1]/min(x/o for x,o in zip(tl,OR)),'eig',min(np.linalg.eigvalsh(q)[0] for q in Q))
    pickle.dump((T,lam,Q,list(range(l.nb)),R,cnt,supp,w),open('tu_%g.pkl'%al,'wb'))
