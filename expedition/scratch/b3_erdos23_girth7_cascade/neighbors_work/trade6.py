from lift import *
import pickle,itertools,flint
from scipy.sparse import csr_matrix,vstack
from threadpoolctl import threadpool_limits
l=Lift(5,3,F3T);k=3;kap=49;H=l.H;nt=len(l.types)
def dist(c):
    def cl(a,b):
        d=min((a-b)%c,(b-a)%c);return 2 if d==0 else (d if d<k else 0)
    cnt=np.zeros(H,np.int64)
    for v in itertools.product(range(c),repeat=4):
        v=(0,)+v;g=np.array([[cl(a,b) for b in v] for a in v],np.int32);np.fill_diagonal(g,0);cnt[L.idof(5,ip(np.ascontiguousarray(g)))]+=1
    return cnt
c7,c5=dist(7),dist(5)
n122=np.array([sum(sorted((l.g[h][x][y],l.g[h][y][z],l.g[h][x][z]))==[1,2,2] for x,y,z in itertools.combinations(range(5),3)) for h in range(H)])
print('S(C5)',(c5@n122)/30/625,'S(C7)',(c7@n122))
NM=[np.rint((M.toarray()*l.fact)).astype(np.int64) for M in l.M];NE=[None if E is None else np.rint(E.toarray()*l.fact).astype(np.int64) for E in l.E];NI=[np.rint(i*l.fact).astype(np.int64) for i in l.I]
R=[]
for b in range(l.nb):
    m=l.info[b][3];K=(NM[b].T@(c7+c5)).reshape(m,m);K=K+K.T;N,r=flint.fmpz_mat(K.tolist()).nullspace()
    rows=[[int(N[i,j]) for i in range(m)] for j in range(r)];rows=[[x//int(np.gcd.reduce([abs(y) for y in q])) for x in q] for q in rows]
    B=flint.fmpz_mat(rows).lll();R.append(np.array([[int(B[i,j]) for j in range(m)] for i in range(r)],dtype=np.int64).T)
in5=[bool(c5@NI[b]) for b in l.types];in7=[bool(c7@NI[b]) for b in l.types]
print('ker',[(l.info[b][3],R[b].shape[1]) for b in range(l.nb)],in5,in7)
def mono(b,kk,cnt):
    x=np.asarray(kk);C=(np.outer(x,x)+np.outer(2-x,2-x)).ravel();return int(cnt@(NE[b]@C))
def tight(b,kk):return mono(b,kk,c7)*49==8*int(c7@NI[b]) and mono(b,kk,c5)*25==8*int(c5@NI[b])
S=set();T=[]
def addc(p,sd,per):
    a=0
    for b in l.types:
        o,i=separate(l,b,p,2,192,sd);z=0
        for v,kk in o:
            kk=max(tuple(int(x) for x in kk),tuple(2-int(x) for x in kk))
            if (b,kk,2) in S or not tight(b,kk):continue
            S.add((b,kk,2));T.append((b,kk,2));a+=1;z+=1
            if z>=per:break
    return a
rng=np.random.default_rng(1);q7,q5=c7/c7.sum(),c5/c5.sum()
for s in range(6):
    q=rng.exponential(size=H);q/=q.sum();u=rng.random()*.6+.2;addc(.95*(u*q7+(1-u)*q5)+.05*q,s,2)
print('init',len(T),[sum(t[0]==b for t in T) for b in l.types],flush=True)

def orb(b):
    import itertools as I
    t=l.typ(b);return len({tuple(int(t[p[i]][p[j]]) for i,j in ((0,1),(0,2),(1,2))) for p in I.permutations(range(3))})
OR=[orb(b) for b in l.types]
Ms=[];ns=[]
for b in range(l.nb):
    U=np.kron(R[b],R[b]).astype(float);M=csr_matrix(l.M[b]@U);Ms.append(vstack([M,csr_matrix((nt,M.shape[1]))]).tocsr());ns.append(R[b].shape[1])
with threadpool_limits(4):
    for rd in range(14):
        lin=np.array([l.cutcol(b,kk,q,1/kap) for b,kk,q in T]).T;tr=np.array([[-1. if cu[0]==b else 0 for cu in T] for b in l.types])
        lin=np.hstack([np.vstack([lin,tr]),np.concatenate([-12/49*n122/30,np.array(OR,float)])[:,None]])
        t,p,lam,Q=solve(lin,Ms,ns,H+nt,tol=1e-11,maxit=70);ph=p[:H]/p[:H].sum();a=addc(ph,rd+50,3);print(rd,'t %.3e'%t,'cuts',lin.shape[1]-1,'add',a,flush=True)
        if t>-1e-9 or not a:break
T=T[:lin.shape[1]-1];tl=[sum(x for cu,x in zip(T,lam) if cu[0]==b)/lam[-1]/o for b,o in zip(l.types,OR)]
res=-(lin@lam+sum(M@q.ravel() for M,q in zip(Ms,Q)))[:H];off=(c7+c5)==0
print('type sums/l0',tl,'eig',[float('%.1e'%np.linalg.eigvalsh(q)[0]) for q in Q],'supp',(~off).sum(),abs(res[~off]).max(),'off',np.sort(res[off])[:6],'lam',np.sort(lam)[:5])
pickle.dump((T,lam,Q,R,c7,c5,n122,in5),open('t6.pkl','wb'))
