from lift import *
import pickle,itertools,flint
from scipy.sparse import csr_matrix
from threadpoolctl import threadpool_limits
from rnd import rnd
k=int(sys.argv[1]);nth=int(sys.argv[2]);n=5;c=2*k+1;kap=c*c
F=forb(k) if k>3 else F3
l=Lift(n,k,F);t0=time.time()
def cl(a,b):
    d=min((a-b)%c,(b-a)%c);return 2 if d==0 else (d if d<k else 0)
cnt=np.zeros(l.H,np.int64)
for v in itertools.product(range(c),repeat=4):
    v=(0,)+v;g=np.array([[cl(a,b) for b in v] for a in v],np.int32);np.fill_diagonal(g,0);cnt[L.idof(5,ip(np.ascontiguousarray(g)))]+=1
supp=np.nonzero(cnt)[0];print('supp',len(supp),flush=True)
NM=[np.rint((M.toarray()*l.fact)).astype(np.int64) for M in l.M];NE=[None if E is None else np.rint(E.toarray()*l.fact).astype(np.int64) for E in l.E];NI=[np.rint(i*l.fact).astype(np.int64) for i in l.I]
ps=cnt/cnt.sum();R=[]
for b in range(l.nb):
    m=l.info[b][3];K=(NM[b].T@cnt).reshape(m,m);K=K+K.T;N,r=flint.fmpz_mat(K.tolist()).nullspace()
    rows=[[int(N[i,j]) for i in range(m)] for j in range(r)];rows=[[x//int(np.gcd.reduce([abs(y) for y in rw])) for x in rw] for rw in rows]
    if r:
        B=flint.fmpz_mat(rows).lll();R.append(np.array([[int(B[i,j]) for j in range(m)] for i in range(r)],dtype=np.int64).T)
    else:R.append(np.zeros((m,0),np.int64))
print('ranks',[(l.info[b][3],l.info[b][3]-R[b].shape[1]) for b in range(l.nb)],flush=True)
def tight(b,kk,q):
    x=np.asarray(kk);C=(np.outer(x,x)+np.outer(q-x,q-x)).ravel();return int(cnt@(NE[b]@C))*kap-2*q*q*int(cnt@NI[b])
T=[];rng=np.random.default_rng(1)
def addc(p,sd,per,thr=None):
    a=0
    for b in l.types:
        o,i=separate(l,b,p,2,256,sd);z=0
        for v,kk in o:
            kk=max(tuple(int(x) for x in kk),tuple(2-int(x) for x in kk))
            if (b,kk,2) in S:continue
            if tight(b,kk,2)==0 and (thr is None or v-i/kap<thr):S.add((b,kk,2));T.append((b,kk,2));a+=1;z+=1
            if z>=per:break
    return a
S=set()
for s in range(4):
    q=rng.exponential(size=l.H);q/=q.sum();addc(.97*ps+.03*q if s else .97*ps+.03/l.H,s,1)
print('init tight cuts',len(T),'types hit',len({t[0] for t in T}),len(l.types),flush=True)
keep=[b for b in range(l.nb) if R[b].shape[1]];Ms=[];ns=[]
for b in keep:
    r=R[b].shape[1];mb=l.info[b][3];U=np.einsum('hab,ai,bj->hij',l.M[b].toarray().reshape(l.H,mb,mb),R[b],R[b],optimize=True);Ms.append(csr_matrix(U.reshape(l.H,-1)));ns.append(r)
with threadpool_limits(nth):
    for rd in range(40):
        lin=np.array([l.cutcol(b,kk,q,1/kap) for b,kk,q in T]).T;t1=time.time()
        t,p,lam,Q=solve(lin,Ms,ns,l.H,tol=1e-10 if rd else 1e-8,maxit=60,verb=k>4);t2=time.time()
        a=addc(p,rd+99,3,(p@lin).min()-1e-10);print('rd',rd,'t %.3e'%t,'dist',abs(p-ps).max(),'cuts',lin.shape[1],'added',a,'%.1fs %.1fs'%(t2-t1,time.time()-t2),flush=True)
        if t>-1e-9 or not a:break
T=T[:lin.shape[1]];res=-(lin@lam+sum(M@q.ravel() for M,q in zip(Ms,Q)))
print('supp resid',abs(res[supp]).max(),'min off',np.sort(res[cnt==0])[:4],'mineig',min(np.linalg.eigvalsh(q)[0] for q in Q),flush=True)
pickle.dump((T,lam,Q,keep,R,cnt,supp,res),open('face_k%d.pkl'%k,'wb'))
if t>-1e-9:
    for D in (10**8,10**10,10**12):
        ce=rnd(l,cnt,kap,T,lam,Q,keep,R,D=D,ncol=260 if k<5 else 500)
        if ce:
            ce['types']=[l.typ(b).tolist() for b in range(l.nb)];ce['flags']=[[int(f) for f in F] for F in l.flags];ce['info']=l.info;pickle.dump(ce,open('cert%d.pkl'%kap,'wb'));print('SAVED',flush=True);break
