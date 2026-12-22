from lift import *
import pickle,itertools
from threadpoolctl import threadpool_limits
import flint
l=Lift(5,4,F4);t0=time.time()
C={0:2,1:1,2:2,3:3,4:0}
col=lambda a,b:C[min((a-b)%9,(b-a)%9)]
cnt=np.zeros(l.H,np.int64)
for v in itertools.product(range(9),repeat=4):
    v=(0,)+v;g=np.array([[col(a,b) for b in v] for a in v],np.int32);np.fill_diagonal(g,0)
    cnt[L.idof(5,ip(np.ascontiguousarray(g)))]+=1
supp=np.nonzero(cnt)[0];print('supp',len(supp),cnt[supp].tolist(),time.time()-t0)
NM=[np.rint((M.toarray()*l.fact)).astype(np.int64) for M in l.M];NE=[None if E is None else np.rint(E.toarray()*l.fact).astype(np.int64) for E in l.E];NI=[np.rint(i*l.fact).astype(np.int64) for i in l.I]
ps=cnt/6561.
R=[]
for b in range(l.nb):
    m=l.info[b][3];K=(NM[b].T@cnt).reshape(m,m);K=K+K.T
    N,r=flint.fmpz_mat(K.tolist()).nullspace();N=np.array([[int(N[i,j]) for j in range(r)] for i in range(m)],dtype=object).reshape(m,r)
    # LLL-reduce for nice basis
    if r:
        B=flint.fmpz_mat(N.T.tolist()).rref()[0] if 0 else flint.fmpz_mat(N.T.tolist())
        g=[int(np.gcd.reduce([abs(int(x)) for x in row])) for row in N.T];B=flint.fmpz_mat([[int(x)//gg for x in row] for row,gg in zip(N.T,g)]).lll()
        N=np.array([[int(B[i,j]) for j in range(m)] for i in range(r)],dtype=np.int64).T
    R.append(N);print(b,l.info[b],'rank',m-r,'ker',r,'max',abs(N).max() if r else 0)
def tight(b,k,q):
    x=np.asarray(k);m=len(x);C=(np.outer(x,x)+np.outer(q-x,q-x)).ravel()
    # mono*120*2*q^2 - 2*q^2*120*f*I
    return int(cnt@(NE[b]@C))*81-2*q*q*int(cnt@NI[b])
cuts=[]
for fn in ('cuts_80.95.pkl','cuts_81.05.pkl','cuts_80.pkl'):
    for c in pickle.load(open(fn,'rb')):
        if c not in cuts:cuts.append(c)
T=[c for c in cuts if tight(*c)==0];print('cuts',len(cuts),'tight',len(T),[ (b,int(cnt@NI[b])) for b in l.types])
f=1/81
Ms=[];ns=[]
from scipy.sparse import csr_matrix
keep=[b for b in range(l.nb) if R[b].shape[1]]
for b in keep:
    r=R[b].shape[1];U=np.kron(R[b],R[b]).astype(float);Ms.append(csr_matrix(l.M[b]@U));ns.append(r)
with threadpool_limits(8):
    for rd in range(12):
        lin=np.array([l.cutcol(b,k,q,f) for b,k,q in T]).T
        t1=time.time();t,p,lam,Q=solve(lin,Ms,ns,l.H,tol=1e-11,maxit=60);print('t',t,'dist p*',abs(p-ps).max(),'%.1fs'%(time.time()-t1),flush=True)
        if t>-1e-9:break
        add=0
        for b in l.types:
            o,i=separate(l,b,p,2,256,rd+99)
            for v,k in o:
                if v-f*i<(p@lin).min()-1e-10 and tight(b,k,2)==0 and (b,k,2) not in T:T.append((b,k,2));add+=1
        print('added',add,len(T),flush=True)
        if not add:break
res=-(lin@lam+sum(M@q.ravel() for M,q in zip(Ms,Q)))
print('supp resid',abs(res[supp]).max(),'min slack off',np.sort(res[cnt==0])[:12])
print('lam',[(c[0],float('%.3g'%x)) for c,x in zip(T,lam)])
for b,q in zip(keep,Q):print(b,ns[keep.index(b)],np.linalg.eigvalsh(q)[:4])
pickle.dump((T,lam,Q,keep,R,cnt,supp,res),open('face.pkl','wb'))
