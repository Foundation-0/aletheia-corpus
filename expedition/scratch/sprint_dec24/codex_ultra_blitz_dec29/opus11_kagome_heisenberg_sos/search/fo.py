# float exploration: cluster dual with translation gauge + ground-state stability (Lindblad) terms. Not trusted.
import numpy as np, itertools, sys, time
from scipy.optimize import minimize
import scipy.linalg as sl
NN=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def D6():
    R=lambda p:(-p[1],p[0]+p[1]); S=lambda p:(p[0]+p[1],-p[1]); out=[]
    for f in (0,1):
        for k in range(6):
            def g(p,f=f,k=k):
                if f:p=S(p)
                for _ in range(k):p=R(p)
                return p
            out.append(g)
    return out
G=D6()
def canon(word):
    best=None
    for g in G:
        w=[tuple(sorted((g(a),g(b)))) for a,b in word]
        m=min(min(p) for p in w); t=(m[0]-m[0]%2,m[1]-m[1]%2)
        w=tuple(sorted(tuple(sorted(((a[0]-t[0],a[1]-t[1]),(b[0]-t[0],b[1]-t[1])))) for a,b in w))
        # translation canonical: min point reduced to residues; min is translation equivariant
        if best is None or w<best:best=w
    return best
def words(sites,kmax):
    prs=[(a,b) for i,a in enumerate(sites) for b in sites[i+1:]]
    out=[]
    def rec(st,cur,used):
        if cur:out.append(tuple(cur))
        if len(cur)==kmax:return
        for i in range(st,len(prs)):
            a,b=prs[i]
            if a in used or b in used:continue
            rec(i+1,cur+[prs[i]],used|{a,b})
    rec(0,[],frozenset());return out
def isnn(p):return (p[1][0]-p[0][0],p[1][1]-p[0][1]) in NN
class Prob:
    def __init__(s,I,E,kmax,rank,only=None,seed=0):
        s.I,s.E=I,E;C=I+E;n=s.n=len(C);s.ni=len(I);ne=len(E);pos={c:i for i,c in enumerate(C)}  # I = high bits
        N=1<<n;bit=lambda i:n-1-i;st=np.arange(N);pc=np.array([bin(x).count('1') for x in range(N)])
        s.sec=[np.where(pc==k)[0] for k in range(n//2+1)]
        cl={}
        for w in words(C,kmax):
            if only and not only(w):continue
            cl.setdefault(canon(w),[]).append(w)
        s.wl=[];s.grp=[];tgt=[]
        for c,ws in cl.items():
            nnc=len(c)==1 and isnn(c[0])
            if len(ws)>1 or nnc:
                s.grp.append((len(s.wl),len(s.wl)+len(ws)));tgt.append(1. if nnc else 0.);s.wl+=ws
        s.tgt=tgt;s.nw=len(s.wl)
        def perm(w):
            x=st.copy()
            for a,b in w:
                i,j=bit(pos[a]),bit(pos[b]);d=((x>>i)^(x>>j))&1;x=x^((d<<i)|(d<<j))
            return x
        inv=np.zeros(N,int)
        for S in s.sec:inv[S]=np.arange(len(S))
        s.loc=[]
        for S in s.sec:
            d=len(S);import scipy.sparse as sp
            rows=np.concatenate([inv[perm(w)[S]]*d+np.arange(d) for w in s.wl]);cols=np.repeat(np.arange(s.nw),d)
            s.loc.append(sp.csr_matrix((np.ones(len(rows)),(rows,cols)),shape=(d*d,s.nw)))
        di,de=1<<s.ni,1<<ne;s.di,s.de=di,de
        X=np.array([[0,1],[1,0]])/2;Z=np.diag([.5,-.5]);Y=np.array([[0,-1],[1,0]])/2 # i*Sy real: Sy.Sy=-Y.Y
        def op(o,i,m):return np.kron(np.kron(np.eye(1<<i),o),np.eye(1<<(m-1-i)))
        HI=np.zeros((di,di))
        for a in range(s.ni):
            for b in range(a+1,s.ni):
                if isnn((I[a],I[b])):
                    HI+=op(X,a,s.ni)@op(X,b,s.ni)+op(Z,a,s.ni)@op(Z,b,s.ni)-op(Y,a,s.ni)@op(Y,b,s.ni)
        s.A=[HI];s.B=[np.eye(de)]
        for e in range(ne):
            nb=[a for a in range(s.ni) if isnn((I[a],E[e]))]
            if nb:
                for o,sg in((X,1),(Z,1),(Y,-1)):
                    s.A.append(sum(op(o,a,s.ni) for a in nb)*sg);s.B.append(op(o,e,ne))
        # check closed neighbourhood
        for a in I:
            assert all((a[0]+d[0],a[1]+d[1]) in pos or ((a[0]+d[0])%2==0 and (a[1]+d[1])%2==0) for d in NN)
        s.A=np.array(s.A);s.B=np.array(s.B);s.H=sum(np.kron(a,b) for a,b in zip(s.A,s.B))
        pi=np.array([bin(x).count('1') for x in range(di)]);s.mask=[];rng=np.random.default_rng(seed)
        for k in range(rank):
            m=[0,0,1,-1,1,-1,2,-2][k%8] if rank>1 else 0
            s.mask.append((pi[:,None]-pi[None,:])==m)
        s.mask=np.array(s.mask).reshape(rank,di,di);s.rank=rank
        s.x0=np.concatenate([np.zeros(s.nw),(s.mask*rng.normal(size=s.mask.shape)*.02).ravel()]) if rank else np.zeros(s.nw)
        s.ev=0
    def coef(s,c):
        c=c.copy()
        for (a,b),t in zip(s.grp,s.tgt):c[a:b]+=(t-c[a:b].sum())/(b-a)
        return c
    def W(s,x):
        c=s.coef(x[:s.nw]);O=x[s.nw:].reshape(s.rank,s.di,s.di)*s.mask if s.rank else None
        D=None
        if s.rank:
            T=np.einsum('kab,xac->kxbc',O,s.A,optimize=True);T=np.einsum('kxbc,kcd->xbd',T,O,optimize=True)
            D=np.einsum('xbd,xef->bedf',T,s.B,optimize=True).reshape(1<<s.n,1<<s.n)
            K=np.einsum('kab,kac->bc',O,O,optimize=True);KH=np.kron(K,np.eye(s.de))@s.H;D-=.5*(KH+KH.T)
        return c,O,D
    def f(s,x,tau):
        c,O,D=s.W(x);ev=[];
        for S,L in zip(s.sec,s.loc):
            M=(L@c).reshape(len(S),len(S))-.5*np.eye(len(S))
            if D is not None:M=M-D[np.ix_(S,S)]
            ev.append(sl.eigh((M+M.T)/2,check_finite=False,driver='evd'))
        mn=min(e[0][0] for e in ev);s.mn=mn
        mult=[1 if 2*k==s.n else 2 for k in range(len(s.sec))]
        Zp=sum(m*np.exp(-(e[0]-mn)/tau).sum() for m,e in zip(mult,ev));F=mn-tau*np.log(Zp)
        gc=np.zeros(s.nw);rho=np.zeros((1<<s.n,1<<s.n)) if s.rank else None
        for m,e,S,L in zip(mult,ev,s.sec,s.loc):
            r=(e[1]*(m*np.exp(-(e[0]-mn)/tau)/Zp))@e[1].T;gc+=L.T@r.ravel()
            if s.rank:rho[np.ix_(S,S)]+=r/m if m==1 else r/2
            if s.rank and m==2:
                Sf=((1<<s.n)-1)^S;rho[np.ix_(Sf,Sf)]+=r/2
        for a,b in s.grp:gc[a:b]-=gc[a:b].mean()
        if not s.rank:return -F,-gc
        R=rho.reshape(s.di,s.de,s.di,s.de);ra=np.einsum('aebf,xfe->xab',R,s.B,optimize=True)
        eta=np.einsum('aebe->ab',(s.H@rho).reshape(s.di,s.de,s.di,s.de))
        # d/dO of -Tr rho D : -(2 A O ra_sym - O(eta+eta^T))
        AO=np.einsum('xab,kbc->xkac',s.A,O,optimize=True)
        g=np.einsum('xkac,xdc->kad',AO,ra,optimize=True)+np.einsum('xba,kbc,xcd->kad',s.A,O,ra,optimize=True)
        g=-(g-O@(eta+eta.T))*s.mask
        return -F,-np.concatenate([gc,g.ravel()])
    def run(s,taus,it,x=None):
        x=s.x0 if x is None else x
        for t in taus:
            t0=time.time();r=minimize(s.f,x,args=(t,),jac=True,method='L-BFGS-B',options=dict(maxiter=it,maxfun=2*it,maxcor=30));x=r.x;s.f(x,t)
            print(f'  tau {t:.0e} F {-r.fun:.6f} lmin {s.mn:.6f} it {r.nit} {time.time()-t0:.1f}s',flush=True)
        return x
tri=[(1,0),(0,1),(1,1)] # down/up triangle
def nbh(I):
    E=[]
    for a in I:
        for d in NN:
            p=(a[0]+d[0],a[1]+d[1])
            if (p[0]%2 or p[1]%2) and p not in I and p not in E:E.append(p)
    return E
