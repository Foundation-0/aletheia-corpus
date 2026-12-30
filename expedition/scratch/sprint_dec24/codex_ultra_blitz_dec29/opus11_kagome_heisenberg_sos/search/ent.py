# float search for the entropy certificate. Not trusted by the verifier.
import numpy as np, scipy.linalg as sl, time, sys, pickle
from fo import NN,G,isnn
c0=(1,0)
R1=[(1,-1),(2,-1)];R2=[(0,-1),(3,-1)];H1=[(1,-2),(3,-2)];H2=[(2,-3),(3,-3)];T1=[(3,-4)];H3=[(1,-3),(4,-3)];R3=[(-1,-1),(4,-1)];H4=[(-1,-2),(5,-2)]
def paths(n):
    ps=[((0,),)] ;cur=[(0,)]
    for _ in range(n):cur=[p+(p[-1]+d,) for p in cur for d in (1,-1) if p[-1]+d>=0]
    out={}
    for p in cur:out.setdefault(p[-1],[]).append(p)
    return {s:sorted(v) for s,v in out.items()}
class Ent:
    def __init__(s,C,novl,minP=4,verbose=True):
        s.C=C;n=s.n=len(C);s.P=paths(n);s.S=sorted(s.P);s.ix={S:{p:i for i,p in enumerate(s.P[S])} for S in s.S}
        s.sw={S:[s.swap(S,i) for i in range(n-1)] for S in s.S};s.pre={}
        pos={x:i for i,x in enumerate(C)};s.pos=pos
        # overlaps g: P->gP inside C
        ov={}
        for g in G:
            for a in C:
                for b in C:
                    ga=g(a);t=(b[0]-ga[0],b[1]-ga[1])
                    if t[0]%2 or t[1]%2:continue
                    m={x:(g(x)[0]+t[0],g(x)[1]+t[1]) for x in C};m={x:y for x,y in m.items() if y in pos}
                    if all(x==y for x,y in m.items()):continue
                    k=frozenset(m.items());ki=frozenset((y,x) for x,y in m.items())
                    if len(m)>=minP and k not in ov and ki not in ov:ov[k]=m
        L=sorted(ov.values(),key=lambda m:-len(m));s.novl_all=[len(m) for m in L];s.ov=[]
        for m in L[:novl]:
            p=[x for x in C if x in m];s.ov.append((len(p),s.permU([pos[x] for x in p]),s.permU([pos[m[x]] for x in p]),p,[m[x] for x in p]))
        s.bonds=[(a,b) for i,a in enumerate(C) for b in C[i+1:] if isnn((a,b))]
        s.PB=[{S:s.swapmat(S,pos[a],pos[b]) for S in s.S} for a,b in s.bonds]
        s.w=np.ones(len(s.bonds))*2/len(s.bonds)
        s.Z=[{r:np.zeros((len(v),)*2) for r,v in paths(o[0]).items()} for o in s.ov]
        s.L={r:np.zeros((len(v),)*2) for r,v in paths(n-1).items()}
        for r in s.L:s.L[r]-=np.eye(len(s.L[r]))*0
        if verbose:print('n',n,'bonds',len(s.bonds),'overlaps',s.novl_all[:14],'used',novl,'dims',{S:len(s.P[S]) for S in s.S},flush=True)
    def swap(s,S,i):
        P=s.P[S];d=len(P);a=np.ones(d);q=np.arange(d);o=np.zeros(d)
        for k,p in enumerate(P):
            j,x,y=p[i],p[i+1],p[i+2]
            if x-j!=y-x:
                a[k]=(-1. if x>j else 1.)/(j+1)
                r=p[:i+1]+(2*j-x,)+p[i+2:]
                if 2*j-x>=0:q[k]=s.ix[S][r];o[k]=np.sqrt(1-a[k]**2)
        return a,q,o
    def lap(s,S,i,M): # (swap_i) M
        a,q,o=s.sw[S][i];return a[:,None]*M+o[:,None]*M[q]
    def permU(s,first): # orthogonal U with U(op on ordered sites 'first',rest) : new order basis <- old
        order=first+[i for i in range(s.n) if i not in first];U={}
        # bubble sort recording adjacent transpositions
        cur=list(range(s.n));seq=[]
        for t in range(s.n):
            k=cur.index(order[t])
            while k>t:cur[k-1],cur[k]=cur[k],cur[k-1];seq.append(k-1);k-=1
        for S in s.S:
            M=np.eye(len(s.P[S]))
            for i in seq:M=s.lap(S,i,M)
            U[S]=M
        return U,not seq
    def swapmat(s,S,i,j):
        M=np.eye(len(s.P[S]));i,j=min(i,j),max(i,j)
        for k in list(range(i,j-1))+[j-1]+list(range(j-2,i-1,-1)):M=s.lap(S,k,M)
        return M
    def pidx(s,k):
        if k not in s.pre:
            sub=paths(k);si={r:{p:i for i,p in enumerate(v)} for r,v in sub.items()};D={}
            for S in s.S:
                t={}
                for i,p in enumerate(s.P[S]):t.setdefault((p[k],p[k:]),{})[p[:k+1]]=i
                D[S]=[(r,np.array([v[q] for q in sub[r]])) for (r,_),v in t.items()]
            s.pre[k]=(D,{r:len(v) for r,v in sub.items()})
        return s.pre[k]
    def ptr(s,k,rho,U=None):
        D,dm=s.pidx(k);out={r:np.zeros((d,d)) for r,d in dm.items()}
        for S in s.S:
            M=rho[S] if U is None or U[1] else U[0][S]@rho[S]@U[0][S].T
            for r,ix in D[S]:out[r]+=(S+1)/(r+1)*M[np.ix_(ix,ix)]
        return out
    def emb(s,k,X,U=None):
        D,_=s.pidx(k);out={}
        for S in s.S:
            M=np.zeros((len(s.P[S]),)*2)
            for r,ix in D[S]:M[np.ix_(ix,ix)]+=X[r]
            out[S]=M if U is None or U[1] else U[0][S].T@M@U[0][S]
        return out
    def expo(s,b):
        K={S:sum(w*(.5*p[S]) for w,p in zip(s.w,s.PB))-.25*s.w.sum()*np.eye(len(s.P[S])) for S in s.S}
        Q={S:-b*K[S] for S in s.S};LL=s.emb(s.n-1,s.L)
        for S in s.S:Q[S]=Q[S]+LL[S]
        for (k,U,V,_,_),Z in zip(s.ov,s.Z):
            a=s.emb(k,Z,U);c=s.emb(k,Z,V)
            for S in s.S:Q[S]+=a[S]-c[S]
        return Q
    def state(s,b):
        Q=s.expo(b);ev={S:sl.eigh(Q[S],check_finite=False) for S in s.S};top=max(e[0][-1] for e in ev.values())
        R={S:(v*np.exp(w-top))@v.T for S,(w,v) in ev.items()};return R,top
def fun(M,f):w,v=sl.eigh(M,check_finite=False);return (v*f(w))@v.T
def logm(M):return fun(M,lambda w:np.log(np.maximum(w,1e-13*max(w[-1],1e-3))))
def sweep(s,b,eta,want_bound):
    R,top=s.state(b);tr=sum((S+1)*np.trace(R[S]) for S in s.S);M=s.ptr(s.n-1,R);bd=None
    if want_bound:
        lam=0
        for r in M:
            if len(M[r]):E=fun(s.L[r],lambda w:np.exp(-w/2));lam=max(lam,sl.eigvalsh(E@M[r]@E)[-1])
        bd=-(np.log(lam)+top)/b
    rho={S:R[S]/tr for S in s.S}
    dL={r:logm(M[r]/tr)-s.L[r] for r in M};dZ=[];mx=0
    for o in s.ov:
        p=s.ptr(o[0],rho,o[1]);q=s.ptr(o[0],rho,o[2]);dZ.append({r:eta*(logm(q[r])-logm(p[r])) for r in p});mx=max(mx,max(abs(p[r]-q[r]).max() for r in p))
    e=np.array([sum((S+1)*np.vdot(rho[S],p[S]) for S in s.S)/2-.25 for p in s.PB])
    ent=lambda Y:-sum((r+1)*(lambda w:(w[w>1e-300]*np.log(w[w>1e-300])).sum())(sl.eigvalsh(Y[r])) for r in Y)
    s.sc=(ent(rho)-ent({r:M[r]/tr for r in M})) if want_bound else None
    s.e=e
    return dL,dZ,bd,mx,(s.w@e)
def flat(L,Z,w):return np.concatenate([L[r].ravel() for r in sorted(L)]+[z[r].ravel() for z in Z for r in sorted(z)]+[w])
def unflat(s,x):
    o=0
    for D in [s.L]+s.Z:
        for r in sorted(D):k=D[r].size;D[r]=x[o:o+k].reshape(D[r].shape);o+=k
    s.w=x[o:]
def solve(s,b,eta=.25,m=6,tmax=50,every=5,ew=1.):
    t0=time.time();X=[];F=[];it=0;best=-9;bx=None
    while time.time()-t0<tmax:
        wb=it%every==0;dL,dZ,bd,mx,en=sweep(s,b,eta,wb)
        x=flat(s.L,s.Z,s.w);f=flat(dL,dZ,ew*(s.e-s.e.mean())/b*0+ew*.3*(s.e-s.e.mean()))
        if wb:
            print(f'  it {it} t {time.time()-t0:.0f} b {b:.2f} bound {bd:.6f} E {en:.6f} S(c|B) {s.sc:.4f} mis {mx:.1e} |f| {np.linalg.norm(f):.2e}',flush=True)
            if bd>best:best=bd;bx=x.copy()
            if it and s.sc is not None:b*=np.clip(1+4*s.sc*0,.8,1.25)
        X.append(x);F.append(f);X=X[-m-1:];F=F[-m-1:]
        if len(F)>1:
            dF=np.array([F[i+1]-F[i] for i in range(len(F)-1)]);dX=np.array([X[i+1]-X[i] for i in range(len(F)-1)])
            A=dF@dF.T;g=np.linalg.solve(A+1e-10*np.trace(A)*np.eye(len(A)),dF@f);xn=x+f-g@(dX+dF)
        else:xn=x+f
        unflat(s,xn);it+=1
    if bx is not None:unflat(s,bx)
    print('BEST',best,'b',b,'its',it,flush=True);return best
