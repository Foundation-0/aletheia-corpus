import ctypes,numpy as np,time,os,sys
L=ctypes.CDLL(os.path.dirname(os.path.abspath(__file__))+'/gen.so')
L.sep.restype=ctypes.c_double;L.ncoo.restype=ctypes.c_long
F3=[(1,1,1),(1,1,0),(1,2,2)];F3T=F3[:2]
F4=[(1,1,1),(1,1,0),(1,1,3),(1,2,2),(1,2,0),(1,3,3),(2,2,3)]
ip=lambda a:a.ctypes.data_as(ctypes.c_void_p)
class Lift:
    def __init__(s,n,nc,forb):
        s.n,s.nc,s.forb=n,nc,forb
        a=np.array([x for t in forb for x in t],np.int32);s.H=L.build(n,nc,ip(a),len(forb));s.nb=L.blocks(n)
        s.info=[];s.flags=[]
        for b in range(s.nb):
            o=np.zeros(4,np.int32);L.binfo(b,ip(o));s.info.append(tuple(int(x) for x in o));f=np.zeros(o[3],np.uint64);L.bflags(b,ip(f));s.flags.append(f)
        def g(w,k):
            o=np.zeros((L.ncoo(w),k),np.int32);L.gcoo(w,ip(o));return o
        s.coo,s.ecoo,s.ind=g(0,5),g(1,5),g(2,3);s.fact=float(np.prod(np.arange(1,n+1)))
        from scipy.sparse import csr_matrix
        s.M=[];s.E=[];s.I=[]
        for b,(k,e,t,m) in enumerate(s.info):
            c=s.coo[s.coo[:,0]==b];s.M.append(csr_matrix((c[:,4]/s.fact,(c[:,1],c[:,2]*m+c[:,3])),shape=(s.H,m*m)))
            c=s.ecoo[s.ecoo[:,0]==b];s.E.append(csr_matrix((c[:,4]/s.fact,(c[:,1],c[:,2]*m+c[:,3])),shape=(s.H,m*m)) if e==1 else None)
            i=np.zeros(s.H);c=s.ind[s.ind[:,0]==b];i[c[:,1]]=c[:,2]/s.fact;s.I.append(i)
        s.types=[b for b in range(s.nb) if s.info[b][1]==1]
        s.g=np.zeros((s.H,n,n),np.int32)
        for h in range(s.H):
            o=np.zeros((n,n),np.int32);L.get(n,h,ip(o));s.g[h]=o
    def typ(s,b):
        k=s.info[b][0]
        if k<2:return np.full((1,1),2,np.int32)
        o=np.zeros((k,k),np.int32);L.get(k,s.info[b][2],ip(o));return o
    def pats(s,b): # colours to r0..r_{s-1}, r0 most significant
        k=s.info[b][0];r=[]
        for f in s.flags[b]:
            f=int(f);q=[]
            for _ in range(k):q.append(f%s.nc);f//=s.nc
            r.append(tuple(q[::-1]))
        return r
    def cutcol(s,b,c,q,f): # expected unordered mono mass minus f*ind; >=0 for real graphs with F>=f
        x=np.asarray(c)/q;m=len(x);C=(np.outer(x,x)+np.outer(1-x,1-x)).ravel();return s.E[b]@C/2-f*s.I[b]
def solve(lin,Ms,ns,H,tol=1e-9,verb=False,maxit=80,obj=None):
    """max t : lin@lam + sum M_b.Q_b + s + t = 0, sum lam =1. returns t,p(primal pseudo distribution),lam,Q"""
    nc=lin.shape[1];sc=np.maximum(np.abs(lin).max(0),1e-12);Ln=np.zeros((H+1,nc+H+1));Ln[:H,:nc]=lin/sc;Ln[np.arange(H),nc+np.arange(H)]=1;Ln[:H,-1]=-1;Ln[H,:nc]=1
    # variable u = 1 - t >=0: lam.. + s - u = -1
    m=H+1;b=np.full(m,-1.0);b[H]=1;cl=np.zeros(nc+H+1);cl[-1]=1;nl=nc+H+1;nt=nl+sum(ns)
    X=[np.eye(n) for n in ns];Z=[np.eye(n) for n in ns];xl=np.ones(nl);zl=np.ones(nl);y=np.zeros(m)
    D=[M.toarray().reshape(H,n,n) for M,n in zip(Ms,ns)];D=[(d+d.transpose(0,2,1))/2 for d in D];DF=[d.reshape(H,-1) for d in D]
    from scipy.sparse import csr_matrix
    SP={id(F):(F if np.count_nonzero(F)>.08*F.size else csr_matrix(F)) for F in DF}
    def mstep(A,dA):
        a=1.0
        for P,d in zip(A,dA):
            C=np.linalg.cholesky(P);w=np.linalg.solve(C,np.linalg.solve(C,d).T);e=np.linalg.eigvalsh((w+w.T)/2)[0]
            if e<0:a=min(a,-0.97/e)
        return a
    for it in range(maxit):
        rp=b-Ln@xl
        for F,x in zip(DF,X):rp[:H]-=F@x.ravel()
        rl=cl-zl-Ln.T@y;Rd=[-z-(F.T@y[:H]).reshape(z.shape) for F,z in zip(DF,Z)]
        mu=(xl@zl+sum((x*z).sum() for x,z in zip(X,Z)))/nt;pi=abs(rp).max();di=max(abs(rl).max(),max([abs(r).max() for r in Rd] or [0]))
        if verb:print(it,'%.2e %.1e %.1e t=%.8f'%(mu,pi,di,1-xl[-1]),flush=True)
        if mu*nt<tol and pi<tol and di<tol:break
        Zi=[np.linalg.inv(z) for z in Z];Zi=[(z+z.T)/2 for z in Zi]
        S=(Ln*(xl/zl))@Ln.T
        for d,F,x,zi in zip(D,DF,X,Zi):
            n=len(x);U=(d.reshape(H*n,n)@zi).reshape(H,n,n).transpose(1,0,2).reshape(n,H*n);U=(x@U).reshape(n,H,n).transpose(1,0,2).reshape(H,n*n);S[:H,:H]+=SP[id(F)]@U.T
        S=(S+S.T)/2;S[np.arange(m),np.arange(m)]*=1+1e-13
        try:C=np.linalg.cholesky(S)
        except Exception:
            try:S[np.arange(m),np.arange(m)]*=1+1e-10;C=np.linalg.cholesky(S)
            except Exception:break
        from scipy.linalg import cho_solve
        def direc(sig,cx,cz,cX,cZ):
            tl=(sig*mu-cx*cz)/zl-xl-xl*rl/zl;T=[]
            for x,zi,r,dx,dz in zip(X,Zi,Rd,cX,cZ):
                W=sig*mu*zi-x-(x@r+dx@dz)@zi;T.append((W+W.T)/2)
            rh=rp-Ln@tl
            for F,t in zip(DF,T):rh[:H]-=F@t.ravel()
            dy=cho_solve((C,True),rh);dzl=rl-Ln.T@dy;dxl=(sig*mu-cx*cz)/zl-xl-xl*dzl/zl;dX=[];dZ=[]
            for F,x,zi,r,t in zip(DF,X,Zi,Rd,T):
                A=(F.T@dy[:H]).reshape(x.shape);dZ.append(r-A);w=x@A@zi;dX.append(t+(w+w.T)/2)
            return dy,dxl,dzl,dX,dZ
        def steps(dxl,dzl,dX,dZ):
            g=lambda v,d:min(1.0,(-0.97*v[d<0]/d[d<0]).min() if (d<0).any() else 1.0)
            return min(g(xl,dxl),mstep(X,dX)),min(g(zl,dzl),mstep(Z,dZ))
        try:
            z0=[np.zeros_like(x) for x in X];_,dxl,dzl,dX,dZ=direc(0,0*xl,0*xl,z0,z0);ap,ad=steps(dxl,dzl,dX,dZ)
            mua=((xl+ap*dxl)@(zl+ad*dzl)+sum(((x+ap*a)*(z+ad*c)).sum() for x,a,z,c in zip(X,dX,Z,dZ)))/nt;sig=min(1,(mua/mu)**2+1e-6)
            if min(ap,ad)<.1:sig=max(sig,.3)
            dy,dxl,dzl,dX,dZ=direc(sig,dxl,dzl,dX,dZ);ap,ad=steps(dxl,dzl,dX,dZ)
        except np.linalg.LinAlgError:break
        if max(ap,ad)<1e-7:break
        xl=xl+ap*dxl;zl=zl+ad*dzl;y=y+ad*dy;X=[x+ap*a for x,a in zip(X,dX)];Z=[z+ad*a for z,a in zip(Z,dZ)]
    p=np.maximum(-y[:H],0);p/=p.sum();return 1-xl[-1],p,xl[:nc]/sc,X
def separate(l,b,p,q=4,tries=128,seed=1):
    m=l.info[b][3];W=(l.E[b].T@p).reshape(m,m);W=np.ascontiguousarray((W+W.T)/2)
    best=np.zeros(m,np.int32);al=np.zeros(tries);als=np.zeros((tries,m),np.int32)
    v=L.sep(m,ip(W),q,tries,ctypes.c_uint(seed),ip(best),ip(al),ip(als));o=np.argsort(al)
    out=[];seen=set()
    for t in o:
        k=tuple(als[t])
        if k not in seen:seen.add(k);out.append((al[t]/2,k))
        if len(out)>=6:break
    return out,l.I[b]@p
def run(l,finv,rounds=60,cuts=None,extra=None,q=2,verb=True,per=2,tol=1e-9,blocks=None,stopneg=None):
    f=1/finv;cuts=list(cuts or []);have=set(cuts);rng=np.random.default_rng(0);bl=list(range(l.nb)) if blocks is None else blocks
    Ms=[l.M[b] for b in bl];ns=[l.info[b][3] for b in bl]
    if not cuts:
        for r in range(3):
            p=rng.exponential(size=l.H) if r else np.ones(l.H);p/=p.sum()
            for b in l.types:
                o,i=separate(l,b,p,q,32,r);
                for v,k in o[:1]:
                    if (b,k,q) not in have:have.add((b,k,q));cuts.append((b,k,q))
    for r in range(rounds):
        lin=np.array([l.cutcol(b,k,qq,f) for b,k,qq in cuts]).T
        if extra is not None:lin=np.hstack([lin,extra])
        t0=time.time();t,p,lam,Q=solve(lin,Ms,ns,l.H,tol=tol);mn=(p@lin).min();added=0;worst=0
        t1=time.time()
        for b in l.types:
            o,i=separate(l,b,p,q,192,r+17)
            for v,k in o[:per]:
                w=v-f*i
                if w<mn-1e-7*0-1e-8:
                    worst=min(worst,w-mn)
                    if (b,k,q) not in have:have.add((b,k,q));cuts.append((b,k,q));added+=1
        if verb:print('1/f=%.4f r%d t=%.3e cuts %d viol %.2e added %d (%.1fs %.1fs)'%(finv,r,t,lin.shape[1],worst,added,t1-t0,time.time()-t1),flush=True)
        if t>1e-7 or not added:break
        if stopneg and worst>-stopneg*abs(t):break
    return t,p,lam,Q,cuts
def forb(k,free=()):
    """colours 1..k-1 = distance (2 also for identical), 0 = distance >=k. odd girth >= 2k+1"""
    F=[]
    for a in range(k):
        for b in range(a,k):
            for c in range(b,k):
                t=(a,b,c)
                if a==0:
                    if b>0 and b+c<k: F.append(t)   # walk of length b+c<k
                else:
                    if (a+b+c)%2 and a+b+c<2*k+1:F.append(t)
                    elif a+b<c and not (a+b+c)%2:F.append(t)
    return F
