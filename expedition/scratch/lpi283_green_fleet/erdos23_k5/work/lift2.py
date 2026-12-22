import ctypes,numpy as np,time,os,sys,itertools
from scipy.linalg import cho_factor,cho_solve
from scipy.sparse import csr_matrix
L=ctypes.CDLL(os.path.dirname(os.path.abspath(__file__))+'/gen2.so')
L.sep.restype=ctypes.c_double;L.ncoo.restype=ctypes.c_long;L.nstat.restype=ctypes.c_long
ip=lambda a:a.ctypes.data_as(ctypes.c_void_p)
def forb(k,nc=None):
    """colours 1..nc-1 = shortest walk length, 0 = none of length <= nc-1; odd girth >= 2k+1"""
    nc=nc or k;F=[]
    for a in range(nc):
        for b in range(a,nc):
            for c in range(b,nc):
                if a==0:
                    if b>0 and b+c<nc:F.append((a,b,c))
                elif (a+b+c)%2 and a+b+c<2*k+1:F.append((a,b,c))
                elif a+b<c and (a+b+c)%2==0:F.append((a,b,c))
    return F
class Lift:
    def __init__(s,n,nc,fb,lb=0,smin=None,verb=True):
        s.n,s.nc,s.forb,s.lb=n,nc,fb,lb
        a=np.array([x for t in fb for x in t],np.int32);s.H=L.build(n,nc,lb,ip(a),len(fb));smin=(n%2 if smin is None else smin);s.nb=L.blocks(n,smin)
        s.info=[];s.flags=[]
        for b in range(s.nb):
            o=np.zeros(4,np.int32);L.binfo(b,ip(o));s.info.append(tuple(int(x) for x in o));f=np.zeros(o[3],np.uint64);L.bflags(b,ip(f));s.flags.append([int(x) for x in f])
        def g(w,k):
            o=np.zeros((L.ncoo(w),k),np.int32);L.gcoo(w,ip(o));return o
        s.coo,s.ecoo,s.ind=g(0,5),g(1,5),g(2,3);s.fact=1
        for i in range(2,n+1):s.fact*=i
        s.M=[];s.E=[];s.I=[]
        for b,(k,e,t,m) in enumerate(s.info):
            c=s.coo[s.coo[:,0]==b];s.M.append((np.ascontiguousarray(c[:,1]),np.ascontiguousarray(c[:,2]),np.ascontiguousarray(c[:,3]),c[:,4]/s.fact))
            if e==1:
                c=s.ecoo[s.ecoo[:,0]==b];s.E.append(csr_matrix((c[:,4]/s.fact,(c[:,1],c[:,2]*m+c[:,3])),shape=(s.H,m*m)))
                i=np.zeros(s.H);c=s.ind[s.ind[:,0]==b];i[c[:,1]]=c[:,2]/s.fact;s.I.append(i)
            else:s.E.append(None);s.I.append(None)
        s.types=[b for b in range(s.nb) if s.info[b][1]==1]
        s.g=np.zeros((s.H,n,n),np.int32);s.l=np.zeros((s.H,n),np.int32)
        for h in range(s.H):
            o=np.zeros((n,n),np.int32);q=np.zeros(n,np.int32);L.get(n,h,ip(o),ip(q));s.g[h]=o;s.l[h]=q
        if verb:print('H',s.H,'blocks',[i[3] for i in s.info],flush=True)
    def typ(s,b):
        k=s.info[b][0];o=np.zeros((k,k),np.int32);q=np.zeros(k,np.int32)
        if k:L.get(k,s.info[b][2],ip(o),ip(q))
        return o,q
    def pats(s,b): # (label rel r0, colours to r0..)
        k=s.info[b][0];r=[]
        for f in s.flags[b]:
            q=[]
            for _ in range(k):q.append(f%s.nc);f//=s.nc
            r.append((f if s.lb else 0,tuple(q[::-1])))
        return r
    def cutcol(s,b,c,q,f):
        x=np.asarray(c)/q;C=(np.outer(x,x)+np.outer(1-x,1-x)).ravel();return s.E[b]@C/2-f*s.I[b]
    def stat(s,m,f):
        c=L.stat(s.n,m);o=np.zeros((L.nstat(),4),np.int32);k=np.zeros(c,np.uint64);L.gstat(ip(o),ip(k))
        A=np.zeros((s.H,c));A[o[:,1],o[:,0]]=(o[:,3]-2*f*o[:,2])/s.fact;return A,[int(x) for x in k]
    def cycle_ids(s,c,colour):
        """distribution of n uniform points on Z_c (and uniform cut position when labelled); colour(d) for cyclic distance d"""
        n=s.n;V=np.array(list(itertools.product(range(c),repeat=n-1)),np.int32);V=np.hstack([np.zeros((len(V),1),np.int32),V])
        d=(V[:,:,None]-V[:,None,:])%c;d=np.minimum(d,c-d);ct=np.array([colour(x) for x in range(c//2+1)],np.int32);g=ct[d].astype(np.int32)
        for i in range(n):g[:,i,i]=0
        cnt=np.zeros(s.H,np.int64)
        for pos in (range(c) if s.lb else [0]):
            # cut with monochromatic edge (pos-1,pos): label of vertex v = parity of (v-pos) mod c
            lab=((V-pos)%c%2).astype(np.int32) if s.lb else np.zeros_like(V)
            lab=np.ascontiguousarray(lab^lab[:,:1]);o=np.zeros(len(V),np.int32);gg=np.ascontiguousarray(g);L.idofs(n,ctypes.c_long(len(V)),ip(gg),ip(lab),ip(o))
            assert o.min()>=0;np.add.at(cnt,o,1)
        return cnt
def solve(lin,Ms,ns,H,free=None,Rs=None,tol=1e-9,verb=False,maxit=80,normf=None,rhs=None):
    """max t : lin@lam + free@g + sum <M_b,R Q_b R'> + s + t = 0, lam>=0, sum lam (+ normf.g) = 1."""
    nc=lin.shape[1];nf=0 if free is None else free.shape[1]
    sc=np.maximum(np.abs(lin).max(0),1e-12);Ln=np.zeros((H+1,nc+1));Ln[:H,:nc]=lin/sc;Ln[H,:nc]=1;Ln[:H,nc]=-1
    if nf:
        sf=np.maximum(np.abs(free).max(0),1e-12);Fr=np.zeros((H+1,nf));Fr[:H]=free/sf
        if normf is not None:Fr[H]=normf/sf
    m=H+1;b=np.full(m,-1.0);b[H]=1
    nl=nc+1+H # lam,u,slacks
    cl=np.zeros(nl);cl[nc]=1;nt=nl+sum(ns)
    X=[np.eye(n) for n in ns];Z=[np.eye(n) for n in ns];xl=np.ones(nl);zl=np.ones(nl);y=np.zeros(m);xf=np.zeros(nf)
    big=[(M if R is None else None) for M,R in zip(Ms,Rs or [None]*len(Ms))]
    Rs=Rs or [None]*len(Ms);N=[len(R) if R is not None else n for R,n in zip(Rs,ns)]
    SP=[csr_matrix((v,(h,i.astype(np.int64)*nn+j)),shape=(H,nn*nn)) for (h,i,j,v),nn in zip(Ms,N)];SPT=[f.T.tocsr() for f in SP]
    up=lambda R,x:x if R is None else R@x@R.T
    dn=lambda R,z:z if R is None else R.T@z@R
    def A(xl_,X_):
        r=Ln@xl_[:nc+1];r[:H]+=xl_[nc+1:]
        for f,R,x in zip(SP,Rs,X_):r[:H]+=f@up(R,x).ravel()
        return r
    def AT(y_):
        zl_=np.empty(nl);zl_[:nc+1]=Ln.T@y_;zl_[nc+1:]=y_[:H];Z_=[]
        for f,R,nn in zip(SPT,Rs,N):
            z=(f@y_[:H]).reshape(nn,nn);z=dn(R,z);Z_.append((z+z.T)/2)
        return zl_,Z_
    def mstep(Cs,dA):
        a=1.0
        for C,d in zip(Cs,dA):
            w=np.linalg.solve(C,np.linalg.solve(C,d).T);e=np.linalg.eigvalsh((w+w.T)/2)[0]
            if e<0:a=min(a,-0.97/e)
        return a
    best=None
    for it in range(maxit):
        rp=b-A(xl,X)
        if nf:rp=rp-Fr@xf
        al_,aZ=AT(y);rl=cl-zl-al_;Rd=[-z-a for z,a in zip(Z,aZ)];rf=-Fr.T@y if nf else np.zeros(0)
        mu=(xl@zl+sum((x*z).sum() for x,z in zip(X,Z)))/nt;pi=abs(rp).max();di=max(abs(rl).max(),max([abs(r).max() for r in Rd] or [0]),abs(rf).max() if nf else 0)
        if verb:print(it,'%.2e %.1e %.1e t=%.8f'%(mu,pi,di,1-xl[nc]),flush=True)
        if mu*nt<tol and pi<tol and di<tol:break
        Zi=[np.linalg.inv(z) for z in Z];Zi=[(z+z.T)/2 for z in Zi]
        w=xl/zl;S=(Ln*w[:nc+1])@Ln.T;S[np.arange(H),np.arange(H)]+=w[nc+1:]
        SS=np.zeros((H,H))
        for (h,i,j,v),R,x,zi,nn in zip(Ms,Rs,X,Zi,N):
            xx=np.ascontiguousarray(up(R,x));zz=np.ascontiguousarray(up(R,zi));L.schur(H,nn,ctypes.c_long(len(h)),ip(h),ip(i),ip(j),ip(v),ip(xx),ip(zz),ip(SS))
        dg=np.diag(SS).copy();SS=np.triu(SS);SS=SS+SS.T;SS[np.arange(H),np.arange(H)]=dg;S[:H,:H]+=SS
        S[np.arange(m),np.arange(m)]*=1+1e-13
        try:C=cho_factor(S,lower=True,check_finite=False)
        except Exception:
            try:S[np.arange(m),np.arange(m)]*=1+1e-10;C=cho_factor(S,lower=True,check_finite=False)
            except Exception:break
        if nf:
            SF=cho_solve(C,Fr,check_finite=False);K=Fr.T@SF;K=(K+K.T)/2;K[np.arange(nf),np.arange(nf)]+=1e-14*np.trace(K)/nf
            try:KC=cho_factor(K,lower=True)
            except Exception:
                K[np.arange(nf),np.arange(nf)]+=1e-11*np.trace(K)/nf
                try:KC=cho_factor(K,lower=True)
                except Exception:break
        def ssolve(r1,r2):
            v=cho_solve(C,r1,check_finite=False)
            if not nf:return v,np.zeros(0)
            dxf=cho_solve(KC,Fr.T@v-r2);return v-SF@dxf,dxf
        def direc(sig,cx,cz,cX,cZ):
            tl=(sig*mu-cx*cz)/zl-xl-xl*rl/zl;T=[]
            for x,zi,r,dx,dz in zip(X,Zi,Rd,cX,cZ):
                W=sig*mu*zi-x-(x@r+dx@dz)@zi;T.append((W+W.T)/2)
            rh=rp-A(tl,T);dy,dxf=ssolve(rh,rf)
            # one refinement step on the reduced system is omitted; residuals are re-measured each iteration
            al2,aZ2=AT(dy);dzl=rl-al2;dxl=(sig*mu-cx*cz)/zl-xl-xl*dzl/zl;dX=[];dZ=[]
            for x,zi,r,t,a in zip(X,Zi,Rd,T,aZ2):
                dZ.append(r-a);w_=x@a@zi;dX.append(t+(w_+w_.T)/2)
            return dy,dxf,dxl,dzl,dX,dZ
        try:
            CX=[np.linalg.cholesky(x) for x in X];CZ=[np.linalg.cholesky(z) for z in Z]
            g=lambda v,d:min(1.0,(-0.97*v[d<0]/d[d<0]).min() if (d<0).any() else 1.0)
            steps=lambda dxl,dzl,dX,dZ:(min(g(xl,dxl),mstep(CX,dX)),min(g(zl,dzl),mstep(CZ,dZ)))
            z0=[np.zeros_like(x) for x in X];_,_,dxl,dzl,dX,dZ=direc(0,0*xl,0*xl,z0,z0);ap,ad=steps(dxl,dzl,dX,dZ)
            mua=((xl+ap*dxl)@(zl+ad*dzl)+sum(((x+ap*a)*(z+ad*c)).sum() for x,a,z,c in zip(X,dX,Z,dZ)))/nt;sig=min(1,(mua/mu)**2+1e-6)
            if min(ap,ad)<.1:sig=max(sig,.3)
            dy,dxf,dxl,dzl,dX,dZ=direc(sig,dxl,dzl,dX,dZ);ap,ad=steps(dxl,dzl,dX,dZ)
        except np.linalg.LinAlgError:break
        if max(ap,ad)<1e-7:break
        xl=xl+ap*dxl;xf=xf+ap*dxf;zl=zl+ad*dzl;y=y+ad*dy;X=[x+ap*a for x,a in zip(X,dX)];Z=[z+ad*a for z,a in zip(Z,dZ)]
    p=np.maximum(-y[:H],0);p/=p.sum()
    return dict(t=1-xl[nc],p=p,lam=xl[:nc]/sc,g=xf/sf if nf else None,Q=X,s=xl[nc+1:],it=it,pi=pi,di=di,mu=mu)
def separate(l,b,p,q=2,tries=128,seed=1,init=None,nout=6):
    m=l.info[b][3];W=(l.E[b].T@p).reshape(m,m);W=np.ascontiguousarray((W+W.T)/2)
    best=np.zeros(m,np.int32);al=np.zeros(tries);als=np.zeros((tries,m),np.int32)
    ini=np.zeros((1,m),np.int32) if init is None else np.ascontiguousarray(np.array(init,np.int32));ni=0 if init is None else len(ini)
    v=L.sep(m,ip(W),q,tries,ctypes.c_uint(seed),ip(best),ip(al),ip(als),ip(ini),ni);o=np.argsort(al)
    out=[];seen=set()
    for t in o:
        k=tuple(int(x) for x in als[t]);k=min(k,tuple(q-x for x in k))
        if k not in seen:seen.add(k);out.append((al[t]/2,k))
        if len(out)>=nout:break
    return out,l.I[b]@p
def chi_rule(l,b):
    return tuple(2*x[0] for x in l.pats(b))
def run(l,f,rounds=20,cuts=None,free=None,Rs=None,verb=True,per=2,tol=1e-9,blocks=None,seedcuts=3,stop=1e-7,filt=None):
    bl=[b for b in range(l.nb) if Rs is None or Rs[b] is None or Rs[b].shape[1]] if blocks is None else blocks
    Ms=[l.M[b] for b in bl];R=None if Rs is None else [Rs[b] for b in bl];ns=[l.info[b][3] if (Rs is None or Rs[b] is None) else Rs[b].shape[1] for b in bl]
    cuts=list(cuts or []);have=set(cuts);rng=np.random.default_rng(0)
    if not cuts:
        for r in range(seedcuts):
            p=rng.exponential(size=l.H) if r else np.ones(l.H);p/=p.sum()
            for b in l.types:
                o,i=separate(l,b,p,2,32,r)
                for v,k in o[:1]:
                    if (b,k) not in have and (filt is None or filt(b,k)):have.add((b,k));cuts.append((b,k))
    res=None
    for r in range(rounds):
        lin=np.array([l.cutcol(b,k,2,f) for b,k in cuts]).T
        t0=time.time();res=solve(lin,Ms,ns,l.H,free=free,Rs=R,tol=tol);p=res['p'];mn=(p@lin).min();added=0;worst=0;t1=time.time()
        for b in l.types:
            o,i=separate(l,b,p,2,192,r+17,nout=per+4);z=0
            for v,k in o:
                w=v-f*i
                if w<mn-1e-8 and (b,k) not in have and (filt is None or filt(b,k)):
                    worst=min(worst,w-mn);have.add((b,k));cuts.append((b,k));added+=1;z+=1
                    if z>=per:break
        if verb:print('1/f=%.4f r%d t=%.3e cuts %d viol %.2e added %d it %d pi %.0e di %.0e (%.1fs %.1fs)'%(1/f,r,res['t'],lin.shape[1],worst,added,res['it'],res['pi'],res['di'],t1-t0,time.time()-t1),flush=True)
        if res['t']>stop or not added:break
    res['cuts']=cuts[:lin.shape[1]];res['allcuts']=cuts;res['bl']=bl;return res
