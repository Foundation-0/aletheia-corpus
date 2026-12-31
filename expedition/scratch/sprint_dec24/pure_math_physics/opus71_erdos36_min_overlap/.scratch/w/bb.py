"""Float discovery: branch and bound over (E, alpha_m, beta_m : m in S). Produces certificates.
Certificate j: u1,u2,p_m,q_m (test function psi), tangent centres c, free gradient g, tangent points z -> Phi, lambda
D_j(y) = V_j - g.(y-c) - w.(y-c)^2  >= 0  with V_j computed at fixed Omega0:  V = K0+lam-int(lam-Phi)+ - Om0*int psi+
"""
import os
for v in("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","RAYON_NUM_THREADS"):os.environ.setdefault(v,"1")
import numpy as np, clarabel, scipy.sparse as sp, time, sys, pickle, heapq
def cint(xi,a,b): return (np.sin(xi*b)-np.sin(xi*a))/xi
def sint(xi,a,b): return (np.cos(xi*a)-np.cos(xi*b))/xi
class Prob:
    def __init__(s,freqs,S,nf,nM,Om0):
        s.fr=list(freqs);s.S=list(S);s.nf=nf;s.nM=nM;s.Om=Om0
        s.dims=["E"]+[(k,m) for m in S for k in "ab"];s.nd=len(s.dims)
        ef=np.linspace(-1,1,nf+1);eM=np.linspace(-2,2,nM+1);n=s.n=nf+nM
        s.xi=np.array([np.pi*m/2 for m in s.fr]);s.s=2*np.sin(s.xi)/s.xi;s.s[abs(s.s)<1e-12]=0
        s.al=np.array([cint(x,ef[:-1],ef[1:]) for x in s.xi]);s.be=np.array([sint(x,ef[:-1],ef[1:]) for x in s.xi])
        s.Am=np.array([cint(x,eM[:-1],eM[1:]) for x in s.xi]);s.Bm=np.array([sint(x,eM[:-1],eM[1:]) for x in s.xi])
        s.E=np.diff(ef**2)/2;s.EM=np.diff(eM**2)/2;s.M2=np.diff(eM**3)/3;s.hf=np.diff(ef);s.hM=np.diff(eM)
        s.ix={m:i for i,m in enumerate(s.fr)}
        # fine grids for evaluating integrals
        s.X=(np.arange(16000)+.5)/16000*4-2;s.dX=4/16000
        s.T=(np.arange(8000)+.5)/8000*2-1;s.dT=2/8000
        s.CX=np.cos(np.outer(s.xi,s.X));s.SX=np.sin(np.outer(s.xi,s.X));s.CT=np.cos(np.outer(s.xi,s.T));s.ST=np.sin(np.outer(s.xi,s.T))
        s.build();s.wt=np.array([6.]+[2.7,2.7]+[.6]*(2*len(s.S)-2))
    def build(s):
        # variables: f, M, tau(slack, elastic) ; minimise tau s.t. M<=Om0+tau  (elastic value = Om)
        nf,nM=s.nf,s.nM;n=nf+nM+1;s.nv=n
        F=lambda v:np.r_[v,np.zeros(nM+1)];G=lambda v:np.r_[np.zeros(nf),v,0]
        eq=[F(s.hf),G(s.hM),G(s.EM)+2*F(s.E)]+[G(s.Bm[i])+s.s[i]*F(s.be[i]) for i in range(len(s.fr))]
        s.beq=[1.,1.,0.]+[0.]*len(s.fr)
        s.Aeq=sp.csc_matrix(np.array(eq))
        s.F=F;s.G=G
        I=sp.eye
        s.Abox=sp.vstack([sp.hstack([-I(nf),sp.csc_matrix((nf,nM+1))]),sp.hstack([I(nf),sp.csc_matrix((nf,nM+1))]),
           sp.hstack([sp.csc_matrix((nM,nf)),-I(nM),sp.csc_matrix((nM,1))]),sp.hstack([sp.csc_matrix((nM,nf)),I(nM),-np.ones((nM,1))])]).tocsc()
        s.bbox=np.r_[np.zeros(nf),np.ones(nf),np.zeros(nM),np.zeros(nM)]
        soc=[];bs=[];cones=[]
        for i in range(len(s.fr)):
            t=s.s[i]*F(s.al[i])-G(s.Am[i])
            soc+=[-t,-2*F(s.al[i]),-2*F(s.be[i]),-t];bs+=[1.,0.,0.,-1.];cones.append(clarabel.SecondOrderConeT(4))
        t=G(s.M2)/2;soc+=[-t,-2*F(s.E),-t];bs+=[1-1/3,0.,-1-1/3];cones.append(clarabel.SecondOrderConeT(3))
        s.Asoc=sp.csc_matrix(np.array(soc));s.bsoc=np.array(bs);s.csoc=cones
        s.dv=[F(s.E)]+[F(s.al[s.ix[m]] if k=="a" else s.be[s.ix[m]]) for k,m in s.dims[1:]]
    def solve(s,lo,hi):
        c=(lo+hi)/2;rows=[];b=[]
        # moment constraint: M2 <= 2/3+2 sec(E)
        rows.append(s.G(s.M2)-4*c[0]*s.dv[0]);b.append(2/3-2*lo[0]*hi[0])
        for j,m in enumerate(s.S):
            i=s.ix[m];a=1+2*j
            rows.append(-s.G(s.Am[i])+s.s[i]*s.F(s.al[i])-2*c[a]*s.dv[a]-2*c[a+1]*s.dv[a+1]);b.append(-lo[a]*hi[a]-lo[a+1]*hi[a+1])
        for d in range(s.nd):
            rows+=[s.dv[d],-s.dv[d]];b+=[hi[d],-lo[d]]
        nr=len(rows)
        A=sp.vstack([s.Aeq,sp.csc_matrix(np.array(rows)),s.Abox,s.Asoc]).tocsc();bb=np.r_[s.beq,b,s.bbox,s.bsoc]
        cones=[clarabel.ZeroConeT(len(s.beq)),clarabel.NonnegativeConeT(nr+len(s.bbox))]+s.csoc
        q=np.zeros(s.nv);q[-1]=1
        st=clarabel.DefaultSettings();st.verbose=False;st.time_limit=6.;st.max_iter=100
        sol=clarabel.DefaultSolver(sp.csc_matrix((s.nv,s.nv)),q,A,bb,cones,st).solve()
        z=np.array(sol.z);x=np.array(sol.x);stt=str(sol.status);s.lastx=x
        if not np.all(np.isfinite(z)):return None
        ne=len(s.beq);y=z[:ne];r=z[ne:ne+nr];so=z[ne+nr+len(s.bbox):]
        nfq=len(s.fr)
        # Stationarity on M: psi = -(sum of dual rows on M density)
        # psi(x)*: coefficient so that  M-part of A^T z = density*hM ; psi := -(density without box rows)
        u0=-y[1];u1=-y[2];q_=-y[3:3+nfq]
        so1=so[:4*nfq].reshape(nfq,4);soE=so[4*nfq:]
        lam=so1[:,0]+so1[:,3]   # multiplier of A_m + |F|^2 - s al <=0
        p=-lam.copy();p2=np.zeros(nfq)
        for j,m in enumerate(s.S):
            p[s.ix[m]]+=r[1+j]
        u2=-r[0]+(soE[0]+soE[2])/2
        zp=np.zeros((nfq,2))
        ok=lam>1e-13
        zp[ok,0]=-so1[ok,1]/lam[ok];zp[ok,1]=-so1[ok,2]/lam[ok]
        cert=dict(u1=u1,u2=u2,p=p,q=q_,c=c)
        g=np.array([r[1+len(s.S)+2*d]-r[2+len(s.S)+2*d] for d in range(s.nd)])
        cert["g"]=g # multiplier of (y-c): objective + g*(y-c)
        # effective tangent points: for non-S : zp ; for S combos handled in finish
        F=x[:s.nf];cert["yp"]=np.array([v[:s.nf]@F for v in s.dv]);cert["z"]=np.where(ok[:,None],zp,np.c_[s.al@F,s.be@F]);cert["Ez"]=float(s.E@F)
        s.yp=cert["yp"];return s.finish(cert),sol.obj_val,stt
    def finish(s,C):
        """normalise, compute Phi, lam, psi-shift u0 optimally, V"""
        p,q,u1,u2,c,g=C["p"],C["q"],C["u1"],C["u2"],C["c"],C["g"]
        ps=u1*s.X+u2*s.X**2+p@s.CX+q@s.SX
        # E[int M psi] - Om int (psi+u0)+ + u0 maximal over u0: int 1[psi+u0>0]=1/Om
        k=int(round(1/s.Om/s.dX));u0=-np.partition(ps,len(ps)-k)[len(ps)-k]
        I=np.maximum(ps+u0,0).sum()*s.dX
        # Phi coefficients on cos/sin(xi t), t ; const K0
        ca=p*s.s;sb=-q*s.s;K0=u0+2/3*u2;e=-2*u1
        w=np.zeros(s.nd);z=C["z"].copy()
        Sset={m:j for j,m in enumerate(s.S)}
        for i,m in enumerate(s.fr):
            if m in Sset: zz=c[1+2*Sset[m]:3+2*Sset[m]];w[1+2*Sset[m]:3+2*Sset[m]]=p[i]
            else: zz=z[i]
            z[i]=zz
            ca[i]+=-2*p[i]*zz[0];sb[i]+=-2*p[i]*zz[1];K0+=p[i]*(zz@zz)
        e+=4*u2*c[0];K0-=2*u2*c[0]**2;w[0]=-2*u2
        # free gradient g: add +g.(y-c) to linear part, subtract in D
        e+=g[0];K0-=g[0]*c[0]
        for j,m in enumerate(s.S):
            i=s.ix[m];ca[i]+=g[1+2*j];sb[i]+=g[2+2*j];K0-=g[1+2*j]*c[1+2*j]+g[2+2*j]*c[2+2*j]
        Ph=e*s.T+ca@s.CT+sb@s.ST
        srt=np.sort(Ph);k=len(srt)//2;lamb=srt[k]
        J=np.maximum(lamb-Ph,0).sum()*s.dT
        V=K0+lamb-J-s.Om*I
        # normalise so that I=1
        bad=[i for i,m in enumerate(s.fr) if m not in Sset and p[i]>0]
        C=dict(u0=u0/I,u1=u1/I,u2=u2/I,p=p/I,q=q/I,c=c,g=g/I,z=z,w=w/I,lam=lamb/I,V=V/I,bad=len(bad))
        return C
    def clean(s,C):
        p=C["p"].copy()
        for i,m in enumerate(s.fr):
            if m not in s.S and p[i]>0:p[i]=0
        C=dict(C);C["p"]=p;return s.finish(C)
def boxmin(Cs,lo,hi):
    """vectorised min over box of V-g(y-c)-w(y-c)^2 ; Cs: dict arrays"""
    a=lo-Cs["c"];b=hi-Cs["c"];g=Cs["g"];w=Cs["w"]
    fa=-g*a-w*a*a;fb=-g*b-w*b*b
    m=np.minimum(fa,fb)
    # if w<0 (convex) interior min
    with np.errstate(divide='ignore',invalid='ignore'):
        yv=np.where(w<0,-g/(2*w),np.inf)
    ins=(w<0)&(yv>a)&(yv<b);m=np.where(ins,np.where(ins,g*g/(4*np.where(w==0,1,w)),0),m)
    return Cs["V"]+m.sum(1),m
def bandb(P,root,T,tolV=2e-7,log=True,seedc=None,maxcert=100000):
    certs=list(seedc or []);arr=None
    def pack():
        return dict(V=np.array([c["V"] for c in certs]),c=np.array([c["c"] for c in certs]),g=np.array([c["g"] for c in certs]),w=np.array([c["w"] for c in certs]))
    if certs:arr=pack()
    leaves=[];stack=[(tuple(root[0]),tuple(root[1]),0)];t0=time.time();ns=0;fails=0
    vol=0.;V0=np.prod(np.array(root[1])-root[0])
    while stack:
        if time.time()-t0>T:break
        lo,hi,dep=stack.pop();lo=np.array(lo);hi=np.array(hi)
        sc=None
        if arr is not None:
            v,m=boxmin(arr,lo,hi);j=int(np.argmax(v))
            if v[j]>=tolV:leaves.append((lo,hi,j));vol+=np.prod(hi-lo)/V0;continue
        r=P.solve(lo,hi);ns+=1
        if r is None:C=None
        else:
            C=P.clean(r[0])
        if C is not None and np.isfinite(C["V"]):
            certs.append(C)
            one=dict(V=np.array([C["V"]]),c=C["c"][None],g=C["g"][None],w=C["w"][None])
            if arr is None:arr=one
            else:arr={k:np.concatenate([arr[k],one[k]]) for k in arr}
            v1,m1=boxmin(one,lo,hi)
            if v1[0]>=tolV:leaves.append((lo,hi,len(certs)-1));vol+=np.prod(hi-lo)/V0;continue
            y=np.clip(P.yp,lo+.1*(hi-lo),hi-.1*(hi-lo));sc=P.wt*(hi-y)*(y-lo)
        else:fails+=1;sc=(hi-lo)*np.array([1.]+[.3]*(P.nd-1))
        d=int(np.argmax(sc+1e-12*(hi-lo)));mid=(lo[d]+hi[d])/2
        if hi[d]-lo[d]<2e-4:
            print("STUCK",lo,hi,r[1:] if r else None,v1,flush=True);return None
        l2=lo.copy();l2[d]=mid;h1=hi.copy();h1[d]=mid
        ch=[(tuple(lo),tuple(h1),dep+1),(tuple(l2),tuple(hi),dep+1)]
        stack+=ch
        if log and ns%100==0:print(ns,"leaves",len(leaves),"stack",len(stack),"dep",dep,"fails",fails,"done %.4f"%vol,round(time.time()-t0,1),flush=True)
    return dict(leaves=leaves,certs=certs,stack=stack,ns=ns,time=time.time()-t0,vol=vol)
if __name__=="__main__":
    Om=float(sys.argv[1]);S=[int(z) for z in sys.argv[2].split(",")];T=float(sys.argv[3]);nf,nM=int(sys.argv[4]),int(sys.argv[5])
    fr=sorted(set(list(range(1,37))+[m+.5 for m in range(1,20)]+S))
    P=Prob(fr,S,nf,nM,Om)
    lo=[0.]+[0.,-.6367]+[-.6367]*(2*len(S)-2);hi=[.5]+[.6367]*(2*len(S))
    r=bandb(P,(np.array(lo),np.array(hi)),T)
    if r:
        print("done" if not r["stack"] else "INCOMPLETE",r["ns"],"certs",len(r["certs"]),"leaves",len(r["leaves"]),"stack",len(r["stack"]),"vol",r["vol"],round(r["time"],1))
        pickle.dump(dict(Om=Om,S=S,fr=fr,root=(lo,hi),**r),open("bb_%s_%s.pkl"%(sys.argv[1],"_".join(map(str,S))),"wb"))
