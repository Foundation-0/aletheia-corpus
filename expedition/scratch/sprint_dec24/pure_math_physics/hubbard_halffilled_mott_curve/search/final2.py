"""PH-reduced float solve -> unfolded, projected, exact integer certificate (search side, not trusted).
final2.py solve tag seeds2-expression ; final2.py round tag bits"""
import sys,json,gzip;from fam2 import *;import unfold as uf
import sfprob
from final import orbit_cols as _oc,actS,orbits as _orb
import final,scipy.sparse.linalg as sla
from fractions import Fraction as Fr
UQ=Fr(os.environ.get('UU','8'))
os.environ['UU']=repr(float(UQ))
def keep(tag,thr,kinds='mt'):
    import prune3
    p=sf_load(tag);s=pickle.load(open(TMP+'/'+tag+'.sol','rb'));use={'m':{},'t':{}}
    for (sec,ir,c,nn),X,B,k in zip(p.d['blocks'],s['X'],p.B,p.K):
        kd='mmzt'[sec];M=np.asarray(B@s['y']).reshape(k,k);w=2 if ir=='E' else 1
        for a,i in enumerate(c): o=prune3.orb(p.d['seeds'][i],kd);use[kd][o]=use[kd].get(o,0)+w*X[a,a]*M[a,a]
    T=sum(sum(u.values()) for u in use.values());f=prune3.f;out={}
    for kd in 'mt':
        q=[o for o,v in use[kd].items() if v>=thr*T];print('keep',tag,kd,len(q),'of',len(use[kd]))
        out[kd]=sorted({(tuple((f(g,x),f(g,y)) for x,y in o[0]),f(g,o[1])) for o in q for g in G4})
    return out
def fam_(*parts):
    m=[];t=[]
    for z in parts:
        if isinstance(z,dict): m+=z['m'];t+=z['t']
        elif isinstance(z,str): m+=S2(z,'m');t+=S2(z,'t')
        else: m+=z
    return dict(m=m,t=t)
def skey(s,k): D,r=s;return (tuple(sorted(D)),r) if k=='m' else ((D[0],)+tuple(sorted(D[1:])),(0,0))
# ---- marked particle-hole map for triplet strings (first pair marked)
def mcontr(j,D): return [(D[:q]+D[q+1:],D[q]) for q in range(len(D)) if D[q][0]==j]
def mmul(D,D2):
    if not D: return [tuple(D2)]
    p,t=D[0],D[1:];o=[(p,)+d for d in mmul(t,D2)]
    for r,q in mcontr(p[1],tuple(D2)): o+=[((p[0],q[1],p[2]+q[2]),)+d for d in mmul(t,r)]
    return o
def mtheta(D):
    if not D: return {():1}
    a,r=D[0],tuple(D[1:]);out={};e=uf.eps(a[0])*uf.eps(a[1])
    def add(d,v): d=tuple(sorted(d));out[d]=out.get(d,0)+v
    s=1 if a[2] else -1
    for d,v in mtheta(r).items():
        if a[0]==a[1] and not a[2]: add(d,2*e*v)
        for z in mmul(((a[1],a[0],a[2]),),d): add(z,s*e*v)
    for q in range(len(r)):
        if r[q][0]==a[1]:
            for d,v in mtheta(r[:q]+((a[0],r[q][1],a[2]+r[q][2]),)+r[q+1:]).items(): add(d,-v)
    return {d:v for d,v in out.items() if v}
def ThT(sd):
    D,_=sd;out={}
    for d,v in mtheta(tuple((i,j,int(q==0)) for q,(i,j) in enumerate(D))).items():
        m=[z for z in d if z[2]];
        if len(m)!=1 or m[0][2]!=1: raise SystemExit('mark')
        k=((m[0][:2],)+tuple(sorted(z[:2] for z in d if not z[2])),(0,0));out[k]=out.get(k,0)+v
    return out
def closureT(S):
    S={skey(s,'t') for s in S};todo=list(S)
    while todo:
        n=[]
        for s in todo:
            for k in ThT(s):
                if k not in S: S.add(k);n.append(k)
        todo=n
    return S
def family(sd):
    m=uf.closure(sd['m']);t=closureT(sd['t']);print('seeds m',len(sd['m']),'->',len(m),' t',len(sd['t']),'->',len(t));return sorted(m),sorted(t)
def reps_cols(S,kd):
    final.poly=(lambda s:half([a for a,b in s[0]],[b for a,b in s[0]],s[1])) if kd=='m' else sfprob.tpoly
    # small representatives first, so that dependent high strings are dropped
    S=sorted(S,key=lambda s:(len(s[0]),s));reps=_orb(S);C=_oc(reps);used=sorted({a for c in C.values() for a,_,_ in c});ren={a:i for i,a in enumerate(used)}
    return [reps[a] for a in used],{ir:[(ren[a],g,nn) for a,g,nn in c] for ir,c in C.items()}
def setup(sd):
    m,t=family(sd);R={};C={}
    for kd,S in (('m',m),('t',t)): R[kd],C[kd]=reps_cols(S,kd)
    print('orbits',{k:len(v) for k,v in R.items()},{k:{i:len(c) for i,c in v.items()} for k,v in C.items()},flush=True)
    return R,C
def cols_of(R,C,kd): return {ir:[(actS(G4[g],R[kd][a]),nn) for a,g,nn in c] for ir,c in C[kd].items()}
def solve(tag,expr):
    t0=time.time();sd=eval(expr);R,C=setup(sd);os.environ['PHS']='1'
    sf_prepare(tag,None,cols={0:cols_of(R,C,'m'),3:cols_of(R,C,'t')});p=sf_load(tag)
    P_,D_,rc,X,y=sf_solve(p,tol=float(os.environ.get('TOL','2e-6')),tlim=float(os.environ.get('CAP','500')),nth=int(os.environ.get('TH','4')))
    pickle.dump(dict(X=X,y=y,P=P_,D=D_,rc=rc,R=R,C=C),open(TMP+'/'+tag+'.fsol','wb'));pickle.dump(dict(X=X,y=y,P=P_,D=D_,rc=rc),open(TMP+'/'+tag+'.sol','wb'));print('RESULT solved P %.8f D %.8f rc %d t %.0f'%(P_,D_,rc,time.time()-t0),flush=True)
def expand_col(rep,g,ir):
    out={}
    for g0 in range(8):
        v=PHI[ir][g0]
        if v:
            s=actS(G4[g0],actS(G4[g],rep));out[s]=out.get(s,0)+v
    return out
def pol(kd,s): return (half([a for a,b in s[0]],[b for a,b in s[0]],s[1]) if kd=='m' else sfprob.tpoly(s))
def Theta(R,C,kd,ir):
    """matrix with Phi(col_i)=sum_j Th_ij col_j in the unnormalised column basis"""
    V=[];W=[];F=uf.Phi if kd=='m' else ThT;mid={}
    def vec(c):
        o={}
        for s,v in c.items():
            for m,w in pol(kd,s).items(): i=mid.setdefault(m,len(mid));o[i]=o.get(i,0)+v*w
        return o
    for a,g,nn in C[kd][ir]:
        c={}
        for s,v in expand_col(R[kd][a],g,ir).items(): c[skey(s,kd)]=c.get(skey(s,kd),0)+v
        q={}
        for s,v in c.items():
            for k,w in F(s).items(): q[k]=q.get(k,0)+v*w
        V.append(vec(c));W.append(vec(q))
    def mat(L): return sp.csr_matrix((np.array([v for o in L for v in o.values()],float),([i for i,o in enumerate(L) for _ in o],[k for o in L for k in o])),shape=(len(L),len(mid)))
    if not V: return np.zeros((0,0))
    A,B=mat(V),mat(W);G=(A@A.T).toarray();H=(B@A.T).toarray();Th=np.linalg.solve(G,H.T).T
    r=abs(B-sp.csr_matrix(np.round(Th,9))@A).max();
    if r>1e-6: raise SystemExit('not Phi-stable %s %s %.2e'%(kd,ir,r))
    return Th
def rnd(tag,bits,n=Fr(1)):
    t0=time.time();s=pickle.load(open(TMP+'/'+tag+'.fsol','rb'));R_,C=s['R'],s['C'];os.environ['PHS']='0';names=list(PHI)
    ft=tag+'_full';sf_prepare(ft,None,cols={0:cols_of(R_,C,'m'),1:cols_of(R_,C,'m'),3:cols_of(R_,C,'t')});p=sf_load(ft)
    secs=[(kd,ir) for kd in 'mt' for ir in names if ir in C[kd] and C[kd][ir]];Xr=dict(zip(secs,s['X']));Xs={}
    for (kd,ir),X in Xr.items():
        nn=np.array([z[2] for z in C[kd][ir]]);G=X/np.outer(nn,nn);Th=Theta(R_,C,kd,ir);Gp=Th.T@G@Th
        if kd=='m': Xs['m',ir]=G/2;Xs['p',ir]=Gp/2
        else: Xs['t',ir]=(G+Gp)/2
    order=[(k,ir) for k in 'mpt' for ir in names if C['t' if k=='t' else 'm'].get(ir)];nz=lambda k,ir:np.array([z[2] for z in C['t' if k=='t' else 'm'][ir]])
    X=[Xs[q]*np.outer(nz(*q),nz(*q)) for q in order]
    if [len(x) for x in X]!=p.K: raise SystemExit('block order')
    R=p.R;N=p.n;j0=np.asarray(R[p.kn].todense()).ravel().nonzero()[0][0];keep=np.array([j for j in range(1,R.shape[1]) if j!=j0])
    Rk=R[:,keep];Br=[(b@Rk).tocsr() for b in p.B];used=np.zeros(len(keep),bool)
    for b in Br: used[np.unique(b.indices)]=True
    Br=[b[:,used].tocsr() for b in Br];Rk=Rk[:,used];cr=Rk.T@p.c
    rp=cr-sum(b.T@x.ravel() for b,x in zip(Br,X));print('unfolded residual max %.2e l1 %.2e'%(np.abs(rp).max(),np.abs(rp).sum()),'t %.1f'%(time.time()-t0),flush=True)
    K=sum((b.T@b) for b in Br).tocsc();K=K+sp.diags(np.full(K.shape[0],1e-12*K.diagonal().max()));print('K',K.shape,K.nnz,flush=True)
    lu_=sla.splu(K.tocsc(),permc_spec='MMD_AT_PLUS_A',diag_pivot_thresh=0.,options=dict(SymmetricMode=True));del K;print('fill',lu_.L.nnz,flush=True);print('factor t %.1f'%(time.time()-t0),flush=True)
    thr=float(os.environ.get('THR','2e-11'))
    for it_ in range(60):
        for _ in range(2):
            rp=cr-sum(b.T@x.ravel() for b,x in zip(Br,X));v=lu_.solve(rp);X=[x+(b@v).reshape(x.shape) for x,b in zip(X,Br)]
        X=[(x+x.T)/2 for x in X];lm=min(np.linalg.eigvalsh(x)[0] for x in X);rp=cr-sum(b.T@x.ravel() for b,x in zip(Br,X))
        print('  projection resid l1 %.1e min eig %.2e'%(np.abs(rp).sum(),lm),flush=True)
        if lm>-3e-12:
            X=[x+(max(0.,-lm)+1e-12)*np.eye(len(x)) for x in X];break
        Y=[]
        for x in X:
            w_,V=np.linalg.eigh(x);q=np.where(w_<10*thr,10*thr-1.9*np.minimum(w_,0),0.);Y.append(x+(V*q)@V.T)
        X=Y
    del lu_
    S=1<<(2*bits);rS=float(S)**.5;Ls=[]
    for x,nn in zip(X,p.nn):
        c=np.linalg.cholesky(x/np.outer(nn,nn));k=len(c);L=[[int(round(float(c[i,j])*rS)) for j in range(i+1)] for i in range(k)]
        for i in range(k): L[i][i]=max(1,L[i][i])
        Ls.append(L)
    ent=np.fromfile(os.path.join(TMP,ft)+'.ent',dtype=np.dtype([('b','i4'),('i','i4'),('j','i4'),('c','i4'),('v0','f8'),('v1','f8')]))
    grad=[0]*N;pack=[]
    for L in Ls:
        k=len(L);A=np.zeros((k,k),object)
        for i in range(k):
            for j in range(i+1): A[i,j]=L[i][j]
        pack.append(A.dot(A.T))
    for b,i,j,c,v,_ in ent.tolist(): grad[c]+=int(round(v))*pack[b][i,j]*(1 if i==j else 2)
    obj=[0]*N;obj[p.k1]=-4*S;UO=Fr(os.environ.get('UOBJ') or UQ);obj[p.kd]=int(UO*S/2);r=[o-g for o,g in zip(obj,grad)]
    rows=[];srcs=[]
    for l in open(os.path.join(TMP,ft)+'.row'):
        t=l.split();k=int(t[1]);rows.append({int(t[2+2*i]):int(float(t[3+2*i])) for i in range(k)});srcs.append(tuple(map(int,t[2+2*k:])))
    pv=p.piv;pr=[rows[k] for k in pv[:,1]];pc={c:i for i,c in enumerate(pv[:,0])};ri=[];ci=[];vv=[]
    for i,q in enumerate(pr):
        for c,v in q.items():
            if c in pc: ri.append(pc[c]);ci.append(i);vv.append(float(v))
    lu=sla.splu(sp.csc_matrix((vv,(ri,ci)),shape=(len(pr),)*2));w=[0]*len(pr)
    for _ in range(4):
        rhs=np.array([float(Fr(r[c],S)) for c in pv[:,0]]);dw=lu.solve(rhs)
        for i,z in enumerate(dw):
            q=int(round(z*2**52));q=q*S>>52
            if q:
                w[i]+=q
                for c,v in pr[i].items(): r[c]-=q*v
    mu=r[p.kn];r[p.kn]=0;lam=r[0];sl1=sum(abs(z)*(1<<p.cls[c][0]) for c,z in enumerate(r) if c);val=Fr(lam,S)+Fr(mu,S)*n-Fr(sl1,S)
    print('EXACT %d/%d = %.12f slack charge %.2e mu %.8f wards %d t %.1f'%(val.numerator,val.denominator,float(val),float(Fr(sl1,S)),float(Fr(mu,S)),sum(1 for z in w if z),time.time()-t0),flush=True)
    LL=dict(zip(order,Ls));flat=lambda D:[[*a,*b] for a,b in D]
    cert=dict(model='2D square Hubbard, t=1, half filling',U=[UO.numerator,UO.denominator],**({'dynamics':[UQ.numerator,UQ.denominator]} if os.environ.get('COMM') else {}),density=[1,1],scale=str(S),mu=str(mu),orbits=[[flat(D),list(r_)] for D,r_ in R_['m']],triplets=[flat(D) for D,_ in R_['t']],
      sectors=[[dict(irrep=ir,cols=[[a,g] for a,g,_ in C['t' if k=='t' else 'm'][ir]],L=[[format(z,'x') for z in q] for q in LL[k,ir]]) for ir in names if (k,ir) in LL] for k in 'mpt'],
      ward=[[list(p.cls[srcs[k][0]][1:]),list(srcs[k][1:]),str(z)] for k,z in zip(pv[:,1],w) if z])
    raw=json.dumps(cert,separators=(',',':')).encode();fn=HERE+'/../cert_'+tag+'.json.gz';gzip.GzipFile(fn,'wb',mtime=0).write(raw);print('certificate bytes',len(raw),'gz',os.path.getsize(fn),'t %.1f'%(time.time()-t0))
if __name__=='__main__':
    if sys.argv[1]=='round': rnd(sys.argv[2],int(sys.argv[3]))
    else: solve(sys.argv[2],sys.argv[3])
