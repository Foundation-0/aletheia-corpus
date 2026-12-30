from ent2 import *
def warm(s,W):
    old=W['C'];n0=len(old);assert s.C[:n0-1]==old[:-1]
    for (p,q),z in zip(W['ov'],W['Z']):
        m=dict(zip(p,q));s.ov.append(s.mk(m));s.Z.append(z);s.cand=[c for c in s.cand if frozenset(c.items())!=frozenset(m.items())]
    D,_=None,None
    k=n0-1;sub=paths(s.n-1);si=paths(k);pi={r:{p:i for i,p in enumerate(v)} for r,v in si.items()}
    for r,v in sub.items():
        t={}
        for i,p in enumerate(v):t.setdefault((p[k],p[k:]),{})[p[:k+1]]=i
        M=np.zeros((len(v),)*2)
        for (r0,_),g in t.items():
            ix=np.array([g[q] for q in si[r0]]);M[np.ix_(ix,ix)]=W['L'][r0]
        s.L[r]=M-np.eye(len(v))*np.log(2)*(s.n-n0)
    s.w=np.zeros(len(s.bonds));wo={}
    ob=[(a,b) for i,a in enumerate(old) for b in old[i+1:] if isnn((a,b))]
    for x,w in zip(ob,W['w']):wo[frozenset(x)]=w
    for i,x in enumerate(s.bonds):s.w[i]=wo.get(frozenset(x),0.)
    return W['b']
def polish(s,b,tmax,save,best=-9):
    t0=time.time();X=[];F=[]
    while time.time()-t0<tmax:
        R,top=s.state(b);M=s.ptr(s.n-1,R);tr=sum((r+1)*np.trace(M[r]) for r in M);lam=0
        for r in M:
            E=fun(s.L[r],lambda w:np.exp(-w/2));lam=max(lam,sl.eigvalsh(E@M[r]@E)[-1])
        bd=-(np.log(lam)+top)/b;print('  polish %.7f  limit %.7f t %.0f'%(bd,-(np.log(tr)+top-np.log(sum((r+1)*np.trace(fun(s.L[r],np.exp)) for r in M)))/b,time.time()-t0),flush=True)
        if bd>best:best=bd;pickle.dump(dict(C=s.C,b=b,L={r:s.L[r].copy() for r in s.L},Z=s.Z,w=s.w,ov=[(o[3],o[4]) for o in s.ov],bound=bd),open(save,'wb'))
        x=np.concatenate([s.L[r].ravel() for r in sorted(s.L)]);f=np.concatenate([logm(M[r]/tr).ravel() for r in sorted(M)])-x
        X.append(x);F.append(f);X=X[-6:];F=F[-6:]
        if len(F)>1:
            dF=np.array([F[i+1]-F[i] for i in range(len(F)-1)]);dX=np.array([X[i+1]-X[i] for i in range(len(F)-1)])
            A=dF@dF.T;g=np.linalg.solve(A+1e-10*np.trace(A)*np.eye(len(A)),dF@f);xn=x+f-g@(dX+dF)
        else:xn=x+f
        o=0
        for r in sorted(s.L):k=s.L[r].size;s.L[r]=xn[o:o+k].reshape(s.L[r].shape);o+=k
    return best
def solve3(s,b,eta,tmax,nov,save,thr=.3,m=8,init_add=0,every=3):
    t0=time.time();X=[];F=[];it=0;hist=0;best=-9
    for _ in range(init_add):
        mm=s.misfits(b);i=int(np.argmax(mm));print('   init add',len(s.cand[i]),'misfit %.2e'%mm[i],flush=True);s.add(i)
    while time.time()-t0<tmax:
        wb=hist%every==every-1;dL,dZ,bd,mx,en=sweep(s,b,eta,wb);x=flat(s.L,s.Z,s.w);f=flat(dL,dZ,0*s.w);nf=np.linalg.norm(f)
        if wb:
            print(f'  it {it} t {time.time()-t0:.0f} b {b:.2f} bound {bd:.6f} E {en:.6f} S {s.sc:.4f} est {en-s.sc/b:.6f} mis {mx:.1e} |f| {nf:.2e}',flush=True)
            pickle.dump(dict(C=s.C,b=b,L=s.L,Z=s.Z,w=s.w,ov=[(o[3],o[4]) for o in s.ov],bound=bd),open(save+'.cur','wb'))
            if nf<thr and hist>=2*every-1:
                if len(s.ov)<nov and s.cand:
                    mm=s.misfits(b);i=int(np.argmax(mm));print('   add',len(s.cand[i]),'misfit %.2e'%mm[i],['%.0e'%q for q in sorted(mm)[::-1][1:5]],flush=True);s.add(i)
                bn=b*(1+np.clip(3*s.sc,-.1,.2));s.scale(bn/b);b=bn;X=[];F=[];hist=0;it+=1;continue
        X.append(x);F.append(f);X=X[-m-1:];F=F[-m-1:]
        if len(F)>1:
            dF=np.array([F[i+1]-F[i] for i in range(len(F)-1)]);dX=np.array([X[i+1]-X[i] for i in range(len(F)-1)])
            A=dF@dF.T;g=np.linalg.solve(A+1e-9*np.trace(A)*np.eye(len(A)),dF@f);xn=x+f-g@(dX+dF)
        else:xn=x+f
        unflat(s,xn);it+=1;hist+=1
    return b
if __name__=='__main__':
    nm,b,tm,tp,nov,ws,ia=sys.argv[1],float(sys.argv[2]),float(sys.argv[3]),float(sys.argv[4]),int(sys.argv[5]),sys.argv[6],int(sys.argv[7])
    C=CL[nm]+[c0];s=Ent2(C,0 if ws!='-' else 2);print(nm,len(C),len(s.bonds),flush=True)
    if ws!='-':b=warm(s,pickle.load(open(ws,'rb')))
    b=solve3(s,b,.35,tm,nov,f'search/w_{nm}.pkl',init_add=ia)
    print('POLISH ov',[o[0] for o in s.ov]);print('FINAL',polish(s,b,tp,f'search/w_{nm}.pkl'),'b',b)
