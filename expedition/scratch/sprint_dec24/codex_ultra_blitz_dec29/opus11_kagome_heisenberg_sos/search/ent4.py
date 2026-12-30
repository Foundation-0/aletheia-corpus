from ent3 import *
import ent,ent2,ent3
DL=[1e-5]
def logr(M):
    w,v=sl.eigh(M,check_finite=False);return (v*np.log(np.maximum(w,0)+DL[0]*0.01))@v.T
ent.logm=logr;ent3.logm=logr
def pick(s,k,big):
    # overlaps: prefer maps covering the new sites, distinct (P,gP) site sets
    got=0
    for m in list(s.cand):
        if got>=k:break
        if len(m)<big or len(m)>=12:continue
        key=(frozenset(m),frozenset(m.values()))
        if key in s.used or (key[1],key[0]) in s.used:continue
        s.used.add(key);s.add(s.cand.index(m));got+=1;print('  pick',len(m),sorted(m.items())[:3],flush=True)
if __name__=='__main__':
    nm,tm,tp,ws,k,eta=sys.argv[1],float(sys.argv[2]),float(sys.argv[3]),sys.argv[4],int(sys.argv[5]),float(sys.argv[6])
    C=CL[nm]+[c0];s=Ent2(C,0);b=warm(s,pickle.load(open(ws,'rb')));s.used=set();pick(s,k,5)
    t0=time.time();X=[];F=[];it=0;hist=0;sched=[(1e-2,.15),(1e-3,.15),(1e-4,.1),(1e-6,.0)];lev=0;DL[0]=sched[0][0]
    while time.time()-t0<tm:
        wb=it%4==3;dL,dZ,bd,mx,en=sweep(s,b,eta,wb);x=flat(s.L,s.Z,s.w);f=flat(dL,dZ,0*s.w);nf=np.linalg.norm(f)
        if wb or it<4:print(f'  it {it} t {time.time()-t0:.0f} b {b:.2f} dl {DL[0]:.0e} bound {bd if bd else 0:.6f} E {en:.6f} S {s.sc if s.sc else 0:.4f} est {en-(s.sc or 0)/b:.6f} mis {mx:.1e} |f| {nf:.2e}',flush=True)
        if wb and it%8==7:pickle.dump(dict(C=s.C,b=b,L=s.L,Z=s.Z,w=s.w,ov=[(o[3],o[4]) for o in s.ov],bound=bd),open(f'search/w_{nm}.cur','wb'))
        if nf<.6 and hist>=6 and wb:
            if lev<3:lev+=1;DL[0]=sched[lev][0]
            bn=b*(1+np.clip(3*s.sc,-.12,.12));s.scale(bn/b);b=bn;X=[];F=[];hist=0;it+=1;continue
        X.append(x);F.append(f);X=X[-9:];F=F[-9:]
        if len(F)>1:
            dF=np.array([F[i+1]-F[i] for i in range(len(F)-1)]);dX=np.array([X[i+1]-X[i] for i in range(len(F)-1)])
            A=dF@dF.T;g=np.linalg.solve(A+1e-9*np.trace(A)*np.eye(len(A)),dF@f);xn=x+f-g@(dX+dF)
        else:xn=x+f
        unflat(s,xn);it+=1;hist+=1
    DL[0]=1e-9;print('FINAL',polish(s,b,tp,f'search/w_{nm}.pkl'),'b',b,flush=True)
