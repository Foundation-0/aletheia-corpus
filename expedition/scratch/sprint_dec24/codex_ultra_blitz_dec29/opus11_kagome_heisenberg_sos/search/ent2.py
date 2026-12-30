from ent import *
class Ent2(Ent):
    def __init__(s,C,init=2,minP=5):
        super().__init__(C,0,minP);s.cand=[]
        seen=set()
        for g in G:
            for a in C:
                for b in C:
                    ga=g(a);t=(b[0]-ga[0],b[1]-ga[1])
                    if t[0]%2 or t[1]%2:continue
                    m={x:(g(x)[0]+t[0],g(x)[1]+t[1]) for x in C};m={x:y for x,y in m.items() if y in s.pos}
                    k=frozenset(m.items());ki=frozenset((y,x) for x,y in m.items())
                    if len(m)<minP or k in seen or ki in seen or all(x==y for x,y in m.items()):continue
                    seen.add(k);s.cand.append(m)
        s.cand.sort(key=lambda m:-len(m));print('cands',[len(m) for m in s.cand],flush=True)
        for _ in range(init):s.add(0)
    def mk(s,m):
        p=[x for x in s.C if x in m];return (len(p),s.permU([s.pos[x] for x in p]),s.permU([s.pos[m[x]] for x in p]),p,[m[x] for x in p])
    def add(s,i):
        m=s.cand.pop(i);s.ov.append(s.mk(m));s.Z.append({r:np.zeros((len(v),)*2) for r,v in paths(len(m)).items()})
    def misfits(s,b):
        R,_=s.state(b);tr=sum((S+1)*np.trace(R[S]) for S in s.S);rho={S:R[S]/tr for S in s.S};out=[]
        for m in s.cand:
            o=s.mk(m);p=s.ptr(o[0],rho,o[1]);q=s.ptr(o[0],rho,o[2]);out.append(sum((r+1)*abs(np.linalg.eigvalsh(p[r]-q[r])).sum() for r in p))
        return out
    def scale(s,r):
        for D in [s.L]+s.Z:
            for k in D:D[k]=D[k]*r
def solve2(s,b,eta=.25,m=7,tmax=50,every=4,nov=5,save=None):
    t0=time.time();X=[];F=[];it=0;best=-9;last=None;hist=0
    while time.time()-t0<tmax:
        wb=hist%every==every-1;dL,dZ,bd,mx,en=sweep(s,b,eta,wb)
        x=flat(s.L,s.Z,s.w);f=flat(dL,dZ,.3*(s.e-s.e.mean())*0);nf=np.linalg.norm(f)
        if wb:
            print(f'  it {it} t {time.time()-t0:.0f} b {b:.2f} bound {bd:.6f} E {en:.6f} S {s.sc:.4f} mis {mx:.1e} |f| {nf:.2e} spread {np.ptp(s.e):.1e}',flush=True)
            if bd>best:
                best=bd
                if save:pickle.dump(dict(C=s.C,b=b,L=s.L,Z=s.Z,w=s.w,ov=[(o[3],o[4]) for o in s.ov],bound=bd),open(save,'wb'))
            if nf<.35 and hist>=every:
                bn=b*(1+np.clip(1.2*s.sc,-.1,.2))
                if abs(bn/b-1)<.01 and len(s.ov)<nov and s.cand or (len(s.ov)<nov and s.cand and s.sc<.06):
                    mm=s.misfits(b);i=int(np.argmax(mm));print('   add overlap',len(s.cand[i]),'misfit %.2e'%mm[i],'others',['%.0e'%q for q in sorted(mm)[::-1][1:5]],flush=True);s.add(i)
                s.scale(bn/b);b=bn;X=[];F=[];hist=0;it+=1;continue
        X.append(x);F.append(f);X=X[-m-1:];F=F[-m-1:]
        if len(F)>1:
            dF=np.array([F[i+1]-F[i] for i in range(len(F)-1)]);dX=np.array([X[i+1]-X[i] for i in range(len(F)-1)])
            A=dF@dF.T;g=np.linalg.solve(A+1e-10*np.trace(A)*np.eye(len(A)),dF@f);xn=x+f-g@(dX+dF)
        else:xn=x+f
        unflat(s,xn);it+=1;hist+=1
    print('BEST %.6f'%best,'b %.2f'%b,'its',it,'ov',[(o[0]) for o in s.ov],flush=True);return best
STAR=[(1,-1),(2,-1),(1,-2),(3,-2),(2,-3),(3,-3),(0,-1),(3,-1),(1,-3),(4,-3),(3,-4)]
TL=[(-1,-1),(-1,0)];BL=[(0,-3),(1,-4)];BB=[(2,-5),(3,-5)];BR=[(5,-4),(5,-3)]
CL={'star':STAR,'9':[(1,-1),(2,-1),(0,-1),(1,-2),(3,-2),(3,-1),(2,-3),(3,-3)],'10':R1+R2+H1+H2+T1,'14TL':STAR+TL,'14BL':STAR+BL,'14BB':STAR+BB,'16BLR':STAR+BL+BR,'16TLBL':STAR+TL+BL,'16TLBR':STAR+TL+BR,'14R3':STAR+R3}
if __name__=='__main__':
    nm,b,tm,nov,eta=sys.argv[1],float(sys.argv[2]),float(sys.argv[3]),int(sys.argv[4]),float(sys.argv[5])
    C=CL[nm]+[c0];bad=[x for x in C if (2-x[0],-x[1]) in C and x!=c0];assert not bad,bad
    s=Ent2(C,2);print(nm,'n',len(C),'bonds',len(s.bonds));solve2(s,b,eta,tmax=tm,nov=nov,save=f'search/w_{nm}.pkl')
