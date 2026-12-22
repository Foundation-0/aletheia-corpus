import lift2
src=open('lift2.py').read()
a=src.index('def solve(');b=src.index('def separate(')
S=src[a:b]
rep=[("def solve(lin,","def solve2(N_,lin,"),("Ln[:H,nc]=-1","Ln[N_,nc]=-1"),("nl=nc+1+H","nl=nc+1+len(N_)"),("r[:H]+=xl_[nc+1:]","r[N_]+=xl_[nc+1:]"),("zl_[nc+1:]=y_[:H]","zl_[nc+1:]=y_[N_]"),("S[np.arange(H),np.arange(H)]+=w[nc+1:]","S[N_,N_]+=w[nc+1:]"),("b=np.full(m,-1.0);b[H]=1","b=np.zeros(m);b[N_]=-1.0;b[H]=1"),("p=np.maximum(-y[:H],0);p/=p.sum()","p=-y[:H]"),("*=1+1e-13","*=1+1e-12")]
for x,y in rep:
    assert S.count(x)>=1,x
    S=S.replace(x,y)
from lab import *
exec(S)
import pickle
from fractions import Fraction as Q
def nullsp(M):
    """rational nullspace (columns) of integer matrix"""
    M=[[Q(int(x)) for x in r] for r in M];n=len(M[0]);piv=[];r=0
    for c in range(n):
        p=next((i for i in range(r,len(M)) if M[i][c]!=0),None)
        if p is None:continue
        M[r],M[p]=M[p],M[r];iv=1/M[r][c];M[r]=[x*iv for x in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]!=0:
                f=M[i][c];M[i]=[x-f*y if y else x for x,y in zip(M[i],M[r])]
        piv.append(c);r+=1
    out=[]
    for c in range(n):
        if c in piv:continue
        v=[Q(0)]*n;v[c]=Q(1)
        for i,pc in enumerate(piv):v[pc]=-M[i][c]
        out.append(v)
    return out
def cyc2(l):
    import itertools
    V=np.array([(0,)+v for v in itertools.product(range(11),repeat=3)],np.int32);d=(V[:,:,None]-V[:,None,:])%11;d=np.minimum(d,11-d);g=np.ascontiguousarray(np.array([2,1,2,3,4,0],np.int32)[d])
    for i in range(4):g[:,i,i]=0
    cnt=np.zeros(l.H,np.int64)
    for s in range(11):
        base=((V-s)%11%2).astype(np.int32)
        for bits in itertools.product((0,1),repeat=4):
            for wt,b in ((1,np.zeros(4,np.int32)),(1,np.array(bits,np.int32))):
                lab=base^((V==s)&(b[None,:]==1)).astype(np.int32);lab=np.ascontiguousarray((lab^lab[:,:1]).astype(np.int32));o=np.zeros(len(V),np.int32);L.idofs(4,ctypes.c_long(len(V)),ip(g),ip(lab),ip(o));assert o.min()>=0;np.add.at(cnt,o,1)
    return cnt
def setup():
    l=Lift(4,5,forb(5,5),lb=1);cnt=cyc2(l);ps=cnt/cnt.sum()
    bases=[]
    for b,(s,e,t,m) in enumerate(l.info):
        h,i,j,v=l.M[b];W=np.zeros((m,m),dtype=np.int64);np.add.at(W,(i,j),cnt[h]*np.rint(v*24).astype(np.int64))
        rows=[list(r) for r in (W+W.T)]
        if e==2:
            v=[]
            for c in l.flags[b]:
                hc=c%5;rest=c//5;l2=rest&1;l1=(rest>>1)&1;v.append(121*int(hc==1 and l1==l2)-2)
            rows.append(v)
        bases.append(nullsp(rows))
    return l,cnt,ps,bases
if __name__=='__main__':
  with threadpool_limits(9):
    l,cnt,ps,bases=setup();f=1/121
    N=np.where(cnt==0)[0];T=np.where(cnt>0)[0];print('tight orbits',len(T),'ranks',[len(b) for b in bases],flush=True)
    Rs=[np.linalg.qr(np.array([[float(x) for x in v] for v in B]).T)[0] if B else np.zeros((l.info[b][3],0)) for b,B in enumerate(bases)]
    bl=[b for b in range(l.nb) if Rs[b].shape[1]]
    F=freecols(l,f);print('free',F.shape,'free.ps',abs(F.T@ps).max(),flush=True)
    chi={(b,min(c,tuple(2-x for x in c))) for b in l.types for c in [chi_rule(l,b)]}
    cost=lambda c:l.cutcol(c[0],c[1],2,f)
    cuts=[];have=set()
    old=pickle.load(open('face121.pkl','rb'))[0]
    def add(b,k):
        if (b,k) in have or (b,k) in chi:return 0
        if abs(cost((b,k))@ps)>1e-12:return 0
        have.add((b,k));cuts.append((b,k));return 1
    for fn in ('th_455_121.pkl','th_455_120.5.pkl','th_455_119.pkl','th_455_117.pkl','th_455_115.pkl'):
        for b,k in pickle.load(open(fn,'rb'))[1]:add(b,k)
    for b,k in old:add(b,k)
    print('seed tight cuts',len(cuts),flush=True)
    for b in l.types:
        for sd in range(4):
            q=ps+[1e-3,1e-2,.1,1][sd]*np.random.default_rng(sd).exponential(size=l.H)/l.H
            for v,k in separate(l,b,q,2,192,sd,nout=10)[0]:add(b,k)
    print('tight cuts',len(cuts),flush=True)
    for r in range(12):
        t0=time.time();lin=np.array([cost(c) for c in cuts]).T
        res=solve2(N,lin,[l.M[b] for b in bl],[Rs[b].shape[1] for b in bl],l.H,free=F,Rs=[Rs[b] for b in bl],tol=1e-9)
        p=res['p'];K=max(0,(-p[T]/ps[T]).max());p1=p+K*ps;mn=(p@lin).min();ad=0
        for b in l.types:
            z=0
            for KK in (1,10,100):
                for v,k in separate(l,b,p1+(KK-1)*K*ps+KK*1e-6*ps,2,192,r+17,nout=12)[0]:
                    if cost((b,k))@p<mn-1e-9:
                        z+=add(b,k)
                    if z>=8:break
            ad+=z
        print('r%d t=%.3e cuts %d added %d it %d pi %.0e di %.0e mu %.0e gmax %.1e  %.1fs'%(r,res['t'],lin.shape[1],ad,res['it'],res['pi'],res['di'],res['mu'],abs(res['g']).max(),time.time()-t0),flush=True)
        pickle.dump((cuts[:lin.shape[1]],res),open('face121b.pkl','wb'))
        if res['t']>1e-6 or not ad:break
