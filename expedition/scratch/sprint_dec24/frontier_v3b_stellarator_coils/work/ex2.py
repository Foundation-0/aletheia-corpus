"""warm start: python ex2.py in out cap key=val ...  specials: rings=R:Z,R:Z  planar=1 (homotopy) sweep of dcs"""
import sys; sys.path.insert(0,'.')
from opt import *; import pickle
inp,out,cap=sys.argv[1],sys.argv[2],float(sys.argv[3]); kv=dict(a.split('=') for a in sys.argv[4:]); T0=time.time(); nfp=2
def build(a,o,nring):
    nc,M,nr=map(int,a[1:4]); return [Fourier(M,64) for _ in range(nc)]+[Ring(64) for _ in range(nring)]
d=pickle.load(open('ex_%s.pkl'%inp,'rb')); a,o,x=d[:3]; nr=int(a[3]); cs=build(a,o,nr); M0=int(a[2])
sf=[Surf(nfp,5,5),Surf(nfp,3,5)]
if 'rings' in kv:
    i=sum(1+c.nd for c in cs); add=[tuple(map(float,q.split(':'))) for q in kv.pop('rings').split(',')]
    x=np.concatenate([x[:i]]+[[0.,R,Z] for R,Z in add]+[x[i:]]); cs+=[Ring(64) for _ in add]; nr+=len(add); a=list(a); a[3]=str(nr)
plan=float(kv.pop('planar',0)); steps=int(kv.pop('steps',1))
new={k:float(v) for k,v in kv.items()}; old=dict(o)
for s in range(1,steps+1):
    oo=dict(old)
    for k,v in new.items(): oo[k]=v if (old.get(k) is None or k[0]=='w') else old[k]+(v-old[k])*s/steps
    if plan: oo['wpl']=plan*10**(-3*(1-s/steps))
    p=Problem(nfp,cs,sf,oo); last=s==steps
    x,f=p.lm(x,3000 if last else 15,verbose=0,tmax=max(3,cap-(time.time()-T0)) if last else max(2,.6*cap/steps),tol=2e-5)
npl=[]
for cc,(J,q) in zip(p.coils,p.split(x)[0]):
    if cc.kind=='mod':
        X=cc.geo(q)[0]; X=X-X.mean(0); npl.append(np.linalg.svd(X,compute_uv=False)[2]/np.sqrt(len(X)))
print(out,kv,'f=%.3e'%f,p.fmt(p.info),'nonplan=%.4f'%max(npl),'rings',[[round(float(v),3) for v in np.append(J,q)] for cc,(J,q) in zip(p.coils,p.split(x)[0]) if cc.kind=='ring'],'%.0fs'%(time.time()-T0),flush=True)
pickle.dump((a,p.o,x),open('ex_%s.pkl'%out,'wb'))
