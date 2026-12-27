"""explorer: python ex.py tag nmod M nring kmax dcs dcc well Lmax seed [planar]   (hard cap ~50 s)"""
import sys; sys.path.insert(0,'.')
from opt import *; from nae1 import *
import pickle
tag=sys.argv[1]; nc,M,nr=map(int,sys.argv[2:5]); kmax,dcs,dcc,well,Lmax=map(float,sys.argv[5:10]); seed=int(sys.argv[10]); planar=len(sys.argv)>11 and sys.argv[11]=='planar'
nfp=2; A=6.; rng=np.random.default_rng(seed); cap=48.; T0=time.time()
c=circ_init(nc,nfp,M,64,r=.55)
if planar:
    c2=[]
    for k in range(nc):
        al=(k+.5)*pi/(nfp*nc); o=Planar(M,64); p=np.zeros(o.nd); p[:3]=[cos(al),sin(al),0]; p[3]=al+pi/2; p[4]=0.; p[5]=.55; c2.append((o,np.concatenate([[1/(2*nfp*nc)],p])))
    c=c2
rp=[(1.95,.45),(.95,1.0),(.25,.5),(1.7,.9)][:nr]
for R,Z in rp: c.append((Ring(64),np.array([0.,R,Z])))
a=nae1([1,.155,.0102],[0,-.154,-.0111],2,.64)
sf=[Surf(nfp,5,5),Surf(nfp,3,5)]
xs=[np.concatenate([[a['iota']],s.fit(surffun(a,r))]) for s,r in zip(sf,(1/A,1/A/2))]
o=dict(vols=[2*pi**2/A**2,2*pi**2/A**2/4],kmax=kmax,dcs=min(dcs,.25),dcc=dcc,Lmax=Lmax,well=None if well<=-1 else well)
p=Problem(nfp,[q for q,_ in c],sf,o)
x=np.concatenate([q for _,q in c]+xs); nco=p.isf[0]; x[:nco]+=.01*rng.normal(size=nco)*(np.abs(x[:nco])>-1)*(1 if seed else 0)
mask=np.zeros(p.n,bool); mask[:nco]=True
x,f=p.lm(x,25,mask=mask,verbose=0)
for d in ([] if dcs<=.25 else list(np.linspace(.25,dcs,max(2,int(round((dcs-.25)/.03))))[:-1])):
    p.o['dcs']=d; x,f=p.lm(x,25,verbose=0)
p.o['dcs']=dcs
x,f=p.lm(x,3000,verbose=0,tmax=cap-(time.time()-T0),tol=1e-5)
nonp=0
for cc,(J,q) in zip(p.coils,p.split(x)[0]):
    if cc.kind=='mod':
        X=cc.geo(q)[0]; X=X-X.mean(0); s=np.linalg.svd(X,compute_uv=False); nonp=max(nonp,s[2]/np.sqrt(len(X)))
print(tag,sys.argv[2:],'f=%.3e'%f,p.fmt(p.info),'nonplan=%.3f'%nonp,'rings',[np.round(q,3).tolist() for cc,(J,qq) in zip(p.coils,p.split(x)[0]) if cc.kind=='ring' for q in [np.append(J,qq)]],'%.0fs'%(time.time()-T0),flush=True)
pickle.dump((sys.argv[1:],p.o,x),open('ex_%s.pkl'%tag,'wb'))
