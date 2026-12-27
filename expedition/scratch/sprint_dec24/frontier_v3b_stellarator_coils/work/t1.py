import sys; sys.path.insert(0,'.')
from opt import *; from nae1 import *
import pickle
nfp=2; nc=int(sys.argv[1]); M=int(sys.argv[2]); kmax=float(sys.argv[3]); dcs=float(sys.argv[4]); A=6.
c=circ_init(nc,nfp,M,64,r=.55)
a=nae1([1,.155,.0102],[0,-.154,-.0111],2,.64)
sf=[Surf(nfp,5,5),Surf(nfp,3,5)]
xs=[np.concatenate([[a['iota']],s.fit(surffun(a,r))]) for s,r in zip(sf,(1/A,1/A/2))]
p=Problem(nfp,[a for a,_ in c],sf,dict(vols=[2*pi**2/A**2,2*pi**2/A**2/4],kmax=kmax,dcs=dcs,dcc=.1))
x=np.concatenate([p_ for _,p_ in c]+xs)
# stage 0: coils only fit given surface
mask=np.zeros(p.n,bool); mask[:p.isf[0]]=True
x,f=p.lm(x,30,mask=mask,verbose=10)
x,f=p.lm(x,300,verbose=20)
pickle.dump((x,),open('t1_%s.pkl'%'_'.join(sys.argv[1:]),'wb'))
