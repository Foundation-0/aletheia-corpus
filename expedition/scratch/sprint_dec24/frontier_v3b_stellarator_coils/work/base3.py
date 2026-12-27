from lab import *
from multiprocessing import Pool
def go(a):
    src,nc,dcs,kmax,Lmax=a; tag='TS_%s_n%d_d%g'%(src,nc,dcs); t0=time.time()
    d=pickle.load(open('PL_%s.pkl'%src,'rb')); M,N=d['M'],d['N']; sf=[Surf(2,M,N),Surf(2,max(3,M-2),N)]
    c=circ_init(nc,2,6,64,r=.55); o=dict(vols=d['o']['vols'],kmax=kmax,dcs=dcs,dcc=.1,Lmax=Lmax,wJr=.01,well=None,wQS=1.)
    p=Problem(2,[q for q,_ in c],sf,o); x=np.concatenate([q for _,q in c]+[d['x'][d['isf'][0]:]]); m=np.zeros(p.n,bool); m[:p.isf[0]]=True
    x,f=p.lm(x,3000,mask=m,verbose=0,tmax=20,tol=1e-7); r1=report(tag+'(II)',p,x,f,t0)
    q,y=truesurf(p,x); save(tag,p,x,f=f,y=y); return r1+'\n'+report(tag+'(true)',q,y,0,t0)
if __name__=='__main__':
    with Pool(3) as P:
        for r in P.imap_unordered(go,[('c7',4,.3,5.,5.5),('c7',4,.35,5.,5.5),('c7',2,.35,5.,8.)]): print(r,flush=True)
