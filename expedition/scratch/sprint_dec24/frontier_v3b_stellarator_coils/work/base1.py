from lab import *
from multiprocessing import Pool
def plasma(a):
    tag,M,t=a; t0=time.time()
    p0,x0=load('m4_dcs0.35'); cs=[Fourier(M,96) for _ in range(4)]; X=[]
    for (J,q) in p0.split(x0)[0][:4]:
        c=q.reshape(3,-1); d=np.zeros((3,2*M+1)); d[:,:7]=c[:,:7]; d[:,M+1:M+7]=c[:,7:13]; X.append(np.concatenate([[J],d.ravel()]))
    o=dict(p0.o); o.update(kmax=12.,dcs=.15,dcc=.03,Lmax=1e9,wmsc=0.,wa=.003)
    p=Problem(2,cs,p0.surfs,o); x=np.concatenate(X+[x0[p0.isf[0]:]]); x,f=p.lm(x,4000,verbose=0,tmax=t,tol=1e-7); save(tag,p,x,f=f); return report(tag,p,x,f,t0)
if __name__=='__main__':
    with Pool(2) as P:
        for r in P.imap_unordered(plasma,[('plasmaI_M8',8,50),('plasmaI_M10',10,50)]): print(r,flush=True)
