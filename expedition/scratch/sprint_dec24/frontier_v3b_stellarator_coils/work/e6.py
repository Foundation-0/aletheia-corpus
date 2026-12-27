from lab import *
from multiprocessing import Pool
def ramp(p,x,ov,n,cap,tol=1e-4):
    old=dict(p.o)
    for s in range(1,n+1):
        for k,v in ov.items():
            o0=min(old.get(k,v),9. if k=='Lmax' else 1e9) if k!='well' else v; p.o[k]=o0+(v-o0)*s/n
        x,f=p.lm(x,400,verbose=0,tmax=cap,tol=tol)
    return x
def job(a):
    kind,src,out,ov,cap=a[:5]; mask=a[5] if len(a)>5 else None; t0=time.time()
    try:
        p,x=load(src,wpl=0.,plmask=None); x=ramp(p,x,ov,3,1.5)
        if kind=='P':
            p.o['plmask']=[c=='1' for c in mask]; p.o['wpl']=3.
            for tol in (.2,.15,.1,.06,.03,.01): p.o['pltol']=tol; x,f=p.lm(x,400,verbose=0,tmax=1.5,tol=1e-4)
            p.o['pltol']=0.; p.o['wpl']=20.
        x,f=p.lm(x,4000,verbose=0,tmax=cap-(time.time()-t0),tol=1e-6)
        save(out,p,x,f=f); return report(out,p,x,f,t0)+' Lk=%s'%np.round(p.info['L'],2).tolist()+' k=%s'%np.round(p.info['kmax'],2).tolist()
    except Exception as e: return repr((a,e))
def run(J,n=6):
    with Pool(n) as P:
        for r in P.imap_unordered(job,J,chunksize=1): print(r,flush=True)
if __name__=='__main__':
    p,x=load('N1_d35_k3',kmax=9.,dcc=0.,dcs=0.,Lmax=99.,well=None); v=np.random.default_rng(0).normal(size=p.n); e=1e-6; r,J=p.residual(x); a,b=p.residual(x+e*v,False),p.residual(x-e*v,False)
    print('jac err',abs((a-b)/2/e-J@v).max(),abs(J@v).max())
    c=dict(kmax=3.5,dcs=.352,Lmax=8.)
    J=[('N','N1_d35_k3','n1a',dict(c,kmax=3.),28),('N','N1_d40_k35','n1b',dict(c,dcs=.402),28),('P','N1_d35_k3','n2a',c,28,'10'),('P','N1_d35_k3','n2a01',c,28,'01'),('P','N1b_d40_k35','n2b',c,28,'10'),('P','HB_s0_k3.5_d0.35','n2c',c,28,'10'),
       ('P','m3_L7','n3_110',dict(c,Lmax=7.),28,'110'),('P','m3_L6','n3_110b',dict(c,Lmax=7.,dcs=.3),28,'110'),('N','B1_d30','b1a',dict(kmax=5.,dcs=.302,Lmax=5.5),28),('N','B1_d35_k35','b1b',dict(kmax=5.,dcs=.352,Lmax=5.5),28),
       ('P','m2_dcs0.35','n2d',c,28,'10'),('P','B1_d35_k35','n4_1101',dict(c,Lmax=6.,dcs=.3),28,'1101')]
    run(J)
