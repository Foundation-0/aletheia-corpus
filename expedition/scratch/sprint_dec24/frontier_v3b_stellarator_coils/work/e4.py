from lab import *
from multiprocessing import Pool
def job(a):
    src,out,ov,cap=a; t0=time.time()
    try:
        p,x=load(src); old=dict(p.o); n=5
        for s in range(1,n+1):
            for k,v in ov.items(): p.o[k]=v if k[0]=='w' else min(old[k],9.5 if k=='Lmax' else 1e9)+(v-min(old[k],9.5 if k=='Lmax' else 1e9))*s/n
            x,f=p.lm(x,4000,verbose=0,tmax=2. if s<n else cap-(time.time()-t0),tol=1e-5 if s<n else 1e-6)
        save(out,p,x,f=f); return report(out,p,x,f,t0)+' Lk=%s'%np.round([l for l in p.info['L']],2).tolist()+' k=%s'%np.round(p.info['kmax'],2).tolist()
    except Exception as e: return repr((a,e))
def run(J,n=6):
    with Pool(n) as P:
        for r in P.imap_unordered(job,J,chunksize=1): print(r,flush=True)
if __name__=='__main__':
    J=[('HP_s0_k3.5_d0.35','HPa_L8',dict(Lmax=8.),27),('HP_s1_k5_d0.35','HPb_L8',dict(Lmax=8.,kmax=3.5),27),('HB_s0_k3.5_d0.35','HBa_L7',dict(Lmax=7.),27),('HP_s0_k3.5_d0.35','HPa_L7',dict(Lmax=7.),27),
       ('HB_s0_k3.5_d0.35','HBa_L8',dict(Lmax=8.),27),('HB_s0_k3.5_d0.35','HBa_L6',dict(Lmax=6.),27),('HP_s0_k5_d0.35','HPc_L8',dict(Lmax=8.,kmax=4.),27),('m4_dcs0.35','m4_L55',dict(Lmax=5.5,wJr=0.01),27),
       ('m4_dcs0.35','m4_L5',dict(Lmax=5.),27),('m3_dcs0.35','m3_L6',dict(Lmax=6.,kmax=3.5),27),('m3_dcs0.35','m3_L7',dict(Lmax=7.,kmax=3.5),27),('m4_dcs0.35','m4_L6',dict(Lmax=6.,kmax=3.5),27)]
    run(J)
