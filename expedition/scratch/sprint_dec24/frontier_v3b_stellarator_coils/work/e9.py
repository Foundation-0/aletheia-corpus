from e8 import *
def pol(a):
    kind,src,out,ov,cap=a[:5]; t0=time.time()
    try:
        p,x=load(src); p.o.update(well=.003,wQS=1.,wpl=0.,plmask=None)
        for k,v in ov.items(): p.o[k]=v
        x,f=p.lm(x,200,verbose=0,tmax=6,tol=1e-4)
        if kind=='P':
            p.o['plmask']=[True,False]; p.o['wpl']=3.
            for tol in (.2,.16,.12,.08,.05,.025,.01): p.o['pltol']=tol; x,f=p.lm(x,400,verbose=0,tmax=2.,tol=1e-4)
            p.o['pltol']=0.; p.o['wpl']=20.
        x,f=p.lm(x,4000,verbose=0,tmax=cap-(time.time()-t0),tol=1e-6); save(out,p,x,f=f); return report(out,p,x,f,t0)+' Lk=%s'%np.round(p.info['L'],2).tolist()+' k=%s'%np.round(p.info['kmax'],2).tolist()
    except Exception as e: return repr((a,e))
def runp(J,n=6):
    with Pool(n) as P:
        for r in P.imap_unordered(pol,J,chunksize=1): print(r,flush=True)
if __name__=='__main__':
    runp([('N','TS_c7_n4_d0.35','B35',dict(kmax=5.,dcs=.352,Lmax=5.5),50),('N','TS_c7_n4_d0.3','B30',dict(kmax=5.,dcs=.302,Lmax=5.5),50),('N','TS_c7_n2_d0.35','N35',dict(kmax=3.,dcs=.352,Lmax=8.),50),
     ('N','TS_c7_n2_d0.35','N40',dict(kmax=3.5,dcs=.402,Lmax=8.),50),('P','TS_c7_n2_d0.35','H35',dict(kmax=4.5,dcs=.352,Lmax=8.),50),('N','TS_c7_n4_d0.35','B35k3',dict(kmax=3.,dcs=.352,Lmax=5.5),50)])
