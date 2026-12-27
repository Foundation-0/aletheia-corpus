from e6 import *
def cont(a):
    src,out,ov,rings,cap=a; t0=time.time()
    try:
        p,x=load(src)
        if rings: p,x=addrings(p,x,[(1.9,.3),(1.2,1.15)])
        for k,v in ov.items(): p.o[k]=v
        x,f=p.lm(x,4000,verbose=0,tmax=cap,tol=1e-6); save(out,p,x,f=f); return report(out,p,x,f,t0)+' Lk=%s'%np.round(p.info['L'],2).tolist()+' k=%s'%np.round(p.info['kmax'],2).tolist()
    except Exception as e: return repr((a,e))
def runc(J,n=6):
    with Pool(n) as P:
        for r in P.imap_unordered(cont,J,chunksize=1): print(r,flush=True)
if __name__=='__main__':
    c=dict(kmax=4.5,dcs=.322)
    runc([('q2_10_s1_k3.5_d0.35','h1',c,0,45),('n2c','h2',c,0,45),('n2d','h3',c,0,45),('q2_10_s2_k3.5_d0.35','h4',c,0,45),('n2c','h2r',c,1,45),('q2_10_s1_k3.5_d0.35','h1L',dict(c,Lmax=8.8),0,45)])
