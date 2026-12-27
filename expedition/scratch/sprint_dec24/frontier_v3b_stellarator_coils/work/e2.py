from lab import *
from multiprocessing import Pool
def job(a):
    src,mask,rings,dcs=a; tag='P%s_%s%s'%(src[:2],mask,'r' if rings else '')
    try:
        t0=time.time(); p,x=load(src,dcs=dcs)
        if rings: p,x=addrings(p,x,[(1.8,.3),(1.2,1.1)])
        p.o['plmask']=[c=='1' for c in mask]; p.o['wpl']=3.
        for tol in (.2,.15,.1,.07,.045,.025,.01,0.):
            p.o['pltol']=tol; p.o['wpl']=3. if tol>0 else 10.; x,f=p.lm(x,400,verbose=0,tmax=2.2 if tol else 7,tol=1e-4 if tol else 1e-5)
        save(tag,p,x,f=f); return report(tag,p,x,f,t0)
    except Exception as e: return repr((a,e))
if __name__=='__main__':
    J=[('m2_dcs0.4','10',0,.35),('m2_dcs0.4','01',0,.35),('m2_dcs0.4','10',1,.35),('m2_dcs0.4','01',1,.35)]
    J+=[('m3_dcs0.35',m,0,.3) for m in ('110','101','011')]+[('m3_dcs0.35',m,1,.3) for m in ('110','101','011','111')]
    J+=[('m4_dcs0.3',m,0,.3) for m in ('1110','1101','1011','0111','1111')]
    with Pool(6) as P:
        for r in P.imap_unordered(job,J): print(r,flush=True)
