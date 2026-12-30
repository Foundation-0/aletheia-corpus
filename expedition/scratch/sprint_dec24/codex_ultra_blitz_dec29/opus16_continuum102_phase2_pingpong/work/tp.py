import sys,time; sys.path.insert(0,sys.argv[1]); import verify_phase2_polar as V
from multiprocessing import Pool
def f(i):
    t=time.time(); r=V.planted(i); return i,r,time.time()-t
if __name__=='__main__':
    with Pool(5) as p:
        for i,r,t in p.imap_unordered(f,range(-1,len(V.PLANTED)),chunksize=1): print('%.1fs'%t,V.PLANTED[i][0] if i>=0 else "GOOD",repr(r),flush=True)
    t=time.time(); print(V.curve_checks(),V.polynomial_identity(),V.curve_checks(lambda a,d:V.c1(a,d,sign=-1)),V.curve_checks(lambda a,d:V.c1(a,d,last=8)),'%.1fs'%(time.time()-t))
