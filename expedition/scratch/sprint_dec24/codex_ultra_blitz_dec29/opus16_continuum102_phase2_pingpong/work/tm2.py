import sys,time; sys.path.insert(0,sys.argv[1]); import interior_solver as s, numpy as np
def f(j):
    Q,a,Ec,n,ph=j
    I=s.Interior(n,a,Q,Ec); R=s.Run(I,1e-8); t=time.time(); ok=R.go('phase',0,.99); m1=R.maps
    ok=ok and R.go('phase',-.01,ph); x=I.measure(ph,R.Y)
    return j,ok,'maps',m1,R.maps,'steps',R.steps,'%.1e %.1e Ts %.2f area %.6f'%(x['ham'],x['mom'],I.Ts.min(),I.area(R.Y)),'%.1fs'%(time.time()-t)
if __name__=='__main__':
    from multiprocessing import Pool
    with Pool(8) as p:
        for r in p.imap(f,[(.5,.5,30.,32,.3),(.5,.5,30.,48,.3),(.5,.5,30.,64,.3),(.2,.9,100.,48,.3),(.2,.9,100.,64,.3),(.2,.9,100.,64,.5),(.2,.9,100.,96,.5),(.2,.9,100.,96,.3)]): print(*r,flush=True)
