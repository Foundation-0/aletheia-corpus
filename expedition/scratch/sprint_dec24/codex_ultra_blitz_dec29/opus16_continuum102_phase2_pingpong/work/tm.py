import sys,time; sys.path.insert(0,sys.argv[1]); import interior_solver as s, numpy as np
for n,ph in ((32,.85),(48,.85),(32,.7),(48,.7),(48,.5)):
    I=s.Interior(n,.5,.5,30.); R=s.Run(I,1e-8); t=time.time(); ok=R.go('phase',0,ph); x=I.measure(ph,R.Y); A=I.area(R.Y); m0=R.maps
    out=[n,ph,'maps',m0,'%.1e %.1e'%(x['ham'],x['mom'])]
    for L,W in ((.1,.1),(.3,1.)):
        R.logs,R.waves=L,W
        r=[R.adapt() for _ in range(4) if I.rhs(ph,R.Y) is not None]; x=I.measure(ph,R.Y); out+=[r,'%.1e %.1e dA %.1e Ts %.2f'%(x['ham'],x['mom'],I.area(R.Y)/A-1,I.Ts.min())]
    print(*out,'%.1fs'%(time.time()-t),flush=True)
