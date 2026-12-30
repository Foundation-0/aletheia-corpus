import sys,time; sys.path.insert(0,sys.argv[1]); import verify_phase2_polar as V, interior_solver as s, numpy as np, math
for n in (8,16):
    I=s.Interior(n,0.,.5,30.); R=s.Run(I,1e-10,remap=False,cfl=1.); t=time.time()
    def cb(R,d):
        if R.steps%400==0 or time.time()-t>6: print(n,R.steps,'d %.5f h %.2e'%(d,R.h),['%.1e'%abs(y).max() for y in R.Y], 'N spread %.1e'%np.ptp(I.N))
        return time.time()-t>6
    print(R.go('phase',0,.7,cb),R.steps, math.log(I.area(R.Y)))
