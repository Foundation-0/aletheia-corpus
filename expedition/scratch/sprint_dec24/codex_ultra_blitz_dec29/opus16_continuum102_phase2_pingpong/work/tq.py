import sys; sys.path.insert(0,sys.argv[1]); import verify_phase2_polar as V,time
t=time.time(); print(V.solver_checks(V.solver),'%.1fs'%(time.time()-t)); t=time.time(); print(V.curve_checks(),V.polynomial_identity(),'%.1fs'%(time.time()-t))
print(V.reissner_nordstroem(.5,30.,.7))
