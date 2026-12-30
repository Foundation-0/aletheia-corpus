import sys,json,math,time; sys.dont_write_bytecode=True
sys.path.insert(0,'ref/pr106_repo/studies/equilibrium-resolution-obstructions/kerr_newman_phase2_polar')
import interior_solver as s
tol,n1,n2=float(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3])
t0=time.time(); I=s.Interior(n1,.1,.9,30.); R=s.Run(I,tol)
R.go('phase',0,.99); R.go('phase',-.01,.9); R.finer(n2); R.waves,R.smooth,R.modes,R.every=.3,.12,.2,5
last=1.
for k in (2,3,4,5,6,7,7.5,8,8.5,9):
    if time.time()-t0>float(sys.argv[4]) or not R.go('late',last*math.log(10),k*math.log(10),lambda R,d: time.time()-t0>float(sys.argv[4])): break
    last=k; x=I.measure(-10.**-k,R.Y); print(json.dumps(dict(tol=tol,n=n2,k=k,ric=x['ric'],s2=x['sigma2'],area=x['area'],ham=x['ham'],mom=x['mom'])),flush=True)
