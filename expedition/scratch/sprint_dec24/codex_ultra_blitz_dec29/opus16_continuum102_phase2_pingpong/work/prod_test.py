import sys,os,time; sys.path.insert(0,sys.argv[1]); from interior_solver import *
t=time.time(); I=Interior(96,.9,.2,100.); R=Run(I,1e-8); R.go('phase',0,.99); R.go('phase',-.01,.9); x=I.measure(-.1,R.Y); print(R.steps,'%.1fs'%(time.time()-t),{k:x[k] for k in ('ham','mom','sigma2','ric','area','Q','J','J_terms')})
B=Basis(48); r=slice_radius(B,.6,0.,3.)
I=Interior(48,.6,0.,0.); R=Run(I,1e-10,remap=False,cfl=1.); R.go('gr',0,3.); a2=.36
for s in (3.,-3.):
    r=slice_radius(B,.6,0.,s); Dl=2*r-r*r-a2; rp=B.D['EE']@r; P=(r*r+a2)**2+Dl*a2*np.sin(B.s)**2; print(s,math.log(float((B.I['OE']@(np.sqrt(P*(1-rp**2/Dl))*np.sin(B.s)))@(1/(2*np.arange(48)+1)))/I.area(R.Y)))
