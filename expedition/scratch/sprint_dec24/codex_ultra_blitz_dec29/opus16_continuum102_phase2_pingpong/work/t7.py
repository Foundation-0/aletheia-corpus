from evo import *
n=int(sys.argv[1]); I=Interior(n,.6,0.,100.); R=Run(I,1e-8); t=time.time(); R.go('p',0,.99); print(n,'steps',R.steps,'rhs',I.nrhs,'inv',I.ninv,'%.1fs'%(time.time()-t),diag(I,.99,R.Y))
