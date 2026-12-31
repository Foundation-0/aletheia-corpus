from ccp import *
fr=list(range(1,29))+[m+.5 for m in range(1,16)]
for sym,nf,nM in((False,50,200),(False,100,300),(True,100,400)):
    t=time.time();r=solve(fr,(0,0),(.3905,.3905),(0.,0.),nf,nM,nobox=True,sym=sym);print(sym,nf,nM,r["val"],r["status"],time.time()-t,flush=True)
