from evo import *
# GR mode: compare with exact Kerr-Newman: area -> A_-, constraints
for a,Q in ((.6,0.),(.5,.5)):
  for n in (32,48):
    I=Interior(n,a,Q,0.); R=Run(I,1e-9,remap=False); t=time.time(); R.go('gr',0.,8.)
    d=diag(I,8.,R.Y); rm=1-math.sqrt(1-a*a-Q*Q); print(a,Q,n,R.steps,round(time.time()-t,1),{k:float('%.4g'%v) for k,v in d.items()},'A-',rm*rm+a*a,'spec tail',[float('%.1e'%abs((I.B.I[PAR[k]]@R.Y[j])[-4:]).max()) for j,k in enumerate(FIELDS)])
