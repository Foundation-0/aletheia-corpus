from m import *
M=Mod(S=2.)
def ramp(L0,L1,t0,t1):
    return lambda t: L0 if t<t0 else (L1 if t>t1 else L0+(L1-L0)*(t-t0)/(t1-t0))
for b in (.1,.13):
  for L0,L1,d in ((1,.65,2),(1,.65,10),(1,.6,1),(.65,1,2),(.6,1,2),(.65,1,10)):
    x,_=M.run([490,460,140],lambda t:(L0,L0,.25,dict(b=b)),500,h=.1)
    l=ramp(L0,L1,0,d)
    z,tr=M.run(x,lambda t:(l(t),l(t),.25,dict(b=b)),300)
    print(b,L0,L1,d,[round(v,1) for v in x],'->',[round(v,1) for v in z],'T1 rng',round(min(r[1] for r in tr),1),round(max(r[1] for r in tr),1),'T2',round(min(r[2] for r in tr),1),round(max(r[2] for r in tr),1))
