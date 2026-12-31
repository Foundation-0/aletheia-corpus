from relax import *
import sys
from scipy.optimize import minimize
ms=[float(a) if '.' in a else int(a) for a in sys.argv[1].split(",")];T=float(sys.argv[2]);nf=120
fr=sorted(set(list(range(1,29))+[m+.5 for m in range(1,20)]+ms))
t=time.time();e=1e-5
r=solve(fr,(0,0),(.3905-e,.3905+e),(0,0),nf,2*nf,sym=True)
print("base",r["val"],{m:round(r["al"][m],4) for m in ms})
p0=[r["al"][m] for m in ms]
best=[1,None]
def v(p):
    if time.time()-t>T:return 1
    r=solve(fr,(0,0),{m:(a-e,a+e) for m,a in zip(ms,p)},{},nf,2*nf,sym=True,concave=ms)
    x=r["val"] if r["val"] and "olved" in r["status"] else 1
    if x<best[0]:best[:]=[x,list(p)]
    return x
S=[np.array(p0)]+[np.array(p0)+.01*np.eye(len(ms))[i] for i in range(len(ms))]
minimize(v,p0,method="Nelder-Mead",options=dict(initial_simplex=S,xatol=1e-4,fatol=1e-7))
print(ms,"min",round(best[0],6),np.round(best[1],4),round(time.time()-t,1),flush=True)
