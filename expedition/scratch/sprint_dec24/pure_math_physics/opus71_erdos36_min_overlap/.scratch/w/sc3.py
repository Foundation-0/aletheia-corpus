from relax import *
import sys
from scipy.optimize import minimize
K=int(sys.argv[1]);nf=int(sys.argv[2]);dens=int(sys.argv[3]);T=float(sys.argv[4])
fr=sorted(set(list(range(1,K+1))+([m+.5 for m in range(1,K//dens)] if dens else [])))
t=time.time()
def v(p):
    E,a,b=p
    if time.time()-t>T:return 1
    r=solve(fr,(E-1e-5,E+1e-5),(a-1e-5,a+1e-5),(b-1e-5,b+1e-5),nf,2*nf)
    return r["val"] if r["val"] else 1
best=(1,)
for p in [(0,.39,0),(0.01,.39,0),(0.01,.39,.01),(0,.39,.01),(.01,.39,-.01),(-.02,.39,.01),(.02,.385,.02)]:
    x=v(p);print(p,round(x,6),round(time.time()-t,1),flush=True)
    if x<best[0]:best=(x,p)
r=minimize(v,best[1],method="Nelder-Mead",options=dict(initial_simplex=[np.array(best[1])+d for d in np.array([[0,0,0],[.01,0,0],[0,.005,0],[0,0,.01]])],xatol=1e-4,fatol=1e-7))
print("min",r.x,r.fun,time.time()-t)
