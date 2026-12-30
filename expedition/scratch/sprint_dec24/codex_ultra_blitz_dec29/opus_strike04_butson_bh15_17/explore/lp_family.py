import sys, os, subprocess, time, pickle
import numpy as np
from scipy.optimize import linprog
from run_lp2 import classes
from cms_lp import zfamily, lower_bound
n,q,K=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3])
t0=time.time()
cl=classes(n,q); zs=zfamily(n,q,K)
print(f"classes {len(cl)} zs {len(zs)} t={time.time()-t0:.0f}",flush=True)
inp=[f"{n} {q}",str(len(cl))]+[" ".join(map(str,c)) for c in cl]+[str(len(zs))]+[" ".join(map(str,z)) for z in zs]
out=subprocess.run(["./sep2","tab"],input="\n".join(inp)+"\n",capture_output=True,text=True,check=True).stdout
A=np.array([list(map(float,l.split())) for l in out.strip().split("\n")])
print(f"table t={time.time()-t0:.0f}",flush=True)
pickle.dump((cl,zs,A),open(f"fam_{n}_{q}_{K}.pkl","wb"))
lb=np.array([float(lower_bound(z,n,q)) for z in zs])
res=linprog(np.zeros(len(cl)),A_ub=-A,b_ub=1-lb,A_eq=np.ones((1,len(cl))),b_eq=[n-1],bounds=[(0,None)]*len(cl),method="highs")
print("status",res.status,res.message)
if res.status==0:
    for w,c in zip(res.x,cl):
        if w>1e-9: print(" w",round(w,6),c)
