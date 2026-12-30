import numpy as np, subprocess, math
from scipy.optimize import linprog
from run_lp2 import classes
from cms_lp import zfamily, lower_bound
n,q=17,12
cl=classes(n,q); zs=zfamily(n,q,2)
inp=[f"{n} {q}",str(len(cl))]+[" ".join(map(str,c)) for c in cl]+[str(len(zs))]+[" ".join(map(str,z)) for z in zs]
out=subprocess.run(["./sep","tab"],input="\n".join(inp)+"\n",capture_output=True,text=True).stdout
A=np.array([list(map(float,l.split())) for l in out.strip().split("\n")])
lb=np.array([float(lower_bound(z,n,q)) for z in zs])
res=linprog(np.zeros(len(cl)),A_ub=-A,b_ub=1-lb,A_eq=np.ones((1,len(cl))),b_eq=[n-1],bounds=[(0,None)]*len(cl),method="highs")
for w,c in zip(res.x,cl):
    if w>1e-10: print(w,c,math.prod(x+1 for x in c))
print("maxV",max(math.prod(x+1 for x in c) for c in cl))
