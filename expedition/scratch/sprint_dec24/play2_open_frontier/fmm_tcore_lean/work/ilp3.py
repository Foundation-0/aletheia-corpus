import sys, numpy as np, json, time
from common import *
from scipy.optimize import milp, LinearConstraint, Bounds
S=[slices(m) for m in range(3)]
R=[[mrank(mat(S[m],x)) for x in range(256)] for m in range(3)]
M0=[mat(S[0],x) for x in range(256)]
def cols(m): return [sum(((m>>(8*j+k))&1)<<j for j in range(8)) for k in range(8)]
par=[bin(i).count('1')&1 for i in range(256)]
x0=int(sys.argv[1]); extra=sys.argv[2] if len(sys.argv)>2 else 'basic'
U0=set(span(cols(M0[x0])))
A=[];lb=[]
for y in range(1,256):
    A.append([1 if par[a&y] else 0 for a in range(256)]); lb.append(R[1][y])
A.append([1 if a in U0 and a else 0 for a in range(256)]); lb.append(4)
if extra=='indep':
    U0l=sorted(U0)
    # 3-dim subspaces U' of U0: complements of hyperplanes: U' = {u in U0 : <u,h>=0} for h in some dual; enumerate via functionals on all 256 restricted
    seenU=set()
    for h in range(1,256):
        Up=frozenset(u for u in U0l if not par[u&h])
        if len(Up)==8 and Up not in seenU:
            seenU.add(Up); A.append([1 if (a in U0 and a not in Up) else 0 for a in range(256)]); lb.append(1)
A=np.array(A,float)
t=time.time()
res=milp(np.ones(256),constraints=[LinearConstraint(A,np.array(lb,float),np.inf)],integrality=np.ones(256),bounds=Bounds(0,16),options={'time_limit':900})
print(x0,extra,res.status,res.fun,time.time()-t,flush=True)
lp=milp(np.ones(256),constraints=[LinearConstraint(A,np.array(lb,float),np.inf)],bounds=Bounds(0,16))
print('LP',lp.fun)
