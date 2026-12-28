import sys, numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix, csr_matrix
fn=sys.argv[1]
subs=[]
for line in open(fn):
    f=list(map(int,line.split())); d,rb,rc,avg=f[:4]; basis=f[4:]
    subs.append((d,max(rb,rc),basis))
par=[bin(i).count('1')&1 for i in range(256)]
def row(basis):
    # a not in W^perp  <=> some basis x with <a,x>=1
    return [a for a in range(256) if any(par[a&x] for x in basis)]
use=[s for s in subs if s[0]<=1 or (s[0]==2) ]
def solve(cons):
    A=lil_matrix((len(cons),256)); lb=[]
    for i,(d,l,b) in enumerate(cons):
        for a in row(b): A[i,a]=1
        lb.append(l)
    res=milp(np.ones(256),constraints=[LinearConstraint(csr_matrix(A),np.array(lb,float),np.inf),LinearConstraint(np.ones((1,256)),16,16)],integrality=np.ones(256),bounds=Bounds(0,16),options={'time_limit':1200})
    return res
cons=use[:]
it=0
while True:
    res=solve(cons); it+=1
    print(it,len(cons),res.status,res.message,flush=True)
    if res.x is None: print("INFEASIBLE"); break
    n=np.round(res.x).astype(int)
    sol=[a for a in range(256) for _ in range(n[a])]
    print(sol)
    viol=[]
    for s in subs:
        k=sum(1 for a in sol if any(par[a&x] for x in s[2]))
        if k<s[1]: viol.append(s)
    print('violations',len(viol))
    if not viol: print("FEASIBLE"); break
    cons+=viol[:2000]
