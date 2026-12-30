import clarabel as cb
import numpy as np
from scipy.sparse import csc_matrix
from model import *
import sys,math,json,time

def solve(X):
    k=len(X.keys)-1
    I=[];J=[];A=[];b=[];cones=[];scales=[]
    def line(f,scale=1):
        scales.append(scale)
        for j,c in f.items():
            if j:I.append(len(b));J.append(j-1);A.append(-scale*c)
        b.append(scale*f.get(0,0))
    for row in X.E+X.I:line(row,1/max([abs(v) for v in row.values()]+[1]))
    cones.extend([cb.ZeroConeT(len(X.E)),cb.NonnegativeConeT(len(X.I))])
    for m,bx in X.B:
        sc=[1/math.sqrt(max([abs(v) for v in bx[i*(i+3)//2].values()]+[1])) for i in range(m)]
        for j in range(m):
            for i in range(j+1):
                line(bx[j*(j+1)//2+i],sc[i]*sc[j]*(1 if i==j else math.sqrt(2)))
        cones.append(cb.PSDTriangleConeT(m))
    A=csc_matrix((A,(I,J)),(len(b),k));b=np.array(b)
    settings=cb.DefaultSettings()
    settings.verbose=False;settings.max_threads=1
    solver=cb.DefaultSolver(csc_matrix((k,k)),np.zeros(k),A,b,cones,settings)
    sol=solver.solve()
    return str(sol.status),np.array(sol.z)*scales,sol.x
def make(n,d,w,m,opts):
    x=Model(n,d,w,m)
    if 'b' in opts:x.blocks('o' in opts)
    if 's' in opts:x.split()
    if 'm' in opts:x.moments()
    return x
if __name__=='__main__':
    opts=sys.argv[1]
    for row in sys.stdin:
        if not row.strip():continue
        p=tuple(map(int,row.split()))
        x=make(*p,opts)
        t=time.time()
        stat,z,y=solve(x)
        print(*p,len(x.keys),len(x.I),stat,round(time.time()-t,2),flush=True)
