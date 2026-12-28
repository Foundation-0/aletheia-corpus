import sys
from common import *
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
mode=int(sys.argv[1]) if len(sys.argv)>1 else 0
S=slices(mode)
R=[mrank(mat(S,x)) for x in range(256)]
A=np.zeros((255,255))
for x in range(1,256):
    for a in range(1,256):
        if bin(a&x).count('1')%2: A[x-1,a-1]=1
b=np.array([R[x] for x in range(1,256)],float)
c=np.ones(255)
res=milp(c,constraints=[LinearConstraint(A,b,np.inf)],integrality=np.ones(255),bounds=Bounds(0,16),options={'disp':False,'time_limit':600})
print(res.status,res.fun,res.message)
if res.x is not None:
    sol=[(a+1,int(round(v))) for a,v in enumerate(res.x) if v>0.5]; print(sol)
# LP
res2=milp(c,constraints=[LinearConstraint(A,b,np.inf)],bounds=Bounds(0,16))
print('LP',res2.fun)
