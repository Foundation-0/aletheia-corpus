import importlib.util
from fractions import Fraction as F
exec(open('lb.py').read().split("for lam in (0,1,2,3")[0])
for lam in (0,1,2,3,4,5,6,8): 
    v=[float(lb(33,p,lam)) for p in range(17)]
    print(lam,2+4*lam,min(v),v.index(min(v)),[round(x,2) for x in v])
