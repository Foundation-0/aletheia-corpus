from runpy import run_path
import sympy as s
from fractions import Fraction as Q
from itertools import permutations
api=run_path("verify_fs03_caustics.py")
F=api["chart"]()[0]
X,Y,T=s.symbols('x y t')
F=[sum(v*X**i*Y**j*T**k for (i,j,k),v in f.terms.items()) for f in F]
def boxes(sides,t):
    A,B,C=[f.subs(T,t) for f in F]
    a,b,c=sides
    p,q=(b*A-a*B,b*C-c*B)
    for start in [(1,1),(1,2),(1,3),(1,4),(3,5),(3,10),(3,30),(10,10),(0.5,5),(0.2,10)]:
        try:
            r=s.nsolve((s.log(A/B)-s.log(s.Rational(a,b)),s.log(C/B)-s.log(s.Rational(c,b))),(X,Y),start,prec=35,maxsteps=30)
            if min(r)>0:
                return [int(round(i*10**14)) for i in r]
        except (ValueError,TypeError, ZeroDivisionError):pass
    return None
for tri in [(25,9,16),(169,144,25),(225,169,196)]:
    for t in (2,3,5):
        print(tri,t,[boxes(tri[i:]+tri[:i],t) for i in range(3)],flush=True)
