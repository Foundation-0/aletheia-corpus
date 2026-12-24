from fractions import Fraction as F
import math

def Eval(E, poly, r):
    # poly dict exp->coef; E takes half-exponent j
    out = {0: F(1)}
    for _ in range(r):
        new = {}
        for a, ca in out.items():
            for b, cb in poly.items():
                new[a+b] = new.get(a+b, F(0)) + ca*cb
        out = new
    return sum(c * E(e//2) for e, c in out.items() if e % 2 == 0)

def st(j): return F(math.comb(2*j,j)//(j+1))
def cm(j): return F(1) if j == 0 else F(math.comb(2*j,j),2)

for name, E in [('ST', st), ('CM', cm)]:
    for k, poly in [(3, {3: F(1), 1: F(-2)}), (4, {4: F(1), 2: F(-3), 0: F(1)})]:
        print(name, 'Sym^', k, [str(Eval(E, poly, r)) for r in range(1,5)])

# check direct ST moments of Sym2 x^2-1 = (0,1,1,3)
for name, E in [('ST', st), ('CM', cm)]:
    print(name, 'Sym^2', [str(Eval(E, {2:F(1),0:F(-1)}, r)) for r in range(1,5)])
