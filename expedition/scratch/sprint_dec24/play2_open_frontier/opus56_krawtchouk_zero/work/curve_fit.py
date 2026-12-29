"""Discover exact low-degree algebraic curves through the fixed-m zeros."""
import os, sys
from fractions import Fraction
import sympy as sp

D = os.path.dirname(os.path.abspath(__file__))
A, B = sp.symbols('A B')

def sym_monos(deg):
    out = []
    for i in range(deg + 1):
        for j in range(i, deg + 1 - i):
            out.append(sp.expand(A**i * B**j + (A**j * B**i if i != j else 0)))
    return out

def load(m):
    pts = set()
    with open(os.path.join(D, 'zeros_m0_20.txt')) as f:
        for line in f:
            p = line.split()
            if len(p) == 5 and p[0] == str(m) and p[4] == 'ZERO':
                a, b = int(p[1]), int(p[2])
                pts.add((a, b)); pts.add((b, a))
    return sorted(pts)

if __name__ == '__main__':
    for m in range(1, 21):
        pts = load(m)
        if len(pts) < 4:
            print('m=%2d: %d points (too few)' % (m, len(pts)), pts); continue
        found = False
        for deg in range(1, 5):
            monos = sym_monos(deg)
            M = sp.Matrix([[e.subs({A: a, B: b}) for e in monos] for (a, b) in pts])
            ns = M.nullspace()
            if ns:
                print('m=%2d deg=%d points=%d nullity=%d' % (m, deg, len(pts), len(ns)))
                for v in ns:
                    poly = sp.factor(sum(sp.Rational(c) * e for c, e in zip(v, monos)))
                    print('   ', poly)
                found = True
                break
        if not found:
            print('m=%2d: NO symmetric curve of degree<=4 through all %d points' % (m, len(pts)))
