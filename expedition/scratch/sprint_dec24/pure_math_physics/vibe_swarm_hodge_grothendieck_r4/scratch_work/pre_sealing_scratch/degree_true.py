#!/usr/bin/env python3
"""Degree distribution of the 84 table entries in t under the TRUE norm."""
import os
import sys
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vector3_coxeter_g2 as V
from impact_jnorm import make_machinery, ONE


def poly_interp(xs, ys):
    """Exact interpolation: coefficients low-to-high via Newton differences."""
    n = len(xs)
    # divided differences
    dd = [list(ys)]
    for level in range(1, n):
        prev = dd[level - 1]
        cur = []
        for i in range(n - level):
            num = prev[i + 1] - prev[i]
            den = xs[i + level] - xs[i]
            cur.append(num / den)
        dd.append(cur)
    # convert Newton form to monomial coefficients
    coeffs = [F(0)] * n
    basis = [F(1)]
    for level in range(n):
        c = dd[level][0]
        for i in range(len(basis)):
            coeffs[i] += c * basis[i]
        # multiply basis by (x - xs[level])
        newb = [F(0)] * (len(basis) + 1)
        for i in range(len(basis)):
            newb[i] -= xs[level] * basis[i]
            newb[i + 1] += basis[i]
        basis = newb
    return coeffs


def main():
    e = V.ounit
    A0 = V.mk((F(1), F(0), F(-1)))
    B0 = V.mk((F(0), F(0), F(0)), e(0), e(0), e(1))
    C0 = V.mk((F(0), F(0), F(0)), e(2), e(4), e(6))
    Nt, taut, jsharpt, jcross, jstart, chartt, dataset84t = make_machinery("true")
    xs = [F(t) for t in range(7)]
    for j in (6, 16, 26):
        tables = []
        for t in range(7):
            tables.append(dataset84t(chartt(A0, B0, V.perturb(C0, j, t))))
        dist = {}
        maxdeg = -1
        odd = 0
        for i in range(84):
            ys = [tables[t][i] for t in range(7)]
            coeffs = poly_interp(xs, ys)
            deg = -1
            for k in range(6, -1, -1):
                if coeffs[k] != 0:
                    deg = k
                    break
            if deg > maxdeg:
                maxdeg = deg
            for k in range(1, 7, 2):
                if coeffs[k] != 0:
                    odd += 1
            key = deg
            dist[key] = dist.get(key, 0) + 1
        print("dir j=%d: degree distribution %s, max degree %d, odd coeff count %d"
              % (j, sorted(dist.items()), maxdeg, odd))


if __name__ == "__main__":
    main()
