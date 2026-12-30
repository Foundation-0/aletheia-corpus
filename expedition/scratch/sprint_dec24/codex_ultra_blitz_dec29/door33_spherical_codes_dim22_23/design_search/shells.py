"""Hierarchical polar extension of HS, using only rational arithmetic and isqrt."""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import json

from base import design


def root(r):
    q = 10**44
    return F(isqrt(q*q*r.numerator // r.denominator), q)


def shell(n):
    k = n-80
    p = root(F(1, 22))
    w = root(F(10, 11))
    r = root(F(120, 121*528))
    h = [F((-1)**i, 12*6**(i//2)) for i in range(k)]
    delta = h[-1]**2 / 10000
    vectors = [[p]*22 + [0], [0]*22 + [1], [0]*22 + [-1]]
    for g in design():
        vectors.append([r*x + (F(1, 11)-delta)*p for x in g] + [0])
    for i, z in enumerate(h):
        B = F(11*99, 30*100)*z*z
        v = [-4*p/11 - w*(int(i == j)-F(1, 22)) for j in range(22)]
        vectors.append([(1-B)*x + B*p for x in v] + [z])
    return [[round(e*10**33) for e in row] for row in vectors]


if __name__ == "__main__":
    directory = Path(__file__).parent
    seeds = json.loads((directory/"seeds.json").read_text())
    if shell(100) != json.loads((directory/'hierarchical_100.json').read_text()):
        raise SystemExit('Exact replay mismatch at 100')
    print('Integer rays reproduced 23-100 hierarchical')
    for n in range(96, 103):
        if f"23-{n}" in seeds:
            continue
        rows = shell(n)
        if rows != json.loads((directory/f"rows_23-{n}.json").read_text()):
            raise SystemExit(f"Exact replay mismatch at {n}")
        print("Integer rays reproduced", f"23-{n}")
