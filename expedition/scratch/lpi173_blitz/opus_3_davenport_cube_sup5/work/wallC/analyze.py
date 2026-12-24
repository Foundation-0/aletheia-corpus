#!/usr/bin/env python3
"""Classify optimal 5-support atoms (from d5 -ties output) as contractions of a 3-circuit.
For each atom, look for 3 of its vectors u,v,w forming a primitive positive circuit (A,B,C) that
dominates the atom's coefficients on them, such that the other two vectors (coefficient 1 each) are
sums of two disjoint nonempty sub-multisets M1, M2 of the deficit multiset (A-a_u)u+(B-a_v)v+(C-a_w)w
with M1+M2 = deficit.  Report sizes |M1|,|M2| (e.g. 2+3 = 'pair + triple') and whether A+B+C = D3."""
import re, sys, itertools
from math import gcd
import arith

def circuit(u, v, w):
    det = lambda a, b: a[0]*b[1]-a[1]*b[0]
    c = (det(v, w), det(w, u), det(u, v))
    if 0 in c or not (all(x > 0 for x in c) or all(x < 0 for x in c)): return None
    c = tuple(abs(x) for x in c); g = gcd(gcd(c[0], c[1]), c[2])
    return tuple(x//g for x in c)

def classify(V, a, m, n):
    out = []
    for T in itertools.combinations(range(5), 3):
        c = circuit(*[V[t] for t in T])
        if not c: continue
        rest = [t for t in range(5) if t not in T]
        defi = [c[k]-a[T[k]] for k in range(3)]
        if min(defi) < 0 or any(a[r] != 1 for r in rest): continue
        # split deficit multiset into M1 (-> rest[0]) and M2 (-> rest[1])
        for M1 in itertools.product(*[range(d+1) for d in defi]):
            M2 = [defi[k]-M1[k] for k in range(3)]
            if sum(M1) == 0 or sum(M2) == 0: continue
            s1 = tuple(sum(M1[k]*V[T[k]][z] for k in range(3)) for z in range(2))
            s2 = tuple(sum(M2[k]*V[T[k]][z] for k in range(3)) for z in range(2))
            if s1 == V[rest[0]] and s2 == V[rest[1]]:
                out.append(dict(tri=[V[t] for t in T], circ=c, circlen=sum(c), D3=arith.D3(m, n),
                                M1=(V[rest[0]], M1), M2=(V[rest[1]], M2), sizes=tuple(sorted((sum(M1), sum(M2))))))
    return out

if __name__ == "__main__":
    for fn in sys.argv[1:]:
        m, n = map(int, re.findall(r'ties_(\d+)_(\d+)', fn)[0])
        for line in open(fn):
            V = [tuple(map(int, t)) for t in re.findall(r'\((-?\d+),(-?\d+)\)', line)]
            a = list(map(int, line.split('coef')[1].split('rays')[0].split()))
            cl = classify(V, a, m, n)
            desc = "; ".join(f"circuit {d['tri']}^{d['circ']} len {d['circlen']} (D3={d['D3']}), "
                             f"{d['M1'][0]}=sum{d['M1'][1]} , {d['M2'][0]}=sum{d['M2'][1]} sizes {d['sizes']}" for d in cl)
            print(f"({m},{n}) len {sum(a)} {list(zip(V, a))}\n    -> {desc if desc else 'NO contraction structure found'}")
