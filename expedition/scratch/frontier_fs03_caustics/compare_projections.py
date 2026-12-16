"""Research crosscheck of primitive resultants against an independent polynomial system."""
import json
import runpy
from fractions import Fraction as Q
from pathlib import Path
import sympy as s

here = Path(__file__).resolve().parent
api = runpy.run_path(str(here/'verify_fs03_caustics.py'))
cert = json.loads((here/'FS03_CAUSTICS_CERT.json').read_text())
x, d = s.symbols('x d')
records = [json.loads(line) for line in (here/'projected.jsonl').read_text().splitlines()]
cases = set()
symbolic = set()
for row in records:
    tri, alpha = tuple(row['squared']), row['alpha']
    if alpha == 'd - 1':
        degree = sum(n*k for n,k,_ in row['gcd_factors'])
        if degree != 36:
            raise ValueError('symbolic degree')
        symbolic.add(tri)
        continue
    E, B = api['equations'](tri, Q(alpha))
    p = api['gcd_poly'](*(api['projection'](E,b) for b in B))
    f = s.Poly(1,x)
    for n,k,expr in row['gcd_factors']:
        f *= s.Poly(expr,x)**k
    if s.Poly.from_list(p[::-1],gens=x).monic() != f.monic():
        raise ValueError('projection mismatch')
    cases.add((tri,alpha))
sides = {tuple(r['squared_sides']) for r in cert['elimination']['records']}
if symbolic != sides or cases != {(tri,a) for tri in sides for a in cert['elimination']['exponents']}:
    raise ValueError('missing record')
print('PASS',len(cases),'primitive projected gcd comparisons and',len(symbolic),'symbolic exponent degrees')
