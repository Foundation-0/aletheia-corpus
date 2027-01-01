#!/usr/bin/env python3
"""Diagnostic: are the 'extra' E6/E7 adjoint lattice points truly inside
conv(W*lam)? Test against ALL coweight inequalities with small coordinates,
with h(d) = max over the Weyl orbit (exact)."""
import sys
from fractions import Fraction as Fr
from itertools import product
sys.path.insert(0, ".")
from independent_checks_lpi509 import System, weyl_orbit

def diagnose(t, lam, xmax=2):
    S = System(t)
    orb = sorted(weyl_orbit(S.A, lam))
    print(f"{t} lam={lam}: orbit size {len(orb)}")
    # candidate extra points from the earlier failing run
    m, total = S.dominance_interval(lam)
    print(f"  dominance interval m={m} total={total}")
    mult = S.freudenthal(lam)
    support = {mu for mu in mult if mult[mu] != 0}
    lattice = set()
    for n in product(*[range(x + 1) for x in m]):
        delta = tuple(sum(n[j] * S.A[j][i] for j in range(S.n))
                      for i in range(S.n))
        x = tuple(lam[i] - delta[i] for i in range(S.n))
        if S.in_weight_polytope(lam, x):
            lattice.add(x)
    extra = sorted(lattice - support)
    print(f"  support={len(support)} lattice={len(lattice)} extra={len(extra)}")
    # test each extra point against ALL coweights d with |d_j| <= xmax
    n = S.n
    tested = 0
    for x in extra[:6]:
        bad = []
        for d in product(range(-xmax, xmax + 1), repeat=n):
            if all(v == 0 for v in d):
                continue
            hx = max(sum(d[j] * w[j] for j in range(n)) for w in orb)
            px = sum(d[j] * x[j] for j in range(n))
            tested += 1
            if px > hx:
                bad.append((d, px, hx))
                if len(bad) >= 3:
                    break
        print(f"  x={x}: {'VIOLATES ' + str(bad) if bad else 'survives all |d|<={xmax} coweight inequalities'}")
    print(f"  (tested {tested} inequalities)")

diagnose("E6", (0, 1, 0, 0, 0, 0), xmax=2)
diagnose("G2", (0, 1), xmax=3)
diagnose("D4" if False else "F4", (1, 0, 0, 0), xmax=2)
