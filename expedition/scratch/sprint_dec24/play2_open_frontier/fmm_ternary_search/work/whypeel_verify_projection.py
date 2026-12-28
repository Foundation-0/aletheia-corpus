#!/usr/bin/env python3
"""Verify T_core = sum of projected B terms (16 rank-1 decomposition)."""
import json
from fractions import Fraction as F
from itertools import product
from pathlib import Path

BASE = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_ternary_search")

# Load everything
d = json.loads((BASE / "deliverable/schemes/q444.json").read_text())
U = [[F(x) for x in row] for row in d["U"]]
V = [[F(x) for x in row] for row in d["V"]]
W = [[F(x) for x in row] for row in d["W"]]

core_data = json.loads((BASE / "work/whypeel_TB_core.json").read_text())
T_core = core_data["T_core"]
Q1 = [[F(x) for x in row] for row in core_data["Q1"]]
Q2 = [[F(x) for x in row] for row in core_data["Q2"]]
Q3 = [[F(x) for x in row] for row in core_data["Q3"]]

tb_data = json.loads((BASE / "work/whypeel_TA_TB.json").read_text())
B_idx = tb_data["B_indices"]
T_B = tb_data["T_B"]

# Verify: T_core[i][j][k] = sum_{r in B} (Q1@U[r])[i] * (Q2@V[r])[j] * (Q3@W[r])[k]
print("=== Verifying T_core = sum of 16 projected B terms ===")
ok = True
for i, j, k in product(range(8), repeat=3):
    val = F(0)
    for r in B_idx:
        qu = sum(Q1[i][a] * U[r][a] for a in range(16))
        qv = sum(Q2[j][b] * V[r][b] for b in range(16))
        qw = sum(Q3[k][c] * W[r][c] for c in range(16))
        val += qu * qv * qw
    if val != T_core[i][j][k]:
        print(f"  MISMATCH at {(i,j,k)}: computed={val}, stored={T_core[i][j][k]}")
        ok = False
        break
print(f"  T_core == sum of 16 projected B terms: {ok}")

# So R_Q(T_core) <= 16. The substitution bound of 23 was WRONG.
# Let me also verify: T_B = sum of original B terms
print("\n=== Verifying T_B = sum of original B terms ===")
ok2 = True
for a, b, c in product(range(16), repeat=3):
    val = F(0)
    for r in B_idx:
        val += U[r][a] * V[r][b] * W[r][c]
    if val != T_B[a][b][c]:
        print(f"  MISMATCH at {(a,b,c)}: computed={val}, stored={T_B[a][b][c]}")
        ok2 = False
        break
print(f"  T_B == sum of 16 original B terms: {ok2}")

# Now: the 16 projected B terms give a rational rank-16 decomposition of T_core.
# Each projected term is (Q1@U[r]) ⊗ (Q2@V[r]) ⊗ (Q3@W[r]).
# Let's check if these projected vectors have any integrality structure.
print("\n=== Projected B-term factors ===")
for r in B_idx:
    qu = [sum(Q1[i][a] * U[r][a] for a in range(16)) for i in range(8)]
    qv = [sum(Q2[j][b] * V[r][b] for b in range(16)) for j in range(8)]
    qw = [sum(Q3[k][c] * W[r][c] for c in range(16)) for k in range(8)]
    # Check denominators
    den_u = max(x.denominator for x in qu)
    den_v = max(x.denominator for x in qv)
    den_w = max(x.denominator for x in qw)
    print(f"  B term {r:2d}: den(Q1@U)={den_u}, den(Q2@V)={den_v}, den(Q3@W)={den_w}")

# The product of denominators should relate to the mass 1/4.
# Actually, the original term is U[r]⊗V[r]⊗W[r] with mass 1/4.
# After projection, the term is (Q1@U[r])⊗(Q2@V[r])⊗(Q3@W[r]).
# The denominators might clear or not.

# Let me check: can we rescale the projected factors to integers?
print("\n=== Attempting to clear denominators in projected B terms ===")
from math import lcm, gcd

for r in B_idx:
    qu = [sum(Q1[i][a] * U[r][a] for a in range(16)) for i in range(8)]
    qv = [sum(Q2[j][b] * V[r][b] for b in range(16)) for j in range(8)]
    qw = [sum(Q3[k][c] * W[r][c] for c in range(16)) for k in range(8)]
    
    # Make each primitive
    def make_primitive(vec):
        den = lcm(*(x.denominator for x in vec))
        ints = [int(x * den) for x in vec]
        g = gcd(*ints) if any(ints) else 1
        return F(g, den), [x // g for x in ints]
    
    su, pu = make_primitive(qu)
    sv, pv = make_primitive(qv)
    sw, pw = make_primitive(qw)
    mass = su * sv * sw
    print(f"  B term {r:2d}: mass={mass}, prim sizes: U={len([x for x in pu if x!=0])}, V={len([x for x in pv if x!=0])}, W={len([x for x in pw if x!=0])}")

print("\n=== Conclusion ===")
print("T_core has an explicit rational rank-16 decomposition (projected B terms).")
print("R_Q(T_core) <= 16. The substitution bound of 23 was a bug.")
print("The question is whether R_Z(T_core) <= 16 (integer rank).")
