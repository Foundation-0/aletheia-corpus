from fractions import Fraction
from itertools import combinations
import sys
sys.path.insert(0, "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/neon_erdos_geom")
from probe_616 import exact_lp_min

# TEST A: 6-EDGE VENN LP FOR ERDOS #616!!
# We already know from our 4-edge LP:
#   r >= 3s + 2  (in continuous scaling t = 1, s = min |E cap E'| >= 1)!
# So for s >= 10/9, we ALREADY have r >= 16/3 => t/r <= 3/16!!
# Thus the ONLY remaining regime to beat 1/5 (and reach 3/16!) is s in [1, 10/9)!
#
# Let's test s = 1 (continuous limit of s = t, the EXACT tight case of 1/5!!):
# Start with E0, E1 with |E0 cap E1| = s = 1 (call X = E0 cap E1).
# Pick E2 avoiding X (except 1 vertex -> measure 0 in continuous limit!).
# Pick E3 avoiding X (except 1 vertex -> measure 0!).
#   => E0 cap E1 cap E2 = 0, E0 cap E1 cap E3 = 0 (in continuous limit!).
#   => {0,1,2,3} has empty intersection => union >= 3r!
#
# Now let Y0 = E0 cap E2 cap E3 (size y0) and Y1 = E1 cap E2 cap E3 (size y1).
# Remember in our 5-edge ALL-5-EMPTY LP at s = 1, the OPTIMAL solution had:
#   y0 = 1/2, y1 = 1/2 (so y0 + y1 = 1 <= 1!), AND
#   E4 avoided Y0 cup Y1 (and {v2, v3}), giving ALL FIVE 4-subsets of {0,1,2,3,4} empty!
#   AND in that pentagon solution, ALL FIVE remaining triple intersections had size 1/2:
#     |014| = 1/2, |124| = 1/2, |034| = 1/2, |023| = 1/2, |123| = 1/2!
#
# NOW PICK A 6TH EDGE E5!!
# Look at the 3 triple intersections involving E4 in the pentagon:
#   Z1 = E0 cap E1 cap E4,  Z2 = E1 cap E2 cap E4,  Z3 = E0 cap E3 cap E4,
#   (and in general all 10 triples of {0,1,2,3,4}:
#    012=0, 013=0, 024, 034, 124, 134, 234, 014, 023, 123)!
# Wait: since E4 avoided Y0 = 023 and Y1 = 123, ALL 4-intersections of {0,1,2,3,4} are 0!
# What is the TOTAL size of ALL triple intersections of {0,1,2,3,4}?!
# In the pentagon: FIVE triples of size 1/2 (total 5/2), and FIVE triples of size 0!
# So ANY TWO triples of size 1/2 have total size <= 1!
# Therefore, we can pick E5 avoiding ANY subset of triples whose total size <= 1!!
# WAIT A SECOND!! CHECK EVEN MORE:
# Pick E5 avoiding TWO triples of {0,1,2,3,4} (say T_a and T_b with |T_a| + |T_b| <= 1,
# OR even simpler: in ANY solution to the 5-edge LP where ALL 10 triples have sizes t_{ijk}:
#   Case 1: There exist TWO triples (not both already 0!) with sum <= 1 -> E5 avoids BOTH!
#   Wait: in the pentagon, the 5 nonzero triples are {023, 123, 014, 124, 034} (each 1/2)!
#   And the 5 zero triples are {012, 013, 024, 134, 234} (each 0)!
#   SO E5 CAN AVOID ALL 5 ZERO TRIPLES (just 5 points -> measure 0!) PLUS ANY TWO NONZERO TRIPLES (sum <= 1)!!
#   WAIT A SECOND!!
#   HOLD EVERYTHING!! STOP AND READ THAT!!
#   If a triple T = E_i cap E_j cap E_k has size 0 in the continuous limit (meaning o(r) vertices!),
#   can E5 avoid IT FOR FREE?
#   Careful! "0 in continuous limit" means o(t) vertices, NOT 1 vertex — wait: if |T| <= eps*t,
#   we can STILL avoid it with budget eps*t!!
#   Even better, in the EXACT 6-edge LP, don't assume zero triples are avoided unless we budget them!
#   Just test: E5 avoids X (Wait: |X| = s = 1! We ALREADY CAN pick E5 avoiding X = E0 cap E1!!)!
#
# WHOA!! TEST THAT FIRST!!
# Pick E2, E3, E4, E5 ALL AVOIDING X = E0 cap E1 (4 private edges of X: E0 cap E1 cap E_j = 0 for j=2,3,4,5!)!!
# WAIT A SECOND! If E2, E3, E4, E5 ALL avoid X = E0 cap E1, then ALL C(4, 2) = 6 4-tuples
#   {0, 1, i, j} (for 2 <= i < j <= 5) have EMPTY intersection => union >= 3r!!
# Let's ALSO test: E4 avoids Y0 cup Y1 (all 5 4-subsets of {0..4} empty), AND E5 avoids
#   (a) Z1 cup Z2 = (014) cup (124)  (assuming |014| + |124| <= 1), OR
#   (b) X = (01), OR
#   (c) ALL 4-subsets of {0,1,2,3,4,5} empty!! (Test if ALL 15 4-subsets empty STILL allows r = 5!!)

def solve_kedge_all4_empty(k, s=Fraction(1)):
    # k edges, ALL C(k, 4) 4-subsets have empty intersection (masks popcount <= 3),
    # ALL C(k, 2) pairs have intersection >= s, ALL C(k, 4) 4-unions >= 3r!
    valid_masks = [m for m in range(1, 1 << k) if m.bit_count() <= 3]
    nv = len(valid_masks)
    obj = [Fraction(0)] * nv + [Fraction(1)]
    eqs = []
    geqs = []
    for i in range(k):
        row = [Fraction(1 if ((m >> i) & 1) else 0) for m in valid_masks] + [Fraction(-1)]
        eqs.append((row, Fraction(0)))
    for i, j in combinations(range(k), 2):
        bit = (1 << i) | (1 << j)
        row = [Fraction(1 if ((m & bit) == bit) else 0) for m in valid_masks] + [Fraction(0)]
        geqs.append((row, s))
    for quad in combinations(range(k), 4):
        sub = sum(1 << x for x in quad)
        row = [Fraction(1 if (m & sub) else 0) for m in valid_masks] + [Fraction(-3)]
        geqs.append((row, Fraction(0)))
    return exact_lp_min(obj, eqs, geqs), valid_masks

print("=== Symmetric k-edge LP: ALL 4-subsets empty intersection & union >= 3r, all pairs >= 1 ===")
for k in (4, 5, 6):
    (st, val, sol), vmasks = solve_kedge_all4_empty(k, Fraction(1))
    print(f"  k={k}: st={st}, r_min={val} => 1/r_min = {1/val if val else None} ({float(1/val) if val else 0:.6f})")
    if sol:
        # Print summary by popcount
        by_pc = {1: Fraction(0), 2: Fraction(0), 3: Fraction(0)}
        for m, v in zip(vmasks, sol[:-1]):
            if v != 0:
                by_pc[m.bit_count()] += v
        print(f"    mass by popcount: { {pc: str(val) for pc, val in by_pc.items()} }")

# ALSO test: 6 edges where ONLY {0,1,2,3}, {0,2,3,4}, {1,2,3,4}, {0,1,2,4}, {0,1,3,4} are empty
# AND E5 avoids (014) cup (124) (so {0,1,4,5}, {1,2,4,5} are ALSO empty, AND |014|+|124| <= 1),
# plus E0 cap E1 == 1, E0 cap E1 cap E2 == 0, E0 cap E1 cap E3 == 0!
def solve_6edge_adaptive():
    # Forbidden 4-tuples: all 5 of {0,1,2,3,4}, plus {0,1,4,5} and {1,2,4,5}!
    forb4 = [
        0b001111, # 0123
        0b010111, # 0124
        0b011011, # 0134
        0b011101, # 0234
        0b011110, # 1234
        0b110011, # 0145
        0b110110, # 1245
    ]
    valid_masks = [m for m in range(1, 64) if not any((m & f) == f for f in forb4)]
    nv = len(valid_masks)
    obj = [Fraction(0)] * nv + [Fraction(1)]
    eqs = []
    geqs = []
    for i in range(6):
        row = [Fraction(1 if ((m >> i) & 1) else 0) for m in valid_masks] + [Fraction(-1)]
        eqs.append((row, Fraction(0)))
    for i, j in combinations(range(6), 2):
        bit = (1 << i) | (1 << j)
        row = [Fraction(1 if ((m & bit) == bit) else 0) for m in valid_masks] + [Fraction(0)]
        geqs.append((row, Fraction(1)))
    # |E0 cap E1| == 1, |012| == 0, |013| == 0
    eqs.append(([Fraction(1 if ((m & 3) == 3) else 0) for m in valid_masks] + [Fraction(0)], Fraction(1)))
    eqs.append(([Fraction(1 if ((m & 0b000111) == 0b000111) else 0) for m in valid_masks] + [Fraction(0)], Fraction(0)))
    eqs.append(([Fraction(1 if ((m & 0b001011) == 0b001011) else 0) for m in valid_masks] + [Fraction(0)], Fraction(0)))
    # All 7 empty 4-tuples have union >= 3r
    for f in forb4:
        row = [Fraction(1 if (m & f) else 0) for m in valid_masks] + [Fraction(-3)]
        geqs.append((row, Fraction(0)))
    # |023| + |123| <= 1  and  |014| + |124| <= 1
    row_y = [Fraction(-1 if ((m & 0b001101) == 0b001101 or (m & 0b001110) == 0b001110) else 0) for m in valid_masks] + [Fraction(0)]
    geqs.append((row_y, Fraction(-1)))
    row_z = [Fraction(-1 if ((m & 0b010011) == 0b010011 or (m & 0b010110) == 0b010110) else 0) for m in valid_masks] + [Fraction(0)]
    geqs.append((row_z, Fraction(-1)))
    return exact_lp_min(obj, eqs, geqs)

st, val, _ = solve_6edge_adaptive()
print(f"\n6-edge adaptive LP: st={st}, r_min={val} => 1/r_min = {1/val if val else None} ({float(1/val) if val else 0:.6f})")
