from fractions import Fraction
from itertools import combinations
import sys
sys.path.insert(0, "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/neon_erdos_geom")
from probe_616 import exact_lp_min

# TEST THE CORNER-A BREAKER ON ERDOS #616!!
# Recall: E0, E1 with |E0 cap E1| = s >= 1 (let X = E0 cap E1).
# E2 avoids U1 subset X (size 1) => |E2 cap X| <= s - 1.
# E3 avoids U2 subset X (size 1, U1 cup U2 = X) => |E3 cap X| <= s - 1 AND E0 cap E1 cap E2 cap E3 = empty!
#
# Now let Y0 = E0 cap E2 cap E3 (size y0) and Y1 = E1 cap E2 cap E3 (size y1).
# Suppose we are in the HARD regime (s in [1, 10/9), and y0 + y1 > 1 — specifically test s = 1,
# where y0 = |E0 cap E2 cap E3| and y1 = |E1 cap E2 cap E3|).
# Wait: what if y0 >= 1/2 (if y0 < 1/2 and y1 < 1/2 then y0 + y1 < 1, handled separately!)?
# By symmetry assume y0 >= y1. Since y0 + y1 >= 1 (or any threshold theta in [1/2, 1]):
#   Split X (size s) into X_a (size s/2) and X_b (size s/2)!
#   Take a subset Y0' subset Y0 of size min(y0, 1 - s/2)! (Wait: for s = 1, 1 - s/2 = 1/2 <= y0!)
#   Wait: even better, split Y0 into Y0_a (size y0/2) and Y0_b (size y0/2)!
#   If s/2 + y0/2 <= 1 (i.e. y0 <= 2 - s; at s = 1, y0 <= 1!!):
#     - Pick E4 avoiding X_a cup Y0_a (size s/2 + y0/2 <= 1)!
#     - Pick E5 avoiding X_b cup Y0_b (size s/2 + y0/2 <= 1)!
#     CHECK THE EMPTY 4-INTERSECTIONS!!
#     1. E0 cap E1 cap E2 cap E3 = empty  (union >= 3r)
#     2. E0 cap E1 cap E4 cap E5 = X cap E4 cap E5 = empty!!  (union >= 3r)
#     3. E0 cap E2 cap E3 cap E4 cap E5 = Y0 cap E4 cap E5 = empty!! (5-edge union >= 3r — wait: that's 5 edges!)
#     WAIT A SECOND!!
#     In (3), E0 cap E2 cap E3 cap E4 cap E5 = empty is 5 edges (union >= 3r is weak for 5 edges!).
#     To make a 4-EDGE empty intersection involving Y0 = E0 cap E2 cap E3,
#     we want E0 cap E2 cap E4 cap E5 = empty!!
#     WHAT IS E0 cap E2?! It is Y0 cup W02 (where W02 = (E0 cap E2) \ E3)!
#     AT CORNER A, W02 = 0 (size 0!!), SO |E0 cap E2| = |Y0| = 1 = s!!
#     IN GENERAL, |E0 cap E2| = s_02!
#     If |E0 cap E2| <= 2 - s (at s = 1, |E0 cap E2| <= 1!!), we can split E0 cap E2 into TWO halves
#     Z_a, Z_b of size |E0 cap E2|/2 <= 1/2, AND split X = E0 cap E1 into TWO halves X_a, X_b of size s/2!
#     THEN:
#       - E4 avoids X_a cup Z_a (size s/2 + |E0 cap E2|/2 <= 1)!
#       - E5 avoids X_b cup Z_b (size s/2 + |E0 cap E2|/2 <= 1)!
#     NOW CHECK THE EMPTY **4-EDGE** INTERSECTIONS!!
#       1. E0 cap E1 cap E2 cap E3 = empty  =>  |E0 cup E1 cup E2 cup E3| >= 3r!
#       2. E0 cap E1 cap E4 cap E5 = empty  =>  |E0 cup E1 cup E4 cup E5| >= 3r!
#       3. E0 cap E2 cap E4 cap E5 = empty  =>  |E0 cup E2 cup E4 cup E5| >= 3r!
#     AND LOOK AT THE UPPER BOUNDS ON TRIPLE INTERSECTIONS!!
#       - |E4 cap X| <= s/2,  |E5 cap X| <= s/2
#       - |E4 cap (E0 cap E2)| <= |E0 cap E2|/2,  |E5 cap (E0 cap E2)| <= |E0 cap E2|/2!
#     WAIT A SECOND!! CHECK WHAT HAPPENS IF |E0 cap E2| = 1 + delta (slightly > 1)!
#     Even if |E0 cap E2| > 1, we STILL know from the 4-edge LP that at r = 5,
#     |E0 cap E2| + |E1 cap E2| + |E0 cap E3| + |E1 cap E3| = 4!
#     SO IF ANY OF THOSE 4 PAIRWISE INTERSECTIONS IS > 1 + eps, THE 4-EDGE LP ALREADY GIVES r >= 5 + eps!!
#     Wait: CHECK THAT!! Earlier we proved:
#       Z = (1) + (2) + (3) + (4) + (5) - (x3 + x4)
#         = |E0 cap E1| + |E0 cap E2| + |E1 cap E2| + |E0 cap E3| + |E1 cap E3| - (x3 + x4)!
#     SO IF |E0 cap E2| = 1 + delta, THEN r >= 5 + delta AUTOMATICALLY FROM THE 4-EDGE LP ALONE!!
#     THEREFORE, WE MAY ASSUME |E0 cap E2| <= 1 + delta (FOR TINY delta!), AND |E0 cap E1| <= 1 + delta!
#     Wait: if |E0 cap E1| = s <= 1 + delta and |E0 cap E2| = s2 <= 1 + delta, then
#       s/2 + s2/2 = 1 + delta (just barely > 1 by delta!), so E4 avoids (1/2 - delta/2) of X and (1/2) of (E0 cap E2),
#       leaving ONLY delta of X unsplit? Wait: even simpler, test s = 1, s2 = 1 FIRST!!
#     Wait: we can ALSO split E1 cap E2 (size s12 ~ 1) OR E0 cap E3 (size s03 ~ 1)!!
#     LET'S TEST THE 6-EDGE LP AT s = s02 = 1 FIRST!!

def solve_6edge_cornerA_breaker(s=Fraction(1), s02=Fraction(1)):
    # 6 edges: 0, 1, 2, 3, 4, 5
    # Empty 4-intersections:
    #   {0, 1, 2, 3}  (mask 0b001111)
    #   {0, 1, 4, 5}  (mask 0b110011)
    #   {0, 2, 4, 5}  (mask 0b110101)
    forb4 = [0b001111, 0b110011, 0b110101]
    valid_masks = [m for m in range(1, 64) if not any((m & f) == f for f in forb4)]
    nv = len(valid_masks)
    obj = [Fraction(0)] * nv + [Fraction(1)]
    eqs = []
    geqs = []
    # Uniformity
    for i in range(6):
        row = [Fraction(1 if ((m >> i) & 1) else 0) for m in valid_masks] + [Fraction(-1)]
        eqs.append((row, Fraction(0)))
    # All pairs >= s
    for i, j in combinations(range(6), 2):
        bit = (1 << i) | (1 << j)
        row = [Fraction(1 if ((m & bit) == bit) else 0) for m in valid_masks] + [Fraction(0)]
        geqs.append((row, s))
    # |E0 cap E1| == s, |E0 cap E2| == s02
    eqs.append(([Fraction(1 if ((m & 0b000011) == 0b000011) else 0) for m in valid_masks] + [Fraction(0)], s))
    eqs.append(([Fraction(1 if ((m & 0b000101) == 0b000101) else 0) for m in valid_masks] + [Fraction(0)], s02))
    # |E2 cap X| <= s - 1, |E3 cap X| <= s - 1
    for bit3 in (0b000111, 0b001011):
        row = [Fraction(-1 if ((m & bit3) == bit3) else 0) for m in valid_masks] + [Fraction(0)]
        geqs.append((row, -(s - 1)))
    # |E4 cap X| <= s/2, |E5 cap X| <= s/2
    for bit3 in (0b010011, 0b100011):
        row = [Fraction(-1 if ((m & bit3) == bit3) else 0) for m in valid_masks] + [Fraction(0)]
        geqs.append((row, -(s / 2)))
    # |E4 cap (E0 cap E2)| <= s02/2, |E5 cap (E0 cap E2)| <= s02/2
    for bit3 in (0b010101, 0b100101):
        row = [Fraction(-1 if ((m & bit3) == bit3) else 0) for m in valid_masks] + [Fraction(0)]
        geqs.append((row, -(s02 / 2)))
    # The 3 empty 4-unions >= 3r!
    for f in forb4:
        row = [Fraction(1 if (m & f) else 0) for m in valid_masks] + [Fraction(-3)]
        geqs.append((row, Fraction(0)))
    return exact_lp_min(obj, eqs, geqs), valid_masks

(st, val, sol), vmasks = solve_6edge_cornerA_breaker()
print(f"Corner-A breaker (E4, E5 split E0capE1 & E0capE2): st={st}, r_min={val} => t/r <= {1/val if val else None} ({float(1/val) if val else 0:.6f})")
if sol:
    for m, v in zip(vmasks, sol[:-1]):
        if v != 0:
            print("  ", [i for i in range(6) if (m>>i)&1], ":", v)
