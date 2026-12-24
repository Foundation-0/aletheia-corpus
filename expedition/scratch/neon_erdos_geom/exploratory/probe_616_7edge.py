from fractions import Fraction
from itertools import combinations
import sys
sys.path.insert(0, "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/neon_erdos_geom")
from probe_616 import exact_lp_min

# Test 1: Start from E0, E1 (|E0 cap E1| = 1).
# Pick E2, E3 avoiding X = E0 cap E1  =>  |012| = |013| = 0, {0,1,2,3} empty!
# Suppose |023| <= 1 and |123| <= 1 (we JUST PROVED |023| > 1+eps or |123| > 1+eps ALREADY gives r >= 5 + 2*eps!!).
# Now pick:
#   - E4 avoiding X_a cup Z_a (splits X = E0 cap E1 and E0 cap E2 in half -> |014| <= 1/2, |024| <= 1/2)
#   - E5 avoiding X_b cup Z_b (other halves -> {0,1,4,5} empty AND {0,2,4,5} empty!)
#   - E6 avoiding Y1 = E1 cap E2 cap E3 (since |Y1| <= 1! -> {1,2,3,6} empty!)
#Wait: 7 edges has 127 masks — let's FIRST test a 6-edge version where E4 avoids Y0 (023) AND E5 avoids Y1 (123)
# AND E4, E5 ALSO split X, or test 7 edges with E0..E6 (127 masks takes ~0.5s in Fraction? Wait: let's test 6 edges first!!).

# 6-edge test 1:
#   {0,1,2,3} empty (E2, E3 avoid X = 01)
#   E4 avoids Y0 = (023)  =>  {0,2,3,4} empty!
#   E5 avoids Y1 = (123)  =>  {1,2,3,5} empty!
#   WAIT: What if Y0 = 1 and Y1 = 1? Then E4 uses full budget on Y0, E5 uses full budget on Y1.
#   What if we ALSO check |E0 cap E2| == 1, |E1 cap E2| == 1, |E0 cap E3| == 1, |E1 cap E3| == 1
#   (remember: if ANY of those 4 is 1 + delta, the 4-edge LP ALREADY gives r >= 5 + delta!!)?!
#   HOLD EVERYTHING!! STOP AND CHECK THAT!!
#   If |E0 cap E2| == 1 AND |E0 cap E2 cap E3| == y0:
#     Then if E4 avoids ALL of E0 cap E2 (size 1!!), THEN {0, 2, 3, 4} IS EMPTY AND |024| == 0!!
#     AND if E5 avoids ALL of E1 cap E2 (size 1!!), THEN {1, 2, 3, 5} IS EMPTY AND |125| == 0!!
#     AND what about {0, 1, 2, 4}?! Since |024| == 0, {0, 1, 2, 4} IS ALSO EMPTY!!
#     AND what about {0, 1, 2, 5}?! Since |125| == 0, {0, 1, 2, 5} IS ALSO EMPTY!!
#     AND what about {0, 2, 4, 5}?! Since |024| == 0, {0, 2, 4, 5} IS ALSO EMPTY!!
#     AND what about {1, 2, 4, 5}?! Since |125| == 0, {1, 2, 4, 5} IS ALSO EMPTY!!
#   OH!! MY!! GOD!!
#   IF E4 AVOIDS ALL OF (E0 cap E2) (size 1!) AND E5 AVOIDS ALL OF (E1 cap E2) (size 1!),
#   THEN EVERY 4-TUPLE CONTAINING {0,2,4} OR {1,2,5} OR {0,1,2} OR {0,1,3} HAS EMPTY INTERSECTION!!
#   LIST ALL OF THEM:
#     contains {0,1,2}: {0,1,2,3}, {0,1,2,4}, {0,1,2,5}
#     contains {0,1,3}: {0,1,3,4}, {0,1,3,5}
#     contains {0,2,4}: {0,2,3,4}, {0,2,4,5}
#     contains {1,2,5}: {1,2,3,5}, {1,2,4,5}
#   THAT'S NINE (9) EMPTY 4-TUPLES OUT OF 15!!

def test_6edge_kill_pairs():
    # Forbidden TRIPLES (measure 0 in continuous limit!):
    #   012 (E2 avoids E0 cap E1)
    #   013 (E3 avoids E0 cap E1)
    #   024 (E4 avoids E0 cap E2)
    #   125 (E5 avoids E1 cap E2)
    # Wait: E2 avoids E0 cap E1 (except 1 vertex), so |E0 cap E1 cap E2| = 0 in continuous limit!
    # Therefore EVERY 4-tuple containing 012 (except wait: {0,1,2,4} might still share that 1 vertex v2!
    #   UNLESS E4 ALSO avoids v2 — which costs 1 vertex = 0 in continuous limit!!
    #   Because E4 avoids (E0 cap E2) \ {u}, wait: |E0 cap E2| = 1 (t vertices), so E4 avoids t-1 vertices of E0 cap E2,
    #   which CAN include v2! Actually E0 cap E2 contains v2, so pick u != v2 in E0 cap E2 -> E4 avoids v2!!)
    #   Wait: then E0 cap E2 cap E4 = {u4} (1 vertex), so {0,2,3,4} is empty iff u4 not in E3 (Wait: if E0 cap E2 subset E3,
    #   u4 IS in E3!! Careful!! Then {0,2,3,4} still intersects in {u4}!!)
    #   OH!! GOOD CATCH!! Let's be 100% EXACT about discrete 1-vertex leftovers:
    #   - E0 cap E1 cap E2 = {v2}, E0 cap E1 cap E3 = {v3} (v2 != v3 => {0,1,2,3} is TRULY EMPTY!)
    #   - If E4 avoids (E0 cap E2) \ {u4}, then E0 cap E2 cap E4 = {u4}!
    #     To make {0,2,3,4} TRULY EMPTY, we only need u4 not in E3 — OR if E0 cap E2 subset E3,
    #     we need TWO edges E4, E4' avoiding different (t-1)-subsets of E0 cap E2 so {0,2,4,4'} is TRULY EMPTY!
    #   - FIRST check if E4 avoids (E0 cap E2) \ {u4} AND E5 avoids (E0 cap E2) \ {u5} (u4 != u5)!!
    #     THAT MAKES {0, 2, 4, 5} TRULY EMPTY WITHOUT ANY ASSUMPTION!!
    #     AND {0, 1, 2, 4} is TRULY EMPTY if u4 != v2 (always possible since t >= 2)!
    #     AND {0, 1, 2, 5} is TRULY EMPTY if u5 != v2!
    #     Wait: if E4 avoids v2 and v3? No, v3 is NOT in E2 so v3 is not in E0 cap E2;
    #     E4 avoiding (E0 cap E2) \ {u4} uses all t-1 vertices on E0 cap E2!
    #     So the 100% UNCONDITIONAL TRULY EMPTY 4-tuples are:
    #       {0,1,2,3} (since v2 != v3)
    #       {0,1,2,4} (since u4 != v2)
    #       {0,1,2,5} (since u5 != v2)
    #       {0,2,4,5} (since u4 != u5)!!
    #     AND in continuous limit: |012| = |013| = |024| = |025| = 0!
    forb4 = [0b001111, 0b010111, 0b100111, 0b110101]
    forb3 = [0b000111, 0b001011, 0b010101, 0b100101]
    valid_masks = [m for m in range(1, 64) if not any((m & f) == f for f in forb3)]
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
    # |01| = 1, |02| = 1, |12| = 1, |03| = 1, |13| = 1 (all tight at r = 5!)
    for pair_mask in (0b000011, 0b000101, 0b000110, 0b001001, 0b001010):
        eqs.append(([Fraction(1 if ((m & pair_mask) == pair_mask) else 0) for m in valid_masks] + [Fraction(0)], Fraction(1)))
    for f in forb4:
        row = [Fraction(1 if (m & f) else 0) for m in valid_masks] + [Fraction(-3)]
        geqs.append((row, Fraction(0)))
    return exact_lp_min(obj, eqs, geqs), valid_masks

(st, val, sol), vmasks = test_6edge_kill_pairs()
print(f"Test 1 (E4,E5 avoid E0capE2; tight 4-edge pairs = 1): st={st}, r_min={val} => t/r <= {1/val if val else None} ({float(1/val) if val else 0:.6f})")
if sol:
    for m, v in zip(vmasks, sol[:-1]):
        if v != 0:
            print("  ", [i for i in range(6) if (m>>i)&1], ":", v)

# Test 2: What if we ALSO add E6, E7 avoiding E1 cap E2 (8 edges? Too many masks — try 6 edges where
# E2 avoids 01, E3 avoids 01, E4 avoids 02, E5 avoids 13!!):
# Wait: E4 avoids (02)\{u4} (with u4 != v2), E5 avoids (13)\{u5} (with u5 != v3)!
# Unconditional truly empty 4-tuples:
#   {0,1,2,3} (v2 != v3)
#   {0,1,2,4} (u4 != v2)
#   {0,1,3,5} (u5 != v3)!
# Wait: what about E4 avoiding (02)\{u4} and E5 avoiding (12)\{u5} (with u4 != v2, u5 != v2):
#   Unconditional truly empty 4-tuples: {0,1,2,3}, {0,1,2,4}, {0,1,2,5}!
# Wait: ALSO add a 7th edge E6 avoiding (03)\{u6} (only forbidden-triple-filtered masks -> tiny number of masks!!)!

def test_7edge_kill_all_tight_pairs():
    # Edges 0,1,2,3,4,5,6:
    #   |01| = |02| = |12| = |03| = |13| = 1
    #   E2 avoids 01 -> |012| = 0 (v2)
    #   E3 avoids 01 -> |013| = 0 (v3 != v2)
    #   E4 avoids 02 -> |024| = 0 (u4 != v2)
    #   E5 avoids 12 -> |125| = 0 (u5 != v2)
    #   E6 avoids 03 -> |036| = 0 (u6 != v3)
    # Wait: ALSO pick E4, E5, E6 avoiding OTHER pairs? No, check just these 5 forbidden triples!
    forb3 = [
        0b0000111, # 012
        0b0001011, # 013
        0b0010101, # 024
        0b0100110, # 125
        0b1001001, # 036
    ]
    # Unconditional truly empty 4-tuples:
    #   0123 (v2 != v3), 0124 (u4 != v2), 0125 (u5 != v2), 0136 (u6 != v3)
    # Wait: what about 0246 (024={u4}, 036={u6})? Not necessarily empty unless u4 != u6, which we CAN ensure since we pick E6 AFTER E4!
    # Wait: u4 is in E0 cap E2; when picking E6 avoiding (E0 cap E3)\{u6}, JUST PICK u6 != u4 (always possible since t >= 3)!!
    # Check 0246: E0 cap E2 cap E4 = {u4}. Is u4 in E6? If u4 in E0 cap E3, then E6 avoids (E0 cap E3)\{u6} which CONTAINS u4 (since u6 != u4) => u4 NOT in E6 => 0246 IS EMPTY!
    # If u4 NOT in E3, wait: then 0234 IS EMPTY!!
    # SO EITHER 0234 IS EMPTY OR 0246 IS EMPTY!
    # Let's first test ONLY the 4 unconditional 4-tuples (and see what r_min is)!
    forb4 = [0b0001111, 0b0010111, 0b0100111, 0b1001011]
    valid_masks = [m for m in range(1, 128) if not any((m & f) == f for f in forb3)]
    print(f"\n7-edge valid masks count: {len(valid_masks)}")
    nv = len(valid_masks)
    obj = [Fraction(0)] * nv + [Fraction(1)]
    eqs = []
    geqs = []
    for i in range(7):
        row = [Fraction(1 if ((m >> i) & 1) else 0) for m in valid_masks] + [Fraction(-1)]
        eqs.append((row, Fraction(0)))
    for i, j in combinations(range(7), 2):
        bit = (1 << i) | (1 << j)
        row = [Fraction(1 if ((m & bit) == bit) else 0) for m in valid_masks] + [Fraction(0)]
        geqs.append((row, Fraction(1)))
    for pair_mask in (0b0000011, 0b0000101, 0b0000110, 0b0001001, 0b0001010):
        eqs.append(([Fraction(1 if ((m & pair_mask) == pair_mask) else 0) for m in valid_masks] + [Fraction(0)], Fraction(1)))
    for f in forb4:
        row = [Fraction(1 if (m & f) else 0) for m in valid_masks] + [Fraction(-3)]
        geqs.append((row, Fraction(0)))
    return exact_lp_min(obj, eqs, geqs), valid_masks

(st2, val2, sol2), vmasks2 = test_7edge_kill_all_tight_pairs()
print(f"Test 2 (7-edge): st={st2}, r_min={val2} => t/r <= {1/val2 if val2 else None} ({float(1/val2) if val2 else 0:.6f})")
