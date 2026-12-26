from fractions import Fraction
from itertools import combinations, product

# Let's check TWO HUGE QUESTIONS in one fast exact script:
# Q1: What is the EXACT value of the 7-edge game on E_1 cap E_2 = empty (alpha = 0)
#     if we allow ALL 5 moves E_3, E_4, E_5, E_6, E_7 to be ADAPTIVE (and even include
#     the outside set U_0 = V \ (E_1 cup E_2))?
# Q2: Can a 3-class continuous hypergraph with 3 profiles (symmetric or asymmetric)
#     OR a 2-class hypergraph with 3 profiles EVER beat tau = 3/4?!

# First, let's test 2-class with 3 profiles a1 < a2 < a3!
# Recall exact tau(w1, w2; [a1, a2, a3]):
#   tau = min(w1 - a1, w2 - 1 + a3, w1 + w2 - 1 - (a2 - a1), w1 + w2 - 1 - (a3 - a2))!
# Notice we can kill a 3-profile family using ANY subset of 2 profiles (already tested!),
# OR using all 3 profiles in a 7-tuple (n1, n2, n3) with n1 + n2 + n3 = 7!
# Let's check if ANY (w1, w2, a1, a2, a3) with tau > 3/4 survives just PAIRWISE (2-profile) kills!

def in_fano_4_3(x, y):
    return (y >= Fraction(1, 3)) and (x >= Fraction(1, 2) or 4 * x + 3 * y >= 3)

def in_gen_split(p, q, r, x, y):
    s = p + 1 - r
    t = q // 2 + 1
    if s < 1 or r <= s:
        return False
    lo = max(Fraction(0), 1 - Fraction(q) * y / t)
    hi = min(Fraction(1), (Fraction(p) * x - s) / (r - s))
    return lo <= hi

def in_maj_k(k_tot, a, x, y):
    m = (k_tot + 1) // 2
    b = k_tot - a
    j_min = max(0, m - b)
    j_max = min(a, m)
    return (j_min <= a * x) and (m - j_max <= b * y) and (m <= a * x + b * y)

def pair_killed(w1, w2, aL, aR):
    b1L = 1 - aL / w1
    b1R = 1 - aR / w1
    b2L = 1 - (1 - aL) / w2
    b2R = 1 - (1 - aR) / w2
    if b1L >= Fraction(3, 7) and b2L >= Fraction(3, 7):
        return "fano_L"
    if b1R >= Fraction(3, 7) and b2R >= Fraction(3, 7):
        return "fano_R"
    if in_fano_4_3(b1L, b1R) and in_fano_4_3(b2L, b2R):
        return "fano_4L_3R"
    if in_fano_4_3(b1R, b1L) and in_fano_4_3(b2R, b2L):
        return "fano_4R_3L"
    for p in range(1, 7):
        q = 7 - p
        for r in range(p // 2 + 1, p + 1):
            if in_gen_split(p, q, r, b1L, b1R) and in_gen_split(p, q, r, b2L, b2R):
                return f"split_{p}_{q}_r{r}_LR"
            if in_gen_split(p, q, r, b1R, b1L) and in_gen_split(p, q, r, b2R, b2L):
                return f"split_{p}_{q}_r{r}_RL"
    for k_tot in (3, 5, 7):
        for a in range(0, k_tot + 1):
            if in_maj_k(k_tot, a, b1L, b1R) and in_maj_k(k_tot, a, b2L, b2R):
                return f"maj{k_tot}_a{a}"
    return None

# WAIT A SECOND! For ANY 2-class hypergraph (with ANY number of profiles!),
# if tau > 3/4, then:
#   - Every profile a must avoid [1 - 4/7*w2, 4/7*w1]!
#   - There MUST be a profile aL < 1 - 4/7*w2 AND a profile aR > 4/7*w1!
#   - Look at the LARGEST profile aL < 1 - 4/7*w2 and the SMALLEST profile aR > 4/7*w1!
#   - Wait: those two are CONSECUTIVE in I (since NO profile can lie in [1 - 4/7*w2, 4/7*w1]!)!
#   - SO THE GAP (aR - aL) IS STILL A REAL GAP OF I!
#   - Wait: what about w1 - a_min and w2 - 1 + a_max? Having MORE profiles a_min < aL and a_max > aR
#     ALLOWS aL to be closer to 1 - 4/7*w2 and aR closer to 4/7*w1 while keeping w1 - a_min > 3/4 and w2 - 1 + a_max > 3/4!
#   LET'S TEST THAT!! Could (a_min, aL, aR, a_max) survive pairwise kills with tau > 3/4?!
#   Check! The gap bound ONLY depends on aL and aR: w1 + w2 - 1 - (aR - aL) > 3/4!
#   And a_min can be as small as max(0, 1 - w2), a_max as large as min(1, w1)!
#   WAIT A SECOND!! Let's check if ANY (w1, w2, aL, aR) with aL < 1 - 4/7*w2, aR > 4/7*w1,
#   w1 - max(0, 1 - w2) > 3/4, w2 - 1 + min(1, w1) > 3/4, AND w1 + w2 - 1 - (aR - aL) > 3/4
#   survives pair_killed(w1, w2, aL, aR) AND pair_killed on (a_min, a_max)!!

vals_w = [Fraction(i, 20) for i in range(15, 41)] # 0.75 .. 2.00
vals_a = [Fraction(i, 40) for i in range(0, 41)]
surv_gap = []
for w1 in vals_w:
    for w2 in vals_w:
        if w2 < w1:
            continue
        # Best possible a_min and a_max:
        a_min = max(Fraction(0), 1 - w2)
        a_max = min(Fraction(1), w1)
        if w1 - a_min <= Fraction(3, 4) or w2 - 1 + a_max <= Fraction(3, 4):
            continue
        # Wait: (a_min, a_max) themselves must survive pair_killed!
        if pair_killed(w1, w2, a_min, a_max) is not None:
            continue
        # Now search for aL < 1 - 4/7*w2 and aR > 4/7*w1 with w1 + w2 - 1 - (aR - aL) > 3/4
        for aL in vals_a:
            if aL < a_min or aL >= 1 - Fraction(4, 7) * w2:
                continue
            for aR in vals_a:
                if aR > a_max or aR <= Fraction(4, 7) * w1:
                    continue
                if w1 + w2 - 1 - (aR - aL) <= Fraction(3, 4):
                    continue
                if pair_killed(w1, w2, aL, aR) is None:
                    # Also check against a_min and a_max!
                    if (pair_killed(w1, w2, a_min, aR) is None and
                        pair_killed(w1, w2, aL, a_max) is None):
                        tau_ub = min(w1 - a_min, w2 - 1 + a_max, w1 + w2 - 1 - (aR - aL))
                        surv_gap.append((tau_ub, w1, w2, a_min, aL, aR, a_max))

print(f"Arbitrary-profile 2-class survivors with tau > 3/4: {len(surv_gap)}")
if surv_gap:
    surv_gap.sort(reverse=True)
    for s in surv_gap[:15]:
        print("  2-CLASS MULTI-PROFILE SURVIVOR:", [f"{x} ({float(x):.4f})" for x in s])
