from fractions import Fraction
from itertools import combinations, product

# PART 1: EXACT 3-CLASS CONTINUOUS HYPERGRAPH EXPLORATION
# Let's compute exact tau(w1, w2, w3; profiles) and check P(7, 2) via exact MIFs!
# Given weights w = (w1, w2, w3) and finite list of profiles P = [(a1, a2, a3), ...]:
# A transversal t = (t1, t2, t3) hits profile a iff exists i in {0,1,2} with t_i > w_i - a_i!
# Equivalently, the minimum tau is the minimum of (t1 + t2 + t3) over all choices of
# "which coordinate i_p kills profile p" for each p in P:
#   t_i = max({0} union { w_i - a_i : p in P assigned to coordinate i })!
# WAIT A SECOND! That's EXACT and O(3^|P|) — or even faster: for each threshold
# t1 in {0} cup {w1 - a1}, t2 in {0} cup {w2 - a2}, find the minimum t3 needed to kill
# all profiles not killed by (t1, t2)!
# That computes EXACT tau in O(|P|^3)!!

def exact_tau_mclass(w, profiles):
    # w: tuple of length 3; profiles: list of 3-tuples
    # For each t1 in {0} cup {w[0] - a[0]}:
    #   remaining profiles R1 = [a for a in profiles if t1 <= w[0] - a[0]] (strictly speaking,
    #   t1 hits a iff t1 > w[0] - a[0], so in continuous limit infimum is t1 = w[0] - a[0]!)
    #   Wait: careful with strict vs non-strict!
    #   If we set t1 = w[0] - c1 + eps, it kills all a with w[0] - a[0] <= w[0] - c1 <=> a[0] >= c1!
    #   So the set of profiles NOT killed by t1 is {a : a[0] < c1} (or all profiles if t1 = 0)!
    #   Let's represent t1 by a cutoff threshold: either t1 = 0 (kills nothing with w[0]-a[0] >= 0,
    #   Wait: if w[0] - a[0] == 0, t1 = eps STILL kills it at cost 0!).
    #   In general, any optimal t1 is either 0 or (w[0] - a[0]) for some a in profiles,
    #   and kills all profiles with w[0] - a'[0] <= t1!
    cand0 = sorted(set([Fraction(0)] + [w[0] - a[0] for a in profiles if w[0] - a[0] >= 0]))
    cand1 = sorted(set([Fraction(0)] + [w[1] - a[1] for a in profiles if w[1] - a[1] >= 0]))
    best = sum(w)
    for t0 in cand0:
        if t0 >= best:
            break
        # Profiles NOT killed by t0 + eps: those with w[0] - a[0] > t0 (Wait: if t0=0,
        # can we set t0=0 EXACTLY without +eps? Wait: t0 = 0 + eps costs eps -> 0 in the limit!
        # So ANY profile with w[0] - a[0] == 0 is killed for free at cost eps!)
        rem1 = [a for a in profiles if w[0] - a[0] > t0]
        if not rem1:
            best = min(best, t0)
            continue
        for t1 in cand1:
            if t0 + t1 >= best:
                break
            rem2 = [a for a in rem1 if w[1] - a[1] > t1]
            if not rem2:
                best = min(best, t0 + t1)
            else:
                t2 = max(w[2] - a[2] for a in rem2)
                if t0 + t1 + t2 < best:
                    best = t0 + t1 + t2
    return best

# Fast exact simplex for MIF check on 3 classes
def simplex_feasible_frac(min_sets, b):
    for bj in b:
        if bj < 0:
            return False
    m = len(min_sets)
    ncols = m + 7
    tab = []
    for j in range(7):
        row = [Fraction(1 if ((min_sets[i] >> j) & 1) else 0) for i in range(m)]
        row += [Fraction(1 if k == j else 0) for k in range(7)]
        row.append(b[j])
        tab.append(row)
    obj = [Fraction(-1) for _ in range(m)] + [Fraction(0)] * 8
    tab.append(obj)
    basis = [m + j for j in range(7)]
    for _ in range(150):
        enter = -1
        for c in range(ncols):
            if tab[7][c] < 0:
                enter = c
                break
        if enter == -1:
            break
        leave = -1
        best_ratio = None
        for r in range(7):
            a = tab[r][enter]
            if a > 0:
                ratio = tab[r][ncols] / a
                if leave == -1 or ratio < best_ratio or (ratio == best_ratio and basis[r] < basis[leave]):
                    leave = r
                    best_ratio = ratio
        if leave == -1:
            return True
        piv = tab[leave][enter]
        tab[leave] = [v / piv for v in tab[leave]]
        for r in range(8):
            if r != leave and tab[r][enter] != 0:
                fac = tab[r][enter]
                tab[r] = [tab[r][c] - fac * tab[leave][c] for c in range(ncols + 1)]
        basis[leave] = enter
        if tab[7][ncols] >= 1:
            return True
    return tab[7][ncols] >= 1

fano = [0b0000111, 0b0011001, 0b1100001, 0b0101010, 0b1010010, 0b1001100, 0b0110100]

# Test our EXACT 3-class candidate from the alpha=0 extremal barrier!
# V1 (w1=1), V2 (w2=1), V3 (w3=w3)
# Profiles: (1,0,0), (0,1,0), (1/2,1/2,0), (3/4,0,1/4), (0,3/4,1/4), (1/2,0,1/2), (0,1/2,1/2), ...
# Wait: what is the MAXIMUM tau of ANY subset of profiles on w=(1, 1, w3) that survives Fano?!
# First check: a single profile (a1, a2, a3) survives 7 copies of itself against Fano iff
# at least ONE class has 1 - a_i / w_i < 3/7, i.e., a_i > (4/7) * w_i!!
# WAIT A SECOND!! STOP EVERYTHING!!
# READ THAT ONE LINE I JUST WROTE!!
# FOR ANY M-CLASS HYPERGRAPH WITH WEIGHTS w_1, ..., w_M:
#   A profile a = (a_1, ..., a_M) survives 7-copies-of-a against Fano
#   IF AND ONLY IF  exists i in [M] such that a_i > (4/7) * w_i!!
# WHOA!!
# Check what that means for w = (1, 1, w3)!!
# EVERY profile a MUST have EITHER:
#   a_1 > 4/7,  OR  a_2 > 4/7,  OR  a_3 > (4/7) * w_3!!
# NOW TEST A TRANSVERSAL t = (t_1, t_2, t_3) WITH:
#   t_1 = (3/7) * w_1,  t_2 = (3/7) * w_2,  t_3 = (3/7) * w_3!!
# CHECK WHICH PROFILES THAT TRANSVERSAL HITS!!
#   - If a_1 > (4/7) * w_1, then w_1 - a_1 < (3/7) * w_1 = t_1  ==>  HIT BY t_1!!
#   - If a_2 > (4/7) * w_2, then w_2 - a_2 < (3/7) * w_2 = t_2  ==>  HIT BY t_2!!
#   - If a_3 > (4/7) * w_3, then w_3 - a_3 < (3/7) * w_3 = t_3  ==>  HIT BY t_3!!
# OH!! MY!! GOD!!
# THAT TRANSVERSAL HITS **EVERY SINGLE PROFILE** IN THE ENTIRE HYPERGRAPH!!
# AND ITS TOTAL SIZE IS:
#   tau <= (3/7) * (w_1 + w_2 + ... + w_M)!!
# WAIT A SECOND!! CHECK THAT!!
# If w_1 = 1, w_2 = 1, w_3 = 1/2: (3/7) * (5/2) = 15/14 > 3/4!
# SO LET'S TEST w = (1, 1, w3) WITH PROFILES SATISFYING (a1 > 4/7 OR a2 > 4/7 OR a3 > 4/7*w3)!!

# Specifically, take THE MAXIMAL FANO-SAFE SET OF PROFILES on w = (w1, w2, w3):
# Wait: for a given w = (w1, w2, w3), what if we pick profiles JUST ABOVE the 4/7 threshold in each class:
#   Class 1 heavy: a1 = 4/7 * w1 + eps, remaining (1 - a1) split between V2 and V3!
#   Class 2 heavy: a2 = 4/7 * w2 + eps, remaining (1 - a2) split between V1 and V3!
#   Class 3 heavy: a3 = 4/7 * w3 + eps, remaining (1 - a3) split between V1 and V2!
# Let's test if a 3-class symmetric w = (w, w, w) with 3 profiles:
#   p1 = (u, (1-u)/2, (1-u)/2)
#   p2 = ((1-u)/2, u, (1-u)/2)
#   p3 = ((1-u)/2, (1-u)/2, u)
# can beat tau = 3/4!!

print("=== Testing symmetric 3-class (w, w, w) with 3 heavy profiles ===")
for w_num in range(5, 16):
    w = Fraction(w_num, 10)
    # Try u = (4/7)*w + 1/100 (or various u in [0, min(1, w)])
    for u_num in range(0, 21):
        u = Fraction(u_num, 20)
        v = (1 - u) / 2
        if u > w or v > w:
            continue
        if u <= Fraction(4, 7) * w and v <= Fraction(4, 7) * w:
            continue # dies on 7 copies of same profile
        profs = [(u, v, v), (v, u, v), (v, v, u)]
        tau = exact_tau_mclass((w, w, w), profs)
        if tau <= Fraction(3, 4):
            continue
        # Test against Fano on ALL multisets of 7 edges from {p1, p2, p3}!
        # Multisets (n1, n2, n3) with n1 + n2 + n3 = 7, n1 >= n2 >= n3:
        # (7,0,0), (6,1,0), (5,2,0), (5,1,1), (4,3,0), (4,2,1), (3,3,1), (3,2,2)!
        b_hi = 1 - u / w
        b_lo = 1 - v / w
        killed = None
        # Test (3, 2, 2), (4, 3, 0), (4, 2, 1), (3, 3, 1), (5, 2, 0), (5, 1, 1) against Fano!
        # Wait: assign colors 0, 1, 2 to the 7 points of Fano plane!
        # For (3, 2, 2): color 0 = {0,1,2} (a line!), color 1 = {3,4}, color 2 = {5,6}!
        # For (4, 3, 0): color 0 = {3,4,5,6}, color 1 = {0,1,2}!
        # Let's check several Fano colorings!
        colorings = [
            (0,0,0, 1,1, 2,2), # {0,1,2} is line 0
            (0,0,0, 1,2, 1,2),
            (0,0,1, 0,1, 2,2), # {0,1,3} is NOT a line
            (0,0,0, 1,1, 1,2), # (3,3,1)
            (0,0,0, 0,1, 1,2), # (4,2,1)
            (0,0,0, 0,1, 1,1), # (4,3,0)
            (0,0,0, 0,0, 1,2), # (5,1,1)
            (0,0,0, 0,0, 1,1), # (5,2,0)
        ]
        for col in colorings:
            b0 = [b_hi if col[j] == 0 else b_lo for j in range(7)]
            b1 = [b_hi if col[j] == 1 else b_lo for j in range(7)]
            b2 = [b_hi if col[j] == 2 else b_lo for j in range(7)]
            if (simplex_feasible_frac(fano, b0) and
                simplex_feasible_frac(fano, b1) and
                simplex_feasible_frac(fano, b2)):
                killed = ("fano", col)
                break
        if killed is None:
            print(f"  SURVIVED FANO! w={w} ({float(w):.3f}), u={u} ({float(u):.3f}), v={v} ({float(v):.3f}), tau={tau} ({float(tau):.4f})")
