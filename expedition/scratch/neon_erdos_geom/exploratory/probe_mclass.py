from fractions import Fraction
from itertools import combinations, product

# Import analytical MIF checks from search_2class_and_smallk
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

# Find which MIFs are needed to kill ALL 2-profile 2-class configs with tau > 3/4,
# AND find max surviving tau on 2-class 2-profile!
def check_subset_mifs(b1L, b1R, b2L, b2R, mode="all"):
    if b1L >= Fraction(3, 7) and b2L >= Fraction(3, 7):
        return "fano_L"
    if b1R >= Fraction(3, 7) and b2R >= Fraction(3, 7):
        return "fano_R"
    if mode == "fano_only":
        if in_fano_4_3(b1L, b1R) and in_fano_4_3(b2L, b2R):
            return "fano_4L_3R"
        if in_fano_4_3(b1R, b1L) and in_fano_4_3(b2R, b2L):
            return "fano_4R_3L"
        return None
    if in_fano_4_3(b1L, b1R) and in_fano_4_3(b2L, b2R):
        return "fano_4L_3R"
    if in_fano_4_3(b1R, b1L) and in_fano_4_3(b2R, b2L):
        return "fano_4R_3L"
    if mode == "fano_plus_splits":
        for p in (4, 5, 6):
            q = 7 - p
            for r in range(p // 2 + 1, p + 1):
                if in_gen_split(p, q, r, b1L, b1R) and in_gen_split(p, q, r, b2L, b2R):
                    return f"split_{p}_{q}_r{r}_LR"
                if in_gen_split(p, q, r, b1R, b1L) and in_gen_split(p, q, r, b2R, b2L):
                    return f"split_{p}_{q}_r{r}_RL"
        return None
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

# Check max tau surviving ALL MIFs on denom 20 grid!
vals_w = [Fraction(i, 10) for i in range(6, 18)] # 0.6..1.7
vals_a = [Fraction(i, 20) for i in range(0, 21)]
best_all = Fraction(0)
best_cfg = None
fano_only_surv = 0
fano_plus_split_surv = 0
killer_counts = {}
for w1 in vals_w:
    for w2 in vals_w:
        if w2 < w1:
            continue
        for aL in vals_a:
            if aL > w1 or (1 - aL) > w2:
                continue
            for aR in vals_a:
                if aR <= aL or aR > w1 or (1 - aR) > w2:
                    continue
                tau = min(w1 - aL, w2 - 1 + aR, w1 + w2 - 1 - (aR - aL))
                if tau < Fraction(6, 10):
                    continue
                b1L = 1 - aL / w1
                b1R = 1 - aR / w1
                b2L = 1 - (1 - aL) / w2
                b2R = 1 - (1 - aR) / w2
                wit = check_subset_mifs(b1L, b1R, b2L, b2R, "all")
                if wit is None:
                    if tau > best_all:
                        best_all = tau
                        best_cfg = (w1, w2, aL, aR)
                elif tau > Fraction(3, 4):
                    killer_counts[wit] = killer_counts.get(wit, 0) + 1
                    if check_subset_mifs(b1L, b1R, b2L, b2R, "fano_only") is None:
                        fano_only_surv += 1
                    if check_subset_mifs(b1L, b1R, b2L, b2R, "fano_plus_splits") is None:
                        fano_plus_split_surv += 1

print(f"Max surviving 2-class 2-profile tau: {best_all} ({float(best_all):.4f}) at {best_cfg}")
print(f"tau > 3/4 surviving fano_only: {fano_only_surv}; surviving fano_plus_splits: {fano_plus_split_surv}")
print("Top killers for tau > 3/4:", sorted(killer_counts.items(), key=lambda kv: -kv[1])[:10])

# NOW TEST SYMMETRIC M-CLASS HYPERGRAPHS!
# Take M classes each of weight w, and profile = uniform over s of the M classes!
# (i.e. each edge picks 1/s of its weight from each of s chosen classes!)
# Wait: for M classes of weight w, and ALL s-subsets of [M] as profiles (each edge takes 1/s in s classes, 0 in M-s):
# 1. What is tau?
#    A transversal t = (t_1, ..., t_M) hits an s-subset S iff exists i in S with w - t_i < 1/s, i.e. t_i > w - 1/s!
#    To hit EVERY s-subset S of [M], the set of "unhit" classes {i : t_i <= w - 1/s} can have size at most s - 1!
#    So AT LEAST M - (s - 1) = M - s + 1 classes must have t_i > w - 1/s!
#    Therefore: tau = (M - s + 1) * (w - 1/s)!!
# 2. When does it satisfy P(7, 2)?!
#    Pick ANY 7 s-subsets S_1, ..., S_7 of [M] (with repetition)!
#    In class i, let c_i = |{j in [7] : i in S_j}| (so sum c_i = 7*s).
#    In class i, for j in S_j, edge j misses b_{i, j} = 1 - 1/(s*w); for j not in S_j, edge j misses 1!
#    WAIT A SECOND!!
#    Look at class i: it misses ALL (7 - c_i) edges NOT containing i (weight 1!), and misses weight (1 - 1/(s*w)) of the c_i edges containing i!
#    CHECK s = 2, M = 3! (Triangle of 3 classes, each edge takes 1/2 from 2 classes!)
#    - tau = (3 - 2 + 1) * (w - 1/2) = 2 * w - 1!
#    - To get tau > 3/4, we need w > 7/8!
#    - TEST w = 7/8 + eps on M = 3, s = 2!
#      Pick 7 edges among the 3 pairs {1,2}, {1,3}, {2,3}:
#      Say 3 copies of {1,2}, 2 copies of {1,3}, 2 copies of {2,3}!
#      Then:
#        - Class 1 is in 5 edges (misses 2 edges completely, misses 1 - 1/(2w) on 5 edges)
#        - Class 2 is in 5 edges (misses 2 edges completely, misses 1 - 1/(2w) on 5 edges)
#        - Class 3 is in 4 edges (misses 3 edges completely, misses 1 - 1/(2w) on 4 edges)
#      WHOA!! WAIT A SECOND!! CHECK THIS RIGHT NOW!!
#      Put b_hit = 1 - 1/(2w) = 1 - 4/7 = 3/7 at w = 7/8!!
#      In Class 1: misses {6, 7} (1, 1) and {1,2,3,4,5} (3/7 each)!
#      In Class 2: misses {4, 5} (1, 1) and {1,2,3,6,7} (3/7 each)!
#      In Class 3: misses {1, 2, 3} (1, 1, 1) and {4,5,6,7} (3/7 each)!
#      CAN ALL 3 VECTORS LIE IN Q(M) FOR SOME MIF M?!
#      TRY M_Fano where {1,2,3} is NOT a line, OR {1,2,3} IS a line!!
#      Wait: look at the 7 Fano lines:
#        {1,2,3}, {1,4,5}, {1,6,7}, {2,4,6}, {2,5,7}, {3,4,7}, {3,5,6}!
#      CHECK Class 3: b3 = (1, 1, 1, 3/7, 3/7, 3/7, 3/7) -> put prob 1 on {1,2,3}!! IN Q(M_Fano)!! (for ANY w >= 1/2!!)
#      CHECK Class 2: b2 = (3/7, 3/7, 3/7, 1, 1, 3/7, 3/7) -> put prob 1 on {1,4,5}?!
#        NO! {1,4,5} needs 1 on element 1, we only have 3/7!
#        Instead put prob 1/3 on {1,4,5}, 1/3 on {2,4,6}? Wait: 4,5 have 1,1!
#        Try prob 1/3 on {1,4,5}, 1/3 on {2,5,7}, 1/3 on {3,4,7}?
#        Check marginals: 1:1/3, 2:1/3, 3:1/3, 4:2/3<=1, 5:2/3<=1, 6:0, 7:2/3! Oh, 7 got 2/3 > 3/7!
#        Try prob 1/2 on {1,4,5} (wait 1 gets 1/2 > 3/7)!
#        WAIT A SECOND!! Let's check with EXACT SIMPLEX for M=3, s=2 AND all (M, s)!!

print("\nTesting symmetric (M, s) block hypergraphs against Fano & ALL splits!")
fano = [0b0000111, 0b0011001, 0b1100001, 0b0101010, 0b1010010, 0b1001100, 0b0110100]

# Exact simplex imported inline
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

# For M=3, s=2: at tau = 3/4 + eps => 2w - 1 = 3/4 => w = 7/8!
# Check w = 7/8 (b_hit = 3/7) AND w = 9/10 (b_hit = 4/9) AND w = 1 (b_hit = 1/2)!
for M, s in [(3, 2), (4, 2), (4, 3), (5, 2), (5, 3), (5, 4), (6, 3), (6, 4), (6, 5), (7, 4)]:
    # tau = (M - s + 1) * (w - 1/s) = 3/4  =>  w_crit = 1/s + 3 / (4*(M - s + 1))
    w_crit = Fraction(1, s) + Fraction(3, 4 * (M - s + 1))
    b_crit = 1 - Fraction(1, s) / w_crit
    print(f"(M={M}, s={s}): w_crit={w_crit} ({float(w_crit):.4f}), b_hit_crit={b_crit} ({float(b_crit):.4f})")
