from fractions import Fraction
from itertools import combinations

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

# Fast analytical checks BEFORE calling simplex!
# 1. Fano(4, 3): L = {0,1,2} (a line of Fano!), R = {3,4,5,6} (complement of line):
#    A vector with value y on L and x on R is in Q(M_Fano) iff:
#    Wait: with prob p on line L (hits L thrice, R 0 times) and (1-p)/6 on the other 6 lines
#    (each hits L once, R twice -> marginal on L is p + (1-p)/3 = (1+2p)/3, marginal on R is (1-p)/2):
#    So (x, y) dominates some point on the segment from (1/2, 1/3) to (0, 1), i.e.,
#    y >= 1/3 AND 4*min(x, 1/2) + 3*y >= 3  <=>  y >= 1/3 AND (x >= 1/2 OR 4*x + 3*y >= 3)!
#    Wait: what if y > 1/3 and x < 1/2? Set p = 1 - 2x in [0, 1], then need y >= (1+2(1-2x))/3 = (3-4x)/3 <=> 4x + 3y >= 3!
#    EXACT!
def in_fano_4_3(x, y):
    # y on the 3-line, x on the 4-complement
    return (y >= Fraction(1, 3)) and (x >= Fraction(1, 2) or 4 * x + 3 * y >= 3)

# 2. Split M(p, q) with r = p, s = 1, t = q//2 + 1 (for p+q=7):
#    Minimal sets: A (size p) and {a} cup (t-subset of B).
#    With value x on A (size p) and y on B (size q):
#    Put prob u on A, and (1-u) uniformly on all {a} cup (t-subset of B):
#    Marginal on A: u + (1-u)/p.
#    Marginal on B: (1-u) * t / q.
#    We need exists u in [0, 1] such that u + (1-u)/p <= x AND (1-u)*t/q <= y!
#    Equivalently: (1-u) <= y*q/t AND u*(p-1)/p <= x - 1/p => 1 - u >= 1 - (p*x - 1)/(p-1) = (p - p*x)/(p-1) (for p >= 2)!
#    Wait: for p >= 2, we need:
#      x >= 1/p AND min(1, y*q/t) >= max(0, (p*(1 - x))/(p - 1))!
#    Check p=6, q=1, t=1: x >= 1/6, y >= 6*(1-x)/5 <=> 6x + 5y >= 6!
#    Check p=4, q=3, t=2: x >= 1/4, 3y/2 >= 4*(1-x)/3 <=> 8x + 9y >= 8!
#    Check p=5, q=2, t=2: x >= 1/5, y >= 5*(1-x)/4 <=> 5x + 4y >= 5!
#    Check p=3, q=4, t=3: x >= 1/3, 4y/3 >= 3*(1-x)/2 <=> 9x + 8y >= 9!
#    Check p=2, q=5, t=3: x >= 1/2, 5y/3 >= 2*(1-x) <=> 6x + 5y >= 6!
def in_split_pq(p, q, x, y):
    t = q // 2 + 1
    if p == 1:
        return x >= 1 or (x >= 0 and y >= Fraction(t, q)) # star on A if u=1
    if x < Fraction(1, p):
        return False
    lo = max(Fraction(0), Fraction(p) * (1 - x) / (p - 1))
    hi = min(Fraction(1), y * q / t)
    return lo <= hi

# 3. General split M(p, q; r, s, t) where 2r > p, s = p+1-r, t = q//2 + 1:
#    Put prob u uniformly on r-subsets of A (marginal u*r/p on A, 0 on B),
#    and (1-u) uniformly on s-of-A cup t-of-B (marginal (1-u)*s/p on A, (1-u)*t/q on B).
#    Need exists u in [0, 1]:
#      (s + (r-s)*u)/p <= x  AND  (1-u)*t/q <= y!
#    Since r > s (as 2r > p => r >= s+1), first is u <= (p*x - s)/(r - s),
#    second is u >= 1 - q*y/t!
def in_gen_split(p, q, r, x, y):
    s = p + 1 - r
    t = q // 2 + 1
    if s < 1 or r <= s:
        return False
    lo = max(Fraction(0), 1 - Fraction(q) * y / t)
    hi = min(Fraction(1), (Fraction(p) * x - s) / (r - s))
    return lo <= hi

# 4. Star on 1 element: x >= 1 (if element in L) or y >= 1 (if in R)
# 5. Maj3 on 3 elements of L: x >= 2/3; or 2 in L, 1 in R: u on {L1,L2}, (1-u)/2 on {L1,R},{L2,R}:
#    L marginal = u + (1-u)/2 = (1+u)/2 <= x, R marginal = 1-u <= y => 2x + y >= 2 and x >= 1/2!
# 6. Maj5 on a in L, 5-a in R; Maj7 on p in L, 7-p in R!
def in_maj_k(k_tot, a, x, y):
    # majority of k_tot (odd): need (k_tot+1)/2 elements.
    # For symmetric (x on a elements, y on k_tot-a elements), check all distributions over sizes?
    # Actually simplest exact condition: exists prob dist over j in max(0, m-(k_tot-a))..min(a, m)
    # where m = (k_tot+1)//2, such that E[j] <= a*x and E[m - j] <= (k_tot-a)*y!
    # Since j + (m - j) = m, E[j] can be ANY value in [j_min, j_max]!
    # So feasible iff j_min <= a*x AND m - j_max <= (k_tot-a)*y AND m <= a*x + (k_tot-a)*y!
    m = (k_tot + 1) // 2
    b = k_tot - a
    j_min = max(0, m - b)
    j_max = min(a, m)
    return (j_min <= a * x) and (m - j_max <= b * y) and (m <= a * x + b * y)

def killed_fast_2profile(b1L, b1R, b2L, b2R):
    # Check if (b1, b2) can BOTH lie in Q(M) for some M in our fast analytical family!
    # All-L or All-R (Fano):
    if b1L >= Fraction(3, 7) and b2L >= Fraction(3, 7):
        return "fano_all_L"
    if b1R >= Fraction(3, 7) and b2R >= Fraction(3, 7):
        return "fano_all_R"
    # Fano (4, 3) both orientations:
    if in_fano_4_3(b1L, b1R) and in_fano_4_3(b2L, b2R):
        return "fano_4L_3R"
    if in_fano_4_3(b1R, b1L) and in_fano_4_3(b2R, b2L):
        return "fano_4R_3L"
    # General splits (p, q; r) both orientations:
    for p in range(1, 7):
        q = 7 - p
        for r in range(p // 2 + 1, p + 1):
            if in_gen_split(p, q, r, b1L, b1R) and in_gen_split(p, q, r, b2L, b2R):
                return f"split_{p}_{q}_r{r}_LR"
            if in_gen_split(p, q, r, b1R, b1L) and in_gen_split(p, q, r, b2R, b2L):
                return f"split_{p}_{q}_r{r}_RL"
    # Majority on 3, 5, 7:
    for k_tot in (3, 5, 7):
        for a in range(0, k_tot + 1):
            if in_maj_k(k_tot, a, b1L, b1R) and in_maj_k(k_tot, a, b2L, b2R):
                return f"maj{k_tot}_a{a}"
    return None

# Run fine grid search over 2-profile 2-class continuous hypergraphs!
vals_w = [Fraction(i, 20) for i in range(15, 36)] # 0.75 .. 1.75
vals_a = [Fraction(i, 40) for i in range(0, 41)]  # 0.00 .. 1.00
tested = 0
survivors = []
for w1 in vals_w:
    for w2 in vals_w:
        if w2 < w1:
            continue
        for aL in vals_a:
            if aL > w1 or (1 - aL) > w2:
                continue
            if w1 - aL <= Fraction(3, 4):
                continue
            for aR in vals_a:
                if aR <= aL or aR > w1 or (1 - aR) > w2:
                    continue
                tau = min(w1 - aL, w2 - 1 + aR, w1 + w2 - 1 - (aR - aL))
                if tau <= Fraction(3, 4):
                    continue
                tested += 1
                b1L = 1 - aL / w1
                b1R = 1 - aR / w1
                b2L = 1 - (1 - aL) / w2
                b2R = 1 - (1 - aR) / w2
                wit = killed_fast_2profile(b1L, b1R, b2L, b2R)
                if wit is None:
                    survivors.append((tau, w1, w2, aL, aR))

print(f"2-profile fine grid (denom 40): tested={tested}, survivors={len(survivors)}")
if survivors:
    survivors.sort(reverse=True)
    for s in survivors[:15]:
        print("  SURVIVOR:", [f"{x} ({float(x):.4f})" for x in s])
