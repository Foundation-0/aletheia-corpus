from fractions import Fraction
from itertools import combinations, product
import random

# 1. Exact simplex for MIF check on arbitrary M classes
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

def exact_tau_3class(w, profiles):
    cand0 = sorted(set([Fraction(0)] + [w[0] - a[0] for a in profiles if w[0] - a[0] >= 0]))
    cand1 = sorted(set([Fraction(0)] + [w[1] - a[1] for a in profiles if w[1] - a[1] >= 0]))
    best = sum(w)
    for t0 in cand0:
        if t0 >= best:
            break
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

fano = [0b0000111, 0b0011001, 0b1100001, 0b0101010, 0b1010010, 0b1001100, 0b0110100]
# Also build split_4_3_r4, split_5_2_r5, split_6_1_r6, split_3_4_r3, maj3, maj5
def get_min(fam):
    fam = sorted(set(fam), key=lambda x: x.bit_count())
    out = []
    for s in fam:
        if not any((m & s) == m for m in out):
            out.append(s)
    return out

mifs_fast = [
    ("fano", fano),
    ("split43", get_min([0b0001111] + [(1<<a)|(1<<b)|(1<<c) for a in range(4) for b,c in combinations(range(4,7), 2)])),
    ("split52", get_min([0b0011111] + [(1<<a)|0b1100000 for a in range(5)])),
    ("split61", get_min([0b0111111] + [(1<<a)|0b1000000 for a in range(6)])),
    ("split34", get_min([0b0000111] + [(1<<a)|sum(1<<x for x in c) for a in range(3) for c in combinations(range(3,7), 3)])),
    ("maj3", get_min([(1<<a)|(1<<b) for a,b in combinations(range(3), 2)])),
]

# Test 1: Search ASYMMETRIC 3-class templates!
# Pick random weights (w1, w2, w3) with sum in [1.8, 3.0], generate ALL Fano-single-safe profiles
# on a coarse grid (denom 8), prune profiles that violate pairwise Fano/split, and check max tau!
rng = random.Random(42)

def profiles_fano_safe(w, denom=8):
    # All (a0, a1, a2) with sum = 1, a_i <= w_i, and exists i with a_i > (4/7)*w_i
    out = []
    for i0 in range(denom + 1):
        a0 = Fraction(i0, denom)
        if a0 > w[0]:
            continue
        for i1 in range(denom + 1 - i0):
            a1 = Fraction(i1, denom)
            a2 = Fraction(denom - i0 - i1, denom)
            if a1 > w[1] or a2 > w[2]:
                continue
            if a0 > Fraction(4, 7) * w[0] or a1 > Fraction(4, 7) * w[1] or a2 > Fraction(4, 7) * w[2]:
                out.append((a0, a1, a2))
    return out

def check_3class_profile_set(w, profs):
    # Quick check if any 7-tuple from profs (focusing on 1, 2, or 3 distinct profiles) violates P(7,2)
    # Check 2-profile patterns first (fast!)
    for i in range(len(profs)):
        for j in range(i + 1, len(profs)):
            pA, pB = profs[i], profs[j]
            # Test Fano (4,3) and splits on {pA, pB}
            for col in [(0,0,0,1,1,1,1), (1,1,1,0,0,0,0), (0,0,0,0,1,1,1), (1,1,1,1,0,0,0),
                        (0,0,0,0,0,1,1), (1,1,1,1,1,0,0), (0,0,0,0,0,0,1), (1,1,1,1,1,1,0)]:
                bs = [[1 - (pA[c] if col[e] == 0 else pB[c]) / w[c] for e in range(7)] for c in range(3)]
                for name, mins in mifs_fast:
                    if all(simplex_feasible_frac(mins, bs[c]) for c in range(3)):
                        return False, (name, i, j, col)
    # Check 3-profile patterns!
    for i, j, k in combinations(range(len(profs)), 3):
        pA, pB, pC = profs[i], profs[j], profs[k]
        for col in [(0,0,0,1,1,2,2), (1,1,1,0,0,2,2), (2,2,2,0,0,1,1),
                    (0,0,0,1,2,1,2), (0,1,2,0,1,2,0)]:
            bs = [[1 - ([pA, pB, pC][col[e]][c]) / w[c] for e in range(7)] for c in range(3)]
            for name, mins in mifs_fast[:4]:
                if all(simplex_feasible_frac(mins, bs[c]) for c in range(3)):
                    return False, (name, i, j, k, col)
    return True, None

# Find maximal clique of pairwise-compatible profiles on several (w1, w2, w3)!
weight_configs = [
    (Fraction(1), Fraction(1), Fraction(1)),
    (Fraction(1), Fraction(1), Fraction(1, 2)),
    (Fraction(1), Fraction(1), Fraction(3, 4)),
    (Fraction(5, 4), Fraction(5, 4), Fraction(1, 2)),
    (Fraction(3, 2), Fraction(1), Fraction(1, 2)),
    (Fraction(3, 2), Fraction(3, 4), Fraction(3, 4)),
    (Fraction(7, 8), Fraction(7, 8), Fraction(7, 8)),
    (Fraction(9, 8), Fraction(9, 8), Fraction(3, 4)),
    (Fraction(4, 3), Fraction(4, 3), Fraction(1, 3)),
    (Fraction(6, 5), Fraction(6, 5), Fraction(3, 5)),
    (Fraction(5, 4), Fraction(3, 4), Fraction(3, 4)),
    (Fraction(11, 8), Fraction(7, 8), Fraction(3, 4)),
]

print("=== Checking maximal pairwise-compatible 3-class profile sets ===")
for w in weight_configs:
    profs = profiles_fano_safe(w, denom=8)
    n = len(profs)
    # Build compatibility graph on profs
    compat = [[True]*n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            ok, _ = check_3class_profile_set(w, [profs[i], profs[j]])
            compat[i][j] = compat[j][i] = ok
    # Greedy + randomized search for clique with max tau!
    best_tau = Fraction(0)
    best_clq = None
    for trial in range(60):
        order = list(range(n))
        rng.shuffle(order)
        clq = []
        for idx in order:
            if all(compat[idx][c] for c in clq):
                clq.append(idx)
        sub = [profs[c] for c in clq]
        if sub:
            t = exact_tau_3class(w, sub)
            if t > best_tau:
                # Verify 3-profile compatibility too
                ok3, wit3 = check_3class_profile_set(w, sub)
                if ok3:
                    best_tau = t
                    best_clq = sub
                else:
                    # Drop one offending profile and re-evaluate
                    while not ok3 and len(sub) > 1:
                        _, *rest = wit3
                        # drop one index in rest
                        sub.pop(rest[1])
                        ok3, wit3 = check_3class_profile_set(w, sub)
                    if ok3:
                        t2 = exact_tau_3class(w, sub)
                        if t2 > best_tau:
                            best_tau = t2
                            best_clq = sub
    print(f"w={[str(x) for x in w]} (n_safe={n}): max_tau={best_tau} ({float(best_tau):.4f}), |clq|={len(best_clq) if best_clq else 0}")
    if best_tau > Fraction(3, 4):
        print("  !!! EXCEEDED 3/4 !!! profiles =", [[str(x) for x in p] for p in best_clq])
