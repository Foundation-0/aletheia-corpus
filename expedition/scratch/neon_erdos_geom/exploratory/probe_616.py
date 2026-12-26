from fractions import Fraction
from itertools import combinations

# EXACT VENN-DIAGRAM LP FOR ERDOS #616!!
# Let G be an r-uniform hypergraph with tau(G) = t where every subfamily spanning <= 3r - 3
# has a 1-transversal (hence G is 3-intersecting, and every subfamily with empty intersection
# spans >= 3r - 2; in asymptotic scaling r = 1, every empty-intersection subfamily spans >= 3!).
#
# Wait: FIRST, let's check our 4-edge LP (already solved by hand: t/r <= 1/5!).
# NOW let's formulate the 5-EDGE and 6-EDGE LPs where we choose edges adaptively using tau(G) = t!!
#
# Let s = min_{E, E'} |E cap E'| >= t (normalize t = 1, so s >= 1, and we MINIMIZE r!).
# So 1/r_min is the UPPER BOUND on t/r!
#   - 4-edge LP gave r >= 5  =>  t/r <= 1/5 = 0.2000!
#   - EHT91 lower bound gives r <= 16/3 = 5.3333  =>  t/r >= 3/16 = 0.1875!
#
# HOW CAN WE PICK 5 OR 6 EDGES USING tau(G) = 1 (normalized) and s = min |E cap E'| >= 1?!
#
# CASE SPLIT ON s (where s = min |E cap E'| >= 1):
# Remember! From 4 edges {E1, E2, E3, E4} where E1 cap E2 = X (size s):
#   - We ALREADY proved:
#     (a) If s >= 4/3: we can still pick E3, E4 with E1 cap E2 cap E3 cap E4 = empty?
#         Wait: if s <= 2 (since t = 1, we cover X with 2 sets U1, U2 of size <= 1!),
#         then 4s <= r  =>  r >= 4s >= 16/3  =>  t/r <= 3/16!!
#         WAIT A SECOND!! CHECK s > 2 TOO!!
#         If s > 2: take ANY 3 edges E1, E2, E3? No, take E1, E2 with |E1 cap E2| = s > 2!
#         Pick U1 subset X of size 1 (= t - eps), get E3 avoiding U1 => |E3 cap X| <= s - 1!
#         Wait: inside E3 (size r), we ALREADY proved:
#           |E3 cap E1| >= s, |E3 cap E2| >= s, |E3 cap E1 cap E2| <= s - 1
#           => r >= |E3 cap E1| + |E3 cap E2| - |E3 cap E1 cap E2| >= 2s - (s - 1) = s + 1!
#         Wait: if s = 3, s + 1 = 4 < 16/3! Can s be >= 2 with r < 16/3?!
#         CHECK! If s >= 2, partition X (size s) into m = ceil(s) parts of size <= 1,
#         get E_3, ..., E_{m+2} avoiding each part! Then E_1 cap E_2 cap ... cap E_{m+2} = empty!
#         For s in [4/3, 2]: m = 2 (4 edges total), and we ALREADY proved r >= 4s >= 16/3!!
#         For s in [2, 3]: m = 3 (5 edges total: E1, E2, E3, E4, E5 with empty 5-intersection!),
#         so |E1 cup ... cup E5| >= 3r! Let's check what r >= f(s) that gives!!
#         Even better: if s >= 2, take ANY 3 edges E1, E2, E3; since every pair intersects in >= s,
#         what if E1 cap E2 cap E3 has size <= 1? Then pick E4 avoiding it => 4 edges, r >= 4s >= 8 >> 16/3!!
#         What if EVERY triple intersects in >= 1 (= t)? Then G is 4-intersecting? Wait: NO,
#         if |E1 cap E2 cap E3| >= 1, pick U subset E1 cap E2 cap E3 of size 1, get E4 avoiding U!
#         We can test BOTH:
#           1. Case s in [1, 4/3): pick E1, E2 (|E1 cap E2| = s).
#              Then E3 avoids U1 subset X (size 1) => |E3 cap X| <= s - 1!
#              E4 avoids U2 subset X (size 1, U1 cup U2 = X) => |E4 cap X| <= s - 1!
#              AND NOW PICK E5!!
#              HOW SHOULD WE PICK E5 IN CASE s in [1, 4/3)?!
#              Look at Y1 = E1 cap E3 cap E4 and Y2 = E2 cap E3 cap E4!
#              - Subcase A: |Y1| <= 1 (or |Y2| <= 1):
#                Pick E5 avoiding ALL of Y1 (plus 1 - |Y1| of X \ E3? OR 1 - |Y1| of Y2!!)!
#                Then E1 cap E3 cap E4 cap E5 = empty!!
#                SO BOTH {E1, E2, E3, E4} AND {E1, E3, E4, E5} HAVE UNION >= 3r!!
#              - Subcase B: |Y1| > 1 AND |Y2| > 1:
#                Then |E3 cap E4| >= |Y1| + |Y2| > 2!!
#                Pick E5 avoiding a 1-subset of Y1 (so |E5 cap Y1| <= |Y1| - 1),
#                AND E6 avoiding the rest of Y1 (if |Y1| <= 2)!
#                Then {E1, E3, E4, E5, E6} has EMPTY intersection AND union >= 3r!
#                Wait: even better, in Subcase B, what if we pick E5 avoiding a 1-subset of X (disjoint from X\U1 and X\U2)?
#                NO! If s = 1, |E3 cap X| = 0? Wait: E3 avoided t - 1 = 1 - eps, so |E3 cap X| <= s - 1 = 0!!
#                (In exact discrete terms: |E3 cap X| = 1, which is 0 in the continuous limit t = 1!!)
#                WAIT A SECOND!! Look at Subcase B when s = 1 (continuous limit):
#                E1 cap E2 = X (size 1).
#                E3, E4, E5 ALL avoid X (in the continuous limit, |E_i cap X| = 0)!
#                SO {E1, E2, E3, E4}, {E1, E2, E3, E5}, {E1, E2, E4, E5} ALL HAVE EMPTY INTERSECTION!!
#                Wait: we ALSO have E3 cap E4 cap E5! If |E3 cap E4 cap E5| <= 1, pick E6 avoiding it!
#                If |E3 cap E4 cap E5| > 1, pick E6 avoiding 1 of Y1...

# Let's solve the EXACT RATIONAL SIMPLEX for the 5-edge and 6-edge Venn LPs right now!!

def solve_min_lp(c_vec, A_le, b_le):
    # Minimize c^T x subject to A_le x <= b_le, x >= 0?
    # Better: maximize -c^T x subject to A_eq x = b_eq, x >= 0 (or inequalities >=).
    # Actually we want: MINIMIZE r subject to:
    #   variables x_1, ..., x_n >= 0 (Venn cell sizes) and r >= 0,
    #   inequalities A_ge * [x, r] >= b_ge (with some b_ge > 0, e.g. >= s >= 1)!
    # Use Dual Simplex (or Big-M / Phase I exact Fraction simplex)!
    # Since n <= 64 and m <= 25, Phase I + Phase II exact Fraction simplex takes < 0.05s!
    pass

def exact_lp_min(obj, eqs, geqs):
    # Minimize obj . v subject to:
    #   v >= 0 (length n)
    #   for (row, rhs) in eqs:  row . v == rhs  (rhs >= 0)
    #   for (row, rhs) in geqs: row . v >= rhs  (if rhs < 0, flip to <= -rhs!)
    n = len(obj)
    # Convert all constraints to standard equality form with rhs >= 0 and slack/surplus/artificial vars
    # Let's build: original vars 0..n-1, slack/surplus vars, then artificial vars!
    rows = [] # list of (coeffs_dict_or_list, rhs, need_art)
    num_slack = 0
    slack_info = []
    for row, rhs in eqs:
        if rhs < 0:
            row = [-x for x in row]
            rhs = -rhs
        rows.append((list(row), rhs, None, True))
    for row, rhs in geqs:
        if rhs >= 0:
            # row . v - surplus = rhs (needs artificial if rhs > 0, or if rhs == 0? if rhs == 0, -row.v + slack = 0!)
            if rhs == 0:
                rows.append(([-x for x in row], Fraction(0), +1, False))
            else:
                rows.append((list(row), rhs, -1, True))
        else:
            # -row . v + slack = -rhs (> 0)
            rows.append(([-x for x in row], -rhs, +1, False))

    m = len(rows)
    # Assign column indices:
    # 0 .. n-1 : original vars
    # next: slack (+1) or surplus (-1) cols
    # next: artificial (+1) cols
    col_count = n
    slack_cols = []
    for i, (rvec, rhs, stype, nart) in enumerate(rows):
        if stype is not None:
            slack_cols.append((i, col_count, stype))
            col_count += 1
    art_start = col_count
    art_cols = []
    for i, (rvec, rhs, stype, nart) in enumerate(rows):
        if nart:
            art_cols.append((i, col_count))
            col_count += 1
    total_vars = col_count

    # Build Phase I tableau: m rows + 1 obj row (minimize sum of artificial vars => z + sum a_i = 0 => -sum a_i)
    # Standard max tableau: row m is reduced costs; we maximize obj_max, so enter col with tab[m][c] < 0!
    # For Phase I: maximize -sum a_i  <=>  z + sum a_i = 0  => initial obj row has +1 at each art col,
    # then subtract each art row from obj row so basic art cols have 0 in obj row!
    tab = [[Fraction(0)] * (total_vars + 1) for _ in range(m + 1)]
    basis = [-1] * m
    for i, (rvec, rhs, stype, nart) in enumerate(rows):
        for j in range(n):
            tab[i][j] = rvec[j]
        tab[i][total_vars] = rhs
    for i, col, stype in slack_cols:
        tab[i][col] = Fraction(stype)
        if stype == +1:
            basis[i] = col
    for i, col in art_cols:
        tab[i][col] = Fraction(1)
        basis[i] = col
        tab[m][col] = Fraction(1) # z + sum a_i = 0 -> we minimize sum a_i, so maximize -sum a_i: wait!
        # Let's use MINIMIZE convention cleanly:
        # Row m stores (c_j - c_B^T B^{-1} A_j). If any entry < 0, entering it DECREASES objective!
        # Wait: RHS of row m stores (- current objective)!
        # Check: initially z - c^T x = 0 => row m is [-c, 0]? No, standard MIN tableau:
        #   row m is [c_0, c_1, ..., 0] representing  c^T x - z = 0  =>  z = c^T x - tab[m][RHS]!
        #   Wait: if we subtract row i from row m, we preserve (c^T x - z = 0)!
        #   So when row m has 0 on basis vars, row m says: sum_{nonbasic} rc_j x_j - z = tab[m][RHS]
        #   => z = -tab[m][RHS] + sum rc_j x_j!
        #   Thus if rc_j < 0, increasing x_j DECREASES z! Optimal when all rc_j >= 0, value = -tab[m][RHS]!

    # Eliminate basic art vars from row m
    for i, col in art_cols:
        for c in range(total_vars + 1):
            tab[m][c] -= tab[i][c]

    def run_simplex(tab, basis, num_vars):
        m_rows = len(basis)
        for it in range(500):
            # Bland's rule: first col < num_vars with tab[m_rows][c] < 0
            enter = -1
            for c in range(num_vars):
                if tab[m_rows][c] < 0:
                    enter = c
                    break
            if enter == -1:
                return "OPT"
            leave = -1
            best_ratio = None
            for r in range(m_rows):
                a = tab[r][enter]
                if a > 0:
                    ratio = tab[r][total_vars] / a
                    if leave == -1 or ratio < best_ratio or (ratio == best_ratio and basis[r] < basis[leave]):
                        leave = r
                        best_ratio = ratio
            if leave == -1:
                return "UNBOUNDED"
            piv = tab[leave][enter]
            tab[leave] = [v / piv for v in tab[leave]]
            for r in range(m_rows + 1):
                if r != leave and tab[r][enter] != 0:
                    fac = tab[r][enter]
                    tab[r] = [tab[r][c] - fac * tab[leave][c] for c in range(total_vars + 1)]
            basis[leave] = enter
        return "ITER_LIMIT"

    st1 = run_simplex(tab, basis, total_vars)
    if st1 != "OPT" or -tab[m][total_vars] > 0:
        return "INFEASIBLE", None, None

    # Drive out any remaining degenerate artificial variables from basis
    for r in range(m):
        if basis[r] >= art_start:
            # Find non-art col with nonzero entry in row r
            piv_c = -1
            for c in range(art_start):
                if tab[r][c] != 0:
                    piv_c = c
                    break
            if piv_c != -1:
                piv = tab[r][piv_c]
                tab[r] = [v / piv for v in tab[r]]
                for rr in range(m):
                    if rr != r and tab[rr][piv_c] != 0:
                        fac = tab[rr][piv_c]
                        tab[rr] = [tab[rr][c] - fac * tab[r][c] for c in range(total_vars + 1)]
                basis[r] = piv_c

    # Phase II: set real objective on cols 0..art_start-1
    tab[m] = [Fraction(0)] * (total_vars + 1)
    for j in range(n):
        tab[m][j] = obj[j]
    for r in range(m):
        bcol = basis[r]
        if bcol < art_start and tab[m][bcol] != 0:
            fac = tab[m][bcol]
            tab[m] = [tab[m][c] - fac * tab[r][c] for c in range(total_vars + 1)]

    st2 = run_simplex(tab, basis, art_start)
    if st2 != "OPT":
        return st2, None, None
    sol = [Fraction(0)] * n
    for r in range(m):
        if basis[r] < n:
            sol[basis[r]] = tab[r][total_vars]
    return "OPT", -tab[m][total_vars], sol

# TEST 1: Sanity check our 4-edge LP!
# Variables: x_mask for mask in 1..14 (exclude 0 and 15 since E1 cap E2 cap E3 cap E4 = empty!), plus r at index 14!
# Constraints (for fixed s >= 1):
#   - Uniformity: for each i in 0..3, sum_{mask has i} x_mask - r == 0
#   - |E1 cap E2| == s
#   - For all other 5 pairs (i, j): |E_i cap E_j| >= s
#   - Union >= 3r: sum_{mask=1..14} x_mask - 3r >= 0
#   - |E3 cap E1 cap E2| <= s - 1  (i.e. -(x_{0111}) >= -(s - 1))
#   - |E4 cap E1 cap E2| <= s - 1  (i.e. -(x_{1011}) >= -(s - 1))
def solve_4edge_lp(s):
    # masks 1..14 => indices 0..13; r => index 14
    n = 15
    obj = [Fraction(0)] * 14 + [Fraction(1)]
    eqs = []
    geqs = []
    # Uniformity
    for i in range(4):
        row = [Fraction(1 if ((m >> i) & 1) else 0) for m in range(1, 15)] + [Fraction(-1)]
        eqs.append((row, Fraction(0)))
    # |E1 cap E2| == s
    row01 = [Fraction(1 if ((m & 0b0011) == 0b0011) else 0) for m in range(1, 15)] + [Fraction(0)]
    eqs.append((row01, s))
    # Other 5 pairs >= s
    for i, j in combinations(range(4), 2):
        if (i, j) == (0, 1):
            continue
        bit = (1 << i) | (1 << j)
        row = [Fraction(1 if ((m & bit) == bit) else 0) for m in range(1, 15)] + [Fraction(0)]
        geqs.append((row, s))
    # Union >= 3r
    row_u = [Fraction(1)] * 14 + [Fraction(-3)]
    geqs.append((row_u, Fraction(0)))
    # x_{0111} <= s - 1 and x_{1011} <= s - 1
    for m_forb in (0b0111, 0b1011):
        row = [Fraction(-1 if m == m_forb else 0) for m in range(1, 15)] + [Fraction(0)]
        geqs.append((row, -(s - 1)))
    st, val, sol = exact_lp_min(obj, eqs, geqs)
    return st, val

print("=== 4-edge LP sanity check ===")
for s in [Fraction(1), Fraction(11, 10), Fraction(5, 4), Fraction(4, 3), Fraction(3, 2)]:
    st, val = solve_4edge_lp(s)
    print(f"  s={s}: st={st}, r_min={val} => t/r <= {1/val if val else None} ({float(1/val) if val else 0:.4f})")

# TEST 2: 5-EDGE LP!!
# Start with E0, E1 with |E0 cap E1| = s in [1, 4/3]!
# Pick E2 avoiding U1 subset X (size 1) => |E2 cap X| <= s - 1!
# Pick E3 avoiding U2 subset X (size 1, U1 cup U2 = X) => |E3 cap X| <= s - 1 AND E0 cap E1 cap E2 cap E3 = empty!
# Now we ALSO pick E4!!
# HOW?! Look at Y0 = E0 cap E2 cap E3 (size y0) and Y1 = E1 cap E2 cap E3 (size y1)!
#   - SUBCASE 1: y0 <= 1 (or y1 <= 1; by symmetry assume y0 <= y1, so y0 <= 1)!
#     Pick E4 avoiding ALL of Y0 PLUS (1 - y0) of X!
#     Wait: EVEN SIMPLER — pick E4 avoiding ALL of Y0 (if y0 <= 1), so E0 cap E2 cap E3 cap E4 = empty!
#     AND what about |E4 cap X|?! We can avoid (1 - y0) of X (inside X \ (E2 cup E3), or anywhere in X!),
#     so |E4 cap X| <= s - (1 - y0) = s - 1 + y0!
#     Wait: if we put the remaining (1 - y0) inside X \ E2 (which has size >= 1!), then E4 avoids (1 - y0) of X \ E2,
#     Wait: even better, if y0 <= 1, we can put ALL of Y0 AND (1 - y0) of Y1 into F4!
#     SO |E4 cap Y0| = 0 AND |E4 cap Y1| <= max(0, y1 - (1 - y0)) = max(0, y0 + y1 - 1)!!
#     HOLD EVERYTHING!! TEST THAT RIGHT NOW!!
#     If E4 avoids Y0 (size y0 <= 1) AND (1 - y0) of Y1:
#       - E0 cap E2 cap E3 cap E4 = empty  ==>  |E0 cup E2 cup E3 cup E4| >= 3r!
#       - E0 cap E1 cap E2 cap E3 = empty  ==>  |E0 cup E1 cup E2 cup E3| >= 3r!
#       - |E4 cap (E1 cap E2 cap E3)| <= y0 + y1 - 1 (when y0 + y1 >= 1; if y0 + y1 <= 1, THEN E4 AVOIDS BOTH Y0 AND Y1,
#         so E1 cap E2 cap E3 cap E4 = empty TOO => |E1 cup E2 cup E3 cup E4| >= 3r!!)
#   - SUBCASE 2: y0 >= 1 AND y1 >= 1!
#     Wait: THEN |E2 cap E3| >= y0 + y1 >= 2!!
#     Let's ALSO check: in Subcase 2 (y0 >= 1 and y1 >= 1), pick E4 avoiding 1 of Y0 (so |E4 cap Y0| <= y0 - 1)
#     OR pick E4 avoiding X \ E2 (wait: |E0 cap E1| = s, we can pick E4 avoiding 1 of X, so |E4 cap X| <= s - 1,
#     AND if we cover X with U1, U2, U3 of size 1, wait: for s = 1, E4 avoids X completely so
#     {E0, E1, E2, E4} AND {E0, E1, E3, E4} BOTH have empty intersection and union >= 3r!!)!

def solve_5edge_subcase1(s, mode="both_empty"):
    # Masks 1..31 (5 edges: bits 0,1,2,3,4), excluding masks with (m & 0b01111) == 0b01111 (E0 cap E1 cap E2 cap E3 = empty)
    # and excluding masks with (m & 0b11101) == 0b11101 (E0 cap E2 cap E3 cap E4 = empty)!
    # If mode == "both_empty": also exclude (m & 0b11110) == 0b11110 (E1 cap E2 cap E3 cap E4 = empty)!
    valid_masks = []
    for m in range(1, 32):
        if (m & 0b01111) == 0b01111:
            continue
        if (m & 0b11101) == 0b11101:
            continue
        if mode == "both_empty" and (m & 0b11110) == 0b11110:
            continue
        valid_masks.append(m)
    nv = len(valid_masks)
    n = nv + 1 # last var is r
    obj = [Fraction(0)] * nv + [Fraction(1)]
    eqs = []
    geqs = []
    # Uniformity for edges 0..4
    for i in range(5):
        row = [Fraction(1 if ((m >> i) & 1) else 0) for m in valid_masks] + [Fraction(-1)]
        eqs.append((row, Fraction(0)))
    # |E0 cap E1| == s
    row01 = [Fraction(1 if ((m & 0b00011) == 0b00011) else 0) for m in valid_masks] + [Fraction(0)]
    eqs.append((row01, s))
    # All other pairs >= s
    for i, j in combinations(range(5), 2):
        if (i, j) == (0, 1):
            continue
        bit = (1 << i) | (1 << j)
        row = [Fraction(1 if ((m & bit) == bit) else 0) for m in valid_masks] + [Fraction(0)]
        geqs.append((row, s))
    # Union of {0,1,2,3} >= 3r
    row_u1 = [Fraction(1 if (m & 0b01111) else 0) for m in valid_masks] + [Fraction(-3)]
    geqs.append((row_u1, Fraction(0)))
    # Union of {0,2,3,4} >= 3r
    row_u2 = [Fraction(1 if (m & 0b11101) else 0) for m in valid_masks] + [Fraction(-3)]
    geqs.append((row_u2, Fraction(0)))
    if mode == "both_empty":
        # Union of {1,2,3,4} >= 3r
        row_u3 = [Fraction(1 if (m & 0b11110) else 0) for m in valid_masks] + [Fraction(-3)]
        geqs.append((row_u3, Fraction(0)))
        # And y0 + y1 <= 1!
        # y0 = |E0 cap E2 cap E3|, y1 = |E1 cap E2 cap E3|
        row_y = [Fraction(-1 if ((m & 0b01101) == 0b01101 or (m & 0b01110) == 0b01110) else 0) for m in valid_masks] + [Fraction(0)]
        geqs.append((row_y, Fraction(-1)))
    else:
        # mode == "y0_le_1_y0y1_ge_1": y0 <= 1, y0 + y1 >= 1, and |E4 cap Y1| <= y0 + y1 - 1!
        # |E4 cap Y1| = sum_{m has 1,2,3,4} x_m <= y0 + y1 - 1  <=>  y0 + y1 - |E4 cap Y1| >= 1!
        row_y0 = [Fraction(-1 if ((m & 0b01101) == 0b01101) else 0) for m in valid_masks] + [Fraction(0)]
        geqs.append((row_y0, Fraction(-1)))
        # y0 + y1 - |E4 cap Y1| >= 1:
        # Note y0 has (0,2,3) (and NOT 1), y1 has (1,2,3) (and NOT 0), |E4 cap Y1| has (1,2,3,4)!
        # So y0 + y1 - |E4 cap Y1| = |E0 cap E2 cap E3| + |(E1 cap E2 cap E3) \ E4| >= 1!
        row_c = [Fraction(1 if (((m & 0b01101) == 0b01101) or ((m & 0b11110) == 0b01110)) else 0) for m in valid_masks] + [Fraction(0)]
        geqs.append((row_c, Fraction(1)))
    # |E2 cap X| <= s - 1 and |E3 cap X| <= s - 1
    for bit3 in (0b00111, 0b01011):
        row = [Fraction(-1 if ((m & bit3) == bit3) else 0) for m in valid_masks] + [Fraction(0)]
        geqs.append((row, -(s - 1)))
    return exact_lp_min(obj, eqs, geqs)

print("\n=== 5-edge LP Subcase 1A (y0 + y1 <= 1 => E4 avoids BOTH Y0 and Y1!) ===")
for s in [Fraction(1), Fraction(11, 10), Fraction(6, 5), Fraction(4, 3)]:
    st, val, _ = solve_5edge_subcase1(s, "both_empty")
    print(f"  s={s}: st={st}, r_min={val} => t/r <= {1/val if val else None} ({float(1/val) if val else 0:.4f})")

print("\n=== 5-edge LP Subcase 1B (y0 <= 1, y0 + y1 >= 1 => E4 avoids Y0 and 1-y0 of Y1!) ===")
for s in [Fraction(1), Fraction(11, 10), Fraction(6, 5), Fraction(4, 3)]:
    st, val, _ = solve_5edge_subcase1(s, "y0_le_1_y0y1_ge_1")
    print(f"  s={s}: st={st}, r_min={val} => t/r <= {1/val if val else None} ({float(1/val) if val else 0:.4f})")
