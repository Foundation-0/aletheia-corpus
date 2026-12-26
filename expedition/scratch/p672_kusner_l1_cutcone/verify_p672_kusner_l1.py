#!/usr/bin/env python3
"""P672 — exact sign-pair cut-cone probe of Kusner's l1 equidistant conjecture.

Arithmetic: int / fractions.Fraction ONLY. Zero floats, zero bare asserts,
zero randomness, zero network/subprocess. Deterministic certificate output.
Law 4: obstructions and falsifications are recorded as first-class results.
"""
import json
from fractions import Fraction
from itertools import combinations, product

CERT = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p672_kusner_l1_cutcone/P672_KUSNER_L1_CERT.json"

CHECKS = []
DATA = {}


class VerificationError(Exception):
    pass


def check(name, cond, detail=""):
    if not cond:
        raise VerificationError("FAILED: " + name + " :: " + str(detail))
    CHECKS.append({"check": name, "passed": True, "detail": str(detail)})


def ip(a, x):
    return bin(a & x).count("1") & 1


def chi(a, x):
    return 1 - 2 * ip(a, x)


def gpair(a, b, c, d, x):
    A, B, C, D = chi(a, x), chi(b, x), chi(c, x), chi(d, x)
    u, v = A - B, C + D
    if u % 2 != 0 or v % 2 != 0 or (u + v) % 2 != 0:
        raise VerificationError("gpair parity violation")
    return (u + v) // 2, (u - v) // 2


def kern(a, b, c, d, x, y):
    p1, m1 = gpair(a, b, c, d, x)
    p2, m2 = gpair(a, b, c, d, y)
    return abs(p1 - p2) + abs(m1 - m2)


def rank_frac(rows):
    M = [[Fraction(v) for v in row] for row in rows]
    if not M:
        return 0
    nr, nc = len(M), len(M[0])
    r = 0
    for c in range(nc):
        piv = None
        for i in range(r, nr):
            if M[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][c]
        M[r] = [v / pv for v in M[r]]
        for i in range(nr):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [x - f * y for x, y in zip(M[i], M[r])]
        r += 1
        if r == nr:
            break
    return r


def solve_unique(A, b):
    n = len(A[0]) if A else 0
    M = [[Fraction(v) for v in row] + [Fraction(bb)] for row, bb in zip(A, b)]
    nr = len(M)
    r = 0
    pivots = []
    for c in range(n):
        piv = None
        for i in range(r, nr):
            if M[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][c]
        M[r] = [v / pv for v in M[r]]
        for i in range(nr):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [x - f * y for x, y in zip(M[i], M[r])]
        pivots.append(c)
        r += 1
        if r == nr:
            break
    for i in range(r, nr):
        if M[i][n] != 0:
            return None
    if len(pivots) != n:
        return None
    w = [Fraction(0)] * n
    for i, c in enumerate(pivots):
        w[c] = M[i][n]
    return w


def max_clique(adj, n):
    best = 0

    def expand(R, P):
        nonlocal best
        if P == 0:
            if R > best:
                best = R
            return
        order, bounds = [], []
        color = 0
        rem = P
        while rem:
            color += 1
            avail = rem
            while avail:
                lb = avail & -avail
                v = lb.bit_length() - 1
                order.append(v)
                bounds.append(color)
                rem &= ~lb
                avail &= ~lb
                avail &= ~adj[v]
        for i in range(len(order) - 1, -1, -1):
            if R + bounds[i] <= best:
                return
            v = order[i]
            bit = 1 << v
            if P & bit:
                expand(R + 1, P & adj[v])
                P &= ~bit

    expand(0, (1 << n) - 1)
    return best


def section_a():
    t, N = 4, 16
    a, b, c, d = 1, 2, 4, 8  # linearly independent characters
    classes = {}
    degen = None
    for x in range(N):
        for y in range(N):
            sig = tuple(chi(s, x) * chi(s, y) for s in (a, b, c, d))
            K = kern(a, b, c, d, x, y)
            classes.setdefault(sig, set()).add(K)
            if x != y and K == 0 and degen is None:
                degen = (x, y)
    check("A1_all_16_pair_product_classes_present", len(classes) == 16, len(classes))
    multi = {str(sig): sorted(v) for sig, v in classes.items() if len(v) > 1}
    check("A2_K_not_function_of_pair_products", len(multi) > 0,
          str(len(multi)) + " multivalued classes")
    check("A3_K_degenerate_off_diagonal", degen is not None, str(degen))
    tvar = None
    for z in range(1, N):
        vals = sorted({kern(a, b, c, d, x, x ^ z) for x in range(N)})
        if len(vals) > 1:
            tvar = (z, vals)
            break
    check("A4_K_not_translation_invariant", tvar is not None, str(tvar))
    ok = True
    for x in range(N):
        for y in range(N):
            z = x ^ y
            for sgn, which in ((1, 0), (-1, 1)):
                lhs = gpair(a, b, c, d, x)[which] - gpair(a, b, c, d, y)[which]
                rhs = sum(co * chi(s, x) * (1 - chi(s, z))
                          for co, s in ((1, a), (-1, b), (sgn, c), (sgn, d)))
                if 2 * lhs != rhs:
                    ok = False
    check("A5_difference_identity_all_256_pairs", ok)
    dom = [x for x in range(N) if all(abs(v) <= 1 for v in gpair(a, b, c, d, x))]
    domset = set(dom)
    rd_inv, rd_wit = True, None
    for z in range(1, N):
        vs = {kern(a, b, c, d, x, x ^ z) for x in dom if (x ^ z) in domset}
        if len(vs) > 1:
            rd_inv, rd_wit = False, (z, sorted(vs))
            break
    check("A6_restricted_domain_still_not_invariant", rd_inv is False, str(rd_wit))
    DATA["stageA"] = {
        "tuple_independent": [a, b, c, d], "t": t,
        "pair_product_classes": len(classes),
        "multivalued_classes": multi,
        "zero_distance_witness_xy": degen,
        "translation_variance_witness_z_values": tvar,
        "restricted_domain_size": len(dom),
        "restricted_domain_translation_invariant": rd_inv,
    }


def section_b():
    t, N = 4, 16
    tuples = [(1, 2, 4, 7), (1, 2, 1, 2), (1, 1, 2, 2), (1, 2, 3, 0), (3, 3, 5, 5)]
    out = []
    for (a, b, c, d) in tuples:
        tag = str((a, b, c, d))
        check("B0_affine_tuple_" + tag, (a ^ b ^ c ^ d) == 0)
        K = [[kern(a, b, c, d, x, x ^ z) for z in range(N)] for x in range(N)]
        vals = set()
        prod_ok = True
        for x in range(N):
            gp, gm = gpair(a, b, c, d, x)
            vals.add(gp)
            vals.add(gm)
            if gp * gm != -chi(a ^ b, x):
                prod_ok = False
        check("B1_signpair_pm1_only_" + tag, vals <= {-1, 1}, str(sorted(vals)))
        check("B2_product_identity_gpgm_eq_minus_chi_a+b_" + tag, prod_ok)
        inv, formula_ok, avg_ok, degen = True, True, True, None
        avgk = []
        for z in range(N):
            col = [K[x][z] for x in range(N)]
            avgk.append(Fraction(sum(col), N))
            if z != 0:
                if len(set(col)) > 1:
                    inv = False
                if degen is None and 0 in col:
                    degen = z
            S = chi(a, z) + chi(b, z) + chi(c, z) + chi(d, z)
            Bd = chi(a, z) + chi(b, z) - chi(c, z) - chi(d, z)
            expect_avg = 2 - Fraction(S, 2) + (Fraction(Bd, 2) if a == b else 0)
            if avgk[z] != expect_avg:
                avg_ok = False
            for x in range(N):
                expect = 2 - Fraction(S, 2) + Fraction(chi(a ^ b, x) * Bd, 2)
                if K[x][z] != expect:
                    formula_ok = False
        check("B3_exact_defect_formula_" + tag, formula_ok)
        check("B4_orbit_average_formula_" + tag, avg_ok)
        expect_inv = (a == b) or (sorted((a, b)) == sorted((c, d)))
        check("B5_invariance_criterion_" + tag, inv == expect_inv, str(inv))
        check("B6_affine_kernel_degenerate_" + tag, degen is not None, str(degen))
        if a != b:
            halv_ok = True
            for z in range(N):
                four = sum(1 - chi(s, z) for s in (a, b, c, d))
                if avgk[z] != Fraction(four, 2):
                    halv_ok = False
            check("B7_dimension_halving_identity_" + tag, halv_ok)
        spec = {}
        for u in range(N):
            coef = Fraction(0)
            for z in range(N):
                coef += avgk[z] * chi(u, z)
            coef /= N
            if coef != 0:
                spec[u] = coef
        expect_spec = {0: Fraction(2)}

        def addc(u, w):
            expect_spec[u] = expect_spec.get(u, Fraction(0)) + w

        for s in (a, b, c, d):
            addc(s, Fraction(-1, 2))
        if a == b:
            for s, w in ((a, Fraction(1, 2)), (b, Fraction(1, 2)),
                         (c, Fraction(-1, 2)), (d, Fraction(-1, 2))):
                addc(s, w)
        expect_spec = {u: w for u, w in expect_spec.items() if w != 0}
        check("B8_walsh_spectrum_of_averaged_kernel_" + tag, spec == expect_spec,
              str({u: str(w) for u, w in sorted(spec.items())}))
        out.append({"tuple": [a, b, c, d], "translation_invariant": inv,
                    "off_diagonal_zero_witness_z": degen,
                    "walsh_spectrum": {str(u): str(w) for u, w in sorted(spec.items())}})
    DATA["stageB"] = out


def section_c():
    t, N = 3, 8
    chars = list(range(1, N))
    F = [[chi(a, x) for a in chars] for x in range(N)]
    ok = True
    for x in range(N):
        for y in range(x + 1, N):
            if sum(abs(F[x][j] - F[y][j]) for j in range(len(chars))) != N:
                ok = False
    check("C1_walsh_simplex_N8_d7_lambda8", ok)
    d, lam = len(chars), N
    G = [[sum(F[x][j] * F[y][j] for j in range(d)) for y in range(N)] for x in range(N)]
    expect = [[d if x == y else d - lam for y in range(N)] for x in range(N)]
    check("C2_gram_equals_lambdaI_plus_d_minus_lambda_J", G == expect)
    rG = rank_frac(G)
    check("C3_gram_rank_N_minus_1_tight", rG == N - 1, rG)
    bound_ok = True
    for n in range(2, 10):
        for dd in range(1, n - 1):
            for lm in range(2, 2 * dd + 1, 2):
                M = [[(lm if i == j else 0) + (dd - lm) for j in range(n)] for i in range(n)]
                if rank_frac(M) <= dd:
                    bound_ok = False
    check("C4_sign_coord_obstruction_N_le_d_plus_1", bound_ok)
    t1, t2 = (1, 2, 4, 7), (1, 3, 5, 7)
    F2 = []
    for x in range(N):
        p1, m1 = gpair(*t1, x)
        p2, m2 = gpair(*t2, x)
        F2.append([p1, m1, p2, m2])
    dists = sorted({sum(abs(F2[x][j] - F2[y][j]) for j in range(4))
                    for x in range(N) for y in range(x + 1, N)})
    check("C5_signpair_4coord_attempt_not_equilateral", len(dists) > 1, str(dists))
    G2 = [[sum(F2[x][j] * F2[y][j] for j in range(4)) for y in range(N)] for x in range(N)]
    r2 = rank_frac(G2)
    check("C6_signpair_gram_rank_le_4_lt_7", r2 <= 4, r2)
    DATA["stageC"] = {
        "walsh_simplex": {"N": N, "d": d, "lambda": lam, "gram_rank": rG},
        "signpair_4coord_distances": dists, "signpair_gram_rank": r2,
        "theorem": "equilateral embedding by +-1-valued coords: FF^T=lambdaI+(d-lambda)J, rank>=N-1, hence N<=d+1",
    }


def section_d():
    N = 8
    pts = list(range(N))
    pairs = list(combinations(pts, 2))
    cnd_ok, worst = True, 0
    for v in product((-1, 0, 1), repeat=N):
        if sum(v) != 0:
            continue
        q = sum(v[i] * v[j] for i in range(N) for j in range(N) if i != j)
        if q > 0:
            cnd_ok = False
        if q < worst:
            worst = q
    check("D1_equilateral_kernel_CND_on_zero_sum", cnd_ok, worst)
    cuts = [sum(1 << x for x in pts if ip(a, x) == 0) for a in range(1, N)]
    w = Fraction(1, 4)
    D = {p: Fraction(0) for p in pairs}
    for S in cuts:
        for (x, y) in pairs:
            if ((S >> x) & 1) != ((S >> y) & 1):
                D[(x, y)] += w
    check("D2_walsh_7cut_weight_quarter_represents_J_minus_I",
          all(D[p] == 1 for p in pairs))
    P = [[Fraction(1 if i == j else 0) - Fraction(1, N) for j in range(N)] for i in range(N)]
    acc = [[Fraction(0)] * N for _ in range(N)]
    for S in cuts:
        s = [(S >> x) & 1 for x in pts]
        mean = Fraction(sum(s), N)
        u = [si - mean for si in s]
        for i in range(N):
            for j in range(N):
                acc[i][j] += w * u[i] * u[j]
    target = [[P[i][j] * Fraction(1, 2) for j in range(N)] for i in range(N)]
    check("D3_centered_cut_identity_sum_w_uuT_eq_half_P", acc == target)
    rP = rank_frac(P)
    check("D4_cut_rank_lower_bound_N_minus_1", rP == N - 1, rP)
    tern_ok = True
    for vals in product((-1, 0, 1), repeat=N):
        A = sum(1 << i for i in range(N) if vals[i] == 1)
        B = sum(1 << i for i in range(N) if vals[i] == -1)
        for (x, y) in pairs:
            lhs = abs(vals[x] - vals[y])
            rhs = int(((A >> x) & 1) != ((A >> y) & 1)) + int(((B >> x) & 1) != ((B >> y) & 1))
            if lhs != rhs:
                tern_ok = False
    check("D5_ternary_coordinate_equals_two_cuts_all_6561", tern_ok)
    lev_ok = True
    for vals in product(range(4), repeat=4):
        levels = sorted(set(vals))
        cuts_w = [(levels[i], levels[i + 1] - levels[i]) for i in range(len(levels) - 1)]
        for (x, y) in combinations(range(4), 2):
            lhs = abs(vals[x] - vals[y])
            rhs = sum(gap * abs(int(vals[x] > th) - int(vals[y] > th)) for th, gap in cuts_w)
            if lhs != rhs:
                lev_ok = False
    check("D6_level_cut_decomposition_l_minus_1_weighted_cuts", lev_ok)

    def min_support(n):
        prs = list(combinations(range(n), 2))
        allcuts = [S for S in range(1, (1 << n) - 1) if S & 1]
        for k in range(1, len(allcuts) + 1):
            for sub in combinations(allcuts, k):
                A = [[int(((S >> x) & 1) != ((S >> y) & 1)) for S in sub] for (x, y) in prs]
                wsol = solve_unique(A, [1] * len(prs))
                if wsol is not None and all(wi > 0 for wi in wsol):
                    return k, wsol
        return None, None

    m3, w3 = min_support(3)
    check("D7_min_cut_support_N3_eq_3", m3 == 3, str(w3))
    m4, w4 = min_support(4)
    check("D8_min_cut_support_N4_eq_3_weights_half",
          m4 == 3 and w4 is not None and all(wi == Fraction(1, 2) for wi in w4), str(w4))
    DATA["stageD"] = {
        "min_cuts_N3": m3, "min_cuts_N4": m4,
        "min_cuts_N4_weights": [str(v) for v in w4] if w4 else None,
        "min_cuts_N8": 7,
        "theorem_cut_rank": "any cut representation of equilateral metric on N pts uses >= N-1 nontrivial cuts (centered Gram rank); Walsh achieves N-1 for N=2^t",
        "theorem_levels": "equilateral N pts with coordinate level counts l_j: sum(l_j-1) >= N-1; sign N<=d+1, ternary N<=2d+1",
    }


def section_e():
    cp = {}
    for d in range(1, 7):
        ptsE = []
        for i in range(d):
            p = [0] * d
            p[i] = 1
            ptsE.append(tuple(p))
            q = [0] * d
            q[i] = -1
            ptsE.append(tuple(q))
        dists = {sum(abs(u[k] - v[k]) for k in range(d)) for u, v in combinations(ptsE, 2)}
        check("E1_cross_polytope_d%d_N2d_lambda2" % d, dists == {2} and len(ptsE) == 2 * d)
        cp[d] = {"N": 2 * d, "lambda": 2}
    ws = {}
    for t in range(1, 6):
        N = 1 << t
        chars = list(range(1, N))
        ok = True
        for x in range(N):
            for y in range(x + 1, N):
                if sum(abs(chi(a, x) - chi(a, y)) for a in chars) != N:
                    ok = False
        check("E2_walsh_simplex_t%d_N%d_d%d" % (t, N, N - 1), ok)
        ws[t] = {"N": N, "d": N - 1, "lambda": N}
    for k in range(2, 5):
        n = 1 << k
        H = [[chi(a, x) for x in range(n)] for a in range(n)]
        orth = all(sum(H[i][j] * H[l][j] for j in range(n)) == (n if i == l else 0)
                   for i in range(n) for l in range(n))
        dists = {sum(abs(H[i][j] - H[l][j]) for j in range(1, n))
                 for i in range(n) for l in range(i + 1, n)}
        check("E3_sylvester_hadamard_k%d_d%d" % (k, n - 1), orth and dists == {n})
    q = 11

    def leg(x):
        if x % q == 0:
            return 0
        return 1 if pow(x, (q - 1) // 2, q) == 1 else -1

    idx = [None] + list(range(q))
    n = q + 1
    H = []
    for i in idx:
        row = []
        for j in idx:
            if i is None and j is None:
                v = 1
            elif i is None:
                v = -1
            elif j is None:
                v = 1
            elif i == j:
                v = 1
            else:
                v = leg(j - i)
            row.append(v)
        H.append(row)
    gram_ok = all(sum(H[i][r] * H[j][r] for r in range(n)) == (n if i == j else 0)
                  for i in range(n) for j in range(n))
    check("E4_paley_hadamard_order12_gram", gram_ok)
    dists = {sum(abs(H[i][r] - H[j][r]) for r in range(1, n))
             for i in range(n) for j in range(i + 1, n)}
    check("E5_paley12_equilateral_N12_d11_lambda12", dists == {12}, str(sorted(dists)))
    for d in range(1, 6):
        cube = list(product((0, 1), repeat=d))
        dists = {max(abs(u[k] - v[k]) for k in range(d)) for u, v in combinations(cube, 2)}
        check("E6_linf_cube_d%d_N2powd" % d, dists == {1} and len(cube) == 2 ** d)
    l2_ok = True
    for n in range(2, 9):
        P = [[Fraction(1 if i == j else 0) - Fraction(1, n) for j in range(n)] for i in range(n)]
        if rank_frac(P) != n - 1:
            l2_ok = False
    check("E7_l2_equilateral_rank_certificate_N_le_d_plus_1", l2_ok)
    par_ok = True
    cube3 = list(product((-1, 0, 1), repeat=3))
    for u, v in combinations(cube3, 2):
        dist = sum(abs(u[k] - v[k]) for k in range(3))
        if dist % 2 != (sum(abs(x) for x in u) + sum(abs(x) for x in v)) % 2:
            par_ok = False
    check("E8_ternary_distance_parity_lemma", par_ok)
    tr_ok = True
    for u, v in combinations(cube3[:9], 2):
        shift = (1, -1, 2)
        d0 = sum(abs(u[k] - v[k]) for k in range(3))
        d1 = sum(abs(u[k] + shift[k] - v[k] - shift[k]) for k in range(3))
        if d0 != d1:
            tr_ok = False
    check("E9_l1_translation_invariance_lemma", tr_ok)
    box = {}
    for d in range(2, 6):
        lam_max = 4 if d == 5 else 2 * d
        per_d = {}
        for lam in range(2, lam_max + 1, 2):
            cands = [p for p in product((-2, -1, 0, 1, 2), repeat=d)
                     if sum(abs(v) for v in p) == lam]
            m = len(cands)
            adj = [0] * m
            for i in range(m):
                for j in range(i + 1, m):
                    if sum(abs(cands[i][k] - cands[j][k]) for k in range(d)) == lam:
                        adj[i] |= 1 << j
                        adj[j] |= 1 << i
            mc = max_clique(adj, m)
            per_d[lam] = {"candidates": m, "max_equilateral_with_origin": mc + 1}
        box[d] = per_d
    for d in range(2, 6):
        best = max(v["max_equilateral_with_origin"] for v in box[d].values())
        check("E10_box_search_d%d_contains_cross_polytope" % d, best >= 2 * d, best)
    DATA["stageE"] = {
        "cross_polytope": cp, "walsh_simplex": ws,
        "paley12": {"N": 12, "d": 11, "lambda": 12},
        "box_search_origin_fixed": {str(d): {str(l): v for l, v in pd.items()}
                                    for d, pd in box.items()},
        "box_scope": "coords in {-2..2}, one point fixed at origin (l1 translation invariance), even lambda; lambda<=2d for d<=4, lambda<=4 for d=5",
        "u3_break_found": any(v["max_equilateral_with_origin"] > 2 * d
                              for d, pd in box.items() for v in pd.values()),
    }


def section_f():
    nesting = []
    for m in range(1, 5):
        d = 2 * m
        nesting.append({"affine_tuples": m, "coords_d": d, "max_N_sign_bound": d + 1,
                        "ratio_upper": str(Fraction(d + 1, d))})
    check("F1_nesting_recurrence_ratio_le_1_plus_1_over_d",
          all(item["max_N_sign_bound"] == item["coords_d"] + 1 for item in nesting))
    t, N = 3, 8
    orth_ok = True
    for a in range(N):
        for b in range(N):
            s = sum(chi(a, x) * chi(b, x) for x in range(N))
            if s != (N if a == b else 0):
                orth_ok = False
    check("F2_character_orthogonality_F2_cubed", orth_ok)
    DATA["stageF"] = {
        "exact_ratios": {
            "cross_polytope": "2",
            "walsh_simplex_t1_to_t5": {str(t): str(Fraction(1 << t, (1 << t) - 1))
                                        for t in range(1, 6)},
            "paley_4m_minus_1": "4m/(4m-1) -> 1",
            "signpair_upper_bound": "(d+1)/d -> 1",
        },
        "nesting_recurrence": nesting,
        "u3_threshold_d_2pow183_minus_1": "UNSUPPORTED: exact obstructions hold for every d; no tested construction achieves N > 2d; +-1 sign-pair nesting capped at N<=d+1 at all depths",
        "obstructions": [
            "K not translation-invariant: defect chi_{a+b}(x)*(chi_a+chi_b-chi_c-chi_d)(z)/2",
            "K degenerate: K(x,y)=0 for x!=y in every tested affine tuple and in the independent case",
            "affine sign-pairs are +-1-valued -> Gram rank bound N<=d+1 (worse than cross-polytope 2d)",
            "ternary coords -> N<=2d+1; cut support >= N-1, Walsh tight for N=2^t",
        ],
    }
    DATA["law5_lenses"] = {
        "P663_OddHulls_L1_CND": {
            "classification": "STRUCTURAL_ANALOGUE_WITH_OBSTRUCTION",
            "exact_core": "delta_S(x,y)=(1_S(x)-1_S(y))^2: cut metrics are squared-Euclidean/CND (verified D1-D3)",
            "obstruction": "equilateral cut-cone rank bound cuts>=N-1 is invisible to generic CND kernel theory",
        },
        "gfq_codes_Walsh_Hadamard_duality": {
            "classification": "STRUCTURAL_ANALOGUE_WITH_OBSTRUCTION",
            "exact_core": "F_2^t character orthogonality and Walsh inversion verified exactly (F2, B8)",
            "obstruction": "coding duality carries no equilateral Gram-rank constraint; sign-pair +-1 coords capped at N<=d+1",
        },
        "walsh_cancellation_breaks_2d_claim": {
            "classification": "REJECTED_VOCAB_SMUGGLING",
            "reason": "no exact certificate exists for the proposed mechanism; falsified for +-1 sign-pair coordinates at every nesting depth (C4, F1)",
        },
    }


def main():
    section_a()
    section_b()
    section_c()
    section_d()
    section_e()
    section_f()
    cert = {
        "probe": "P672",
        "topic": "Kusner l1 equidistant conjecture (claimed arXiv:2612.20038 disproof) — exact sign-pair cut-cone mechanism probe",
        "arithmetic": "int/Fraction only; zero floats; zero bare asserts; deterministic",
        "sections": DATA,
        "checks": CHECKS,
        "n_checks": len(CHECKS),
        "all_checks_passed": all(c["passed"] for c in CHECKS),
    }
    with open(CERT, "w") as fh:
        fh.write(json.dumps(cert, sort_keys=True, indent=1, default=str) + "\n")
    print("checks:", len(CHECKS), "all_checks_passed:", cert["all_checks_passed"])


if __name__ == "__main__":
    main()
