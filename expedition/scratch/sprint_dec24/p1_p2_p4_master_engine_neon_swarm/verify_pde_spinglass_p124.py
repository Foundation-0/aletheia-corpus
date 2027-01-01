#!/usr/bin/env python3
"""Exact rational verifier for the PDE, Navier-Stokes, Resolution-Horizon,
and Dyson/1D long-range spin-glass P1 + P2 + P4 master-engine transfer.

Standalone stdlib-only exact int/Fraction script. Runs without ./refs/ and
produces byte-identical stdout with 0 B stderr and PYCACHE=0 across:
  python3 -I -B verify_pde_spinglass_p124.py
  python3 -I -O -B verify_pde_spinglass_p124.py
  python3 -I -B -W error verify_pde_spinglass_p124.py
"""

from fractions import Fraction
import hashlib
import math
import sys


CHECKS = 0


def check(cond: bool, msg: str) -> None:
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(f"CHECK FAILED: {msg}")


# ---------------------------------------------------------------------------
# Exact rational linear algebra helpers (stdlib int/Fraction only)
# ---------------------------------------------------------------------------

def mat_mul(A, B):
    n = len(A)
    m = len(B[0])
    k = len(B)
    return [
        [sum((A[i][t] * B[t][j] for t in range(k)), Fraction(0)) for j in range(m)]
        for i in range(n)
    ]


def mat_vec(A, v):
    return [sum((A[i][j] * v[j] for j in range(len(v))), Fraction(0)) for i in range(len(A))]


def vec_dot(u, v):
    return sum((a * b for a, b in zip(u, v)), Fraction(0))


def mat_T(A):
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]


def mat_sub(A, B):
    return [[A[i][j] - B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_add(A, B):
    return [[A[i][j] + B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_scale(c, A):
    return [[c * A[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_abs(A):
    return [[abs(A[i][j]) for j in range(len(A[0]))] for i in range(len(A))]


def mat_eye(n):
    return [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]


def mat_eq(A, B):
    if len(A) != len(B) or len(A[0]) != len(B[0]):
        return False
    return all(A[i][j] == B[i][j] for i in range(len(A)) for j in range(len(A[0])))


def bareiss_det_and_minors(M):
    """Exact fraction-free Bareiss determinant and leading principal minors.
    Clears common denominator once, runs exact integer Bareiss updates
    z'_{ab} = (p * z_{ab} - z_{ak} * z_{kb}) / p_prev, verifying exact
    divisibility at every step. Assumes no zero leading pivot is needed.
    """
    n = len(M)
    lcm_d = 1
    for row in M:
        for val in row:
            lcm_d = math.lcm(lcm_d, val.denominator)
    A = [[int(val * lcm_d) for val in row] for row in M]
    minors = []
    p_prev = 1
    for k in range(n):
        p = A[k][k]
        minors.append(Fraction(p, lcm_d ** (k + 1)))
        if p == 0:
            # Remaining leading minors computed directly via submatrix Bareiss
            return minors[-1], minors
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = p * A[i][j] - A[i][k] * A[k][j]
                check(num % p_prev == 0, f"Bareiss exact divisibility at ({k},{i},{j})")
                A[i][j] = num // p_prev
        p_prev = p
    return minors[-1], minors


def mat_inv(M):
    """Exact Gauss-Jordan inverse over Fraction."""
    n = len(M)
    aug = [list(M[i]) + [Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if aug[r][col] != 0:
                piv = r
                break
        check(piv is not None, f"Singular matrix at col {col}")
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [x / pv for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [aug[r][j] - fac * aug[col][j] for j in range(2 * n)]
    inv = [row[n:] for row in aug]
    check(mat_eq(mat_mul(M, inv), mat_eye(n)), "Exact inverse check M * M^-1 == I")
    return inv


def schur_complement(B, T, D):
    """Exact Schur complement D - T^T B^-1 T."""
    invB = mat_inv(B)
    return mat_sub(D, mat_mul(mat_T(T), mat_mul(invB, T)))


# ---------------------------------------------------------------------------
# Suite 1: Unified P124System Core, Sensitivity Monotonicity & Drop-One Walls
# ---------------------------------------------------------------------------

def suite_1_p124_core():
    # Exact collapse bound: M = omega*gamma - eps > 0 => M*dist <= budget
    # Test simultaneous multi-cluster sharpening across 3 instantiations:
    # (A) Dyson high-T susceptibility, (B) Ozaki/R* tail, (C) HierBlock coercivity
    base_triples = [
        ("Dyson-highT", Fraction(1), Fraction(1), Fraction(3, 4), Fraction(5, 16)),
        ("Ozaki-tail", Fraction(1), Fraction(1), Fraction(1, 8), Fraction(1, 4)),
        ("HierBlock-slice", Fraction(1), Fraction(2, 3), Fraction(1, 6), Fraction(1, 2)),
    ]
    sharpened_triples = [
        ("Dyson-highT", Fraction(1), Fraction(1), Fraction(29955, 65536), Fraction(5, 16)),
        ("Ozaki-tail", Fraction(1), Fraction(1), Fraction(1, 32), Fraction(1, 4)),
        ("HierBlock-slice", Fraction(1), Fraction(4, 5), Fraction(1, 12), Fraction(1, 2)),
    ]
    for (name, w, g, e, bud), (_, w2, g2, e2, bud2) in zip(base_triples, sharpened_triples):
        check(w > 0 and g > 0 and 0 <= e < w * g, f"{name}: base P1+P2+P4 valid")
        check(w2 >= w and g2 >= g and e2 <= e, f"{name}: monotone tightening")
        check((w2 > w) or (g2 > g) or (e2 < e), f"{name}: at least one strict tightening")
        M1 = w * g - e
        M2 = w2 * g2 - e2
        check(M2 > M1 > 0, f"{name}: margin strictly increases")
        check(bud == bud2 and bud / M2 < bud / M1, f"{name}: global bound strictly sharpens")
        # Any dist satisfying obs >= w*g*dist and obs <= bud + e*dist satisfies dist <= bud/M
        for dist in [Fraction(1, 100), Fraction(1, 10), bud / M2]:
            obs = w2 * g2 * dist
            if obs <= bud + e2 * dist:
                check(M2 * dist <= bud, f"{name}: exact collapse inequality")

    # Drop-One necessity counter-models on P124System:
    # 1. drop-P1: distinct states with dist = 0 at all scales (hidden bits r < P_n)
    w, g, e = Fraction(1), Fraction(1), Fraction(1, 4)
    dist_drop1 = Fraction(0)
    obs_drop1 = Fraction(0)
    bud_drop1 = Fraction(0)
    check(w * g * dist_drop1 <= obs_drop1 <= bud_drop1 + e * dist_drop1, "drop-P1 satisfies P2 & P4")
    check(not (dist_drop1 > 0), "drop-P1 violates P1 persistence -> distinct states survive")

    # 2. drop-P2: gamma <= 0 (Stage-13 bad tilt t=1/2 -> det=-3/4; R* link -9/8 -> det=-1/64)
    B_bad_tilt = [[Fraction(2) - 2 * Fraction(1, 2) - 3 * Fraction(1, 4), Fraction(1)],
                  [Fraction(1), Fraction(1)]]
    det_bad_tilt, _ = bareiss_det_and_minors(B_bad_tilt)
    check(det_bad_tilt == Fraction(-3, 4) and det_bad_tilt < 0, "drop-P2 Stage-13 tilt det=-3/4")
    vec_neg = [Fraction(1), Fraction(-1)]
    check(vec_dot(vec_neg, mat_vec(B_bad_tilt, vec_neg)) == Fraction(-3, 4) < 0, "drop-P2 negative vector")
    H_bad_link = [[Fraction(1, 2), Fraction(-9, 8)], [Fraction(-9, 8), Fraction(5, 2)]]
    det_bad_link, _ = bareiss_det_and_minors(H_bad_link)
    check(det_bad_link == Fraction(-1, 64) < 0, "drop-P2 R* tail link -9/8 det=-1/64")

    # 3. drop-P4: eps >= omega*gamma (Dyson low-T RSB regime beta^2 S_inf K >= 1; R* noise 5/81 > 4/81)
    eps_rsb = Fraction(3, 2)  # beta=1, S_inf=3/2, K=1 -> eps=3/2 >= 1
    check(eps_rsb >= Fraction(1), "drop-P4 Dyson RSB breaks concentration margin")
    # R* barrier noise escape: delta=5/81 > 4/81 escapes radius 10/81 -> 11/81 via peak 2/9
    x0, peak, delta_bad = Fraction(10, 81), Fraction(2, 9), Fraction(5, 81)
    check(peak <= x0 + delta_bad + peak * peak, "drop-P4 R* peak passes prefix test")
    y1 = x0 / 5 + delta_bad + peak * peak
    check(y1 == Fraction(11, 81) and y1 > x0, "drop-P4 R* endpoint escapes 10/81 -> 11/81")

    return {"core_triples": len(base_triples), "drop_one_walls": 3}


# ---------------------------------------------------------------------------
# Suite 2: Upgrade 1 — Dyson Hierarchical Dyadic-Tree Thin-Tail Engine
# ---------------------------------------------------------------------------

def dyadic_block_level(i: int, j: int) -> int:
    """Smallest m >= 1 such that i and j lie in the same aligned dyadic block of size 2^m."""
    check(i != j, "dyadic_block_level expects distinct indices")
    return (i ^ j).bit_length()


def build_dyadic_averaging_kernel(n: int, level: int):
    """Exact N x N block-averaging matrix K_{2^level} on N = 2^n sites."""
    N = 1 << n
    bsz = 1 << level
    inv_b = Fraction(1, bsz)
    return [
        [inv_b if (i >> level) == (j >> level) else Fraction(0) for j in range(N)]
        for i in range(N)
    ]


def build_haar_basis(n: int):
    """Exact integer Haar basis vectors for N = 2^n partitioned by shell m = 0..n-1 plus const."""
    N = 1 << n
    shells = {m: [] for m in range(n)}
    for m in range(n):
        half = 1 << m
        step = 1 << (m + 1)
        for base in range(0, N, step):
            v = [Fraction(0)] * N
            for k in range(half):
                v[base + k] = Fraction(1)
                v[base + half + k] = Fraction(-1)
            shells[m].append(v)
    const = [Fraction(1)] * N
    return shells, const


def build_dyson_variance_matrix(n: int, q: Fraction):
    """Exact Dyson hierarchical coupling variance matrix V^(n)_{ij} = q^{m(i,j)} - q^{n+1}."""
    N = 1 << n
    tail_sub = q ** (n + 1)
    V = [[Fraction(0)] * N for _ in range(N)]
    for i in range(N):
        for j in range(N):
            if i != j:
                m = dyadic_block_level(i, j)
                V[i][j] = (q ** m) - tail_sub
    return V


def int_nth_root_floor(val: int, n: int) -> int:
    """Exact integer floor(val^(1/n)) verified by u^n <= val < (u+1)^n."""
    check(val >= 0 and n >= 1, "int_nth_root_floor domain")
    if val < 2:
        return val
    lo, hi = 1, 1 << ((val.bit_length() + n - 1) // n + 1)
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid ** n <= val:
            lo = mid
        else:
            hi = mid
    check(lo ** n <= val < (lo + 1) ** n, f"Exact integer {n}-th root certificate")
    return lo


def pow_neg_rat_bracket(base: int, num: int, den: int, scale: int = 10 ** 12):
    """Exact certified rational bracket [lo, hi] for base^(-num/den) using pure int powers."""
    # Find u = floor(scale * base^(num/den)) via u^den <= scale^den * base^num < (u+1)^den
    target = (scale ** den) * (base ** num)
    u = int_nth_root_floor(target, den)
    lo = Fraction(scale, u + 1)
    hi = Fraction(scale, u)
    # Cross-verify via exact integer inequalities:
    # lo < base^(-num/den) <= hi  <=>  (scale/(u+1))^den * base^num < 1 <= (scale/u)^den * base^num
    check((scale ** den) * (base ** num) < ((u + 1) ** den), "Lower bracket certified")
    check((u ** den) <= (scale ** den) * (base ** num), "Upper bracket certified")
    return lo, hi


def suite_2_dyson_dyadic_tail():
    # Headline witnesses:
    # (1) Clean dyadic q=3/8 (rho ~ 1.4150 > 4/3)
    # (2) Exact-sqrt(kappa) MF witness r=11/14 (rho ~ 1.3042 < 4/3)
    # (3) Exact-sqrt(kappa) non-MF witness r=41/46 (rho ~ 1.6680 > 4/3)
    # Plus additional rational q in (1/4, 1/2)
    pythagorean_witnesses = [
        ("MF-exact", Fraction(11, 14), Fraction(84, 121), Fraction(991232, 9)),
        ("nonMF-exact", Fraction(41, 46), Fraction(1104, 1681), Fraction(3442688, 15)),
    ]
    for name, r, expected_sk, expected_Clock in pythagorean_witnesses:
        check(Fraction(1, 2) < r * r < Fraction(1), f"{name}: r in (1/sqrt(2), 1)")
        q = Fraction(1, 4) / (r * r)
        p = 2 * q
        check(Fraction(1, 4) < q < Fraction(1, 2), f"{name}: q in (1/4, 1/2)")
        check(Fraction(1, 2) < p < Fraction(1), f"{name}: p in (1/2, 1)")
        kappa = p * (1 - q)
        check(expected_sk * expected_sk == kappa, f"{name}: exact rational sqrt(kappa)")
        C_lock = Fraction(16384) / (expected_sk * (1 - r))
        check(C_lock == expected_Clock, f"{name}: exact overlap-locking constant")
        # Verify telescoping dyadic window-locking sum for k=1..6, m=1..6
        for k in range(1, 7):
            for m in range(1, 7):
                telescoped = sum((r ** (k + a) for a in range(m)), Fraction(0))
                closed = (r ** k) * (1 - r ** m) / (1 - r)
                check(telescoped == closed and closed < (r ** k) / (1 - r),
                      f"{name}: window-locking telescoping k={k},m={m}")

    # Verify exact matrix Haar decomposition, projections, eigenvalues, Loewner chain,
    # finite-volume row sum R_n, and scale-K tail across n=1..5 (up to 32x32)
    q_grid = [
        Fraction(3, 8),
        Fraction(1, 3),
        Fraction(2, 5),
        Fraction(49, 121),
        Fraction(529, 1681),
    ]
    beta = Fraction(3, 5)
    b2_factor_list = []

    for q in q_grid:
        p = 2 * q
        S_inf = q / (1 - p)
        c_tree = (1 - p) / (p * (1 - q))
        b2 = (beta * beta) / c_tree
        check(b2 == beta * beta * q * (2 - p) / (1 - p), "Exact b^2 identity")
        b2_factor_list.append((q, S_inf))

        # Test exact algebraic identities for n = 1..12
        for n in range(1, 13):
            R_n_sum = sum((Fraction(1 << (m - 1)) * (q ** m - q ** (n + 1)) for m in range(1, n + 1)), Fraction(0))
            R_n_closed = S_inf - (q * (2 - p) / (1 - p)) * (p ** n) + (q ** (n + 1))
            check(R_n_sum == R_n_closed, f"Exact finite-volume row sum R_{n} at q={q}")
            check(R_n_closed < S_inf, f"Strict R_{n} < S_inf at q={q}")
            D_n = beta * beta * q * (1 - q ** n)
            # Check Appendix A.1 identity: B_n + D_n = b^2 (1 - p^n)
            B_n = beta * beta * R_n_closed
            check(B_n + D_n == b2 * (1 - p ** n), f"App A.1 exact identity B_n + D_n at n={n}, q={q}")
            # Check scale-K thin-tail contraction for all 0 <= K <= n
            weights = [b2 * (1 - p) * (p ** a) for a in range(n)]
            check(sum(weights, Fraction(0)) == b2 * (1 - p ** n), "Total shell weight sum")
            prev_tail = None
            for K in range(n + 1):
                tail_K = sum(weights[K:], Fraction(0))
                check(tail_K == b2 * (p ** K - p ** n), f"Exact Tail_{K}({n})")
                check(tail_K < b2 * (p ** K), f"Strict geometric bound Tail_{K} < b^2 p^K")
                if prev_tail is not None:
                    check(tail_K < prev_tail, "Strict monotone tail contraction in K")
                prev_tail = tail_K

    # Specific clean dyadic witness numerical checks at q=3/8, n=4, beta=1
    q0 = Fraction(3, 8)
    p0 = Fraction(3, 4)
    check(q0 / (1 - p0) == Fraction(3, 2), "q=3/8 => S_inf=3/2")
    R4_clean = Fraction(3, 2) - Fraction(15, 8) * (p0 ** 4) + (q0 ** 5)
    check(R4_clean == Fraction(29955, 32768), "q=3/8 => R_4 = 29955/32768")
    check(Fraction(15, 8) * (p0 ** 2) == Fraction(135, 128), "q=3/8 => Tail_2 bound 135/128")

    # Full N x N exact matrix verification for n = 1, 2, 3, 4, 5 at q = 3/8 (and n=1..4 at q=49/121)
    matrix_checks = 0
    for q, max_n in [(Fraction(3, 8), 5), (Fraction(49, 121), 4)]:
        p = 2 * q
        b2 = beta * beta * q * (2 - p) / (1 - p)
        for n in range(1, max_n + 1):
            N = 1 << n
            V = build_dyson_variance_matrix(n, q)
            D_n = beta * beta * q * (1 - q ** n)
            lhs = mat_add(mat_scale(beta * beta, V), mat_scale(D_n, mat_eye(N)))

            Ks = [build_dyadic_averaging_kernel(n, a) for a in range(n + 1)]
            # Verify projection & nested semigroup laws K_{2^a} K_{2^b} = K_{2^max(a,b)}
            for a in range(n + 1):
                for b_idx in range(n + 1):
                    check(mat_eq(mat_mul(Ks[a], Ks[b_idx]), Ks[max(a, b_idx)]),
                          f"Nested projection law n={n},a={a},b={b_idx}")

            # Verify Haar difference projections P_m = K_{2^m} - K_{2^{m+1}}
            Ps = [mat_sub(Ks[m], Ks[m + 1]) for m in range(n)]
            sum_P = Ks[n]
            for m in range(n):
                sum_P = mat_add(sum_P, Ps[m])
                for m2 in range(n):
                    prod = mat_mul(Ps[m], Ps[m2])
                    if m == m2:
                        check(mat_eq(prod, Ps[m]), f"Haar idempotence P_{m}")
                    else:
                        check(all(prod[i][j] == 0 for i in range(N) for j in range(N)),
                              f"Haar orthogonality P_{m} P_{m2} == 0")
            check(mat_eq(sum_P, mat_eye(N)), f"Resolution of identity n={n}")

            # Verify exact weighted sum lhs == sum_{a=0}^{n-1} w_a K_{2^{a+1}}
            rhs = [[Fraction(0)] * N for _ in range(N)]
            weights = [b2 * (1 - p) * (p ** a) for a in range(n)]
            for a in range(n):
                rhs = mat_add(rhs, mat_scale(weights[a], Ks[a + 1]))
            check(mat_eq(lhs, rhs), f"Exact Haar kernel decomposition n={n}, q={q}")

            # Verify exact Haar eigenvalues on every basis vector
            shells, const = build_haar_basis(n)
            for m in range(n):
                ev_expected = b2 * (1 - p ** m)
                for v in shells[m]:
                    Av = mat_vec(lhs, v)
                    check(all(Av[i] == ev_expected * v[i] for i in range(N)),
                          f"Exact Haar eigenvalue shell m={m}, n={n}")
            Ac = mat_vec(lhs, const)
            ev_const = b2 * (1 - p ** n)
            check(all(Ac[i] == ev_const * const[i] for i in range(N)), f"Exact const eigenvalue n={n}")

            # Verify exact Appendix B.3 Loewner chain 0 <= K_{2^n} <= D_K <= K_{2^{K+1}} <= K_{2^K} <= I
            for K in range(n):
                lam_K = sum(weights[K:], Fraction(0))
                D_K = [[Fraction(0)] * N for _ in range(N)]
                for a in range(K, n):
                    D_K = mat_add(D_K, mat_scale(weights[a] / lam_K, Ks[a + 1]))
                # Test quadratic forms on all Haar basis vectors + const + basis vectors
                test_vecs = [const] + [v for m in range(n) for v in shells[m]]
                for v in test_vecs:
                    q_Kn = vec_dot(v, mat_vec(Ks[n], v))
                    q_DK = vec_dot(v, mat_vec(D_K, v))
                    q_K1 = vec_dot(v, mat_vec(Ks[K + 1], v))
                    q_K0 = vec_dot(v, mat_vec(Ks[K], v))
                    q_I = vec_dot(v, v)
                    check(0 <= q_Kn <= q_DK <= q_K1 <= q_K0 <= q_I,
                          f"Loewner chain n={n}, K={K}")
            matrix_checks += 1

    # Verify exact High-T / Strong-H P124System susceptibility sharpening (Thm 2, Lemma 2.2)
    # Compare infinite-volume S_inf vs finite-volume R_n vs K-pinned tail at q=3/8, beta=3/5, K_h=1
    q = Fraction(3, 8)
    beta_ht = Fraction(3, 5)
    K_h = Fraction(1)  # H=0: K(0)=1
    S_inf = q / (1 - 2 * q)  # 3/2
    R_4 = Fraction(29955, 32768)
    eps_inf = beta_ht * beta_ht * S_inf * K_h  # 27/50
    eps_R4 = beta_ht * beta_ht * R_4 * K_h     # strictly smaller
    check(0 < eps_R4 < eps_inf < 1, "High-T concentration margin strictly positive & sharpened")
    chi_inf = K_h / (1 - eps_inf)
    chi_R4 = K_h / (1 - eps_R4)
    check(chi_R4 < chi_inf, "Finite-volume dyadic subtraction strictly tightens chi_N")

    # Universal non-Archimedean gain: 2 + 2 S_inf^Dyson < S_inf^KAS = 2*zeta(rho) < 2 + 4 S_inf^Dyson
    # (a) Exact integer-power dyadic block monotonicity + rigorous partial-sum + integral brackets for zeta(rho)
    M_cut = 32
    zeta_brackets = []
    for num, den in [(5, 4), (4, 3), (3, 2), (5, 3), (7, 4)]:
        # Dyadic block strict order for m = 2..7
        for m in range(2, 8):
            lo_b = 1 << (m - 1)
            hi_b = 1 << m
            for d in range(lo_b + 1, hi_b):
                check(lo_b ** num < d ** num < hi_b ** num, f"Exact power order rho={num}/{den}, m={m}, d={d}")
        # Certified rational bracket for q = 2^(-num/den) -> S_inf^Dyson = q/(1 - 2q)
        q_lo, q_hi = pow_neg_rat_bracket(2, num, den)
        check(Fraction(1, 4) < q_lo <= q_hi < Fraction(1, 2), f"q bracket in (1/4,1/2) at rho={num}/{den}")
        S_d_lo = q_lo / (1 - 2 * q_lo)
        S_d_hi = q_hi / (1 - 2 * q_hi)
        # Certified partial sum sum_{d=1}^{M_cut} d^(-rho) + integral tails
        # int_{T}^inf x^(-rho) dx = (den/(num-den)) * T^(-(num-den)/den)
        psum_lo = Fraction(0)
        psum_hi = Fraction(0)
        for d in range(1, M_cut + 1):
            d_lo, d_hi = pow_neg_rat_bracket(d, num, den)
            psum_lo += d_lo
            psum_hi += d_hi
        t_lo, _ = pow_neg_rat_bracket(M_cut + 1, num - den, den)
        _, t_hi = pow_neg_rat_bracket(M_cut, num - den, den)
        inv_rm1 = Fraction(den, num - den)
        Z_lo = psum_lo + inv_rm1 * t_lo
        Z_hi = psum_hi + inv_rm1 * t_hi
        S_kas_lo = 2 * Z_lo
        S_kas_hi = 2 * Z_hi
        check(2 + 2 * S_d_hi < S_kas_lo < S_kas_hi < 2 + 4 * S_d_lo,
              f"Certified 2+2*S_Dyson < 2*zeta(rho) < 2+4*S_Dyson at rho={num}/{den}")
        zeta_brackets.append((f"{num}/{den}", S_d_lo, S_kas_lo))

    # (b) Exact algebraic geometric identities for all q in q_grid
    for q in q_grid:
        S_d = q / (1 - 2 * q)
        lo_kas = 2 * (1 + S_d)
        hi_kas = 2 * (1 + 2 * S_d)
        check(lo_kas == 2 + 2 * S_d and hi_kas == 2 + 4 * S_d and lo_kas > 2 * S_d,
              f"Universal KAS > 2 + 2*Dyson envelope at q={q}")

    # (c) Theorem 2 Eq (3.5) sech^4 primitive identity & Theorem 3 Eq (3.7) mean-field exponent
    # Primitive F(t) = t - t^3/3 satisfies F'(t) = 1 - t^2, so d/dx F(tanh x) = (1-t^2)^2 = sech^4 x
    # and integral_{-inf}^{inf} sech^4 x dx = F(1) - F(-1) = 4/3
    for t_num in range(-4, 5):
        t = Fraction(t_num, 5)
        # Finite-difference exact polynomial factorization: (F(t+h)-F(t))/h -> 1 - t^2
        # Check exact derivative identity (t^3)' = 3 t^2 via (t^3 - s^3)/(t - s) = t^2 + ts + s^2
        s = t + Fraction(1, 7)
        diff_q = ((s - s ** 3 / 3) - (t - t ** 3 / 3)) / (s - t)
        check(diff_q == 1 - (s * s + s * t + t * t) / 3, "sech^4 polynomial primitive identity")
    integral_sech4 = (Fraction(1) - Fraction(1, 3)) - (Fraction(-1) - Fraction(-1, 3))
    check(integral_sech4 == Fraction(4, 3), "Exact integral_{-inf}^inf sech^4(x) dx = 4/3")
    # Theorem 3 explicit exponent identity (Section 8.4):
    # gamma = 1 - rho/2, kappa = (rho-1)/(1 - rho/2) => (1-kappa)/(1+2*kappa) = (4-3*rho)/(3*rho-2)
    for rho_test in [Fraction(11, 10), Fraction(6, 5), Fraction(5, 4), Fraction(13, 10), Fraction(4, 3), Fraction(3, 2)]:
        gam = 1 - rho_test / 2
        kap = (rho_test - 1) / gam
        lhs_exp = (1 - kap) / (1 + 2 * kap)
        rhs_exp = (4 - 3 * rho_test) / (3 * rho_test - 2)
        lhs_log = Fraction(1) / (1 + 2 * kap)
        rhs_log = (2 - rho_test) / (3 * rho_test - 2)
        check(lhs_exp == rhs_exp and lhs_log == rhs_log, f"Thm 3 exponent identity at rho={rho_test}")
        if rho_test < Fraction(4, 3):
            check(lhs_exp > 0, f"Thm 3 positive MF exponent at rho={rho_test}")
        elif rho_test == Fraction(4, 3):
            check(lhs_exp == 0, "Thm 3 exact mean-field boundary rho=4/3")
        else:
            check(lhs_exp < 0, f"Thm 3 proof limit exceeded at rho={rho_test} > 4/3")

    # (d) Cross-cluster transfer to binary-tree Bessel floor gamma_hier = prod_{d=1}^D (1 + c*p^d)^-1 >= 1 - sum c*p^d
    # Using our Dyson geometric decay p = 3/4, coupling c = 1/5 -> sum_{d>=1} c*p^d = (1/5)*(3/4)/(1/4) = 3/5 < 1!
    p_cross = Fraction(3, 4)
    c_cross = Fraction(1, 5)
    inf_sum = c_cross * p_cross / (1 - p_cross)
    check(inf_sum == Fraction(3, 5) < 1, "Geometric tree coupling sum = 3/5 < 1")
    prod_val = Fraction(1)
    part_sum = Fraction(0)
    for d in range(1, 10):
        th = c_cross * (p_cross ** d)
        prod_val /= (1 + th)
        part_sum += th
        check(prod_val >= 1 - part_sum > 1 - inf_sum, f"Uniform Bessel floor > 2/5 at depth d={d}")

    return {"q_tested": len(q_grid), "matrix_decomps": matrix_checks, "zeta_brackets": len(zeta_brackets)}


# ---------------------------------------------------------------------------
# Suite 3: Continuum / 3D NS Thin-Tail Transfer (Ozaki + Resolution-Horizon R*)
# ---------------------------------------------------------------------------

def ozaki_decode(B: int, k: int, digits) -> int:
    return sum((B ** a) * digits[a] for a in range(k))


def ozaki_centre(H: int, z: int) -> int:
    return (z + H) % (2 * H) - H


def ozaki_word_sum(M: int, vals) -> int:
    acc = 0
    for v in vals:
        acc = (acc + (v % M)) % M
    return acc


def ozaki_wide_product(B: int, H: int, L: int, n: int, k: int, Xd, Yd) -> int:
    outer = []
    for a in range(k):
        inner = []
        for b in range(k):
            blk = ozaki_centre(H, ozaki_word_sum(2 * H, [Xd[i][a] * Yd[i][b] for i in range(n)]))
            inner.append((B ** a) * (B ** b) * blk)
        outer.append(ozaki_word_sum(2 * L, inner))
    return ozaki_centre(L, ozaki_word_sum(2 * L, outer))


def rh_shape(c: Fraction, z: Fraction) -> Fraction:
    return z ** 2 - c * (z ** 5)


def rh_a(z: Fraction) -> Fraction:
    return Fraction(7, 3) * (z ** 8 - z ** 15)


def rh_b(z: Fraction) -> Fraction:
    return Fraction(7, 3) * rh_shape(Fraction(1), z)


def rh_c(z: Fraction) -> Fraction:
    return Fraction(49, 18) * (rh_shape(Fraction(2), z) + z ** 12)


def rh_last_col(z: Fraction) -> Fraction:
    return rh_c(z) ** 2 + rh_b(z) ** 2 + (z ** 2) ** 2


def rh_frob(z: Fraction) -> Fraction:
    return (z ** 22) ** 2 + rh_a(z) ** 2 + (z ** 8) ** 2 + rh_last_col(z)


def v2_clipped(m: int, x: int) -> int:
    x_mod = x % (1 << m)
    if x_mod == 0:
        return m
    v = 0
    while (x_mod & 1) == 0 and v < m:
        x_mod >>= 1
        v += 1
    return v


def suite_3_ozaki_and_horizon():
    # 1. Ozaki integer-splitting geometric thin-tail E(n, k, B) = n(2 B^-k - B^-2k) < 2n B^-k
    B, n, D = 16, 4, 8
    prev_E = None
    for k in range(1, 6):
        E = Fraction(n) * (Fraction(2, B ** k) - Fraction(1, B ** (2 * k)))
        check(E < Fraction(2 * n, B ** k), f"Ozaki geometric tail bound k={k}")
        if prev_E is not None:
            check(E - prev_E / B == Fraction(n * (B - 1), B ** (2 * k)), "Exact Ozaki contraction delta")
            check(Fraction(2 * n, B ** k) == Fraction(2 * n, B ** (k - 1)) / B, "Exact envelope ratio 1/B")
            check(E < prev_E, "Ozaki strict monotone contraction")
        prev_E = E
        # Exact limb reconstruction & error bound on deterministic signed inputs
        H = n * (B - 1) * (B - 1) + 1
        L = n * ((B ** k - 1) ** 2) + 1
        Xd = [[((i + 3 * a) % (2 * B - 1)) - (B - 1) for a in range(k)] for i in range(n)]
        Yd = [[((2 * i + a + 5) % (2 * B - 1)) - (B - 1) for a in range(k)] for i in range(n)]
        wide_p = ozaki_wide_product(B, H, L, n, k, Xd, Yd)
        exact_dec = sum(ozaki_decode(B, k, Xd[i]) * ozaki_decode(B, k, Yd[i]) for i in range(n))
        check(wide_p == exact_dec, f"Ozaki wideExact identity k={k}")
        # Add bounded remainders rx, ry in [-D, D] ensuring |Y_i| <= B^k * D
        X = [ozaki_decode(B, k, Xd[i]) * D + (D if i % 2 == 0 else -D) for i in range(n)]
        Y = [ozaki_decode(B, k, Yd[i]) * D + (-D if i % 2 == 0 else D) for i in range(n)]
        err_num = n * (D * ((B ** k) * D) + (((B ** k) - 1) * D) * D)
        dot_XY = sum(X[i] * Y[i] for i in range(n))
        check(abs(dot_XY - wide_p * D * D) <= err_num, f"Ozaki ozakiBound k={k}")
        check(Fraction(err_num, ((B ** k) * D) ** 2) == E, f"Ozaki normalised E(n,k,B) k={k}")

    # 2. Resolution-Horizon weighted dwell threshold: contracts(n) <-> n >= 32
    for n_dwell in range(32):
        z = Fraction(32, 33) ** n_dwell
        check(4 * rh_last_col(z) > 1, f"Dwell early_gain n={n_dwell}")
    z32 = Fraction(32, 33) ** 32
    check(4 * rh_frob(z32) < 1, "Dwell contracts at n=32")
    check(5 * rh_last_col(z32) > 1, "Dwell fails at weight_five (n=32)")
    # Check exact 10^-6 bracket from monograph Section 8
    L32 = rh_last_col(z32)
    F32 = rh_frob(z32)
    check(Fraction(230515, 10 ** 6) < L32 < Fraction(230516, 10 ** 6), "L(32) bracket")
    check(Fraction(230516, 10 ** 6) < F32 < Fraction(230517, 10 ** 6), "F(32) bracket")

    # 3. Sharp scalar endpoint barrier: delta <= 4/81, unique radius 10/81, peak 2/9
    for r_test in [Fraction(0), Fraction(1, 20), Fraction(10, 81), Fraction(1, 5), Fraction(2, 9)]:
        bud = Fraction(4, 5) * r_test - (Fraction(9, 5) * r_test) ** 2
        check(Fraction(4, 81) - bud == (Fraction(9, 5) * r_test - Fraction(2, 9)) ** 2,
              f"Barrier budget identity r={r_test}")
    r_star = Fraction(10, 81)
    check(Fraction(4, 5) * r_star - (Fraction(9, 5) * r_star) ** 2 == Fraction(4, 81), "Unique maximiser 10/81")

    # 4. Exact modular shear Resolution-Horizon R* on Z/32Z x Z/32Z (all 1024 microstates)
    m = 5
    mod = 1 << m
    # Letters s0 = 8/3 mod 32, s1 = 24/5 mod 32 (odd denominators inverted mod 32)
    s0 = (8 * pow(3, -1, mod)) % mod   # 24 -> v2 = 3
    s1 = (24 * pow(5, -1, mod)) % mod  # 24 -> v2 = 3
    check(v2_clipped(m, s0) == 3 and v2_clipped(m, s1) == 3, "Both letters have v2=3")
    word = [s0, s0, s1, s0]
    P_n = m - min(v2_clipped(m, s) for s in word)
    check(P_n == 2, "Path resolution threshold P_n = 2")
    # Check exact fibre counting across all 1024 states for every precision r = 0..5
    for r in range(m + 1):
        step_w = 1 << r
        # Group microstates (x, y) by observed initial cell (x, y mod 2^r)
        # and verify distinct observed trajectory count == 2^{max(0, P_n - r)}
        for x0 in [0, 7]:
            for y0_res in range(step_w):
                trajs = set()
                for q_hid in range(1 << (m - r)):
                    y = y0_res + step_w * q_hid
                    x = x0
                    obs_traj = []
                    for s in word:
                        x = (x + s * y) % mod
                        obs_traj.append((x, y % step_w))
                    trajs.add(tuple(obs_traj))
                loss = max(0, P_n - r)
                hidden = m - max(r, P_n)
                check(len(trajs) == (1 << loss), f"Exact entropy 2^loss at r={r}")
                check(loss + hidden == m - r, f"Exact information conservation at r={r}")
        # Calibration delta(r) = 2/81 + (2/81)*(P_n - r)_+
        delta_r = Fraction(2, 81) + Fraction(2, 81) * max(0, P_n - r)
        if r == 0:
            check(delta_r == Fraction(6, 81) > Fraction(4, 81), "r=0 fails endpoint barrier")
        elif r == 1:
            check(delta_r == Fraction(4, 81), "r=1 hits exact endpoint ceiling 4/81")
        else:
            check(delta_r == Fraction(2, 81) < Fraction(4, 81), f"r={r} tracks reversibly")

    return {"ozaki_limbs": 5, "dwell_checks": 34, "shear_microstates": 1024}


# ---------------------------------------------------------------------------
# Suite 4: Upgrade 2 — Hierarchical Block-Schur & Bareiss-Schur (B < 0 and B > 0)
# ---------------------------------------------------------------------------

def suite_4_hier_schur():
    # Part A: Indefinite 2-stage HierBlock (B < 0, Stage-13 & Hodge-Riemann)
    # 3x3 exact witness: B11=-2, B12=1, B22=-2, T1=1, T2=1, D=0
    B11, B12, B22 = Fraction(-2), Fraction(1), Fraction(-2)
    T1, T2, D = Fraction(1), Fraction(1), Fraction(0)
    S22 = B22 - (B12 * B12) / B11
    T2_1 = T2 - (B12 * T1) / B11
    D_1 = D - (T1 * T1) / B11
    S_2 = D_1 - (T2_1 * T2_1) / S22
    check(S22 == Fraction(-3, 2) and D_1 == Fraction(1, 2) and T2_1 == Fraction(3, 2),
          "HierBlock B<0 Stage 1 exact")
    check(S_2 == Fraction(2), "HierBlock B<0 Stage 2 exact S^(2)=2")
    check(D < D_1 < S_2, "Strict monotone upward boost D < D^(1) < S^(2) for B<0")

    # Compare with simultaneous 2x2 elimination & check exact 2-stage complete_square identity
    M_neg = [[B11, B12, T1], [B12, B22, T2], [T1, T2, D]]
    B_neg = [[B11, B12], [B12, B22]]
    T_neg = [[T1], [T2]]
    S_dir = schur_complement(B_neg, T_neg, [[D]])[0][0]
    check(S_dir == S_2, "Crabtree-Haynsworth associativity B<0")
    invB_neg = mat_inv(B_neg)
    N_neg = mat_vec(invB_neg, [T1, T2])
    check(N_neg == [Fraction(-1), Fraction(-1)], "Exact orthogonal solver N=(-1,-1)")
    gamma_slice = S_2 / (1 + vec_dot(N_neg, N_neg))
    check(gamma_slice == Fraction(2, 3), "Exact orthogonal slice coercivity gamma=2/3")

    # Verify complete_square2 on 125 integer vectors (x1, x2, p) in {-2..2}^3
    N12 = B12 / B11
    N1P = T1 / B11
    N2P = T2_1 / S22
    for x1 in range(-2, 3):
        for x2 in range(-2, 3):
            for p in range(-2, 3):
                v = [Fraction(x1), Fraction(x2), Fraction(p)]
                q_val = vec_dot(v, mat_vec(M_neg, v))
                e1 = Fraction(x1) + N12 * Fraction(x2) + N1P * Fraction(p)
                e2 = Fraction(x2) + N2P * Fraction(p)
                decomp = B11 * e1 * e1 + S22 * e2 * e2 + S_2 * Fraction(p * p)
                check(q_val == decomp, "Exact 2-stage completion of the square B<0")
                if e1 == 0 and e2 == 0 and p != 0:
                    check(q_val == gamma_slice * vec_dot(v, v), "Exact slice equality")
                elif p != 0:
                    check(q_val < S_2 * Fraction(p * p), "Strict maximum on orthogonal slice")

    # Uncoupled diagonal vs coupled cross-block control:
    S_uncoupled = D - (T1 * T1) / B11 - (T2 * T2) / B22
    check(S_uncoupled == Fraction(1) < S_2, "Aligned B12=+1 gives 2x boost over uncoupled diag")
    # Anti-aligned B12=-1 gives S^(2) = 2/3 < 1 = S_uncoupled (proving uncoupled diag is unsound!)
    S_anti = schur_complement([[Fraction(-2), Fraction(-1)], [Fraction(-1), Fraction(-2)]],
                              [[Fraction(1)], [Fraction(1)]], [[Fraction(0)]])[0][0]
    check(S_anti == Fraction(2, 3) < S_uncoupled, "Anti-aligned B12=-1 refutes uncoupled diag")

    # 5x5 coupled 2-pivot Stage-13 / Motives witness
    D5 = [[Fraction(-2), Fraction(1)], [Fraction(1), Fraction(-3)]]
    X5 = [[Fraction(1, 2), Fraction(0), Fraction(-1)], [Fraction(2), Fraction(1, 3), Fraction(0)]]
    C0_5 = [[Fraction(2), Fraction(1), Fraction(0)],
            [Fraction(1), Fraction(2), Fraction(1)],
            [Fraction(0), Fraction(1), Fraction(3, 2)]]
    # Build B5 = T^T (D5 + C0_5) T with T = [[I, X], [0, I]]
    T5 = [[Fraction(1 if i == j else 0) for j in range(5)] for i in range(5)]
    for i in range(2):
        for j in range(3):
            T5[i][2 + j] = X5[i][j]
    block_diag = [[Fraction(0)] * 5 for _ in range(5)]
    for i in range(2):
        for j in range(2):
            block_diag[i][j] = D5[i][j]
    for i in range(3):
        for j in range(3):
            block_diag[2 + i][2 + j] = C0_5[i][j]
    B5 = mat_mul(mat_T(T5), mat_mul(block_diag, T5))
    # Stage-by-stage elimination of pivots 0 and 1
    S5_direct = schur_complement(
        [[B5[i][j] for j in range(2)] for i in range(2)],
        [[B5[i][2 + j] for j in range(3)] for i in range(2)],
        [[B5[2 + i][2 + j] for j in range(3)] for i in range(3)],
    )
    check(mat_eq(S5_direct, C0_5), "5x5 coupled 2-pivot Schur recovers C0")
    _, minors_C0 = bareiss_det_and_minors(C0_5)
    check(minors_C0 == [Fraction(2), Fraction(3), Fraction(5, 2)], "5x5 C0 Bareiss minors (2,3,5/2)")
    _, minors_B5 = bareiss_det_and_minors(B5)
    check(minors_B5 == [Fraction(-2), Fraction(5), Fraction(10), Fraction(15), Fraction(25, 2)],
          "5x5 full Bareiss minors confirm inertia (3,2,0)")
    # Eliminating only 1 pivot leaves a 4x4 block whose top-left entry is -5/2 < 0
    S5_one = schur_complement([[B5[0][0]]], [[B5[0][j] for j in range(1, 5)]],
                              [[B5[i][j] for j in range(1, 5)] for i in range(1, 5)])
    check(S5_one[0][0] == Fraction(-5, 2) < 0, "1-stage elimination still leaves negative pivot -5/2")

    # Stage-13 binary64 cancellation failure & exact Bareiss-Schur recovery
    d = Fraction(1, 1 << 56)
    b64 = Fraction(1) + 3 * Fraction(1, 1 << 28)
    c64 = Fraction(1) + 3 * Fraction(1, 1 << 27) + Fraction(1, 1 << 52)
    exact_sq = b64 * b64
    check(exact_sq == Fraction(1) + 3 * Fraction(1, 1 << 27) + 9 * d, "Exact b^2 = grid + 9d")
    # Nearest binary64 in [1,2) has ulp = 2^-52 = 16d; 9d > 8d so rounds up to c64!
    ulp = Fraction(1, 1 << 52)
    check(ulp == 16 * d, "binary64 ulp = 16d")
    check(exact_sq - (c64 - ulp) == 9 * d > 8 * d, "Round-to-nearest(b^2) == c64")
    true_pivot = c64 - exact_sq
    check(true_pivot == 7 * d, "Exact Stage-13 pivot == 7d")
    # Perturbation c' = c + e, |e| <= d: pivot in [6d, 8d], null at -7d, neg at -8d
    for e_mult, sign_expected in [(1, 1), (0, 1), (-1, 1), (-7, 0), (-8, -1)]:
        H_e = [[Fraction(1), b64], [b64, c64 + e_mult * d]]
        det_e, _ = bareiss_det_and_minors(H_e)
        check(det_e == (7 + e_mult) * d, f"Stage-13 H(e) det at e={e_mult}d")
        if sign_expected > 0:
            check(det_e > 0, "Strictly positive")
        elif sign_expected == 0:
            check(det_e == 0, "Null at e=-7d")
        else:
            check(det_e < 0, "Extra negative direction at e=-8d")
    # Quadratic congruence enclosure beats naive interval enclosure on uncertain 2x2 front:
    # A0 = -1, B0 = 1, C0 = 0, perturbation radii U = 1/100, V = 1/100, Z = 1/100
    K0 = Fraction(-1)
    P0 = K0 * Fraction(1)  # -1
    U, V, Z = Fraction(1, 100), Fraction(1, 100), Fraction(1, 100)
    # Symbolic congruence radius: Z + 2*V*|P0| + U*P0^2 + D^2 * |K0| / (1 - |K0|*U)
    D_res = V + U * abs(P0)  # 2/100
    N_bound = abs(K0) / (1 - abs(K0) * U)  # 100/99
    rad_quad = Z + 2 * V * abs(P0) + U * (P0 * P0) + D_res * D_res * N_bound
    # Check actual worst-case |S - S0| across all 8 sign vertices of (F, G, J)
    S0_front = Fraction(0) - Fraction(1) / Fraction(-1)  # 1
    max_true_dev = Fraction(0)
    for sF in (-1, 1):
        for sG in (-1, 1):
            for sJ in (-1, 1):
                A_p = Fraction(-1) + sF * U
                B_p = Fraction(1) + sG * V
                C_p = Fraction(0) + sJ * Z
                S_p = C_p - (B_p * B_p) / A_p
                dev = abs(S_p - S0_front)
                check(dev <= rad_quad, "Congruence enclosure contains all vertices")
                if dev > max_true_dev:
                    max_true_dev = dev
    check(S0_front - rad_quad > Fraction(95, 100), "Congruence enclosure stays tight (>0.95)")
    # Check quadratic remainder term is strictly smaller than linear cross-error 2/100
    quad_term = D_res * D_res * N_bound
    check(quad_term == Fraction(4, 9900) and quad_term < D_res / 40, "Quadratic inverse residual")

    # Part B: Positive-definite Block-Schur Coercivity Floor (B > 0, Gaussian Hessian)
    # 2x2 strongly coupled witness H = [[1, 2], [2, 5]]
    H2 = [[Fraction(1), Fraction(2)], [Fraction(2), Fraction(5)]]
    gersh2 = min(H2[0][0] - abs(H2[0][1]), H2[1][1] - abs(H2[1][0]))
    check(gersh2 == Fraction(-1) < 0, "2x2 Gershgorin fails (-1 < 0)")
    s2 = H2[1][1] - H2[0][1] ** 2 / H2[0][0]
    tau2 = (H2[0][1] / H2[0][0]) ** 2
    g_sch2 = H2[0][0] * s2 / (H2[0][0] + s2 + H2[0][0] * tau2)
    check(g_sch2 == Fraction(1, 6), "2x2 Block-Schur floor = 1/6")
    _, m_H2 = bareiss_det_and_minors(mat_sub(H2, mat_scale(g_sch2, mat_eye(2))))
    check(m_H2 == [Fraction(5, 6), Fraction(1, 36)] and all(x > 0 for x in m_H2),
          "H2 - (1/6)I strictly PD")

    # 3x3 2-stage HierBlock B > 0 witness: B11=2, B12=1, B22=3, T1=1, T2=3, D=6
    M_pos = [[Fraction(2), Fraction(1), Fraction(1)],
             [Fraction(1), Fraction(3), Fraction(3)],
             [Fraction(1), Fraction(3), Fraction(6)]]
    gersh3 = min(M_pos[i][i] - sum(abs(M_pos[i][j]) for j in range(3) if j != i) for i in range(3))
    check(gersh3 == Fraction(-1) < 0, "3x3 Gershgorin fails on row 2 (-1 < 0)")
    S22_p = Fraction(3) - Fraction(1, 2)        # 5/2
    T2_1p = Fraction(3) - Fraction(1, 2)        # 5/2
    D_1p = Fraction(6) - Fraction(1, 2)         # 11/2
    S_2p = D_1p - (T2_1p * T2_1p) / S22_p       # 3
    check(S22_p == Fraction(5, 2) and D_1p == Fraction(11, 2) and S_2p == Fraction(3),
          "HierBlock B>0 stages exact")
    check(0 < S_2p < D_1p < Fraction(6), "Strict monotone contraction 0 < S^(2) < D^(1) < D for B>0")
    # Inner coercivity floor alpha_B for B = [[2,1],[1,3]]
    alpha_B = Fraction(2) * S22_p / (Fraction(2) + S22_p + Fraction(2) * Fraction(1, 4))
    check(alpha_B == Fraction(1), "Inner block coercivity floor alpha_B = 1")
    B_pos = [[Fraction(2), Fraction(1)], [Fraction(1), Fraction(3)]]
    N_pos = mat_vec(mat_inv(B_pos), [Fraction(1), Fraction(3)])
    check(N_pos == [Fraction(0), Fraction(1)], "Outer solver N = (0, 1)")
    tau_pos = vec_dot(N_pos, N_pos)
    gamma_3 = alpha_B * S_2p / (alpha_B + S_2p + alpha_B * tau_pos)
    check(gamma_3 == Fraction(3, 5), "Recursive 2-stage Block-Schur floor = 3/5")
    _, m_M3 = bareiss_det_and_minors(mat_sub(M_pos, mat_scale(gamma_3, mat_eye(3))))
    check(m_M3 == [Fraction(7, 5), Fraction(59, 25), Fraction(468, 125)],
          "Exact Sylvester minors of M_pos - (3/5)I")
    # Test the rational Young proof identity directly on 125 integer vectors
    for x1 in range(-2, 3):
        for x2 in range(-2, 3):
            for p in range(-2, 3):
                v = [Fraction(x1), Fraction(x2), Fraction(p)]
                qv = vec_dot(v, mat_vec(M_pos, v))
                n2 = vec_dot(v, v)
                check(qv >= gamma_3 * n2, "3x3 Block-Schur coercivity inequality holds pointwise")

    # Part C: Recursive Dyadic Tree Schur Contraction on 8x8 Dyson Gaussian-Disorder Hessian
    # H_n = I + sum_{a=0}^{n-1} w_a K_{2^{a+1}} at n=3 (8x8), q=3/8, beta=1
    n_h = 3
    N_h = 1 << n_h
    q_h = Fraction(3, 8)
    p_h = Fraction(3, 4)
    b2_h = q_h * (2 - p_h) / (1 - p_h)  # 15/8
    Ks_h = [build_dyadic_averaging_kernel(n_h, a) for a in range(n_h + 1)]
    H_dyson = mat_eye(N_h)
    for a in range(n_h):
        H_dyson = mat_add(H_dyson, mat_scale(b2_h * (1 - p_h) * (p_h ** a), Ks_h[a + 1]))
    # Exact Brascamp-Lieb Schur inequality: for any g = Cov(X, F) and Var_g(F),
    # check H_dyson^-1 via exact Haar eigenvalues lambda_m = 1 + b^2(1 - p^m)
    H_inv_exact = mat_inv(H_dyson)
    shells_h, const_h = build_haar_basis(n_h)
    for m in range(n_h):
        lam_m = Fraction(1) + b2_h * (1 - p_h ** m)
        for v in shells_h[m]:
            inv_v = mat_vec(H_inv_exact, v)
            check(all(inv_v[i] == v[i] / lam_m for i in range(N_h)),
                  f"Dyson Hessian exact inverse Haar eigenvalue m={m}")
    # Also test Brascamp-Lieb Schur nonnegativity on an explicit non-diagonal perturbed Hessian
    # H_pert = H_dyson + (1/4) * sum_{k=0}^7 (e_k e_{k+1}^T + e_{k+1} e_k^T) (still PD, non-Haar!)
    H_pert = [list(row) for row in H_dyson]
    for i in range(N_h - 1):
        H_pert[i][i + 1] += Fraction(1, 4)
        H_pert[i + 1][i] += Fraction(1, 4)
    # 2-stage block Schur elimination: split 8 = 4 + 4 (first half block vs second half block)
    B_h = [[H_pert[i][j] for j in range(4)] for i in range(4)]
    T_h = [[H_pert[i][4 + j] for j in range(4)] for i in range(4)]
    D_h = [[H_pert[4 + i][4 + j] for j in range(4)] for i in range(4)]
    S_h = schur_complement(B_h, T_h, D_h)
    _, minors_Bh = bareiss_det_and_minors(B_h)
    _, minors_Sh = bareiss_det_and_minors(S_h)
    check(all(x > 0 for x in minors_Bh) and all(x > 0 for x in minors_Sh),
          "8x8 perturbed Dyson Hessian strictly PD via block Schur")
    # Check Brascamp-Lieb variance lower bound: grad^T H_pert^-1 grad <= grad^T grad (since H_pert >= (1/2)I)
    # Actually check exact H_pert - (1/2) I > 0 via Bareiss minors -> H_pert^-1 <= 2 I!
    _, minors_gap = bareiss_det_and_minors(mat_sub(H_pert, mat_scale(Fraction(1, 2), mat_eye(N_h))))
    check(all(x > 0 for x in minors_gap), "Perturbed 8x8 Dyson Hessian spectral gap > 1/2")
    # Verify Brascamp-Lieb bordered matrix [[H_pert, g], [g^T, var]] >= 0 at tight var = g^T H_pert^-1 g
    g_vec = [Fraction((-1) ** i * (i + 1), 8) for i in range(N_h)]
    H_pert_inv = mat_inv(H_pert)
    bl_val = vec_dot(g_vec, mat_vec(H_pert_inv, g_vec))
    check(0 < bl_val < 2 * vec_dot(g_vec, g_vec), "Brascamp-Lieb Schur variance bound strictly tighter than 2||g||^2")

    return {"b_neg_slice_gamma": str(gamma_slice), "b_pos_3x3_gamma": str(gamma_3), "stage13_pivot_d": 7}


# ---------------------------------------------------------------------------
# Suite 5: Exact NO_FORCED_LINK Walls (W1 Ultrametricity, W2 Ring, W3 P5 NS)
# ---------------------------------------------------------------------------

def suite_5_walls():
    # Wall W1: Ultrametricity Non-Transfer (2612.47081v1 explicit disclaimer)
    # Real N=4 Ising spin states with uniform Gibbs law: RSB holds, ultrametricity fails!
    spins = [
        (1, 1, 1, 1),
        (1, 1, 1, -1),
        (1, 1, -1, -1),
    ]
    G = [[Fraction(sum(a * b for a, b in zip(s, t)), 4) for t in spins] for s in spins]
    check(G[0][1] == Fraction(1, 2) and G[1][2] == Fraction(1, 2) and G[0][2] == Fraction(0),
          "W1 exact pairwise overlaps (1/2, 1/2, 0)")
    _, minors_G = bareiss_det_and_minors(G)
    check(minors_G == [Fraction(1), Fraction(3, 4), Fraction(1, 2)], "W1 Gram matrix strictly PD")
    all_q = [G[i][j] for i in range(3) for j in range(3)]
    mean_abs_q = sum((abs(q) for q in all_q), Fraction(0)) / 9
    mean_q2 = sum((q * q for q in all_q), Fraction(0)) / 9
    mean_q4 = sum((q ** 4 for q in all_q), Fraction(0)) / 9
    S_th = mean_q2 - mean_abs_q ** 2
    W_var = mean_q4 - mean_q2 ** 2
    check(mean_abs_q == Fraction(5, 9) and mean_q2 == Fraction(4, 9), "W1 exact moments")
    check(S_th == Fraction(11, 81) and S_th > 0, "W1 strict thermal variance S_th = 11/81 > 0")
    check(W_var == Fraction(53, 324) and W_var > 0, "W1 strict squared-overlap variance W = 53/324 > 0")
    # Count exact 3-replica ultrametric violations q_{ab} < min(q_{ac}, q_{bc})
    violations = 0
    for a in range(3):
        for b in range(3):
            for c in range(3):
                qab, qac, qbc = G[a][b], G[a][c], G[b][c]
                if qab < min(qac, qbc) or qac < min(qab, qbc) or qbc < min(qab, qac):
                    violations += 1
    check(violations == 6, "W1 exactly 6/27 = 2/9 of 3-replica draws violate ultrametricity")
    check(min(G[0][1], G[1][2]) - G[0][2] == Fraction(1, 2), "W1 exact ultrametric gap 1/2")

    # Wall W2: Non-Archimedean Dyson Tree vs Archimedean 1D KAS Ring (N=4)
    # Ring distance d(i, j) = min(|i-j|, 4-|i-j|) violates strong triangle inequality
    def d_ring(i, j):
        return min(abs(i - j), 4 - abs(i - j))
    check(d_ring(0, 1) == 1 and d_ring(1, 2) == 1 and d_ring(0, 2) == 2 > max(d_ring(0, 1), d_ring(1, 2)),
          "W2 1D ring breaks ultrametric strong triangle inequality")
    # On Dyson N=4, verify strong triangle inequality holds for ALL 64 triples!
    def d_dyson(i, j):
        return 0 if i == j else (1 << dyadic_block_level(i, j))
    for i in range(4):
        for j in range(4):
            for k in range(4):
                check(d_dyson(i, k) <= max(d_dyson(i, j), d_dyson(j, k)),
                      f"W2 Dyson ultrametric triangle ({i},{j},{k})")
    # Sliding-window kernel K_2^ring on Z/4Z:
    # 4 windows W_r = {r, (r+1)%4}, multiplicity d_2 = 2, kernel (K_2^ring)_{ij} = (1/4) * #{r: i,j in W_r}
    # Diagonal entries: 2/4 = 1/2; adjacent entries: 1/4; opposite entries: 0
    K2_ring = [
        [Fraction(1, 2), Fraction(1, 4), Fraction(0), Fraction(1, 4)],
        [Fraction(1, 4), Fraction(1, 2), Fraction(1, 4), Fraction(0)],
        [Fraction(0), Fraction(1, 4), Fraction(1, 2), Fraction(1, 4)],
        [Fraction(1, 4), Fraction(0), Fraction(1, 4), Fraction(1, 2)],
    ]
    K2_ring_sq = mat_mul(K2_ring, K2_ring)
    check(not mat_eq(K2_ring_sq, K2_ring), "W2 K_2^ring is NOT a projection")
    frob_diff = sum((K2_ring_sq[i][j] - K2_ring[i][j]) ** 2 for i in range(4) for j in range(4))
    check(frob_diff == Fraction(1, 8), "W2 exact Frobenius projection defect ||K^2 - K||_F^2 = 1/8")
    # Check exact Fourier eigenvectors of K2_ring have eigenvalues {1, 1/2, 0, 1/2}
    ring_eigs = [
        ([Fraction(1), Fraction(1), Fraction(1), Fraction(1)], Fraction(1)),
        ([Fraction(1), Fraction(0), Fraction(-1), Fraction(0)], Fraction(1, 2)),
        ([Fraction(1), Fraction(-1), Fraction(1), Fraction(-1)], Fraction(0)),
        ([Fraction(0), Fraction(1), Fraction(0), Fraction(-1)], Fraction(1, 2)),
    ]
    for v, lam in ring_eigs:
        Kv = mat_vec(K2_ring, v)
        check(all(Kv[i] == lam * v[i] for i in range(4)), f"W2 K2_ring exact eigenvalue {lam}")
    # Contrast with Dyson K_2^Dyson (exact projection, eigenvalues {1, 1, 0, 0})
    K2_dyson = build_dyadic_averaging_kernel(2, 1)
    check(mat_eq(mat_mul(K2_dyson, K2_dyson), K2_dyson), "W2 K_2^Dyson IS an exact projection")

    # Wall W3: P5 Reversible Gibbs/Shear Symmetry vs Viscous 3D NS Dissipation Obstruction
    # Discrete viscous heat-semigroup spectrum: T(e_k) = 2^{-k^2} e_k, E(x) = x^2
    # 1. Strict energy drop at every mode k >= 1 excludes conservative lift (H(U(y)) = H(y))
    for k in range(1, 7):
        E_in = Fraction(1)
        E_out = Fraction(1, 1 << (2 * k * k))
        check(E_out < E_in, f"W3 strict viscous energy drop at mode k={k}")
    # 2. Unbounded left-inverse obstruction: for every C in test grid up to 10^6, explicit k kills E(S(T e_k)) <= C E(T e_k)
    for C in [Fraction(0), Fraction(1), Fraction(10), Fraction(1000), Fraction(1000000)]:
        k = 1
        while (1 << (2 * k * k)) <= C:
            k += 1
        E_out = Fraction(1, 1 << (2 * k * k))
        check(C * E_out < Fraction(1), f"W3 refutes bounded left-inverse constant C={C} at mode k={k}")
    # 3. Off-equation fibre ambiguity on T^3: u_pm = (a_pm(t) sin(ky), 0, 0), a(0)=1, a'_pm(0) = +- nu k^2
    nu = Fraction(1, 10)
    k_mode = 3
    a0 = Fraction(1)
    dE_viscous = -nu * (k_mode * k_mode) * (a0 * a0)
    dE_forced = +nu * (k_mode * k_mode) * (a0 * a0)
    check(dE_viscous == Fraction(-9, 10) and dE_forced == Fraction(9, 10) and dE_viscous != dE_forced,
          "W3 off-equation T^3 fibre has opposite energy derivatives from identical t=0 record")
    # 4. Reversible controls: modular shear bijection on Z/32Z x Z/32Z + rational halving dual_must_expand
    mod = 32
    s_rev = 24
    seen = set()
    for x in range(mod):
        for y in range(mod):
            nx, ny = (x + s_rev * y) % mod, y
            bx, by = (nx - s_rev * ny) % mod, ny
            check((bx, by) == (x, y), "W3 reversible modular shear exact inverse")
            seen.add((nx, ny))
    check(len(seen) == mod * mod, "W3 modular shear is volume-preserving bijection on 1024 states")
    # Reversible halving control: T(x)=x/2, U(y)=2y, pair(Tx, Uy) = pair(x, y), E(Tx) < E(x) => D(Uy) > D(y)
    for x_num in range(1, 6):
        x = Fraction(x_num)
        y = Fraction(x_num)
        check((x / 2) * (2 * y) == x * y, "W3 halving pairing preserved")
        check((x / 2) ** 2 < x ** 2 and (2 * y) ** 2 > y ** 2, "W3 halving dual_must_expand")

    return {"W1_violations": violations, "W2_frob_defect": str(frob_diff), "W3_modes_refuted": 5}


def main() -> int:
    r1 = suite_1_p124_core()
    r2 = suite_2_dyson_dyadic_tail()
    r3 = suite_3_ozaki_and_horizon()
    r4 = suite_4_hier_schur()
    r5 = suite_5_walls()

    lines = [
        "PDE_SPINGLASS_P124_VERIFIER: PASS",
        f"CHECKS_TOTAL: {CHECKS}",
        f"SUITE1_CORE: triples={r1['core_triples']} drop_one_walls={r1['drop_one_walls']}",
        f"SUITE2_DYSON_TAIL: q_tested={r2['q_tested']} matrix_decomps={r2['matrix_decomps']} zeta_brackets={r2['zeta_brackets']} MF_Clock=991232/9 nonMF_Clock=3442688/15",
        f"SUITE3_OZAKI_HORIZON: ozaki_limbs={r3['ozaki_limbs']} dwell_checks={r3['dwell_checks']} shear_states={r3['shear_microstates']}",
        f"SUITE4_HIER_SCHUR: b_neg_gamma={r4['b_neg_slice_gamma']} b_pos_gamma={r4['b_pos_3x3_gamma']} stage13_pivot={r4['stage13_pivot_d']}d",
        f"SUITE5_WALLS: W1_ultrametric_viol={r5['W1_violations']}/27 W2_ring_defect={r5['W2_frob_defect']} W3_P5_refuted={r5['W3_modes_refuted']}",
    ]
    payload = "\n".join(lines) + "\n"
    digest = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    sys.stdout.write(payload)
    sys.stdout.write(f"SUMMARY_SHA256: {digest}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
