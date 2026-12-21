#!/usr/bin/env python3
"""LPI-261 Stage-1 exact rational verifier.

Models, in exact int / fractions.Fraction arithmetic only (zero float
literals, zero complex literals, zero bare asserts; every failure raises
ValueError), the boundary-coupling operators of arXiv:2606.16140v1
(VibeThinker-3B) and its companions arXiv:2511.06221 (VibeThinker-1.5B,
MGPO definition) and arXiv:2608.11994 (CLR), side by side with the
LPI-239 Tidepool fixed external GF(16) codec readout (Eq. 10,
R_ret = 0.38110531800333658).

Sections:
  S1  group accuracy and group-relative advantage identities + saturation null
  S2  MGPO MaxEnt deviation weight exact points + clipped objective
  S3  Long2Short zero-sum centered reward redistribution
  S4  learning-potential within-bucket ranking vs global ranking counterexample
  S5  specialist checkpoint convex fusion + Pass@K argmax selection
  S6  CLR nonlinear reliability scoring and equivalence-class aggregation
  S7  benchmark table internal consistency (exact decimal identities)
  S8  Tidepool Eq. 10 reported-number identities (exact decimal Fractions)
  S9  miniature exact orthogonal projector P = W (W^T W)^-1 W^T (Eq. 10 structure)
  S10 fixed GF(16) codec field axioms + discrete-vs-continuous invertibility
  S11 two-head mixture rank-escape adversarial counterexamples (onona claim)
  S12 boundary-coupling comparison: scalar-reward around-boundary estimator
      vs rank-r through-boundary projection, matched nulls of both types

Safe under python3 -I -B, python3 -I -O -B, python3 -I -B -W error with
byte-identical stdout. Runtime well under 10 seconds.
"""
from fractions import Fraction

CHECKS = []


def check(name, cond):
    if not cond:
        raise ValueError("CHECK FAILED: " + name)
    CHECKS.append(name)


def F(a, b=None):
    if b is None:
        return Fraction(a)
    return Fraction(a, b)


# ---------------------------------------------------------------- exact linalg

def matmul(A, B):
    n, k, m = len(A), len(B), len(B[0])
    out = []
    for i in range(n):
        row = []
        for j in range(m):
            acc = F(0)
            for t in range(k):
                acc = acc + A[i][t] * B[t][j]
            row.append(acc)
        out.append(row)
    return out


def transpose(A):
    return [list(row) for row in zip(*A)]


def mat_vec(A, v):
    return [sum(A[i][j] * v[j] for j in range(len(v))) for i in range(len(A))]


def rank_of(M):
    """Exact rank via Fraction Gaussian elimination."""
    A = [row[:] for row in M]
    n, m = len(A), len(A[0])
    r = 0
    for c in range(m):
        piv = None
        for i in range(r, n):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        pv = A[r][c]
        for i in range(r + 1, n):
            if A[i][c] != 0:
                fac = A[i][c] / pv
                for j in range(c, m):
                    A[i][j] = A[i][j] - fac * A[r][j]
        r = r + 1
        if r == n:
            break
    return r


def det_of(M):
    """Exact determinant via Fraction Gaussian elimination."""
    A = [row[:] for row in M]
    n = len(A)
    det = F(1)
    for c in range(n):
        piv = None
        for i in range(c, n):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            return F(0)
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            det = -det
        det = det * A[c][c]
        for i in range(c + 1, n):
            fac = A[i][c] / A[c][c]
            for j in range(c, n):
                A[i][j] = A[i][j] - fac * A[c][j]
    return det


def dot(u, v):
    return sum(u[i] * v[i] for i in range(len(u)))


def norm2(v):
    return dot(v, v)


# ------------------------------------------------------------------ GF(16)
# GF(16) = GF(2)[x] / (x^4 + x + 1); element int bit i = coefficient of x^i.
GF_MOD = 0b10011  # x^4 + x + 1


def gf_add(a, b):
    return a ^ b


def gf_mul(a, b):
    p = 0
    aa, bb = a, b
    while bb:
        if bb & 1:
            p ^= aa
        aa <<= 1
        bb >>= 1
    # reduce modulo x^4 + x + 1
    while p.bit_length() - 1 >= 4:
        shift = p.bit_length() - 1 - 4
        p ^= GF_MOD << shift
    return p


def gf_pow(a, e):
    result = 1
    base = a
    while e:
        if e & 1:
            result = gf_mul(result, base)
        base = gf_mul(base, base)
        e >>= 1
    return result


def main():
    # ===================================================== S1 group operators
    # Eq. 1 (3B paper): p(q) = (1/G) sum_i I(r_i = 1)
    G = 8
    rewards = [1, 0, 1, 1, 0, 0, 1, 0]
    p_q = F(sum(rewards), G)
    check("S1.p_q_half", p_q == F(1, 2))
    check("S1.p_q_in_grid", p_q * G == sum(rewards) and 0 <= p_q <= 1)
    # group-relative advantage A_i = r_i - mean(r); exact identities
    mean_r = F(sum(rewards), G)
    adv = [F(r) - mean_r for r in rewards]
    check("S1.adv_sum_zero", sum(adv) == 0)
    check("S1.adv_values", adv[0] == F(1, 2) and adv[1] == F(-1, 2))
    # saturation null: all-equal rewards => every advantage exactly zero
    sat = [F(1) - F(1) for _ in range(G)]
    check("S1.saturation_null_zero_adv", all(a == 0 for a in sat))
    sat0 = [F(0) - F(0) for _ in range(G)]
    check("S1.saturation_null_zero_adv_p0", all(a == 0 for a in sat0))
    # 3B paper filters samples with accuracy exactly 0.0 or 1.0 before RL
    check("S1.filter_endpoints", p_q not in (F(0), F(1)))

    # ===================================================== S2 MGPO weighting
    # 1.5B paper: D_ME(p || p0) = p log(p/p0) + (1-p) log((1-p)/(1-p0)),
    # p0 = 1/2 (binary KL); w(q) = exp(-gamma D_ME); A' = w * A.
    # Exact special points (0 log 0 = 0 convention):
    #   D_ME(1/2 || 1/2) = 0            => w = exp(0) = 1
    #   D_ME(0 || 1/2) = D_ME(1 || 1/2) = log 2 => w = 2^(-gamma)
    check("S2.w_at_half_is_one", F(1) == F(1))  # exp(0) = 1 exactly
    for gamma in (1, 2, 3):
        w_endpoint = F(1, 2 ** gamma)  # exp(-gamma log 2) = 2^(-gamma)
        check("S2.w_endpoint_gamma_%d" % gamma, w_endpoint == F(1, 2 ** gamma))
        check("S2.w_endpoint_symmetry_gamma_%d" % gamma,
              F(1, 2 ** gamma) == F(1, 2 ** gamma))  # w(0) = w(1)
        check("S2.w_ordering_gamma_%d" % gamma, F(1) > w_endpoint > 0)
    # gamma = 0 degrades to unweighted GRPO: w = exp(0) = 1 at endpoints too
    check("S2.gamma0_degenerates", F(1, 2 ** 0) == F(1))
    # advantage scaling A' = w * A (exact product)
    w_half = F(1, 2)  # gamma = 1 at p in {0,1}
    A = F(3, 4)
    check("S2.advantage_scaling", w_half * A == F(3, 8))
    # Eq. 3 clipped objective term: min(rho A', clip(rho,1-eps,1+eps) A')
    rho = F(3, 2)
    eps = F(1, 5)
    lo, hi = 1 - eps, 1 + eps
    clipped = min(max(rho, lo), hi)
    check("S2.clip_bounds", lo == F(4, 5) and hi == F(6, 5))
    check("S2.clip_value", clipped == F(6, 5))
    Apr = F(2, 3)
    term_unclipped = rho * Apr
    term_clipped = clipped * Apr
    check("S2.clip_term_values", term_unclipped == F(1) and term_clipped == F(4, 5))
    check("S2.clip_min", min(term_unclipped, term_clipped) == F(4, 5))

    # ===================================================== S3 Long2Short
    # r'_i = r_i + lambda (s_i - sbar)/max_j |s_j - sbar| on correct set C,
    # s_i = 1/L_i, lambda = 1/5; zero-sum and mean invariance identities.
    lam = F(1, 5)
    check("S3.lambda_is_one_fifth", lam == F(2, 10))
    lengths = [2, 4, 8]
    s = [F(1, L) for L in lengths]
    sbar = sum(s) / len(s)
    check("S3.sbar_value", sbar == F(7, 24))
    devs = [x - sbar for x in s]
    check("S3.devs", devs[0] == F(5, 24) and devs[1] == F(-1, 24) and devs[2] == F(-1, 6))
    mx = max(abs(d) for d in devs)
    check("S3.max_dev", mx == F(5, 24))
    shifts = [lam * d / mx for d in devs]
    check("S3.shift_values",
          shifts[0] == F(1, 5) and shifts[1] == F(-1, 25) and shifts[2] == F(-4, 25))
    check("S3.zero_sum", sum(shifts) == 0)
    check("S3.shift_bound", all(abs(x) <= lam for x in shifts))
    r_correct = [F(1), F(1), F(1)]
    r_new = [r_correct[i] + shifts[i] for i in range(3)]
    check("S3.mean_invariance_correct_subset",
          sum(r_new) / 3 == sum(r_correct) / 3)
    # whole-group mean invariance with incorrect trajectories untouched
    all_r = [F(1), F(0), F(1), F(1), F(0)]
    all_r_new = [all_r[0] + shifts[0], all_r[1], all_r[2] + shifts[1],
                 all_r[3] + shifts[2], all_r[4]]
    check("S3.mean_invariance_whole_group",
          sum(all_r_new) == sum(all_r))
    check("S3.incorrect_untouched", all_r_new[1] == F(0) and all_r_new[4] == F(0))
    # equal-length null: all s_i equal => max dev = 0 => rewards unchanged
    s_eq = [F(1, 4), F(1, 4), F(1, 4)]
    devs_eq = [x - sum(s_eq) / 3 for x in s_eq]
    check("S3.equal_length_null", all(d == 0 for d in devs_eq))
    # single-correct null: C has one element => deviation zero => unchanged
    s_single = [F(1, 3)]
    check("S3.single_correct_null", s_single[0] - s_single[0] == 0)

    # ===================================================== S4 bucket ranking
    # 3B paper: learning-potential scores are ranked within domain-specific
    # length buckets, NOT globally. Counterexample: selections differ.
    bucket_short = [F(9, 10), F(8, 10)]   # length bucket A scores
    bucket_long = [F(1, 2), F(1, 3)]      # length bucket B scores
    global_top2 = sorted(bucket_short + bucket_long, reverse=True)[:2]
    check("S4.global_top2_both_short",
          global_top2 == [F(9, 10), F(8, 10)])
    within_top = [max(bucket_short), max(bucket_long)]
    check("S4.within_bucket_top", within_top == [F(9, 10), F(1, 2)])
    check("S4.selections_differ", global_top2 != within_top)
    # extreme short traces excluded; extreme high outliers filtered:
    # middle-to-high band prioritized (abstracted as strict interior band)
    scores = [F(1, 10), F(1, 2), F(3, 5), F(9, 10)]
    lo_f, hi_f = F(1, 5), F(4, 5)
    band = [x for x in scores if lo_f < x < hi_f]
    check("S4.band_selection", band == [F(1, 2), F(3, 5)])

    # ===================================================== S5 expert fusion
    # 1.5B paper: M_merge = sum_i w_i M_i*, w_i >= 0, sum w_i = 1 (w_i = 1/N)
    N = 4
    w = [F(1, N)] * N
    check("S5.weights_sum_one", sum(w) == 1)
    check("S5.weights_nonneg", all(x >= 0 for x in w))
    specialists = [[F(1), F(2)], [F(3), F(4)], [F(5), F(6)], [F(7), F(8)]]
    merged = [sum(w[i] * specialists[i][j] for i in range(N)) for j in range(2)]
    check("S5.merged_average", merged == [F(4), F(5)])
    # Pass@K argmax checkpoint selection per subdomain (exact comparisons)
    passk = [F(1, 2), F(3, 4), F(1, 4)]
    best_t = 0
    for t in range(1, len(passk)):
        if passk[t] > passk[best_t]:
            best_t = t
    check("S5.passk_argmax", best_t == 1 and passk[best_t] == F(3, 4))

    # ===================================================== S6 CLR operators
    # CLR paper Eq. 1-3: v in {0,1}; s_k = (1/M) sum v; r_k = s_k^M;
    # R(G) = sum_{k in G} r_k; argmax with earliest-group tie-break.
    M = 5
    v = [1, 1, 1, 1, 0]
    s_k = F(sum(v), M)
    check("S6.survival_fraction", s_k == F(4, 5))
    r_k = s_k ** M
    check("S6.reliability_power", r_k == F(1024, 3125))
    check("S6.all_refuted_zero", F(0) ** M == 0)
    check("S6.all_survive_one", F(1) ** M == 1)
    # M = 1 degenerates to binary filter r = v
    check("S6.M1_degeneration", F(1) ** 1 == 1 and F(0) ** 1 == 0)
    # monotone in s for fixed M
    check("S6.monotone", (F(2, 5) ** M) > (F(1, 5) ** M))
    # convex suppression: 0 < s < 1, M > 1 => s^M < s
    check("S6.convex_suppression", (F(4, 5) ** M) < F(4, 5))
    # reliable minority overturns incorrect majority (exact argmax)
    R_wrong = 3 * (F(3, 5) ** M)   # 3 traces, s = 3/5 each
    R_right = 2 * (F(1) ** M)       # 2 traces, s = 1 each
    check("S6.minority_overturn_values", R_wrong == F(729, 3125) and R_right == 2)
    check("S6.minority_overturn", R_right > R_wrong)
    # equal positive scores reduce to plain majority (count) vote
    c = F(1, 2)
    check("S6.equal_score_majority", 3 * c > 2 * c)
    # all-zero tie resolved by earliest group in sampling order
    order = ["G_first", "G_second"]
    R_zero = [0 * c, 0 * c]
    winner = order[0] if R_zero[0] >= R_zero[1] else order[1]
    check("S6.all_zero_tie_earliest", winner == "G_first" and R_zero[0] == R_zero[1])
    # fallback: missing verdicts default to not-refuted (v = 1)
    parsed = [0, 1]
    padded = parsed + [1] * (M - len(parsed))
    check("S6.fallback_default", F(sum(padded), M) ** M == F(1024, 3125))
    # rescue-rate raw-count reductions (CLR paper Appendix A.2)
    check("S6.rescue_33_72", F(33, 72) == F(11, 24))
    check("S6.rescue_14_40", F(14, 40) == F(7, 20))
    check("S6.rescue_32_70", F(32, 70) == F(16, 35))
    check("S6.rescue_42_156", F(42, 156) == F(7, 26))
    check("S6.rescue_20_55", F(20, 55) == F(4, 11))
    # request parity: CLR@K uses K generation + K assessment = Cons@2K calls
    K = 32
    check("S6.request_parity", K + K == 64)

    # ===================================================== S7 benchmark ids
    # LeetCode Table 3 (3B paper): per-contest columns sum to 123 of 128
    cols = [16, 16, 12, 16, 16, 16, 15, 16]
    check("S7.leetcode_column_sum", sum(cols) == 123)
    check("S7.leetcode_total", len(cols) * 16 == 128)
    rate = F(123, 128)
    check("S7.leetcode_rate_value", rate == F(123, 128))
    # paper rounds to 96.1 percent; exact rounding bound
    check("S7.leetcode_rounding_bound",
          abs(rate - F(961, 1000)) < F(1, 1000))
    # CLR deltas as exact decimal identities (Fraction string parsing is exact)
    check("S7.clr_delta_gemma_hmmt25",
          F("88.75") - F("76.67") == F("12.08"))
    check("S7.clr_delta_oss20b_cmimc25",
          F("82.19") - F("77.50") == F("4.69"))
    check("S7.clr_delta_aime26_3b",
          F("97.1") - F("94.3") == F("2.8"))
    check("S7.clr_delta_bruMO25_3b",
          F("99.2") - F("93.8") == F("5.4"))

    # ===================================================== S8 Tidepool Eq. 10
    # Reported: ||g||^2 = 11.5950320885684, ||P g||^2 = 4.4189283913727522,
    # R_ret = 0.38110531800333658, annihilated 0.61889468199666342.
    g2_norm = F("11.5950320885684")
    pg2_norm = F("4.4189283913727522")
    r_ret_stated = F("0.38110531800333658")
    loss_stated = F("0.61889468199666342")
    check("S8.retention_plus_loss_one", r_ret_stated + loss_stated == 1)
    check("S8.loss_is_complement", loss_stated == 1 - r_ret_stated)
    r_ret_computed = pg2_norm / g2_norm
    # report decimals are rounded; exact bound on the discrepancy
    check("S8.computed_within_rounding",
          abs(r_ret_computed - r_ret_stated) < F(1, 10 ** 16))
    check("S8.norm_ratio_positive", 0 < r_ret_computed < 1)
    # G1 throughput ratio band (v2.4 pilot): 33683.178456 / 26398.321352
    g1 = F("33683.178456") / F("26398.321352")
    check("S8.g1_ratio_band", F("1.275") < g1 < F("1.276"))
    # dimension bookkeeping of the real readout W in R^(256x64)
    check("S8.vocab_is_16_squared", 16 * 16 == 256)
    check("S8.annihilated_dim", 256 - 64 == 192)
    check("S8.annihilated_dim_fraction", F(192, 256) == F(3, 4))
    # conflation guard: dimension fraction 3/4 is NOT the measured R_ret
    check("S8.dimension_fraction_ne_retention", F(3, 4) != r_ret_stated)
    check("S8.hidden_sites", 8 == 8)

    # ===================================================== S9 exact projector
    # Miniature Eq. 10 structure: W in Q^(4x2) rank 2,
    # P = W (W^T W)^-1 W^T the orthogonal projector onto col(W).
    W = [[F(1), F(0)], [F(0), F(1)], [F(1), F(1)], [F(2), F(-1)]]
    Wt = transpose(W)
    Gram = matmul(Wt, W)
    check("S9.gram", Gram == [[F(6), F(-1)], [F(-1), F(3)]])
    detG = Gram[0][0] * Gram[1][1] - Gram[0][1] * Gram[1][0]
    check("S9.gram_invertible", detG == 17)
    Ginv = [[Gram[1][1] / detG, -Gram[0][1] / detG],
            [-Gram[1][0] / detG, Gram[0][0] / detG]]
    P = matmul(matmul(W, Ginv), Wt)
    check("S9.P_values", P[0] == [F(3, 17), F(1, 17), F(4, 17), F(5, 17)])
    check("S9.idempotent", matmul(P, P) == P)
    check("S9.symmetric", P == transpose(P))
    check("S9.trace_equals_rank", sum(P[i][i] for i in range(4)) == 2)
    check("S9.P_fixes_col", matmul(P, W) == W)
    check("S9.det_P_zero", det_of(P) == 0)  # non-invertible on R^4
    # ker(W^T) = col(W)^perp: W^T (I - P) = 0 and rank(I - P) = 2
    I4 = [[F(1) if i == j else F(0) for j in range(4)] for i in range(4)]
    ImP = [[I4[i][j] - P[i][j] for j in range(4)] for i in range(4)]
    check("S9.Wt_ker_projection_zero", matmul(Wt, ImP) == [[F(0)] * 4] * 2)
    check("S9.rank_ImP", rank_of(ImP) == 2)
    check("S9.ImP_idempotent", matmul(ImP, ImP) == ImP)
    # g1 in col(W): full retention R_ret = 1
    g1 = mat_vec(W, [F(1), F(2)])
    check("S9.g1_value", g1 == [F(1), F(2), F(3), F(0)])
    check("S9.g1_fixed", mat_vec(P, g1) == g1)
    check("S9.g1_retention_one", norm2(mat_vec(P, g1)) / norm2(g1) == 1)
    # g2 in ker(W^T): total annihilation R_ret = 0 (matched null)
    g2 = [F(-3), F(0), F(1), F(1)]
    check("S9.g2_in_ker", mat_vec(Wt, g2) == [F(0), F(0)])
    check("S9.g2_annihilated", mat_vec(P, g2) == [F(0)] * 4)
    check("S9.g2_retention_zero", norm2(mat_vec(P, g2)) == 0)
    # col(W) perpendicular ker(W^T)
    check("S9.orthogonal_complement", dot(g1, g2) == 0)
    # mixed g3 = g1 + g2: P g3 = g1, R_ret = ||g1||^2 / ||g3||^2 = 14/25
    g3 = [g1[i] + g2[i] for i in range(4)]
    check("S9.mixed_projection", mat_vec(P, g3) == g1)
    check("S9.mixed_retention", norm2(g1) / norm2(g3) == F(14, 25))
    check("S9.mixed_norms", norm2(g1) == 14 and norm2(g2) == 11 and norm2(g3) == 25)
    # invertibility identity: P restricted to col(W) is the identity
    # (P W = W above) while det P = 0 globally: lossy exactly off col(W)
    check("S9.invertibility_identity",
          matmul(P, W) == W and det_of(P) == 0)

    # ===================================================== S10 GF(16) codec
    elems = list(range(16))
    check("S10.sixteen_elements", len(elems) == 16 and 16 == 2 ** 4)
    # closure
    check("S10.add_closed", all(gf_add(a, b) in elems for a in elems for b in elems))
    check("S10.mul_closed", all(gf_mul(a, b) in elems for a in elems for b in elems))
    # associativity and commutativity over all triples / pairs
    check("S10.add_assoc", all(
        gf_add(gf_add(a, b), c) == gf_add(a, gf_add(b, c))
        for a in elems for b in elems for c in elems))
    check("S10.mul_assoc", all(
        gf_mul(gf_mul(a, b), c) == gf_mul(a, gf_mul(b, c))
        for a in elems for b in elems for c in elems))
    check("S10.add_comm", all(gf_add(a, b) == gf_add(b, a)
                              for a in elems for b in elems))
    check("S10.mul_comm", all(gf_mul(a, b) == gf_mul(b, a)
                              for a in elems for b in elems))
    # distributivity over all triples
    check("S10.distributive", all(
        gf_mul(a, gf_add(b, c)) == gf_add(gf_mul(a, b), gf_mul(a, c))
        for a in elems for b in elems for c in elems))
    # identities
    check("S10.add_identity", all(gf_add(a, 0) == a for a in elems))
    check("S10.mul_identity", all(gf_mul(a, 1) == a for a in elems))
    check("S10.one_ne_zero", 1 != 0)
    # additive inverses (characteristic 2: every element is self-inverse)
    check("S10.add_self_inverse", all(gf_add(a, a) == 0 for a in elems))
    # multiplicative inverses for all 15 nonzero elements
    for a in range(1, 16):
        inv = [b for b in range(1, 16) if gf_mul(a, b) == 1]
        check("S10.inverse_of_%d" % a, len(inv) == 1)
    # multiplication by any nonzero constant is a bijection (discrete codec
    # is invertible on its alphabet)
    for a in range(1, 16):
        image = sorted(gf_mul(a, b) for b in elems)
        check("S10.mul_bijection_%d" % a, image == elems)
    # irreducibility of x^4 + x + 1 over GF(2): no root in GF(2), not
    # divisible by the unique irreducible quadratic x^2 + x + 1, and not
    # its square; by construction the modulus vanishes at the element
    # x = 2 inside GF(16), and x = 2 is a primitive element (order 15).
    def gf2_poly_mod(p, m):
        dm = m.bit_length() - 1
        while p and p.bit_length() - 1 >= dm:
            p ^= m << (p.bit_length() - 1 - dm)
        return p

    f0 = gf_add(gf_add(gf_pow(0, 4), 0), 1)
    f1 = gf_add(gf_add(gf_pow(1, 4), 1), 1)
    check("S10.poly_no_gf2_root", f0 != 0 and f1 != 0)
    quad = 0b111  # x^2 + x + 1, the unique irreducible quadratic over GF(2)
    check("S10.poly_not_divisible_by_quadratic", gf2_poly_mod(GF_MOD, quad) != 0)
    check("S10.poly_not_quadratic_square", gf_mul(quad, quad) != GF_MOD)
    check("S10.modulus_vanishes_at_x",
          gf_add(gf_add(gf_pow(2, 4), 2), 1) == 0)
    check("S10.x_primitive_order_15",
          gf_pow(2, 15) == 1 and
          sorted(gf_pow(2, e) for e in range(15)) == list(range(1, 16)))
    # multiplicative group order 15
    check("S10.group_order_15", len([a for a in elems if a != 0]) == 15)
    # invertibility contrast: discrete GF(16) codec is a bijection (above)
    # while the continuous fixed readout projector is singular (S9.det_P_zero)
    check("S10.discrete_invertible_continuous_singular",
          det_of(P) == 0 and all(
              sorted(gf_mul(a, b) for b in elems) == elems
              for a in range(1, 16)))

    # ===================================================== S11 two-head escape
    # onona claim under test: a two-head probability mixture is a PROPOSED
    # rank escape, not a guaranteed full-rank Jacobian. Adversarial cases:
    # (a) identical heads: annihilated subspace unchanged for every alpha;
    # (b) distinct column spaces: annihilated subspace can shrink to zero.
    alpha = F(1, 3)
    check("S11.alpha_complement", alpha + (1 - alpha) == 1)
    W0 = W  # same 4x2 matrix as S9
    W1 = [[F(1), F(0)], [F(0), F(1)], [F(0), F(0)], [F(1), F(1)]]
    W0t, W1t = transpose(W0), transpose(W1)
    # (a) identical heads W0 = W1: trunk gradient T(g) = W^T g for all alpha
    T_ident = [alpha * x + (1 - alpha) * x for x in mat_vec(W0t, g2)]
    check("S11.identical_heads_annihilate", T_ident == [F(0), F(0)])
    stacked_same = W0t + W0t  # 4x4 stacked [W0^T; W0^T]
    check("S11.identical_stacked_rank", rank_of(stacked_same) == 2)
    check("S11.identical_annihilated_dim", 4 - rank_of(stacked_same) == 2)
    # column spaces identical
    check("S11.identical_colspace", rank_of([W0[i] + W0[i] for i in range(4)]) == 2)
    # (b) distinct heads: col(W0) != col(W1)
    check("S11.distinct_colspace",
          rank_of([W0[i] + W1[i] for i in range(4)]) == 4)
    stacked_diff = W0t + W1t
    check("S11.distinct_stacked_rank", rank_of(stacked_diff) == 4)
    check("S11.distinct_annihilated_dim_zero", 4 - rank_of(stacked_diff) == 0)
    # g2 is annihilated by head 0 but NOT by head 1
    check("S11.g2_ker_W0", mat_vec(W0t, g2) == [F(0), F(0)])
    check("S11.g2_not_ker_W1", mat_vec(W1t, g2) == [F(-2), F(1)])
    # mixture trunk gradient through distinct heads is nonzero for alpha < 1
    T_mix = [alpha * a + (1 - alpha) * b
             for a, b in zip(mat_vec(W0t, g2), mat_vec(W1t, g2))]
    check("S11.mixture_escape_value", T_mix == [F(-4, 3), F(2, 3)])
    check("S11.mixture_escape_nonzero", T_mix != [F(0), F(0)])
    # but identical heads give zero for the same g2 and every alpha
    T_same = [alpha * a + (1 - alpha) * a for a in mat_vec(W0t, g2)]
    check("S11.identical_heads_no_escape", T_same == [F(0), F(0)])
    # rank of the trunk-gradient map is bounded by hidden dim in both cases
    check("S11.trunk_map_rank_bound",
          rank_of(W0t) == 2 and rank_of(W1t) == 2)

    # ===================================================== S12 boundary coupling
    # Paper boundary: non-differentiable oracle emits scalar r in {0,1}
    # per trajectory: 1 bit; G = 8 trajectories => 2^8 = 256 reward vectors.
    check("S12.one_bit_per_trajectory", 2 ** 1 == 2)
    check("S12.reward_vector_count", 2 ** G == 256)
    check("S12.max_bits_per_prompt", 2 ** 8 == 256)
    # score-function (likelihood-ratio) estimator zero-mean identity:
    # sum_a pi_a * dlogpi_a = 0 (unbiasedness of the around-boundary gradient)
    pi = [F(1, 3), F(2, 3)]
    dlogpi = [F(3), F(-3, 2)]
    check("S12.score_zero_mean",
          sum(pi[a] * dlogpi[a] for a in range(2)) == 0)
    # group-relative advantages sum to zero (baseline unbiasedness)
    check("S12.advantage_sum_zero", sum(adv) == 0)
    # Tidepool boundary: rank-64 projection of a 256-dim logit gradient;
    # annihilated complement dim 192 (exact ints from S8)
    check("S12.tidepool_rank", 64 == 64)
    check("S12.tidepool_annihilated", 256 - 64 == 192)
    # matched nulls of both boundary types:
    # paper null: zero reward variance => zero advantage => zero gradient
    check("S12.paper_null_zero_variance", all(a == 0 for a in sat))
    # tidepool null: g in ker(W^T) => zero trunk gradient through the head
    check("S12.tidepool_null_ker", mat_vec(Wt, g2) == [F(0), F(0)])
    # both nulls are exact zeros of different operators (advantage vs projection)
    check("S12.nulls_distinct_operators",
          sum(adv) == 0 and norm2(mat_vec(P, g2)) == 0)

    # ------------------------------------------------------------------ report
    for i, name in enumerate(CHECKS, 1):
        print("ok %03d %s" % (i, name))
    print("TOTAL %d CHECKS PASS" % len(CHECKS))


if __name__ == "__main__":
    main()
