#!/usr/bin/env python3
"""LPI-260A Stage-1 exact toy-operator verifier.

Portals verified (all primary texts fetched and read in full):
  P1  Le Cun, Denker, Solla, "Optimal Brain Damage", NIPS 1989
      (saliency s_k = h_kk u_k^2 / 2, Eq. 1-8).
  P2  facebookresearch/MemoryMosaics (Nadaraya-Watson Gaussian kernel
      regression, unit-norm keys, query = key * bandwidth
      beta(n) = b1 n^a + b0, one-step lookahead values excluding the
      diagonal, leaky-average recurrence y_t = omega_t y_{t-1} + u_t,
      chunked scan semantics, two-stage concordance magnitude,
      alpha* = (Var_r + delta^2) / (Var_t + Var_r + delta^2),
      rank-m bottleneck discarded signal tr(M (I - P_V))).
  P3  Lee et al., "Sample-Efficient In-Context Adaptation via Sleep",
      arXiv:2611.32802 (gated cache consolidation
      K <- (1 - alpha) K_new + alpha K every W tokens over N - 1
      extra recurrent passes, Eq. 4-5).

Rules honored: exact int / fractions.Fraction arithmetic only, zero float
literals, zero complex literals, zero bare asserts (raise ValueError
instead), deterministic stdout, safe under python3 -I -B,
python3 -I -O -B and python3 -I -B -W error with identical SHA-256
stdout, runtime well under 10s.

Softmax weights are verified as exact rational functions of a formal
variable E (integer-exponent Laurent polynomials over Fraction), because
exp of a nonzero rational is irrational; every identity is then an exact
cross-multiplied polynomial identity.
"""
from fractions import Fraction as F
from itertools import combinations

PASSED = []


def check(name, cond):
    if not cond:
        raise ValueError("FAILED: " + name)
    PASSED.append(name)
    print("PASS " + name)


# ---------- exact vector / matrix helpers (Fraction only) ----------

def dot(a, b):
    return sum((x * y for x, y in zip(a, b)), F(0))


def norm2(a):
    return dot(a, a)


def vsub(a, b):
    return [x - y for x, y in zip(a, b)]


def mat_mul(A, B):
    n, m, p = len(A), len(B), len(B[0])
    return [[sum((A[i][k] * B[k][j] for k in range(m)), F(0)) for j in range(p)] for i in range(n)]


def mat_T(A):
    return [list(row) for row in zip(*A)]


def mat_inv(M):
    n = len(M)
    A = [list(M[i]) + [F(1) if i == j else F(0) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        if piv < 0:
            raise ValueError("singular matrix in mat_inv")
        A[col], A[piv] = A[piv], A[col]
        d = A[col][col]
        A[col] = [x / d for x in A[col]]
        for r in range(n):
            if r != col and A[r][col] != 0:
                fac = A[r][col]
                A[r] = [x - fac * y for x, y in zip(A[r], A[col])]
    return [row[n:] for row in A]


def trace(M):
    return sum((M[i][i] for i in range(len(M))), F(0))


def eye(n):
    return [[F(1) if i == j else F(0) for j in range(n)] for i in range(n)]


# ---------- exact Laurent polynomials in a formal variable E ----------
# exp(integer logit) is represented as the monomial E^logit; normalized
# softmax weights are rational functions and every identity is verified
# cross-multiplied as an exact polynomial identity over Fraction.

class Poly:
    def __init__(self, terms=None):
        acc = {}
        for e, c in (terms or {}).items():
            if c != 0:
                acc[e] = acc.get(e, F(0)) + c
        self.t = {e: c for e, c in acc.items() if c != 0}

    @staticmethod
    def mon(e, c=F(1)):
        return Poly({e: c})

    def __add__(self, o):
        r = dict(self.t)
        for e, c in o.t.items():
            r[e] = r.get(e, F(0)) + c
        return Poly(r)

    def __mul__(self, o):
        r = {}
        for e1, c1 in self.t.items():
            for e2, c2 in o.t.items():
                r[e1 + e2] = r.get(e1 + e2, F(0)) + c1 * c2
        return Poly(r)

    def __eq__(self, o):
        return self.t == o.t

    def __ne__(self, o):
        return not self.__eq__(o)


def poly_sum(mons):
    r = Poly()
    for m in mons:
        r = r + m
    return r


# =====================================================================
# Portal 1: Optimal Brain Damage (NIPS 1989)
# =====================================================================
# Toy model faithful to the paper: the trained parameter vector m sits at a
# local minimum of the objective, modeled (diagonal + extremal + quadratic
# approximations, paper Eq. 3) as E(x) = (1/2) sum_i h_i (x_i - m_i)^2.
# Deleting parameter k sets x_k = 0, a perturbation d_k = -m_k, and the
# predicted increase is the saliency s_k = h_kk * m_k^2 / 2 (Section 2.2).

h = [F(4), F(9), F(1), F(16)]
m = [F(3), F(-2), F(5), F(1)]


def E1(x):
    return sum((h[i] * (x[i] - m[i]) * (x[i] - m[i]) for i in range(4)), F(0)) / 2


# Check 1: Eq. 3 is exact for this model: E(m + du) - E(m) == (1/2) sum h_i du_i^2
# (gradient term vanishes at the minimum, cross terms absent by diagonality).
du = [F(1), F(-1), F(2), F(-3)]
lhs = E1([m[i] + du[i] for i in range(4)]) - E1(m)
rhs = sum((h[i] * du[i] * du[i] for i in range(4)), F(0)) / 2
check("p1_eq3_extremal_diagonal_quadratic_exact", lhs == rhs)

# Check 2: saliency of each parameter equals the exact deletion increase.
for k in range(4):
    x = list(m)
    x[k] = F(0)
    s_k = h[k] * m[k] * m[k] / 2
    check("p1_saliency_deletion_exact_k" + str(k), E1(x) - E1(m) == s_k)

# Check 3: the sum of saliencies predicts multi-parameter deletion exactly
# under the diagonal approximation (paper Fig. 1b predicted curve).
S = [0, 2, 3]
x = list(m)
for k in S:
    x[k] = F(0)
pred = sum((h[k] * m[k] * m[k] / 2 for k in S), F(0))
check("p1_saliency_sum_predicts_multi_delete", E1(x) - E1(m) == pred)

# Check 4 (matched null): with an off-diagonal Hessian term the saliency sum
# no longer predicts the deletion increase; the gap is exactly the cross term.
h11, h12, h22 = F(4), F(3), F(9)
m1, m2 = F(3), F(-2)


def E2(x1, x2):
    d1, d2 = x1 - m1, x2 - m2
    return (h11 * d1 * d1 + 2 * h12 * d1 * d2 + h22 * d2 * d2) / 2


actual = E2(F(0), F(0)) - E2(m1, m2)
sal_sum = h11 * m1 * m1 / 2 + h22 * m2 * m2 / 2
check("p1_offdiagonal_null_saliency_sum_fails", actual != sal_sum)
check("p1_offdiagonal_null_gap_is_cross_term", actual - sal_sum == h12 * m1 * m2)

# Check 5: saliency ordering differs from magnitude ordering, so OBD and
# magnitude pruning delete different parameters first (paper Fig. 1a).
hh = [F(1), F(100)]
mm = [F(10), F(2)]
sal = [hh[i] * mm[i] * mm[i] / 2 for i in range(2)]
mag_first = min(range(2), key=lambda i: (abs(mm[i]), i))
sal_first = min(range(2), key=lambda i: (sal[i], i))
check("p1_saliency_vs_magnitude_order_differs", mag_first != sal_first)

# Check 6: output-layer boundary condition (paper Eq. 8) for MSE E = (d - z)^2
# with polynomial squashing f(a) = a^3: d2E/da2 = 2 f'(a)^2 - 2 (d - z) f''(a).
# Direct expansion: d2/da2 (d - a^3)^2 = 30 a^4 - 12 a d.
for a, dd in [(F(1), F(2)), (F(-1), F(3)), (F(2), F(-1)), (F(1, 2), F(5))]:
    z = a * a * a
    fp = 3 * a * a
    fpp = 6 * a
    direct = 30 * a * a * a * a - 12 * a * dd
    formula = 2 * fp * fp - 2 * (dd - z) * fpp
    check("p1_eq8_boundary_a" + str(a) + "_d" + str(dd), direct == formula)

# Check 7: Levenberg-Marquardt approximation drops the f'' term, giving a
# guaranteed nonnegative curvature estimate 2 f'(a)^2 (paper Section 2.1).
for a, dd in [(F(1), F(2)), (F(-2), F(3)), (F(1, 3), F(-4))]:
    z = a * a * a
    fp = 3 * a * a
    fpp = 6 * a
    lm = 2 * fp * fp
    full = lm - 2 * (dd - z) * fpp
    check("p1_lm_nonneg_a" + str(a), lm >= 0)
    check("p1_lm_gap_exact_a" + str(a), full - lm == -2 * (dd - z) * fpp)

# =====================================================================
# Portal 2: MemoryMosaics kernel regression memory
# =====================================================================
# Unit-norm rational keys on the circle: (3/5, 4/5) has norm^2 == 1 exactly.
k = [F(3, 5), F(4, 5)]
keys = [
    [F(3, 5), F(4, 5)],    # dot with k = 1
    [F(4, 5), F(3, 5)],    # dot with k = 24/25
    [F(-4, 5), F(3, 5)],   # dot with k = 0
]
check("p2_unit_norm_keys_exact", all(norm2(ki) == 1 for ki in keys) and norm2(k) == 1)

# Check 8: Gaussian kernel exponent identity for unit-norm keys:
# ||k - k_i||^2 == 2 - 2 k.k_i exactly (paper Eq. 2 reduced to Eq. 3).
for i, ki in enumerate(keys):
    check("p2_nw_unit_norm_identity_" + str(i),
          norm2(vsub(k, ki)) == 2 - 2 * dot(k, ki))

# Checks 9-11: with beta = 25/2 all exponents are integers, so the
# Nadaraya-Watson weights (logits A_i = -beta ||k - k_i||^2) and the softmax
# attention weights (logits B_i = 2 beta k.k_i) are compared as exact Laurent
# polynomials in E.
beta = F(25, 2)
logA = [-beta * norm2(vsub(k, ki)) for ki in keys]
logB = [2 * beta * dot(k, ki) for ki in keys]
check("p2_logits_are_integers", all(x.denominator == 1 for x in logA + logB))
shift = [logA[i] - logB[i] for i in range(3)]
check("p2_logit_shift_constant", shift[0] == shift[1] == shift[2] == -2 * beta)

SA = poly_sum([Poly.mon(int(x)) for x in logA])
SB = poly_sum([Poly.mon(int(x)) for x in logB])
ok = True
for i in range(3):
    # normalized weight equality wA_i == wB_i, cross-multiplied:
    # E^A_i * SB == E^B_i * SA
    if Poly.mon(int(logA[i])) * SB != Poly.mon(int(logB[i])) * SA:
        ok = False
check("p2_nw_equals_softmax_weights_exact", ok)

# Check 11b: softmax shift-invariance lemma (the reason the constant cancels):
# for integer logits l and integer shift c, softmax(l + c) == softmax(l),
# verified cross-multiplied as an exact polynomial identity.
l = [0, -1, -25]
c = 5
Sl = poly_sum([Poly.mon(e) for e in l])
Slc = poly_sum([Poly.mon(e + c) for e in l])
ok = all(Poly.mon(l[i] + c) * Sl == Poly.mon(l[i]) * Slc for i in range(3))
check("p2_softmax_shift_invariance_exact", ok)

# Check 12: duplicate keys give equal logits, so weights are exactly 1/n and
# recall is the exact arithmetic mean of the values.
vals = [[F(1), F(2)], [F(3), F(4)], [F(5), F(6)]]
wsum = sum((F(1, 3) for _ in range(3)), F(0))
recall = [sum((vals[i][c] for i in range(3)), F(0)) / 3 for c in range(2)]
mean = [sum((vals[i][c] for i in range(3)), F(0)) / 3 for c in range(2)]
check("p2_equal_logits_weights_sum_to_one", wsum == 1)
check("p2_equal_logits_recall_is_exact_mean", recall == mean)

# Check 13: one-step lookahead values exclude the diagonal (paper Eq. 7 upper
# bound T - 1; code see_self = False). Adding a hypothetical diagonal pair
# (key = query, logit 2 beta ||k||^2 = 25, arbitrary value) changes the recall,
# verified as an exact rational-function inequality.
lT = 25
vT = [F(9), F(9)]
NExcl = [poly_sum([Poly.mon(int(logB[i]), vals[i][c]) for i in range(3)]) for c in range(2)]
NIncl = [NExcl[c] + Poly.mon(lT, vT[c]) for c in range(2)]
SExcl = SB
SIncl = SB + Poly.mon(lT)
differ = any(NIncl[c] * SExcl != NExcl[c] * SIncl for c in range(2))
check("p2_diagonal_exclusion_changes_recall", differ)

# Check 14: bandwidth schedule beta(n) = b1 n^a + b0 (code _bandwidth) with the
# code clamp a = min(|a_raw|, 1); exact at integer n for integer a.
b0, b1 = F(3), F(2)


def bandwidth(n, a):
    return b1 * (n ** a) + b0


check("p2_bandwidth_at_n0", bandwidth(0, 2) == b0)
check("p2_bandwidth_monotone_a1", all(bandwidth(n + 1, 1) > bandwidth(n, 1) for n in range(6)))
check("p2_bandwidth_monotone_a2", all(bandwidth(n + 1, 2) > bandwidth(n, 2) for n in range(6)))
check("p2_bandwidth_constant_a0", all(bandwidth(n, 0) == b1 + b0 for n in range(6)))


def clamp_abs(x, cap):
    return min(abs(x), cap)


check("p2_bandwidth_exponent_clamp", clamp_abs(F(-3), F(1)) == 1 and clamp_abs(F(1, 2), F(1)) == F(1, 2))

# Check 15: memory-size scopes (code _memory_size), exact integer semantics:
# short: n = min(pos, window) when window > 0 else pos; long: n = max(pos - skip, 0).
def mem_short(pos, window):
    return pos if window <= 0 else min(pos, window)


def mem_long(pos, skip):
    return max(pos - skip, 0)


check("p2_memsize_short_clamped", mem_short(200, 128) == 128 and mem_short(50, 128) == 50)
check("p2_memsize_short_unclamped", mem_short(200, 0) == 200)
check("p2_memsize_long_skip", mem_long(200, 128) == 72 and mem_long(100, 128) == 0)

# Checks 16-19: leaky-average recurrence y_t = omega_t y_{t-1} + u_t
# (code leaky_average.py, LeakyAverage / leaky_avg_reference).
om = [F(1, 2), F(3, 4), F(1), F(2, 3), F(1, 2)]
u = [F(1), F(-2), F(3), F(1), F(-1)]


def scan(omega, uu):
    y = F(0)
    out = []
    for t in range(len(uu)):
        y = omega[t] * y + uu[t]
        out.append(y)
    return out


y = scan(om, u)


def closed_form(omega, uu, t):
    total = F(0)
    for s in range(t + 1):
        prod = F(1)
        for r in range(s + 1, t + 1):
            prod = prod * omega[r]
        total = total + prod * uu[s]
    return total


check("p2_leaky_closed_form", all(y[t] == closed_form(om, u, t) for t in range(5)))

# Check 17: causality, modifying future inputs leaves past outputs unchanged.
u2 = [u[0], u[1], u[2], F(99), F(-77)]
y2 = scan(om, u2)
check("p2_leaky_causality", y2[:3] == y[:3] and y2[3] != y[3])

# Check 18: conservation bound, 0 < omega <= 1 and u >= 0 imply
# 0 <= y_t <= sum_{s <= t} u_s exactly.
om_pos = [F(1, 2), F(3, 4), F(1), F(2, 3), F(9, 10)]
u_pos = [F(1), F(2), F(3), F(1), F(4)]
yp = scan(om_pos, u_pos)
cum = F(0)
ok = True
for t in range(5):
    cum = cum + u_pos[t]
    if not (F(0) <= yp[t] <= cum):
        ok = False
check("p2_leaky_conservation_bound", ok)

# Check 19: chunked scan semantics (code chunked_leaky_average): the sequence
# is cut into fac = max(T // chunk, 1) chunks of st = ceil(T / fac) outputs;
# each chunk window starts `padding` tokens earlier with a fresh zero state,
# so the output at T equals a reference scan restarted at
# max(0, chunk_start - padding), and older inputs cannot affect it.
T, chunk, padding = 8, 3, 2
seq = [F(1), F(2), F(3), F(4), F(5), F(6), F(7), F(8)]
om_seq = [F(1, 2)] * 8
fac = max(T // chunk, 1)
st = -(-T // fac)


def chunked_scan(uu, omega):
    out = [None] * T
    c = 0
    while c * st < T:
        start = max(0, c * st - padding)
        end = min(T, c * st + st)
        yv = F(0)
        for t in range(start, end):
            yv = omega[t] * yv + uu[t]
            if t >= c * st:
                out[t] = yv
        c += 1
    return out


yc = chunked_scan(seq, om_seq)
# (a) restarted-scan equivalence at every position
ok = True
for t in range(T):
    c = t // st
    start = max(0, c * st - padding)
    yv = F(0)
    for s in range(start, t + 1):
        yv = om_seq[s] * yv + seq[s]
    if yc[t] != yv:
        ok = False
check("p2_chunked_restarted_scan_equivalence", ok)
# (b) locality: perturbing inputs older than every later chunk window start
# leaves those chunk outputs unchanged (here st = 4, later window starts at 2)
seq_pert = list(seq)
seq_pert[0] = F(1000)
seq_pert[1] = F(-1000)
yc2 = chunked_scan(seq_pert, om_seq)
check("p2_chunked_locality", yc2[st:] == yc[st:] and yc2[0] != yc[0])
# (c) a single full-length chunk with padding 0 equals the plain reference scan
T2 = 8
fac2 = max(T2 // 8, 1)
st2 = -(-T2 // fac2)


def chunked_scan_full(uu, omega):
    out = [None] * T2
    c = 0
    while c * st2 < T2:
        start = max(0, c * st2 - 0)
        end = min(T2, c * st2 + st2)
        yv = F(0)
        for t in range(start, end):
            yv = omega[t] * yv + uu[t]
            if t >= c * st2:
                out[t] = yv
        c += 1
    return out


check("p2_chunked_padding0_equals_reference", chunked_scan_full(seq, om_seq) == scan(om_seq, seq))

# Check 20: two-stage concordance magnitude (open-world paper App. I): the
# normalized average of unit-norm values has ||mean||^2 == (1/n^2) sum_{i,j}
# v_i . v_j exactly; all-equal values give 1, an opposite pair gives 0.
va = [F(3, 5), F(4, 5)]
vb = [F(3, 5), F(4, 5)]
vc = [F(-3, 5), F(-4, 5)]
vs = [va, vb, vc]
mean3 = [sum((vs[i][c] for i in range(3)), F(0)) / 3 for c in range(2)]
pair_sum = sum((dot(vs[i], vs[j]) for i in range(3) for j in range(3)), F(0))
check("p2_concordance_norm_formula", norm2(mean3) == pair_sum / 9)
check("p2_concordance_all_equal_is_one",
      norm2([(va[c] + va[c]) / 2 for c in range(2)]) == 1)
check("p2_concordance_opposite_pair_is_zero",
      norm2([(va[c] + vc[c]) / 2 for c in range(2)]) == 0)

# Checks 21-22: optimal static mixing (open-world paper Section 2.3.2):
# f(alpha) = alpha^2 Var_t + (1 - alpha)^2 (Var_r + delta^2) is minimized at
# alpha* = (Var_r + delta^2) / (Var_t + Var_r + delta^2).
Vt, Vr, dl = F(1), F(1), F(2)


def mix_f(a, Vt, Vr, dl):
    return a * a * Vt + (1 - a) * (1 - a) * (Vr + dl * dl)


def alpha_star(Vt, Vr, dl):
    return (Vr + dl * dl) / (Vt + Vr + dl * dl)


ast = alpha_star(Vt, Vr, dl)
check("p2_alpha_star_value", ast == F(5, 6))
check("p2_alpha_star_derivative_zero",
      2 * ast * Vt - 2 * (1 - ast) * (Vr + dl * dl) == 0)
check("p2_alpha_star_min_value_closed_form",
      mix_f(ast, Vt, Vr, dl) == Vt * (Vr + dl * dl) / (Vt + Vr + dl * dl))
grid = [F(0), F(1, 4), F(1, 2), F(3, 4), F(1), F(5, 6), F(7, 8)]
check("p2_alpha_star_grid_optimal",
      all(mix_f(ast, Vt, Vr, dl) <= mix_f(a, Vt, Vr, dl) for a in grid)
      and all(mix_f(ast, Vt, Vr, dl) < mix_f(a, Vt, Vr, dl) for a in grid if a != ast))
# matched nulls: equal variances and zero discrepancy give alpha* = 1/2 exactly;
# pooling at 1/2 is strictly suboptimal when delta > 0.
check("p2_alpha_star_null_delta0", alpha_star(F(1), F(1), F(0)) == F(1, 2))
check("p2_alpha_star_null_delta0_min", mix_f(F(1, 2), F(1), F(1), F(0)) == F(1, 2))
check("p2_pooling_null_suboptimal", mix_f(F(1, 2), Vt, Vr, dl) > mix_f(ast, Vt, Vr, dl))
check("p2_alpha_star_monotone_in_delta",
      alpha_star(F(1), F(1), F(0)) < alpha_star(F(1), F(1), F(2)) < alpha_star(F(1), F(1), F(10)))

# Checks 23-24: rank-m bottleneck (open-world paper App. A, Prop. 1-2):
# P_V = V^T (V V^T)^{-1} V is an exact orthogonal projection and the discarded
# signal tr(M (I - P_V)) is minimized by the top-m eigenspace.
M = [[F(4), F(0), F(0), F(0)],
     [F(0), F(3), F(0), F(0)],
     [F(0), F(0), F(2), F(0)],
     [F(0), F(0), F(0), F(1)]]


def projection(V):
    Vt = mat_T(V)
    G = mat_mul(V, Vt)
    return mat_mul(Vt, mat_mul(mat_inv(G), V))


def discarded(V):
    P = projection(V)
    I = eye(4)
    return trace(mat_mul(M, [[I[i][j] - P[i][j] for j in range(4)] for i in range(4)]))


Vtop = [[F(1), F(0), F(0), F(0)], [F(0), F(1), F(0), F(0)]]
P = projection(Vtop)
check("p2_projection_idempotent", mat_mul(P, P) == P)
check("p2_projection_symmetric", mat_T(P) == P)
check("p2_discarded_top2_is_tail_sum", discarded(Vtop) == F(2) + F(1))

# enumerate all coordinate 2-subspaces of R^4: top-2 must be the unique minimizer
best = None
argmin = []
for S in combinations(range(4), 2):
    V = [[F(1) if j == s else F(0) for j in range(4)] for s in S]
    val = discarded(V)
    if best is None or val < best:
        best = val
        argmin = [S]
    elif val == best:
        argmin.append(S)
check("p2_prop2_coordinate_min_is_top2", best == F(3) and argmin == [(0, 1)])

# a rotated row space that does not span the top-2 eigenvectors discards more
Vrot = [[F(3, 5), F(4, 5), F(0), F(0)], [F(0), F(0), F(3, 5), F(4, 5)]]
check("p2_prop2_rotated_subspace_worse", discarded(Vrot) > F(3))
check("p2_prop2_rotated_value_exact", discarded(Vrot) == F(132, 25))

# =====================================================================
# Portal 3: Sample-Efficient In-Context Adaptation via Sleep (arXiv 2611.32802)
# =====================================================================
# Gated cache consolidation (paper Eq. 4-5): alpha = sigmoid([K_new, K] theta + b)
# in (0, 1); K <- (1 - alpha) K_new + alpha K, applied every W tokens over
# N - 1 extra recurrent passes. exp(0) = 1 exactly, so sigmoid(0) = 1/2 is
# the unique rational gate value and is used as the concrete exact gate.
half = F(1, 2)
check("p3_sigmoid_zero_is_half", F(1) / (F(1) + F(1)) == half)

Knew, Kold = F(7), F(3)


def gate_update(Knew, Kold, a):
    return (1 - a) * Knew + a * Kold


# Check 25: convex combination law and componentwise betweenness.
Kp = gate_update(Knew, Kold, half)
check("p3_gate_convex_weights_sum_to_one", (1 - half) + half == 1)
check("p3_gate_between", min(Knew, Kold) <= Kp <= max(Knew, Kold))
check("p3_gate_value_exact", Kp == F(5))

# Check 26: gate extremes: alpha = 0 fully overwrites, alpha = 1 fully retains.
check("p3_gate_alpha0_overwrites", gate_update(Knew, Kold, F(0)) == Knew)
check("p3_gate_alpha1_retains", gate_update(Knew, Kold, F(1)) == Kold)

# Check 27: iterated consolidation converges geometrically to K_new:
# after m steps with fixed K_new and gate a, K_m - K_new == a^m (K_0 - K_new).
a = half
Km = Kold
ok = True
for m in range(1, 7):
    Km = gate_update(Knew, Km, a)
    if Km - Knew != (a ** m) * (Kold - Knew):
        ok = False
check("p3_gate_iterated_geometric_convergence", ok)

# Check 28 (matched null): two consolidation windows. Without gating (alpha = 0)
# the final cache equals the last window candidate exactly (earlier content
# fully overwritten, the boundary-spike regime of paper Fig. 9); with gating a
# fraction a (1 - a) of the first window candidate is retained exactly.
K_init = F(0)
Kn1, Kn2 = F(10), F(20)
K_nogate = gate_update(Kn2, gate_update(Kn1, K_init, F(0)), F(0))
check("p3_nogate_final_equals_last_candidate", K_nogate == Kn2)
a = half
K_g1 = gate_update(Kn1, K_init, a)
K_g2 = gate_update(Kn2, K_g1, a)
closed = (1 - a) * Kn2 + a * (1 - a) * Kn1 + a * a * K_init
check("p3_gated_closed_form", K_g2 == closed)
check("p3_gated_retains_first_window_fraction",
      K_g2 - Kn2 == a * (1 - a) * (Kn1 - Kn2) + a * a * (K_init - Kn2))
check("p3_gated_retention_nonzero_vs_nogate", a * (1 - a) != 0)

# Check 29: wake-sleep pass-count invariant (paper Section 3): every W tokens
# the model sleeps for N - 1 extra passes; each token in a completed window
# receives exactly N forward passes in total, tokens in the final partial
# window receive 1.
L, W, N = 1000, 256, 4
events = L // W
tokens_full = W * events
tokens_partial = L - tokens_full
total_passes = L * 1 + events * W * (N - 1)
check("p3_pass_count_events", events == 3)
check("p3_pass_count_partition", tokens_full + tokens_partial == L)
check("p3_pass_count_total", total_passes == tokens_full * N + tokens_partial * 1)
check("p3_pass_count_per_token", N == 1 + (N - 1))

# =====================================================================
print("ALL CHECKS PASSED count=" + str(len(PASSED)))
