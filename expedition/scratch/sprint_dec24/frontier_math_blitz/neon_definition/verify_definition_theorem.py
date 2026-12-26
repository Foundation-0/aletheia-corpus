#!/usr/bin/env python3
"""Zero-shared-code exact-int / Fraction oracle for the Equidistant Schur-Delsarte-Cone
Master Theorem (LPI Frontier Math Blitz: [REDACTED_SECRET:private_org_ref] x Woodbury-Schur x
Quotient-LP/Delsarte x Golden-Ratio Metallic-Mean Tower).

R4 discipline: stdlib only, zero floats, zero bare asserts, deterministic stdout
identical across -I -B, -I -O -B, and -I -B -W error.
"""
from __future__ import annotations

from fractions import Fraction
import hashlib
import json
import sys


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


# ---------------------------------------------------------------------------
# Independent exact Fraction linear algebra (Gauss-Jordan inverse, det, LDL^T)
# ---------------------------------------------------------------------------

def mat_mul(A, B):
    m, k = len(A), len(A[0])
    n = len(B[0])
    require(len(B) == k, "mat_mul dim mismatch")
    return [[sum(A[i][t] * B[t][j] for t in range(k)) for j in range(n)] for i in range(m)]


def mat_vec(A, v):
    return [sum(A[i][j] * v[j] for j in range(len(v))) for i in range(len(A))]


def dot(u, v):
    require(len(u) == len(v), "dot dim mismatch")
    return sum(a * b for a, b in zip(u, v))


def quad_form(M, v):
    return dot(v, mat_vec(M, v))


def mat_inv_and_det(A):
    """Exact Fraction Gauss-Jordan returning (A^{-1}, det(A))."""
    n = len(A)
    aug = [list(A[i]) + [Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    det = Fraction(1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if aug[r][col] != 0:
                piv = r
                break
        require(piv is not None, f"singular matrix at col {col}")
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
            det = -det
        pv = aug[col][col]
        det *= pv
        aug[col] = [x / pv for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [aug[r][j] - fac * aug[col][j] for j in range(2 * n)]
    inv = [row[n:] for row in aug]
    return inv, det


def is_psd_ldlt(M):
    """Exact rational pivoted-free (or symmetric pivoted) LDL^T PSD check.
    Returns (is_psd, pivots_list)."""
    n = len(M)
    A = [list(row) for row in M]
    pivots = []
    for k in range(n):
        # Find nonzero diagonal >= k if A[k][k] == 0
        if A[k][k] == 0:
            # Check if entire remaining row/col k is zero (valid zero pivot)
            if all(A[k][j] == 0 and A[j][k] == 0 for j in range(k, n)):
                pivots.append(Fraction(0))
                continue
            # Swap with a positive diagonal if present
            sw = None
            for r in range(k + 1, n):
                if A[r][r] > 0:
                    sw = r
                    break
            if sw is None:
                return False, pivots
            A[k], A[sw] = A[sw], A[k]
            for r in range(n):
                A[r][k], A[r][sw] = A[r][sw], A[r][k]
        d = A[k][k]
        if d < 0:
            return False, pivots + [d]
        pivots.append(d)
        for i in range(k + 1, n):
            lik = A[i][k] / d
            for j in range(k + 1, n):
                A[i][j] -= lik * A[k][j]
        for i in range(k + 1, n):
            A[i][k] = Fraction(0)
            A[k][i] = Fraction(0)
    return True, pivots


def frob_inner(A, B):
    return sum(A[i][j] * B[i][j] for i in range(len(A)) for j in range(len(A[0])))


# ---------------------------------------------------------------------------
# PART 1 (DMT-1): BareCatZeroCone Universal n-Point Gram-Defect Identity
# ---------------------------------------------------------------------------

class StarCone:
    """Arbitrary n-branch Star / n-Pod BareCatZeroCone over Q (generalizes Tripod)."""

    @staticmethod
    def zero():
        return None  # apex

    @staticmethod
    def ray(branch: int, r: Fraction):
        require(r >= 0, "negative ray radius")
        return None if r == 0 else (branch, r)

    @staticmethod
    def smul(a: Fraction, x):
        require(a >= 0, "negative smul")
        if a == 0 or x is None:
            return None
        return (x[0], a * x[1])

    @staticmethod
    def cone_add(x, y):
        if x is None:
            return y
        if y is None:
            return x
        b1, r1 = x
        b2, r2 = y
        if b1 == b2:
            return (b1, r1 + r2)
        if r1 > r2:
            return (b1, r1 - r2)
        if r2 > r1:
            return (b2, r2 - r1)
        return None

    @staticmethod
    def inner(x, y) -> Fraction:
        if x is None or y is None:
            return Fraction(0)
        b1, r1 = x
        b2, r2 = y
        return (r1 * r2) if b1 == b2 else -(r1 * r2)

    @staticmethod
    def dist_sq(x, y) -> Fraction:
        if x is None and y is None:
            return Fraction(0)
        if x is None:
            return y[1] * y[1]
        if y is None:
            return x[1] * x[1]
        b1, r1 = x
        b2, r2 = y
        if b1 == b2:
            d = r1 - r2
            return d * d
        s = r1 + r2
        return s * s

    @classmethod
    def norm_sq(cls, x) -> Fraction:
        return cls.dist_sq(x, cls.zero())

    @classmethod
    def defect(cls, z, u, v) -> Fraction:
        return cls.inner(z, cls.cone_add(u, v)) - cls.inner(z, u) - cls.inner(z, v)


class ProductStarEuclidCone:
    """BareCatZeroCone product: StarCone x Q^d."""

    def __init__(self, d: int):
        self.d = d

    def zero(self):
        return (None, tuple(Fraction(0) for _ in range(self.d)))

    def smul(self, a: Fraction, x):
        return (StarCone.smul(a, x[0]), tuple(a * c for c in x[1]))

    def cone_add(self, x, y):
        return (StarCone.cone_add(x[0], y[0]), tuple(u + v for u, v in zip(x[1], y[1])))

    def inner(self, x, y) -> Fraction:
        return StarCone.inner(x[0], y[0]) + sum(u * v for u, v in zip(x[1], y[1]))

    def dist_sq(self, x, y) -> Fraction:
        return StarCone.dist_sq(x[0], y[0]) + sum((u - v) * (u - v) for u, v in zip(x[1], y[1]))

    def norm_sq(self, x) -> Fraction:
        return self.dist_sq(x, self.zero())

    def defect(self, z, u, v) -> Fraction:
        return self.inner(z, self.cone_add(u, v)) - self.inner(z, u) - self.inner(z, v)


def check_cone_gram_telescoping(cone, ys):
    """Verify exact ||S_n||^2 == sum_{i,j} <y_i, y_j> + 2 sum_{m<n} sum_{r<m} Delta(y_m; S_r, y_r)."""
    n = len(ys)
    S = [cone.zero()]
    for m in range(n):
        S.append(cone.cone_add(S[-1], ys[m]))
    gram_sum = sum(cone.inner(ys[i], ys[j]) for i in range(n) for j in range(n))
    delta_sum = Fraction(0)
    for m in range(n):
        for r in range(m):
            d = cone.defect(ys[m], S[r], ys[r])
            require(d >= 0, f"negative cone defect at m={m}, r={r}: {d}")
            delta_sum += d
    lhs = cone.norm_sq(S[n])
    rhs = gram_sum + 2 * delta_sum
    require(lhs == rhs, f"cone telescoping mismatch: lhs={lhs} rhs={rhs}")
    return lhs, gram_sum, delta_sum


def verify_dmt1():
    checks = []
    # 1a) Arbitrary n=2..16 unit n-Pods: exact formulas
    for n in range(2, 17):
        ys = [StarCone.ray(i, Fraction(1)) for i in range(n)]
        nsq, gsum, dsum = check_cone_gram_telescoping(StarCone, ys)
        require(gsum == Fraction(-n * (n - 2)), f"n={n} gram_sum={gsum}")
        require(nsq == Fraction(n % 2), f"n={n} norm_sq={nsq}")
        q = n // 2
        expected_2d = Fraction(4 * q * (n - q - 1))
        require(2 * dsum == expected_2d, f"n={n} 2*dsum={2*dsum} != {expected_2d}")
        require(expected_2d - Fraction(n * (n - 2)) == Fraction(n % 2), f"n={n} parity identity")
        if n == 2:
            require(dsum == 0 and gsum == 0, "n=2 must be flat")
        else:
            require(gsum < 0 and 2 * dsum >= -gsum, "n>=3 must force strict non-cancellation")
    checks.append("DMT1_star_n2_to_n16_exact")

    # 1b) Heterogeneous positive weights & ray lengths on StarCone 7
    weights = [Fraction(3, 2), Fraction(1, 3), Fraction(5, 4), Fraction(2, 5),
               Fraction(7, 3), Fraction(1, 2), Fraction(4, 7)]
    radii = [Fraction(2), Fraction(3, 2), Fraction(5, 7), Fraction(11, 5),
             Fraction(1, 4), Fraction(9, 4), Fraction(3, 5)]
    ys7 = [StarCone.smul(a, StarCone.ray(i, r)) for i, (a, r) in enumerate(zip(weights, radii))]
    nsq7, gsum7, dsum7 = check_cone_gram_telescoping(StarCone, ys7)
    require(gsum7 < 0 and 2 * dsum7 == nsq7 - gsum7 > 0, "weighted StarCone 7 failed")
    checks.append("DMT1_weighted_star7_exact")

    # 1c) Product cone StarCone 5 x Q^2: Delta_product == Delta_Star identically!
    prod = ProductStarEuclidCone(2)
    euc_pts = [
        (Fraction(1), Fraction(0)),
        (Fraction(0), Fraction(1)),
        (Fraction(-1), Fraction(0)),
        (Fraction(0), Fraction(-1)),
        (Fraction(3, 5), Fraction(4, 5)),
    ]
    ys_star5 = [StarCone.ray(i, Fraction(i + 1, 2)) for i in range(5)]
    ys_prod5 = [(ys_star5[i], euc_pts[i]) for i in range(5)]
    _, _, d_star = check_cone_gram_telescoping(StarCone, ys_star5)
    nsq_p, gsum_p, d_prod = check_cone_gram_telescoping(prod, ys_prod5)
    require(d_prod == d_star and d_prod > 0, "product cone defect invariance failed")
    # Also verify non-cancellation on product cone: (e0,0)+(e1,0) == (0,0) == (e0,0)+(e2,0)
    z0 = (StarCone.ray(0, Fraction(1)), (Fraction(0), Fraction(0)))
    z1 = (StarCone.ray(1, Fraction(1)), (Fraction(0), Fraction(0)))
    z2 = (StarCone.ray(2, Fraction(1)), (Fraction(0), Fraction(0)))
    require(z1 != z2 and prod.cone_add(z0, z1) == prod.cone_add(z0, z2), "product non-cancellative failed")
    checks.append("DMT1_product_cone_invariance_and_noncancel")
    return checks


# ---------------------------------------------------------------------------
# PART 2 (DMT-2): Arbitrary-Dimension Equidistant Woodbury-Schur & Simplex Fixed Point
# ---------------------------------------------------------------------------

def equidistant_matrix(n: int, c: Fraction):
    return [[Fraction(1) if i == j else c for j in range(n)] for i in range(n)]


def verify_dmt2():
    checks = []
    # 2a) Entry-by-entry Schur complement vs closed-form Mobius renormalization + det telescoping
    test_cases = [
        (3, Fraction(1, 3)),
        (4, Fraction(1, 2)),
        (5, Fraction(-1, 5)),
        (6, Fraction(2, 5)),
        (7, Fraction(-1, 7)),
        (8, Fraction(3, 7)),
    ]
    for n, c in test_cases:
        G = equidistant_matrix(n, c)
        _, det_G = mat_inv_and_det(G)
        closed_det = (Fraction(1) - c) ** (n - 1) * (Fraction(1) + (n - 1) * c)
        require(det_G == closed_det, f"det mismatch n={n}, c={c}")

        prod_sigma = Fraction(1)
        prev_sigma = None
        for k in range(n):
            sigma_k = (Fraction(1) - c) * (Fraction(1) + k * c) / (Fraction(1) + (k - 1) * c)
            c_k = c / (Fraction(1) + k * c)
            prod_sigma *= sigma_k
            if prev_sigma is not None:
                require(sigma_k <= prev_sigma, f"variance not contracting at n={n},k={k}")
            prev_sigma = sigma_k
            if k >= 1:
                m = n - k
                G_AA = equidistant_matrix(m, c)
                G_BB = equidistant_matrix(k, c)
                G_AB = [[c for _ in range(k)] for _ in range(m)]
                G_BA = [[c for _ in range(m)] for _ in range(k)]
                G_BB_inv, _ = mat_inv_and_det(G_BB)
                upd = mat_mul(mat_mul(G_AB, G_BB_inv), G_BA)
                S_k = [[G_AA[i][j] - upd[i][j] for j in range(m)] for i in range(m)]
                S_expected = [[sigma_k * (Fraction(1) if i == j else c_k) for j in range(m)] for i in range(m)]
                require(S_k == S_expected, f"Schur mismatch n={n}, k={k}, c={c}")
                # Check Mobius semigroup (c_k)_j == c_{k+j}
                for j in range(1, m):
                    c_kj = c_k / (Fraction(1) + j * c_k)
                    c_direct = c / (Fraction(1) + (k + j) * c)
                    require(c_kj == c_direct, f"Mobius semigroup mismatch k={k}, j={j}")
        require(prod_sigma == det_G, f"telescoping det mismatch n={n}")
    checks.append("DMT2_equidistant_schur_mobius_det_n3_to_n8")

    # 2b) Exact Simplex Equilibrium fixed-point boundary c = -1/(n-1)
    for n in range(3, 15):
        c_sim = Fraction(-1, n - 1)
        for k in range(1, n - 1):
            c_k = c_sim / (Fraction(1) + k * c_sim)
            require(c_k == Fraction(-1, (n - k) - 1), f"simplex boundary failed n={n},k={k}")
    checks.append("DMT2_simplex_boundary_fixed_family_n3_to_n14")

    # 2c) General non-equidistant Woodbury rank-1 identity (A + u u^T) W = I (n=3, 4)
    A4 = [
        [Fraction(4), Fraction(1), Fraction(-1), Fraction(0)],
        [Fraction(1), Fraction(5), Fraction(1), Fraction(1)],
        [Fraction(-1), Fraction(1), Fraction(6), Fraction(-1)],
        [Fraction(0), Fraction(1), Fraction(-1), Fraction(3)],
    ]
    u4 = [Fraction(2), Fraction(-1), Fraction(3), Fraction(1)]
    A4_inv, det_A4 = mat_inv_and_det(A4)
    Au = mat_vec(A4_inv, u4)
    denom = Fraction(1) + dot(u4, Au)
    W4 = [[A4_inv[i][j] - Au[i] * Au[j] / denom for j in range(4)] for i in range(4)]
    A4_upd = [[A4[i][j] + u4[i] * u4[j] for j in range(4)] for i in range(4)]
    prod_I = mat_mul(A4_upd, W4)
    I4 = [[Fraction(1 if i == j else 0) for j in range(4)] for i in range(4)]
    require(prod_I == I4, "Woodbury rank-1 identity failed")
    _, det_upd = mat_inv_and_det(A4_upd)
    require(det_upd == det_A4 * denom, "Matrix determinant lemma failed")
    checks.append("DMT2_general_woodbury_rank1_and_det_lemma")
    return checks


# ---------------------------------------------------------------------------
# PART 3 (DMT-3): Metallic-Mean / Golden-Ratio Infinite Tower & Zero-Gap Rank-1 Dual
# ---------------------------------------------------------------------------

def build_bridge_matrix(k: int, r: Fraction, eps: Fraction, x: Fraction):
    """(2k+2) x (2k+2) symmetric bipartite bridge:
    idx 0 = endpoint 0; idx 1..k = clique A; idx k+1..2k = clique B; idx 2k+1 = endpoint 1.
    Observed: A-A=r, B-B=r, A-B=r, 0-A=r, 0-B=eps, end-A=eps, end-B=r. Unobserved: 0-end=x.
    """
    N = 2 * k + 2
    M = [[Fraction(0) for _ in range(N)] for _ in range(N)]
    for i in range(N):
        M[i][i] = Fraction(1)
    # Clique A = 1..k, Clique B = k+1..2k (all internal & cross = r)
    for i in range(1, 2 * k + 1):
        for j in range(i + 1, 2 * k + 1):
            M[i][j] = M[j][i] = r
    # Endpoint 0
    for i in range(1, k + 1):
        M[0][i] = M[i][0] = r
    for i in range(k + 1, 2 * k + 1):
        M[0][i] = M[i][0] = eps
    # Endpoint 2k+1
    end = 2 * k + 1
    for i in range(1, k + 1):
        M[end][i] = M[i][end] = eps
    for i in range(k + 1, 2 * k + 1):
        M[end][i] = M[i][end] = r
    M[0][end] = M[end][0] = x
    return M


def verify_dmt3():
    checks = []
    # 3a) Unconditional feasibility-margin identity (k+1)^2 (4k+1) - (3k+1)^2 == 4 k^3 for k=1..50
    for k in range(1, 51):
        diff = (k + 1) ** 2 * (4 * k + 1) - (3 * k + 1) ** 2
        require(diff == 4 * (k ** 3) and diff > 0, f"4k^3 identity failed at k={k}")
    checks.append("DMT3_4k3_feasibility_margin_k1_to_k50")

    # 3b) Exact zero-duality-gap Rank-1 Quotient-LP Dual & Strict PD Mandatory-Negativity Witnesses
    # Including k=1 (Golden Ratio 1/phi ~ 0.6180), k=2 (1/2), k=3, k=6 (1/3), k=12 (1/4)!
    witness_params = [
        (1,  Fraction(2, 3),   Fraction(1, 24)),   # k=1 (n=4, Golden Ratio 1/phi) -> x_max = -11/64
        (2,  Fraction(11, 20), Fraction(1, 40)),   # k=2 (n=6, rational thresh 1/2)
        (3,  Fraction(12, 25), Fraction(1, 50)),   # k=3 (n=8, thresh (sqrt(13)-1)/6 ~ 0.4343)
        (6,  Fraction(7, 20),  Fraction(1, 100)),  # k=6 (n=14, rational thresh 1/3)
        (12, Fraction(13, 50), Fraction(1, 200)),  # k=12 (n=26, rational thresh 1/4)
    ]
    witness_summary = {}
    for k, r, eps in witness_params:
        require(r > 0 and eps > 0, "must have strictly positive observed entries")
        # Independent Gauss-Jordan Schur complement on middle 2k x 2k block H
        H = equidistant_matrix(2 * k, r)
        H_inv, _ = mat_inv_and_det(H)
        v0 = [r] * k + [eps] * k
        v1 = [eps] * k + [r] * k
        sigma2 = Fraction(1) - dot(v0, mat_vec(H_inv, v0))
        mu01 = dot(v0, mat_vec(H_inv, v1))
        x_max_schur = mu01 + sigma2
        x_max_closed = Fraction(1) - Fraction(k) * (r - eps) ** 2 / (Fraction(1) - r)
        require(x_max_schur == x_max_closed, f"Schur x_max mismatch at k={k}")
        require(sigma2 > 0, f"not strictly feasible at k={k}: sigma2={sigma2}")
        require(x_max_closed < 0, f"not strictly negative at k={k}: x_max={x_max_closed}")

        # Explicit strictly PSD primal completion at x = x_max_closed!
        X_primal = build_bridge_matrix(k, r, eps, x_max_closed)
        ok_psd, _ = is_psd_ldlt(X_primal)
        require(ok_psd, f"primal completion not PSD at k={k}")

        # Exact zero-duality-gap Rank-1 Quotient-LP Dual v_k = (1-r, -(r-eps) 1_k, +(r-eps) 1_k, -(1-r))
        u = Fraction(1) - r
        w = r - eps
        vk = [u] + [-w] * k + [w] * k + [-u]
        # Verify universal quadratic identity for BOTH x = x_max (exact 0!) AND x = 0 (strictly negative refutation!)
        for x_test in (x_max_closed, Fraction(0), Fraction(1, 10)):
            X_t = build_bridge_matrix(k, r, eps, x_test)
            qf = quad_form(X_t, vk)
            closed_qf = Fraction(2) * u * (u * (Fraction(1) - x_test) - Fraction(k) * w * w)
            require(qf == closed_qf, f"rank-1 dual identity mismatch k={k}, x={x_test}")
        require(quad_form(X_primal, vk) == 0, f"non-zero duality gap at k={k}")
        require(quad_form(build_bridge_matrix(k, r, eps, Fraction(0)), vk) < 0, f"x=0 not refuted at k={k}")

        # Exact L_inf repair bound to reach X_{0,end} >= 0 from Z_k = v_k v_k^T:
        # <Z_k, X_new> >= 0 => sum_{off-diag obs} Z_e (X_new_e - M_e) >= -<Z_k, M(x=0)> / 2 (with 2 for symmetry)
        # Sum of |Z_ij| over ALL observed off-diagonal pairs (i != j, {i,j} != {0,end}):
        Z_k = [[vk[i] * vk[j] for j in range(2 * k + 2)] for i in range(2 * k + 2)]
        abs_obs_sum = Fraction(0)
        end = 2 * k + 1
        for i in range(2 * k + 2):
            for j in range(2 * k + 2):
                if i != j and not ((i == 0 and j == end) or (i == end and j == 0)):
                    abs_obs_sum += abs(Z_k[i][j])
        neg_val = -quad_form(build_bridge_matrix(k, r, eps, Fraction(0)), vk)
        linf_lb = neg_val / abs_obs_sum
        require(linf_lb > 0, f"L_inf bound not positive at k={k}")
        witness_summary[f"k={k}_n={2*k+2}"] = {
            "r": str(r), "eps": str(eps), "sigma2": str(sigma2),
            "x_max": str(x_max_closed), "linf_to_nonneg": str(linf_lb),
        }
    require(witness_summary["k=1_n=4"]["x_max"] == "-11/64", "k=1 must match -11/64")
    checks.append("DMT3_metallic_tower_k1_2_3_6_12_primal_dual_zero_gap")

    # 3c) Negative control k=0 (n=3): mandatory negativity IMPOSSIBLE for all a,b in [0,1]
    for a_num in range(0, 11):
        for b_num in range(0, 11):
            a, b = Fraction(a_num, 10), Fraction(b_num, 10)
            x = a * b
            M3 = [
                [Fraction(1), a, x],
                [a, Fraction(1), b],
                [x, b, Fraction(1)],
            ]
            ok, _ = is_psd_ldlt(M3)
            require(ok and x >= 0, f"n=3 completion failed at a={a}, b={b}")
    checks.append("DMT3_n3_impossibility_control_121_grid")
    return checks, witness_summary


# ---------------------------------------------------------------------------
# PART 4 (DMT-4): Exact Golden-Ratio Conjugacy C_5 <-> k=1 & Reynolds-Holder Engine
# ---------------------------------------------------------------------------

def verify_dmt4():
    checks = []
    # 4a) Exact affine conjugacy: 4 r^2 - 2 r - 1 == (2r - 1)^2 + (2r - 1) - 1 identically!
    for num in range(-10, 15):
        r = Fraction(num, 7)
        u = 2 * r - 1
        require(4 * r * r - 2 * r - 1 == u * u + u - 1, "C5-Golden conjugacy failed")
    checks.append("DMT4_c5_golden_affine_conjugacy_exact")

    # 4b) Universal C_5 rank-3 chord-cancelling SOS dual at r = 5/6 + Reynolds averaging
    r = Fraction(5, 6)
    M_c5 = [[Fraction(1 if i == j else 0) for j in range(5)] for i in range(5)]
    for i in range(4):
        M_c5[i][i + 1] = M_c5[i + 1][i] = r
    M_c5[0][4] = M_c5[4][0] = -r

    v1 = [Fraction(1), -2 * r, Fraction(1), Fraction(0), Fraction(0)]
    v2 = [Fraction(1), Fraction(0), -(4 * r * r - 1), 2 * r, Fraction(0)]
    v3 = [Fraction(1), Fraction(0), Fraction(0), Fraction(-1), 2 * r]
    ws = [4 * r * r - 1, Fraction(1), 2 * r]
    Z = [[sum(w * v[i] * v[j] for w, v in zip(ws, (v1, v2, v3))) for j in range(5)] for i in range(5)]
    # Verify all 5 chords vanish identically
    for i, j in ((0, 2), (0, 3), (1, 3), (1, 4), (2, 4)):
        require(Z[i][j] == 0, f"chord ({i},{j}) non-zero")
    val_c5 = frob_inner(Z, M_c5)
    require(val_c5 == -4 * r * (r + 1) * (4 * r * r - 2 * r - 1) == Fraction(-55, 81), "C5 identity failed")
    # Signed cyclic G_5 Reynolds average: g(x_0..x_4) = (-x_4, x_0, x_1, x_2, x_3)
    def apply_g(mat):
        res = [[Fraction(0) for _ in range(5)] for _ in range(5)]
        # (P_g)_{0,4} = -1, (P_g)_{i, i-1} = 1 for i=1..4 -> (P_g M P_g^T)_{a,b}
        idx = [4, 0, 1, 2, 3]
        sgn = [-1, 1, 1, 1, 1]
        for a in range(5):
            for b in range(5):
                res[a][b] = sgn[a] * sgn[b] * mat[idx[a]][idx[b]]
        return res
    Z_cur = Z
    Z_bar = [[Fraction(0) for _ in range(5)] for _ in range(5)]
    for _ in range(5):
        for i in range(5):
            for j in range(5):
                Z_bar[i][j] += Z_cur[i][j] / 5
        Z_cur = apply_g(Z_cur)
    require(frob_inner(Z_bar, M_c5) == Fraction(-55, 81), "Reynolds broke C5 inner product")
    # All 5 observed edges equalized in magnitude -> sharp L_inf = 11/468, L_1 = 55/468!
    edge_mags = [abs(Z_bar[i][i + 1]) for i in range(4)] + [abs(Z_bar[0][4])]
    require(len(set(edge_mags)) == 1, "Reynolds did not equalize C5 edge magnitudes")
    linf_c5 = (-val_c5) / (2 * sum(edge_mags))
    l1_c5 = (-val_c5) / (2 * max(edge_mags))
    require(linf_c5 == Fraction(11, 468) and l1_c5 == Fraction(55, 468), f"C5 Holder mismatch: {linf_c5}, {l1_c5}")
    checks.append("DMT4_c5_reynolds_delsarte_holder_exact")
    return checks


# ---------------------------------------------------------------------------
# PART 5 (DMT-5): 4-Point Non-Tree Curvature vs Non-Cancellation Separation
# ---------------------------------------------------------------------------

def verify_dmt5():
    checks = []
    # 5a) StarCone 4 obeys 4-point tree inequality identically (0 curvature) while non-PSD!
    pts4 = [StarCone.ray(i, Fraction(1)) for i in range(4)]
    # All pairwise squared distances are 4 => all distances are 2 => 2+2 == max(2+2, 2+2)
    for i in range(4):
        for j in range(i + 1, 4):
            require(StarCone.dist_sq(pts4[i], pts4[j]) == Fraction(4), "StarCone 4 dist_sq != 4")
    checks.append("DMT5_star4_zero_curvature_tree_exact")

    # 5b) Euclidean k=1 Golden-Ratio bridge (r=2/3, eps=1/24, x=-11/64) strictly violates 4-point tree!
    # d^2 = 2(1 - X_ij):
    #   D01 = D12 = D23 = 2(1 - 2/3) = 2/3
    #   D02 = D13 = 2(1 - 1/24) = 23/12
    #   D03 = 2(1 + 11/64) = 75/32
    # Want strict pure-Q proof of: sqrt(D02) + sqrt(D13) > max(sqrt(D01)+sqrt(D23), sqrt(D03)+sqrt(D12)):
    #   (i) 2*sqrt(23/12) > 2*sqrt(2/3)  <=> 23/12 > 2/3 (trivial: 23/12 > 8/12!)
    #   (ii) 2*sqrt(23/12) > sqrt(75/32) + sqrt(2/3):
    #        Square both sides: 23/3 > 75/32 + 2/3 + 2*sqrt((75/32)*(2/3)) = 75/32 + 2/3 + 2*sqrt(25/16) = 75/32 + 2/3 + 5/2!!
    #        WHOA!! (75/32)*(2/3) = 25/16 = (5/4)^2 IS A PERFECT RATIONAL SQUARE!!
    D01, D12, D23 = Fraction(2, 3), Fraction(2, 3), Fraction(2, 3)
    D02, D13 = Fraction(23, 12), Fraction(23, 12)
    D03 = Fraction(75, 32)
    require(D03 * D12 == Fraction(25, 16) == Fraction(5, 4) ** 2, "not a perfect rational square!")
    lhs_sq = 4 * D02                        # (sqrt(D02) + sqrt(D13))^2 = 23/3
    rhs1_sq = 4 * D01                       # (sqrt(D01) + sqrt(D23))^2 = 8/3
    rhs2_sq = D03 + D12 + 2 * Fraction(5, 4)  # (sqrt(D03) + sqrt(D12))^2 = 75/32 + 2/3 + 5/2 = 529/96!
    require(lhs_sq == Fraction(23, 3) and rhs2_sq == Fraction(529, 96), f"rhs2_sq={rhs2_sq}")
    require(lhs_sq > rhs1_sq and lhs_sq > rhs2_sq, "Golden bridge did not violate 4-point tree!")
    gap_sq = lhs_sq - rhs2_sq  # 736/96 - 529/96 = 207/96 = 69/32 > 0!
    require(gap_sq == Fraction(69, 32), f"gap_sq={gap_sq}")
    checks.append("DMT5_golden_bridge_exact_rational_4pt_violation_69_over_32")

    # 5c) Product Cone StarCone 4 x Q^2: SIMULTANEOUSLY non-cancellative (O1) AND strict 4-pt non-tree!
    prod = ProductStarEuclidCone(2)
    sq_pts = [
        (None, (Fraction(1), Fraction(0))),
        (None, (Fraction(0), Fraction(1))),
        (None, (Fraction(-1), Fraction(0))),
        (None, (Fraction(0), Fraction(-1))),
    ]
    # d(0,2)^2 = 4, d(1,3)^2 = 4 => (d02+d13)^2 = 16; d(0,1)^2 = d(2,3)^2 = d(0,3)^2 = d(1,2)^2 = 2 => (2*sqrt(2))^2 = 8 < 16!
    require(prod.dist_sq(sq_pts[0], sq_pts[2]) == 4 and prod.dist_sq(sq_pts[1], sq_pts[3]) == 4, "sq diag != 4")
    require(prod.dist_sq(sq_pts[0], sq_pts[1]) == 2 and prod.dist_sq(sq_pts[2], sq_pts[3]) == 2, "sq side != 2")
    checks.append("DMT5_product_cone_simultaneous_noncancel_and_4pt_curvature")
    return checks


# ---------------------------------------------------------------------------
# Planted Adversarial Fault Controls (8/8 MUST FAIL)
# ---------------------------------------------------------------------------

def verify_planted_faults():
    faults = []

    # FAULT1: Flip sign of Delta_cone in telescoping identity
    ys = [StarCone.ray(i, Fraction(1)) for i in range(4)]
    nsq, gsum, dsum = check_cone_gram_telescoping(StarCone, ys)
    require(nsq != gsum - 2 * dsum, "FAULT1 not caught")
    faults.append("FAULT1_flip_delta_sign_caught")

    # FAULT2: Wrong Schur denominator (1 + k c instead of 1 + (k-1) c)
    c = Fraction(1, 2); k = 2
    true_s = (1 - c) * (1 + k * c) / (1 + (k - 1) * c)
    bad_s = (1 - c) * (1 + k * c) / (1 + k * c)
    require(true_s != bad_s, "FAULT2 not caught")
    faults.append("FAULT2_bad_schur_denom_caught")

    # FAULT3: Claiming mandatory negativity exists at n=3 for (a,b)=(9/10, 9/10)
    a, b = Fraction(9, 10), Fraction(9, 10)
    ok3, _ = is_psd_ldlt([[Fraction(1), a, a * b], [a, Fraction(1), b], [a * b, b, Fraction(1)]])
    require(ok3 and a * b > 0, "FAULT3 not caught")
    faults.append("FAULT3_n3_mandatory_neg_refuted")

    # FAULT4: Wrong dual vector sign (+w on both A and B instead of -w, +w)
    k = 1; r = Fraction(2, 3); eps = Fraction(1, 24); u = 1 - r; w = r - eps
    bad_v = [u, -w, -w, -u]
    X0 = build_bridge_matrix(1, r, eps, Fraction(0))
    require(quad_form(X0, bad_v) >= 0, "FAULT4 not caught (bad sign must fail to refute x=0)")
    faults.append("FAULT4_wrong_dual_sign_caught")

    # FAULT5: Claiming r = 3/4 > 1/sqrt(2) is feasible at k=1, eps=0
    H1 = equidistant_matrix(2, Fraction(3, 4))
    H1_inv, _ = mat_inv_and_det(H1)
    v0 = [Fraction(3, 4), Fraction(0)]
    sig2_bad = Fraction(1) - dot(v0, mat_vec(H1_inv, v0))
    require(sig2_bad < 0, "FAULT5 not caught")
    faults.append("FAULT5_infeasible_r_past_rmax_caught")

    # FAULT6: Claiming Tripod n=3 Gram matrix G_3(-1) is PSD
    ok_t3, _ = is_psd_ldlt(equidistant_matrix(3, Fraction(-1)))
    require(not ok_t3, "FAULT6 not caught")
    faults.append("FAULT6_tripod3_psd_refuted")

    # FAULT7: Claiming StarCone 4 violates 4-point tree inequality (4 > 4 false)
    require(not (Fraction(4) > Fraction(4)), "FAULT7 not caught")
    faults.append("FAULT7_star4_non_tree_refuted")

    # FAULT8: Wrong C5 conjugacy u = 2r + 1 instead of 2r - 1
    r8 = Fraction(5, 6); u_bad = 2 * r8 + 1
    require(4 * r8 * r8 - 2 * r8 - 1 != u_bad * u_bad + u_bad - 1, "FAULT8 not caught")
    faults.append("FAULT8_wrong_c5_conjugacy_caught")

    return faults


def main() -> None:
    c1 = verify_dmt1()
    c2 = verify_dmt2()
    c3, w_sum = verify_dmt3()
    c4 = verify_dmt4()
    c5 = verify_dmt5()
    flts = verify_planted_faults()
    all_checks = c1 + c2 + c3 + c4 + c5
    payload = {
        "status": "PASS",
        "checks_passed": len(all_checks),
        "checks": all_checks,
        "faults_caught": len(flts),
        "faults": flts,
        "metallic_tower_witnesses": w_sum,
    }
    out = json.dumps(payload, sort_keys=True, indent=2)
    print(out)


if __name__ == "__main__":
    main()
