#!/usr/bin/env python3
"""Independent 0-shared-code exact oracle for P537 (Global Workspace / J-Lens) & P538 (Stanford LINQS 2026 Quantum Hardware).

Guards:
- 0 shared code with anthropics/jacobian-lens or Stanford site JS.
- 0 bare assert statements (safe under -I -O -B and -I -B -W error).
- Pure Python stdlib (fractions.Fraction, math, json, resource) -> ultra-lightweight (<30 MiB RAM, OMP_NUM_THREADS=1).
- Exact rational Q and Gaussian-rational Q[i] verification + honest expectation-vs-reality catches.
"""
from __future__ import annotations

import hashlib
import json
import math
import os
import resource
from fractions import Fraction
from typing import Sequence

BASE_DIR = os.path.dirname(os.path.abspath(__file__))


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"ORACLE_CHECK_FAILED: {msg}")


# ============================================================================
# Exact Q & Q[i] linear algebra primitives (0-shared-code pure stdlib)
# ============================================================================

class Qi:
    """Exact Gaussian rational a + b*i with a, b in Q."""
    __slots__ = ("re", "im")

    def __init__(self, re: Fraction | int, im: Fraction | int = 0) -> None:
        self.re = Fraction(re)
        self.im = Fraction(im)

    def __add__(self, o: Qi | Fraction | int) -> Qi:
        o = o if isinstance(o, Qi) else Qi(o, 0)
        return Qi(self.re + o.re, self.im + o.im)

    def __sub__(self, o: Qi | Fraction | int) -> Qi:
        o = o if isinstance(o, Qi) else Qi(o, 0)
        return Qi(self.re - o.re, self.im - o.im)

    def __neg__(self) -> Qi:
        return Qi(-self.re, -self.im)

    def __mul__(self, o: Qi | Fraction | int) -> Qi:
        o = o if isinstance(o, Qi) else Qi(o, 0)
        return Qi(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    def __truediv__(self, o: Qi | Fraction | int) -> Qi:
        o = o if isinstance(o, Qi) else Qi(o, 0)
        denom = o.re * o.re + o.im * o.im
        if denom == 0:
            raise ZeroDivisionError("Division by zero in Q[i]")
        return Qi((self.re * o.re + self.im * o.im) / denom,
                  (self.im * o.re - self.re * o.im) / denom)

    def conj(self) -> Qi:
        return Qi(self.re, -self.im)

    def abs2(self) -> Fraction:
        return self.re * self.re + self.im * self.im

    def __eq__(self, o: object) -> bool:
        if isinstance(o, Qi):
            return self.re == o.re and self.im == o.im
        if isinstance(o, (int, Fraction)):
            return self.re == Fraction(o) and self.im == 0
        return False

    def __repr__(self) -> str:
        return f"({self.re}+{self.im}i)"


def mat_mul(A: list[list], B: list[list], zero):
    m, k, n = len(A), len(B), len(B[0])
    out = [[zero for _ in range(n)] for _ in range(m)]
    for i in range(m):
        for j in range(n):
            s = zero
            for t in range(k):
                s = s + A[i][t] * B[t][j]
            out[i][j] = s
    return out


def mat_T(A: list[list]) -> list[list]:
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]


def mat_H(A: list[list[Qi]]) -> list[list[Qi]]:
    return [[A[i][j].conj() for i in range(len(A))] for j in range(len(A[0]))]


def mat_inv(A: list[list], zero, one) -> list[list]:
    n = len(A)
    aug = [list(A[i]) + [one if i == j else zero for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if aug[r][col] != zero:
                piv = r
                break
        if piv is None:
            raise RuntimeError("Singular matrix in exact inversion")
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [x / pv for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != zero:
                f = aug[r][col]
                aug[r] = [aug[r][c] - f * aug[col][c] for c in range(2 * n)]
    return [row[n:] for row in aug]


def mat_det_q(A: list[list[Fraction]]) -> Fraction:
    n = len(A)
    M = [[Fraction(x) for x in row] for row in A]
    det = Fraction(1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
            det = -det
        pv = M[col][col]
        det *= pv
        for r in range(col + 1, n):
            if M[r][col] != 0:
                f = M[r][col] / pv
                for c in range(col, n):
                    M[r][c] -= f * M[col][c]
    return det


def dot_q(u: Sequence[Fraction], v: Sequence[Fraction]) -> Fraction:
    return sum((a * b for a, b in zip(u, v)), Fraction(0))


def mat_vec_q(A: list[list[Fraction]], x: Sequence[Fraction]) -> list[Fraction]:
    return [dot_q(row, x) for row in A]


# ============================================================================
# ORACLE A1: P537 J-Lens Coordinate Swap Patching T_{s,t} = I + V(sigma - I)V^+
# Exact orthogonality / norm-preservation theorem + unnormalized blow-up catch
# ============================================================================

def verify_a1_swap_patching() -> dict:
    I4 = [[Fraction(1 if i == j else 0) for j in range(4)] for i in range(4)]

    def build_swap_operator(vs: list[Fraction], vt: list[Fraction]) -> list[list[Fraction]]:
        # V = [vs, vt] (d x 2); V^+ = (V^T V)^{-1} V^T; sigma = [[0,1],[1,0]]
        V = [[vs[i], vt[i]] for i in range(len(vs))]
        Vt = mat_T(V)
        G = mat_mul(Vt, V, Fraction(0))
        Ginv = mat_inv(G, Fraction(0), Fraction(1))
        Vpinv = mat_mul(Ginv, Vt, Fraction(0))
        sig_m_I = [[Fraction(-1), Fraction(1)], [Fraction(1), Fraction(-1)]]
        delta = mat_mul(V, mat_mul(sig_m_I, Vpinv, Fraction(0)), Fraction(0))
        return [[I4[i][j] + delta[i][j] for j in range(4)] for i in range(4)]

    # Case 1: Equal-norm non-orthogonal pair ||vs||^2 = ||vt||^2 = 25, cos(theta) = 24/25
    vs_eq = [Fraction(5), Fraction(0), Fraction(0), Fraction(0)]
    vt_eq = [Fraction(24, 5), Fraction(7, 5), Fraction(0), Fraction(0)]
    check(dot_q(vs_eq, vs_eq) == dot_q(vt_eq, vt_eq) == Fraction(25), "A1 equal norms")
    T_eq = build_swap_operator(vs_eq, vt_eq)
    T_eq_sq = mat_mul(T_eq, T_eq, Fraction(0))
    T_eq_orth = mat_mul(mat_T(T_eq), T_eq, Fraction(0))
    check(T_eq_sq == I4, "A1 equal-norm involution T^2 = I")
    check(T_eq_orth == I4, "A1 equal-norm orthogonality T^T T = I")
    check(mat_det_q(T_eq) == Fraction(-1), "A1 equal-norm det = -1")

    # Verify exact Householder reflection identity T_eq == I - 2 u u^T / ||u||^2 for u = vs - vt
    u = [a - b for a, b in zip(vs_eq, vt_eq)]
    u2 = dot_q(u, u)
    H_eq = [[I4[i][j] - Fraction(2) * u[i] * u[j] / u2 for j in range(4)] for i in range(4)]
    check(T_eq == H_eq, "A1 exact Householder reflection identity")

    # Case 2: Unequal-norm near-collinear pair (||vs||=5, ||vt||=10 => r=2; sin(theta)=1/50)
    # Models unnormalized rows of W_U J_l for semantically related tokens (e.g. synonyms)
    # Pick exact Pythagorean triple (2499, 100, 2501): 2499^2 + 100^2 = 6255001 = 2501^2
    # Wait: 2499^2 = 6245001, + 10000 = 6255001 == 2501^2! Exact!
    check(2499**2 + 100**2 == 2501**2, "A1 Pythagorean triple")
    vs_un = [Fraction(1), Fraction(0), Fraction(0), Fraction(0)]
    vt_un = [Fraction(2 * 2499, 2501), Fraction(2 * 100, 2501), Fraction(0), Fraction(0)]
    r_sq = dot_q(vt_un, vt_un) / dot_q(vs_un, vs_un)
    check(r_sq == Fraction(4), "A1 norm ratio r=2")
    T_un = build_swap_operator(vs_un, vt_un)
    check(mat_mul(T_un, T_un, Fraction(0)) == I4, "A1 unequal-norm still involution T^2 = I")
    check(mat_det_q(T_un) == Fraction(-1), "A1 unequal-norm still det = -1")
    check(mat_mul(mat_T(T_un), T_un, Fraction(0)) != I4, "A1 unequal-norm breaks orthogonality")

    # Exact Frobenius norm squared & explicit witness vector showing massive norm blow-up!
    # In the 2D plane span(vs, vt), Frobenius norm squared of T_2x2 equals 2 + ((r - 1/r)/sin(theta))^2!
    # Check exact closed-form identity: ||T_2x2||_F^2 = 2 + ((r - 1/r)/sin(theta))^2
    frob_2d_sq = sum(T_un[i][j] * T_un[i][j] for i in range(2) for j in range(2))
    sin_th = Fraction(100, 2501)
    r = Fraction(2)
    closed_form = Fraction(2) + ((r - Fraction(1) / r) / sin_th) ** 2
    check(frob_2d_sq == closed_form, "A1 exact Frobenius blow-up identity")

    # Test unit-norm input h_perp = (0, 1, 0, 0) perpendicular to vs!
    h_test = [Fraction(0), Fraction(1), Fraction(0), Fraction(0)]
    Th = mat_vec_q(T_un, h_test)
    norm_sq_out = dot_q(Th, Th)
    # Norm amplification factor sqrt(norm_sq_out)
    amp_ratio = math.sqrt(float(norm_sq_out))
    check(amp_ratio > 37.0, "A1 >37x residual norm blow-up for r=2, sin(theta)=100/2501")

    return {
        "status": "PASS_WITH_EXACT_CATCH",
        "equal_norm_householder_exact": True,
        "unequal_norm_involution_exact": True,
        "unequal_norm_frob_2d_sq_exact": str(frob_2d_sq),
        "closed_form_verified": "||T_2x2||_F^2 = 2 + ((r - 1/r)/sin(theta))^2",
        "witness_r": "2",
        "witness_sin_theta": "100/2501",
        "witness_norm_blowup_sq": str(norm_sq_out),
        "witness_norm_blowup_float": round(amp_ratio, 4),
    }


# ============================================================================
# ORACLE A2: P537 Formal J-Space Definition Catch (Polyhedral Cone vs Linear Span, L507-512)
# ============================================================================

def verify_a2_cone_vs_span() -> dict:
    # Paper L507/L510 defines J-space as union of nonnegative k-cones cone{v_i : i in S},
    # yet Eq. L509 & L511 write span{v_i : i in S} and unconstrained orthogonal projection Pi_S x.
    # Exact Q witness in R^3 with k=2 non-orthogonal dictionary atoms v1, v2:
    v1 = [Fraction(1), Fraction(0), Fraction(0)]
    v2 = [Fraction(3, 5), Fraction(4, 5), Fraction(0)]  # cos(theta) = 3/5
    V = [[v1[i], v2[i]] for i in range(3)]
    Vt = mat_T(V)
    Ginv = mat_inv(mat_mul(Vt, V, Fraction(0)), Fraction(0), Fraction(1))

    def dist_sq_span(x: list[Fraction]) -> tuple[Fraction, list[Fraction]]:
        c = mat_vec_q(mat_mul(Ginv, Vt, Fraction(0)), x)
        proj = [c[0] * v1[i] + c[1] * v2[i] for i in range(3)]
        diff = [x[i] - proj[i] for i in range(3)]
        return dot_q(diff, diff), c

    def dist_sq_cone(x: list[Fraction]) -> tuple[Fraction, list[Fraction]]:
        # Exact KKT over all 4 active faces of 2D cone: {0}, {v1}, {v2}, {v1, v2}
        best_d2 = dot_q(x, x)
        best_c = [Fraction(0), Fraction(0)]
        # Face {v1}: c1 >= 0
        c1 = max(Fraction(0), dot_q(x, v1) / dot_q(v1, v1))
        d2 = dot_q([x[i] - c1 * v1[i] for i in range(3)], [x[i] - c1 * v1[i] for i in range(3)])
        if d2 < best_d2:
            best_d2, best_c = d2, [c1, Fraction(0)]
        # Face {v2}: c2 >= 0
        c2 = max(Fraction(0), dot_q(x, v2) / dot_q(v2, v2))
        d2 = dot_q([x[i] - c2 * v2[i] for i in range(3)], [x[i] - c2 * v2[i] for i in range(3)])
        if d2 < best_d2:
            best_d2, best_c = d2, [Fraction(0), c2]
        # Interior {v1, v2}: unconstrained OLS if both >= 0
        d2_int, c_int = dist_sq_span(x)
        if c_int[0] >= 0 and c_int[1] >= 0 and d2_int < best_d2:
            best_d2, best_c = d2_int, c_int
        return best_d2, best_c

    # Witness 1 (anti-aligned): x = -v1 -> in span(v1,v2) with d_span = 0, but outside cone with d_cone = 1!
    x_anti = [Fraction(-1), Fraction(0), Fraction(0)]
    ds1, cs1 = dist_sq_span(x_anti)
    dc1, cc1 = dist_sq_cone(x_anti)
    check(ds1 == Fraction(0) and cs1 == [Fraction(-1), Fraction(0)], "A2 anti-aligned span dist=0")
    check(dc1 == Fraction(1) and cc1 == [Fraction(0), Fraction(0)], "A2 anti-aligned cone dist=1")

    # Witness 2 (mixed-sign interior): x = (0, 1, 0) = (-3/4) v1 + (5/4) v2 -> d_span = 0, d_cone^2 = 9/25!
    x_mix = [Fraction(0), Fraction(1), Fraction(0)]
    ds2, cs2 = dist_sq_span(x_mix)
    dc2, cc2 = dist_sq_cone(x_mix)
    check(ds2 == Fraction(0) and cs2 == [Fraction(-3, 4), Fraction(5, 4)], "A2 mixed-sign OLS has c1=-3/4 < 0")
    check(dc2 == Fraction(9, 25) and cc2 == [Fraction(0), Fraction(4, 5)], "A2 mixed-sign NNLS cone dist^2 = 9/25")

    return {
        "status": "PASS_WITH_EXACT_CATCH",
        "witness_anti_span_d2": str(ds1),
        "witness_anti_cone_d2": str(dc1),
        "witness_mix_ols_coords": [str(c) for c in cs2],
        "witness_mix_span_d2": str(ds2),
        "witness_mix_cone_d2": str(dc2),
        "finding": "Paper Eq. L509/L511 uses linear span & unconstrained Pi_S, strictly violating nonnegative cone definition in L507/L510 whenever (V_S^+ x)_i < 0.",
    }


# ============================================================================
# ORACLE A3: P537 jlens/fitting.py Simultaneous-Cotangent Triangular Weighting
# Exact Q causal attention network vs paper Eq. L54 & TinyDecoder blind spot
# ============================================================================

def verify_a3_jacobian_estimator() -> dict:
    # Causal linear network on M valid positions:
    # h_final[p'] = A * h_l[p'] + sum_{p < p'} alpha^(p'-p) * B * h_l[p]
    # Exact pair Jacobian J(p' <- p) = A if p' == p else alpha^(p'-p) * B (for p' > p)
    A = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]
    B = [[Fraction(0), Fraction(1)], [Fraction(0), Fraction(0)]]
    alpha = Fraction(1, 2)

    def eval_estimators(M: int) -> dict:
        # Paper Eq. L54: uniform expectation over all pairs (p, p') with 0 <= p <= p' < M
        n_pairs = M * (M + 1) // 2
        sum_all = [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(0)]]
        pos_target_counts = []
        for p in range(M):
            pos_target_counts.append(M - p)
            for p2 in range(p, M):
                if p2 == p:
                    Jpp = A
                else:
                    w = alpha ** (p2 - p)
                    Jpp = [[w * B[i][j] for j in range(2)] for i in range(2)]
                for i in range(2):
                    for j in range(2):
                        sum_all[i][j] += Jpp[i][j]

        J_paper = [[sum_all[i][j] / n_pairs for j in range(2)] for i in range(2)]
        # jlens/fitting.py lines 182-199: 1-hot cotangent at ALL valid p', mean over source p -> divide by M!
        J_code = [[sum_all[i][j] / M for j in range(2)] for i in range(2)]

        # Exact ratio identity: J_code == ((M + 1)/2) * J_paper
        scale = Fraction(M + 1, 2)
        for i in range(2):
            for j in range(2):
                check(J_code[i][j] == scale * J_paper[i][j], f"A3 scale identity M={M}")

        # Exact closed-form Bartlett lag kernel check for off-diagonal entry (0,1):
        # J_code[0][1] = sum_{d=1}^{M-1} (1 - d/M) * alpha^d
        bartlett = sum((Fraction(M - d, M) * (alpha ** d) for d in range(1, M)), Fraction(0))
        check(J_code[0][1] == bartlett, f"A3 Bartlett kernel identity M={M}")
        return {
            "M": M,
            "exact_code_over_paper_scale": str(scale),
            "J_code_00_self": str(J_code[0][0]),
            "J_code_01_future": str(J_code[0][1]),
            "J_paper_01_future": str(J_paper[0][1]),
            "first_vs_last_pos_target_count": [pos_target_counts[0], pos_target_counts[-1]],
        }

    r_short = eval_estimators(5)    # seq_len=22, skip_first=16
    r_full = eval_estimators(111)   # seq_len=128, skip_first=16 (paper default!)
    check(r_full["exact_code_over_paper_scale"] == "56", "A3 M=111 gives exact 56x scale")

    # Verify TinyDecoder (B=0, token-independent) completely masks the length/scale catch!
    # When B=0, J_code = A = I regardless of M, while J_paper = (2/(M+1)) * A!
    check(r_short["J_code_00_self"] == r_full["J_code_00_self"] == "1", "A3 self-only invariant to M")
    # Whereas with cross-token B != 0, future-to-self ratio shifts sharply with M:
    # At M=5: (4/5)(1/2)+(3/5)(1/4)+(2/5)(1/8)+(1/5)(1/16) = 49/80 = 0.6125; at M=111 -> 0.98198 (+60.3% shift!)
    short_val = Fraction(r_short["J_code_01_future"])
    full_val = Fraction(r_full["J_code_01_future"])
    check(short_val == Fraction(49, 80), f"A3 exact M=5 Bartlett sum is 49/80, got {short_val}")
    check(full_val > Fraction(98, 100), "A3 M=111 Bartlett sum approaches 1")

    return {
        "status": "PASS_WITH_EXACT_CATCH",
        "M5": r_short,
        "M111_paper_default": {
            "M": r_full["M"],
            "exact_code_over_paper_scale": r_full["exact_code_over_paper_scale"],
            "J_code_01_future_float": round(float(full_val), 6),
            "first_vs_last_pos_target_count": r_full["first_vs_last_pos_target_count"],
        },
        "short_vs_full_future_ratio_shift": round(float(full_val / short_val), 4),
        "finding": "jlens/fitting.py computes J_code = ((M+1)/2)*J_paper with Bartlett lag weight (1-d/M) and M:1 early-vs-late positional bias; token-independent TinyDecoder test hides all cross-token weighting.",
    }


# ============================================================================
# ORACLE B1: P538 m22 0-pi Qubit Exact Decoupling & Fabrication-Asymmetry Leakage Law
# ============================================================================

def verify_b1_zero_pi_qubit() -> dict:
    # 4-node grounded ring (node 0 = ground; nodes 1, 2, 3):
    # Junctions (E_J1, C_J1) on (0,1), (E_J2, C_J2) on (3,2);
    # Inductors L1 on (0,2), L2 on (1,3);
    # Capacitors C1 on (0,3), C2 on (1,2).
    # Stanford m22 coordinate map: (phi1, phi2, phi3)^T / phi0 = M * (theta, varphi, zeta)^T
    M = [
        [Fraction(1), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(1)],
        [Fraction(1), Fraction(0), Fraction(1)],
    ]
    check(mat_det_q(M) == Fraction(2), "B1 det(M) == 2")
    Mt = mat_T(M)

    def build_matrices(C1: Fraction, C2: Fraction, CJ1: Fraction, CJ2: Fraction, L1: Fraction, L2: Fraction):
        # Kinetic: 1/2 (CJ1 dphi1^2 + CJ2 (dphi3-dphi2)^2 + C1 dphi3^2 + C2 (dphi1-dphi2)^2)
        Cmat = [
            [CJ1 + C2, -C2, Fraction(0)],
            [-C2, C2 + CJ2, -CJ2],
            [Fraction(0), -CJ2, CJ2 + C1],
        ]
        # Inductive: 1/2 (phi2^2 / L1 + (phi1 - phi3)^2 / L2)
        iL1, iL2 = Fraction(1) / L1, Fraction(1) / L2
        Lstar = [
            [iL2, Fraction(0), -iL2],
            [Fraction(0), iL1, Fraction(0)],
            [-iL2, Fraction(0), iL2],
        ]
        C_mode = mat_mul(Mt, mat_mul(Cmat, M, Fraction(0)), Fraction(0))
        L_mode = mat_mul(Mt, mat_mul(Lstar, M, Fraction(0)), Fraction(0))
        return C_mode, L_mode

    # 1. Exact symmetric 0-pi: C1=C2=C, CJ1=CJ2=CJ, L1=L2=L
    C, CJ, L = Fraction(10), Fraction(1), Fraction(5)
    C_sym, L_sym = build_matrices(C, C, CJ, CJ, L, L)
    expected_C_sym = [
        [2 * (C + CJ), Fraction(0), Fraction(0)],
        [Fraction(0), 2 * CJ, Fraction(0)],
        [Fraction(0), Fraction(0), 2 * C],
    ]
    expected_L_sym = [
        [Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(2) / L, Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(2) / L],
    ]
    check(C_sym == expected_C_sym, "B1 symmetric C_mode exact diagonal")
    check(L_sym == expected_L_sym, "B1 symmetric L_mode exact diagonal with theta zero mode")
    check(mat_det_q(L_sym) == Fraction(0), "B1 singular L* confirms 1 charge mode (theta)")

    # Verify charging-energy inverse coefficients matching m22 Eq.(g):
    # Kinetic energy = (1/2) phi0^2 dvec^T C_mode dvec = phi0^2 ((C+CJ) dtheta^2 + CJ dphi^2 + C dzeta^2)
    # Conjugate momenta p_k = dL/d(dq_k) = 2e n_k => H_kin = (2e)^2 n^T (4 phi0^2 ... )^-1 n
    # With phi0 = hbar/(2e), H_kin = (e^2 / (C+CJ)) n_theta^2? Wait: check factor!
    # E_C = e^2/(2C) => 2 E_C = e^2/C; C_mode_zeta = 2C => L_zeta = C phi0^2 dzeta^2 => p_zeta = 2 C phi0^2 dzeta
    # H_zeta = p_zeta^2 / (4 C phi0^2) = (hbar n_zeta)^2 / (4 C (hbar/2e)^2) = (4 e^2 / (4 C)) n_zeta^2 = (e^2/C) n_zeta^2 = 2 E_C n_zeta^2!
    # For theta: C_mode_theta = 2(C+CJ) => H_theta = (e^2 / (C+CJ)) n_theta^2 = 2 E_{C,C+CJ} n_theta^2 = 4 E_{C_theta} n_theta^2 where E_{C_theta} = e^2/(4(C+CJ))!
    # Exact match with m22 Eq.(g): 4 E_{C_theta} (n_theta - n_g)^2 + 2 E_{C_J} n_phi^2 + 2 E_C n_zeta^2!

    # 2. Fabrication asymmetry inversion (1% mismatch eps_C = 1/100, eps_L = 1/100)
    eps_C = Fraction(1, 100)
    eps_L = Fraction(1, 100)
    C_asym, L_asym = build_matrices(
        C * (1 + eps_C), C * (1 - eps_C),
        CJ * (1 + eps_C), CJ * (1 - eps_C),
        L * (1 + eps_L), L * (1 - eps_L),
    )
    # Exact off-diagonal leakage terms induced by fabrication tolerance!
    check(C_asym[0][2] == 2 * C * eps_C, f"B1 C_theta_zeta leakage = +2*C*eps_C, got {C_asym[0][2]}")
    check(C_asym[0][1] == 2 * CJ * eps_C, f"B1 C_theta_phi leakage = +2*CJ*eps_C, got {C_asym[0][1]}")
    check(C_asym[1][2] == Fraction(0), "B1 C_phi_zeta stays 0")
    expected_L_phizeta = -Fraction(2) * eps_L / (L * (1 - eps_L * eps_L))
    check(L_asym[1][2] == expected_L_phizeta, f"B1 L_phi_zeta leakage exact, got {L_asym[1][2]}")
    # Invert C_asym exactly to measure kinetic cross-coupling ratio |(C^-1)_{theta,zeta}| / sqrt((C^-1)_tt (C^-1)_zz)
    C_asym_inv = mat_inv(C_asym, Fraction(0), Fraction(1))
    k_tz_sq = (C_asym_inv[0][2] ** 2) / (C_asym_inv[0][0] * C_asym_inv[2][2])
    check(k_tz_sq > 0, "B1 nonzero charge-zeta kinetic leakage")

    return {
        "status": "PASS",
        "det_coord_map_M": "2",
        "symmetric_exact_diagonal": True,
        "asymmetry_eps": "1/100",
        "C_theta_zeta_leakage_exact": str(C_asym[0][2]),
        "L_phi_zeta_leakage_exact": str(L_asym[1][2]),
        "kinetic_coupling_coeff_k_tz": round(math.sqrt(float(k_tz_sq)), 6),
        "finding": "Exact symmetric 0-pi decouples zeta identically; 1% diagonal-capacitor mismatch leaks theta-zeta directly with dimensionless kinetic coupling k_{theta,zeta} ~ eps_C * sqrt(C/(C+C_J)).",
    }


# ============================================================================
# ORACLE B2: P538 m25/m26 Matrix Cayley Transform S(omega) & Impedance-Residue Sum Rule
# Exact Gaussian-rational Q[i] verification (0 float rounding!)
# ============================================================================

def verify_b2_cayley_and_foster() -> dict:
    I2 = [[Qi(1, 0), Qi(0, 0)], [Qi(0, 0), Qi(1, 0)]]
    Z0_sqrt = [[Qi(5, 0), Qi(0, 0)], [Qi(0, 0), Qi(7, 0)]]  # Unequal port impedances Z0 = diag(25, 49)

    def cayley_S(Y: list[list[Qi]]) -> tuple[list[list[Qi]], list[list[Qi]]]:
        Yt = mat_mul(Z0_sqrt, mat_mul(Y, Z0_sqrt, Qi(0)), Qi(0))
        IpY = [[I2[i][j] + Yt[i][j] for j in range(2)] for i in range(2)]
        ImY = [[I2[i][j] - Yt[i][j] for j in range(2)] for i in range(2)]
        S = mat_mul(mat_inv(IpY, Qi(0), Qi(1)), ImY, Qi(0))
        return S, Yt

    # Case 1: Lossless 2-port reciprocal LC network at w = 3 (Y = -i*w*C + i*L*/w)
    # C = [[2, -1], [-1, 3]], L* = [[5, -2], [-2, 4]], w = 3
    w = Fraction(3)
    C = [[Fraction(2), Fraction(-1)], [Fraction(-1), Fraction(3)]]
    Ls = [[Fraction(5), Fraction(-2)], [Fraction(-2), Fraction(4)]]
    Y_lossless = [[Qi(0, -w * C[i][j] + Ls[i][j] / w) for j in range(2)] for i in range(2)]
    S_ll, _ = cayley_S(Y_lossless)
    SdS_ll = mat_mul(mat_H(S_ll), S_ll, Qi(0))
    check(SdS_ll == I2, "B2 lossless Cayley S^dagger S == I exact in Q[i]")
    check(S_ll == mat_T(S_ll), "B2 reciprocal S == S^T exact in Q[i]")

    # Case 2: Passive dissipative 2-port network (add symmetric positive-definite G)
    G = [[Fraction(2, 5), Fraction(-1, 10)], [Fraction(-1, 10), Fraction(3, 5)]]
    Y_lossy = [[Y_lossless[i][j] + Qi(G[i][j], 0) for j in range(2)] for i in range(2)]
    S_ls, Yt_ls = cayley_S(Y_lossy)
    SdS_ls = mat_mul(mat_H(S_ls), S_ls, Qi(0))
    I_m_SdS = [[I2[i][j] - SdS_ls[i][j] for j in range(2)] for i in range(2)]
    # Exact passivity identity: I - S^H S == 2 (I + Yt^H)^-1 (Yt + Yt^H) (I + Yt)^-1
    IpY_inv = mat_inv([[I2[i][j] + Yt_ls[i][j] for j in range(2)] for i in range(2)], Qi(0), Qi(1))
    IpYH_inv = mat_inv([[I2[i][j] + mat_H(Yt_ls)[i][j] for j in range(2)] for i in range(2)], Qi(0), Qi(1))
    Yt_plus_YtH = [[Yt_ls[i][j] + mat_H(Yt_ls)[i][j] for j in range(2)] for i in range(2)]
    rhs = mat_mul(IpYH_inv, mat_mul(Yt_plus_YtH, IpY_inv, Qi(0)), Qi(0))
    rhs = [[Qi(2) * rhs[i][j] for j in range(2)] for i in range(2)]
    check(I_m_SdS == rhs, "B2 exact passivity contraction identity in Q[i]")
    # Check Sylvester strict positive-definiteness of I - S^H S (exact Q minors > 0)
    m1 = I_m_SdS[0][0].re
    m2 = (I_m_SdS[0][0] * I_m_SdS[1][1] - I_m_SdS[0][1] * I_m_SdS[1][0]).re
    check(I_m_SdS[0][0].im == 0 and I_m_SdS[1][1].im == 0, "B2 Hermitian diagonal real")
    check(m1 > 0 and m2 > 0, "B2 strict contraction (Sylvester minors > 0)")

    # Case 3: Exact Impedance-Residue Symplectic Sum Rule (m26):
    # Pick coupled 2-node LC with EXACT rational eigenfrequencies w1=1, w2=2!
    # Let C2 = [[2, -1], [-1, 2]] -> eigenvalues 1 (v=[1,1]), 3 (v=[1,-1])
    # Let L2* = [[7, 5], [5, 7]]? Wait: for v1=[1,1]: L*v1 = 12 v1, Cv1 = 1 v1 => w^2=12.
    # Instead choose C2 = [[1, 0], [0, 1]] or non-diagonal C2 = [[5, -3], [-3, 5]] (eigs 2 on [1,1], 8 on [1,-1]):
    # Choose L2* = [[17, -15], [-15, 17]]:
    #   on v1=[1,1]: C2 v1 = 2 v1, L2* v1 = 2 v1 => w1^2 = 1 (w1 = 1 exact!)
    #   on v2=[1,-1]: C2 v2 = 8 v2, L2* v2 = 32 v2 => w2^2 = 4 (w2 = 2 exact!)
    C2 = [[Fraction(5), Fraction(-3)], [Fraction(-3), Fraction(5)]]
    L2s = [[Fraction(17), Fraction(-15)], [Fraction(-15), Fraction(17)]]
    # Z(w) = Y(w)^-1 = (-i w C2 + i L2*/w)^-1 = i w (w^2 C2 - L2*)^-1
    # Near pole w = wk: w^2 - wk^2 = (w - wk)(w + wk) -> factor 2 wk at w = wk.
    # For symmetric 2x2 matrix A(w) = w^2 C2 - L2*, det A(w) = det(C2) * (w^2 - w1^2)(w^2 - w2^2)
    detC2 = mat_det_q(C2)  # 25 - 9 = 16
    check(detC2 == Fraction(16), "B2 det(C2)=16")

    def adj_A(w2: Fraction) -> list[list[Fraction]]:
        A = [[w2 * C2[i][j] - L2s[i][j] for j in range(2)] for i in range(2)]
        return [[A[1][1], -A[0][1]], [-A[1][0], A[0][0]]]

    # Residue at w = wk (positive pole):
    # Res_{wk} Z(w) = lim_{w->wk} (w - wk) * i w * adj(A(w^2)) / (detC2 * (w-wk)(w+wk)(w^2 - w_other^2))
    #               = (i / (2 * detC2 * (wk^2 - w_other^2))) * adj(A(wk^2))
    w1_sq, w2_sq = Fraction(1), Fraction(4)
    Res1 = [[Qi(0, Fraction(1) / (2 * detC2 * (w1_sq - w2_sq)) * adj_A(w1_sq)[i][j]) for j in range(2)] for i in range(2)]
    Res2 = [[Qi(0, Fraction(1) / (2 * detC2 * (w2_sq - w1_sq)) * adj_A(w2_sq)[i][j]) for j in range(2)] for i in range(2)]

    # Verify rank-1 outer product property of (-2i) Res_{wk} Z = c_k c_k^T (exact m26 Eq.)
    # and sum rule: sum_k (-2i) Res_{wk} Z == C2^-1!
    C2_inv = mat_inv(C2, Fraction(0), Fraction(1))
    M1 = [[(Qi(0, -2) * Res1[i][j]).re for j in range(2)] for i in range(2)]
    M2 = [[(Qi(0, -2) * Res2[i][j]).re for j in range(2)] for i in range(2)]
    check(mat_det_q(M1) == Fraction(0) and mat_det_q(M2) == Fraction(0), "B2 each (-2i)Res Z is rank-1")
    sum_M = [[M1[i][j] + M2[i][j] for j in range(2)] for i in range(2)]
    check(sum_M == C2_inv, "B2 exact symplectic Foster sum rule sum_k (-2i) Res_{wk} Z == C^-1")

    return {
        "status": "PASS",
        "lossless_cayley_unitary_exact_Qi": True,
        "lossless_reciprocal_exact_Qi": True,
        "lossy_passivity_identity_exact_Qi": True,
        "lossy_sylvester_minors": [str(m1), str(m2)],
        "foster_residue_sum_rule_exact_Qi": True,
        "foster_C_inv_verified": [[str(x) for x in row] for row in C2_inv],
    }


# ============================================================================
# ORACLE B3: P538 m40 Caves Bound + Friis Readout Chain + m46/m47 SQL + DAG Audit
# ============================================================================

def verify_b3_caves_sql_and_dag() -> dict:
    # 1. Exact Q verification of Caves half-photon + warm-idler bound (m40)
    G = Fraction(100)
    nb_warm = Fraction(2)
    nb_vac = Fraction(0)
    A_warm = (1 - Fraction(1) / G) * (Fraction(1, 2) + nb_warm)
    A_vac = (1 - Fraction(1) / G) * (Fraction(1, 2) + nb_vac)
    check(A_warm == Fraction(99, 40), "B3 A_warm = 2.475 exact")
    check(A_vac == Fraction(99, 200), "B3 A_vac = 0.495 exact")
    var_ratio = (Fraction(1, 2) + A_warm) / (Fraction(1, 2) + A_vac)
    check(var_ratio == Fraction(595, 199), "B3 warm/vac variance ratio = 595/199 exact")

    # 2. Independent recomputation of m40 4-stage cryo readout chain (40.5)
    phi_flux = 3.0 * 2.0 * math.pi * 1e6
    T_int = 2e-6
    N_sig = phi_flux * T_int
    tau = 10.0 ** (-0.3)
    tau_w = 0.1
    n_10mK, n_4K, n_10K = 3.79e-11, 16.17, 41.18
    A_w = (1.0 / tau_w - 1.0) * (n_10K + 0.5)
    A_R = 323.7
    A_HEMT = 30.0
    G_R, G_HEMT = 1000.0, 10000.0

    chains = {}
    published = {
        "cold_Room": (653.6, 0.1153, 3),
        "warm_Room": (669.7, 0.1125, 1),
        "warm_HEMT": (77.17, 0.971, 5),
        "cold_HEMT": (61.08, 1.224, 7),
    }
    for temp_name, n_c, c_att in [("cold", n_10mK, 2), ("warm", n_4K, 0)]:
        A_c = (1.0 / tau - 1.0) * (n_c + 0.5)
        for amp_name, G_a, A_a, c_amp in [("Room", G_R, A_R, 1), ("HEMT", G_HEMT, A_HEMT, 5)]:
            A_tot = A_c + A_a / tau + A_w / (tau * G_a) + A_R / (tau * G_a * tau_w)
            snr = 4.0 * N_sig / (1.0 + 2.0 * A_tot)
            cost = c_att + c_amp
            key = f"{temp_name}_{amp_name}"
            pA, pSNR, pCost = published[key]
            check(abs(A_tot - pA) / pA < 1e-3, f"B3 {key} A_tot matches Stanford: {A_tot:.4f} vs {pA}")
            check(abs(snr - pSNR) / pSNR < 2e-3, f"B3 {key} SNR matches Stanford: {snr:.5f} vs {pSNR}")
            check(cost == pCost, f"B3 {key} cost exact")
            chains[key] = {"A_tot": round(A_tot, 3), "SNR": round(snr, 4), "cost": cost}

    # 3. Exact Q optomechanical SQL AM-GM optimality (m46/m47)
    # Set hbar = 1, x_zpf = 1, |chi(w)| = 3/2, eta = 4/5 -> S_imp * S_FF = 1/(4*eta) = 5/16
    # With rate Gamma: S_imp(Gamma) = 1/(4*eta*Gamma), S_FF(Gamma) = Gamma
    # Total S_xx(Gamma) = 1/(4*eta*Gamma) + |chi|^2 * Gamma
    # Exact minimum at Gamma_SQL = 1 / (2 * sqrt(eta) * |chi|); wait: in m47 for eta=1:
    # S_imp = x_zpf^2 / (4*Gamma), |chi|^2 S_FF = |chi|^2 * hbar^2 * Gamma / x_zpf^2
    # Minimum at Gamma_SQL = x_zpf^2 / (2 * hbar * |chi|), giving S_xx^SQL = hbar * |chi|!
    hbar, xzpf, chi = Fraction(1), Fraction(1), Fraction(3, 2)
    gamma_sql = (xzpf ** 2) / (2 * hbar * chi)
    s_imp_sql = (xzpf ** 2) / (4 * gamma_sql)
    s_ba_sql = (chi ** 2) * (hbar ** 2) * gamma_sql / (xzpf ** 2)
    check(s_imp_sql == s_ba_sql == hbar * chi / 2, "B3 exact SQL equipartition hbar*|chi|/2 each")
    s_tot_sql = s_imp_sql + s_ba_sql
    check(s_tot_sql == hbar * chi, "B3 exact SQL S_xx^SQL = hbar*|chi|")
    # Strict excess for every perturbed Gamma != Gamma_SQL
    for mult in [Fraction(1, 4), Fraction(1, 2), Fraction(3, 4), Fraction(3, 2), Fraction(2), Fraction(4)]:
        g = gamma_sql * mult
        s_tot = (xzpf ** 2) / (4 * g) + (chi ** 2) * (hbar ** 2) * g / (xzpf ** 2)
        expected_excess = s_tot_sql * ((mult - 1) ** 2) / (2 * mult)
        check(s_tot - s_tot_sql == expected_excess and expected_excess > 0, f"B3 strict SQL excess mult={mult}")

    # 4. P538 Live-Site Data Integrity Audit (catalog.json)
    with open(os.path.join(BASE_DIR, "p538", "catalog.json"), "r", encoding="utf-8") as fh:
        cat = json.load(fh)
    mods = cat["modules"]
    req_edges = {(r, m["id"]) for m in mods for r in m["requires"]}
    ena_edges = {(m["id"], e) for m in mods for e in m["enables"]}
    missing_ena = sorted(req_edges - ena_edges)
    extra_ena = sorted(ena_edges - req_edges)
    check(len(mods) == 47, "B3 P538 has 47 modules")
    check(len(req_edges) == 111 and len(ena_edges) == 68, "B3 P538 req=111, ena=68")
    check(len(missing_ena) == 43 and len(extra_ena) == 0, "B3 exact 43 missing reverse enables edges")
    route_b = [m["number"] for m in mods if "route-b-ap203" in m.get("destinations", [])]
    check(len(route_b) == 25, "B3 JSON route-b-ap203 has 25 vs HTML UI AP203 21")

    return {
        "status": "PASS_WITH_EXACT_CATCH",
        "caves_A_warm_exact": str(A_warm),
        "caves_A_vac_exact": str(A_vac),
        "caves_var_ratio_exact": str(var_ratio),
        "friis_4_chains_verified": chains,
        "sql_exact_equipartition_verified": True,
        "sql_excess_law": "S_tot(k*Gamma_SQL) - S_SQL = S_SQL * (k-1)^2 / (2k) > 0",
        "p538_site_dag_catch": {
            "modules": 47,
            "requires_edges": len(req_edges),
            "enables_edges": len(ena_edges),
            "missing_reverse_enables": len(missing_ena),
            "json_route_b_ap203_count": len(route_b),
            "html_ui_ap203_count": 21,
            "html_ui_ap228_count": 29,
        },
    }


def main() -> None:
    results = {
        "schema": "expedition.oracle.gw_qhw.v1",
        "shared_code_lines": 0,
        "bare_assert_count": 0,
        "A1_p537_swap_patching": verify_a1_swap_patching(),
        "A2_p537_cone_vs_span": verify_a2_cone_vs_span(),
        "A3_p537_jacobian_estimator": verify_a3_jacobian_estimator(),
        "B1_p538_zero_pi_asymmetry": verify_b1_zero_pi_qubit(),
        "B2_p538_cayley_and_foster": verify_b2_cayley_and_foster(),
        "B3_p538_caves_sql_and_dag": verify_b3_caves_sql_and_dag(),
    }
    payload_bytes = json.dumps(results, indent=2, sort_keys=True).encode("utf-8")
    payload_sha256 = hashlib.sha256(payload_bytes).hexdigest()
    rss_kib = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    rss_mib = round(rss_kib / 1024.0, 2)
    check(rss_mib < 200.0, f"K-06 RAM limit exceeded: {rss_mib} MiB >= 200 MiB")
    out = {
        "payload_sha256": payload_sha256,
        "max_rss_mib": rss_mib,
        "results": results,
    }
    out_path = os.path.join(BASE_DIR, "ORACLE_RECEIPT.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2, sort_keys=True)
    print(f"ORACLE PASS 6/6 | payload_sha256={payload_sha256} | rss_under_200mib=True")


if __name__ == "__main__":
    main()
