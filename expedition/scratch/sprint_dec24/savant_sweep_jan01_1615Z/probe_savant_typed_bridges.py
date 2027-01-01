#!/usr/bin/env python3
"""Independent zero-shared-code exact int/Fraction oracle for Savant 4M typed bridges.

Tests two cross-wave typed bridges (zero floats, zero bare assert statements):
  1. Bridge B-1: Discrete Pontryagin adjoint (I - J)^T p = grad_l (math0#669)
     joined with GDN / ScalingPC / ReDAPT gated rank-1 + skip DAG operators
     (math0#666, weft-loom#105).
  2. Bridge B-2: W_2(F_p) Witt-carry 2-cocycle S_1(X, Y) (math0#670)
     joined with Metallic-Clock mod p -> mod p^2 period-lift / Wall-Sun-Sun
     defects for M_m = [[m, 1], [1, 0]] (LPI-454 H3, math0#640).
"""

from __future__ import annotations

import hashlib
import json
import math
from fractions import Fraction


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"CHECK FAILED: {msg}")


# =============================================================================
# Bridge B-1: (I - J)^T p = grad_l x GDN / ScalingPC / ReDAPT skip-DAG
# =============================================================================

def mat_vec(M: list[list[Fraction]], v: list[Fraction]) -> list[Fraction]:
    return [sum(M[i][j] * v[j] for j in range(len(v))) for i in range(len(M))]


def mat_t(M: list[list[Fraction]]) -> list[list[Fraction]]:
    rows, cols = len(M), len(M[0])
    return [[M[r][c] for r in range(rows)] for c in range(cols)]


def mat_mul_q(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    r, k, c = len(A), len(B), len(B[0])
    return [[sum(A[i][t] * B[t][j] for t in range(k)) for j in range(c)] for i in range(r)]


def norm_sq(v: list[Fraction]) -> Fraction:
    return sum(x * x for x in v)


def gdn_block(g: Fraction, beta: Fraction, k: list[Fraction]) -> list[list[Fraction]]:
    """A = (1 - g) * (I - beta * k k^T), symmetric rank-1 GDN transition block."""
    d = len(k)
    scale = Fraction(1) - g
    return [
        [scale * ((Fraction(1) if i == j else Fraction(0)) - beta * k[i] * k[j]) for j in range(d)]
        for i in range(d)
    ]


def solve_block_upper_adjoint(
    J_blocks: dict[tuple[int, int], list[list[Fraction]]],
    grad_blocks: list[list[Fraction]],
    T: int,
    d: int,
) -> list[list[Fraction]]:
    """Exact backward solution of (I - J)^T p = grad for strictly lower-triangular J."""
    p: list[list[Fraction]] = [[Fraction(0)] * d for _ in range(T)]
    for t in range(T - 1, -1, -1):
        acc = list(grad_blocks[t])
        for s in range(t + 1, T):
            if (s, t) in J_blocks:
                AT = mat_t(J_blocks[(s, t)])
                contrib = mat_vec(AT, p[s])
                acc = [acc[i] + contrib[i] for i in range(d)]
        p[t] = acc
    return p


def assemble_full_I_minus_J(
    J_blocks: dict[tuple[int, int], list[list[Fraction]]], T: int, d: int
) -> list[list[Fraction]]:
    n = T * d
    M = [[Fraction(1) if i == j else Fraction(0) for j in range(n)] for i in range(n)]
    for (r, c), blk in J_blocks.items():
        check(r > c, "J must be strictly block lower triangular")
        for i in range(d):
            for j in range(d):
                M[r * d + i][c * d + j] -= blk[i][j]
    return M


def run_bridge_b1() -> dict:
    # 1. 4-step GDN + skip DAG: verify exact (I - J)^T p = grad AND exact Woodbury sensitivity
    T, d = 4, 2
    A0 = gdn_block(Fraction(1, 3), Fraction(1, 2), [Fraction(1), Fraction(0)])
    A1 = gdn_block(Fraction(1, 3), Fraction(2, 5), [Fraction(3, 5), Fraction(4, 5)])
    A2 = gdn_block(Fraction(1, 4), Fraction(1, 3), [Fraction(0), Fraction(1)])
    S20 = [[Fraction(3, 4), Fraction(0)], [Fraction(0), Fraction(3, 4)]]
    S31 = [[Fraction(-1, 2), Fraction(1, 4)], [Fraction(1, 4), Fraction(1, 2)]]
    J_base = {(1, 0): A0, (2, 1): A1, (3, 2): A2, (2, 0): S20, (3, 1): S31}
    grad = [
        [Fraction(1, 2), Fraction(-1, 3)],
        [Fraction(2, 5), Fraction(1, 7)],
        [Fraction(-1, 4), Fraction(3, 5)],
        [Fraction(3, 2), Fraction(-2, 3)],
    ]
    p_base = solve_block_upper_adjoint(J_base, grad, T, d)
    flat_p = [x for blk in p_base for x in blk]
    flat_g = [x for blk in grad for x in blk]
    IMJ = assemble_full_I_minus_J(J_base, T, d)
    lhs = mat_vec(mat_t(IMJ), flat_p)
    check(lhs == flat_g, "(I - J)^T p != grad on GDN+skip DAG")

    # Rank-1 gate perturbation at step 1 (beta_1: 2/5 -> 7/5, g_1 unchanged):
    # Exact Woodbury / resolvent identity: Delta_p = (I - J_base)^{-T} (Delta_J)^T p_new
    A1_new = gdn_block(Fraction(1, 3), Fraction(7, 5), [Fraction(3, 5), Fraction(4, 5)])
    J_new = dict(J_base)
    J_new[(2, 1)] = A1_new
    p_new = solve_block_upper_adjoint(J_new, grad, T, d)
    dA1 = [[A1_new[i][j] - A1[i][j] for j in range(d)] for i in range(d)]
    # (Delta_J)^T p_new lives solely at block t=1: dA1^T p_new[2]
    rhs_delta = [[Fraction(0)] * d for _ in range(T)]
    rhs_delta[1] = mat_vec(mat_t(dA1), p_new[2])
    dp_woodbury = solve_block_upper_adjoint(J_base, rhs_delta, T, d)
    dp_direct = [[p_new[t][i] - p_base[t][i] for i in range(d)] for t in range(T)]
    check(dp_woodbury == dp_direct, "Exact rank-1 gate Woodbury sensitivity failed")

    # 2. Pure Householder GDN chain (g=0, beta*||k||^2 = 2) -> exact dual norm conservation
    H0 = gdn_block(Fraction(0), Fraction(2), [Fraction(3, 5), Fraction(4, 5)])
    H1 = gdn_block(Fraction(0), Fraction(2), [Fraction(5, 13), Fraction(12, 13)])
    check(mat_mul_q(mat_t(H0), H0) == [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]], "H0 not orthogonal")
    check(mat_mul_q(mat_t(H1), H1) == [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]], "H1 not orthogonal")
    p_term = [Fraction(7), Fraction(-11)]
    p_house = solve_block_upper_adjoint({(1, 0): H0, (2, 1): H1}, [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(0)], p_term], 3, 2)
    check(norm_sq(p_house[0]) == norm_sq(p_house[1]) == norm_sq(p_house[2]), "Householder dual norm not conserved")

    # 3. Contractive-Skip Costate Interference Amplification Obstruction:
    # Every edge has operator norm < 1: A0 = A1 = (2/3) I (||A|| = 2/3), S20 = +(3/4) I (||S|| = 3/4).
    # Chain alone decays ||p_0||^2 / ||p_2||^2 = (4/9)^2 = 16/81 < 1.
    # Adding contractive skip +(3/4) I amplifies ||p_0||^2 / ||p_2||^2 = (4/9 + 3/4)^2 = (43/36)^2 = 1849/1296 > 1!
    # Opposite sign skip -(3/4) I cancels to (4/9 - 3/4)^2 = (11/36)^2 = 121/1296.
    C = [[Fraction(2, 3), Fraction(0)], [Fraction(0), Fraction(2, 3)]]
    S_pos = [[Fraction(3, 4), Fraction(0)], [Fraction(0), Fraction(3, 4)]]
    S_neg = [[Fraction(-3, 4), Fraction(0)], [Fraction(0), Fraction(-3, 4)]]
    g_term = [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(0)], [Fraction(1), Fraction(0)]]
    p_chain = solve_block_upper_adjoint({(1, 0): C, (2, 1): C}, g_term, 3, 2)
    p_amp = solve_block_upper_adjoint({(1, 0): C, (2, 1): C, (2, 0): S_pos}, g_term, 3, 2)
    p_can = solve_block_upper_adjoint({(1, 0): C, (2, 1): C, (2, 0): S_neg}, g_term, 3, 2)
    r_chain = norm_sq(p_chain[0]) / norm_sq(p_chain[2])
    r_amp = norm_sq(p_amp[0]) / norm_sq(p_amp[2])
    r_can = norm_sq(p_can[0]) / norm_sq(p_can[2])
    check(r_chain == Fraction(16, 81), f"r_chain={r_chain}")
    check(r_amp == Fraction(1849, 1296) and r_amp > 1, f"r_amp={r_amp}")
    check(r_can == Fraction(121, 1296), f"r_can={r_can}")

    return {
        "gdn_skip_adjoint_exact": True,
        "rank1_gate_woodbury_exact": True,
        "householder_dual_norm_conserved": str(norm_sq(p_house[0])),
        "contractive_chain_ratio": f"{r_chain.numerator}/{r_chain.denominator}",
        "contractive_skip_amplification_ratio": f"{r_amp.numerator}/{r_amp.denominator}",
        "contractive_skip_cancellation_ratio": f"{r_can.numerator}/{r_can.denominator}",
    }


# =============================================================================
# Bridge B-2: W_2(F_p) Witt-Carry Cocycle S_1 x Metallic-Clock Period Lift
# =============================================================================

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for d in range(2, math.isqrt(n) + 1):
        if n % d == 0:
            return False
    return True


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) // 2, p)
    return 1 if r == 1 else -1


def mat2_mul(A: list[list[int]], B: list[list[int]], mod: int) -> list[list[int]]:
    return [
        [(A[0][0] * B[0][0] + A[0][1] * B[1][0]) % mod, (A[0][0] * B[0][1] + A[0][1] * B[1][1]) % mod],
        [(A[1][0] * B[0][0] + A[1][1] * B[1][0]) % mod, (A[1][0] * B[0][1] + A[1][1] * B[1][1]) % mod],
    ]


def mat2_pow(M: list[list[int]], e: int, mod: int) -> list[list[int]]:
    R = [[1, 0], [0, 1]]
    B = [[M[0][0] % mod, M[0][1] % mod], [M[1][0] % mod, M[1][1] % mod]]
    while e > 0:
        if e & 1:
            R = mat2_mul(R, B, mod)
        B = mat2_mul(B, B, mod)
        e >>= 1
    return R


def pisano_period(m: int, mod: int) -> int:
    M = [[m % mod, 1], [1, 0]]
    cur = [[1, 0], [0, 1]]
    for k in range(1, 6 * mod * mod + 10):
        cur = mat2_mul(cur, M, mod)
        if cur == [[1, 0], [0, 1]]:
            return k
    raise RuntimeError(f"period not found m={m}, mod={mod}")


def quad_mul(a: tuple[int, int], b: tuple[int, int], m: int, mod: int) -> tuple[int, int]:
    """Multiply in Z[theta]/(theta^2 - m*theta - 1, mod)."""
    return (
        (a[0] * b[0] + a[1] * b[1]) % mod,
        (a[0] * b[1] + a[1] * b[0] + m * a[1] * b[1]) % mod,
    )


def quad_pow(a: tuple[int, int], e: int, m: int, mod: int) -> tuple[int, int]:
    r = (1, 0)
    b = (a[0] % mod, a[1] % mod)
    while e > 0:
        if e & 1:
            r = quad_mul(r, b, m, mod)
        b = quad_mul(b, b, m, mod)
        e >>= 1
    return r


def lucas_L_mod(m: int, n: int, mod: int) -> int:
    """L_0 = 2, L_1 = m, L_{k+1} = m*L_k + L_{k-1} mod `mod`."""
    if n == 0:
        return 2 % mod
    if n == 1:
        return m % mod
    a, b = 2 % mod, m % mod
    for _ in range(2, n + 1):
        a, b = b, (m * b + a) % mod
    return b


def witt_S1_int(x: int, y: int, p: int) -> int:
    """W_2(F_p) Witt-carry 2-cocycle S_1(x, y) = (x^p + y^p - (x + y)^p) // p mod p."""
    num = pow(x, p, p * p) + pow(y, p, p * p) - pow(x + y, p, p * p)
    num %= p * p
    check(num % p == 0, "S_1 numerator not divisible by p")
    return (num // p) % p


def run_bridge_b2() -> dict:
    # 1. Verify math0#670 W_2(F_p) block-merge cocycle law on commuting scalars / blocks
    # For D^{[p]}(A) = ((sum_{x in A} x)^p - sum_{x in A} x^p) / p mod p:
    # D^{[p]}(A u B) == D^{[p]}(A) + D^{[p]}(B) - S_1(S_A, S_B) (mod p)
    merge_checks = 0
    for p in (3, 5, 7):
        for A, B in (([1, 2], [3, 4]), ([2, 5, 1], [4, 2]), ([1, 1, 1], [2, 2])):
            def d_op(xs: list[int]) -> int:
                s = sum(xs)
                num = (pow(s, p, p * p) - sum(pow(x, p, p * p) for x in xs)) % (p * p)
                check(num % p == 0, "D^[p] not divisible by p")
                return (num // p) % p
            lhs = d_op(A + B)
            rhs = (d_op(A) + d_op(B) - witt_S1_int(sum(A), sum(B), p)) % p
            check(lhs == rhs, f"W_2 block merge failed at p={p}")
            merge_checks += 1

    # 2. Naive Savant falsifier check: does (M_m - I)^p / p match the Pisano carry Q_1 directly?
    # At m=1, p=3: M_1 = [[1,1],[1,0]], M_1 - I = [[0,1],[1,-1]].
    # (M_1 - I)^3 = [[1, -2], [-2, 3]] is NOT 0 mod 3, so naive (M-I)^p/p does NOT even exist mod 3!
    M1 = [[1, 1], [1, 0]]
    M1_minus_I = [[0, 1], [1, -1]]
    M1_mI_3 = mat2_pow(M1_minus_I, 3, 9)
    naive_M_minus_I_divisible_by_3 = all(M1_mI_3[r][c] % 3 == 0 for r in range(2) for c in range(2))
    check(not naive_M_minus_I_divisible_by_3, "Expected naive (M-I)^p falsifier to fail")

    # 3. UNIVERSAL METALLIC-CLOCK WITT-CARRY MATRIX THEOREM + HARMONIC LUCAS LAW
    # For EVERY m in 1..12 and EVERY odd prime p < 200 with p not dividing (m^2 + 4):
    #   (a) S_1(alpha, beta) := (alpha^p + beta^p - (alpha+beta)^p)/p mod p
    #       == sum_{j=1}^{(p-1)/2} L_{p-2j}(m) * j^{-1} (mod p)
    #   (b) (m^2 + 4) * (U_{p-eps}(m) / p) == 2 * (delta_p(m) + S_1(alpha, beta)) (mod p)
    #   (c) M_m^{p-eps} == eps*I + p * (U_{p-eps}(m)/p) * (M_m - (m/2)*I) (mod p^2)
    #   (d) For p <= 50: pi_m(p^2) == pi_m(p)  <==>  delta_p(m) + S_1(alpha, beta) == 0 (mod p)
    pairs_checked = 0
    pisano_checked = 0
    wss_hits = []
    for m in range(1, 13):
        delta = m * m + 4
        M = [[m, 1], [1, 0]]
        for p in range(3, 200):
            if not is_prime(p) or delta % p == 0:
                continue
            eps = legendre(delta, p)
            p2 = p * p
            # Eigenvalues alpha = theta, beta = m - theta in Z[theta]/(theta^2 - m*theta - 1, p^2)
            ap = quad_pow((0, 1), p, m, p2)
            bp = quad_pow((m, -1), p, m, p2)
            check((ap[1] + bp[1]) % p2 == 0, f"trace not rational m={m} p={p}")
            L_p = (ap[0] + bp[0]) % p2
            mp = pow(m, p, p2)
            diff_S1 = (L_p - mp) % p2
            check(diff_S1 % p == 0, f"S1 not div by p m={m} p={p}")
            S1_ab = (diff_S1 // p) % p
            # (a) Exact harmonic Lucas sum identity for S_1(alpha, beta)
            harm_sum = 0
            for j in range(1, (p - 1) // 2 + 1):
                harm_sum = (harm_sum + lucas_L_mod(m, p - 2 * j, p) * pow(j, -1, p)) % p
            check(S1_ab == harm_sum, f"Harmonic Lucas S1 mismatch m={m} p={p}: {S1_ab} != {harm_sum}")

            delta_p_m = ((mp - m) % p2) // p
            w = (delta_p_m + S1_ab) % p
            check(w == (((L_p - m) % p2) // p) % p, "w != (L_p - m)/p mod p")

            # (b) Exact scalar carry identity (BOTH split eps=+1 and inert eps=-1)
            Mp_eps = mat2_pow(M, p - eps, p2)
            U_pe = Mp_eps[0][1]
            check(U_pe % p == 0, f"U_(p-eps) not div by p m={m} p={p}")
            u_quo = (U_pe // p) % p
            check((delta * u_quo) % p == (2 * w) % p, f"Scalar carry law failed m={m} p={p}")

            # (c) Exact traceless matrix carry law
            inv2 = (p + 1) // 2
            half_m = (m * inv2) % p
            Q_exp = [[(u_quo * half_m) % p, u_quo % p], [u_quo % p, (-u_quo * half_m) % p]]
            for r in range(2):
                for c in range(2):
                    base = (eps % p2) if r == c else 0
                    diff = (Mp_eps[r][c] - base) % p2
                    check(diff % p == 0 and (diff // p) % p == Q_exp[r][c], f"Matrix Q mismatch m={m} p={p}")

            # (d) Exact Pisano period-lift equivalence for p <= 50
            if p <= 50:
                pi_p = pisano_period(m, p)
                pi_p2 = pisano_period(m, p2)
                check((pi_p2 == pi_p) == (w == 0), f"WSS period lift mismatch m={m} p={p}")
                pisano_checked += 1

            if w == 0:
                wss_hits.append({"m": m, "p": p, "eps": eps, "delta_p_m": delta_p_m, "S1_ab": S1_ab})
            pairs_checked += 1

    return {
        "w2_block_merge_checks": merge_checks,
        "naive_M_minus_I_pow_p_refuted": True,
        "metallic_witt_matrix_and_harmonic_lucas_pairs_verified": pairs_checked,
        "pisano_period_lift_equivalence_pairs_verified": pisano_checked,
        "generalized_wall_sun_sun_hits_m1_to_12_p_lt_200": wss_hits,
    }


def main() -> None:
    payload = {
        "oracle": "savant_4m_typed_bridges",
        "bridge_b1_pontryagin_gdn_skip": run_bridge_b1(),
        "bridge_b2_witt_carry_metallic_clock": run_bridge_b2(),
        "all_passed": True,
    }
    canon = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    out = {
        "payload": payload,
        "payload_sha256": hashlib.sha256(canon).hexdigest(),
    }
    print(json.dumps(out, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
