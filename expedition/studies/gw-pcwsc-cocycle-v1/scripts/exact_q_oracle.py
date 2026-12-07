#!/usr/bin/env python3
"""Independent 0-shared-code exact-Q oracle for EXP-GW-PCWSC-JLENS-COCYCLE-V1.

Guards:
- 0 imports from gw_pcwsc_cocycle or any external repo (0 shared code).
- 0 bare assert statements (safe under -I -B, -I -O -B, and -I -B -W error).
- 0 floating-point operations in any exact-Q check (pure fractions.Fraction).
- Deterministic canonical JSON receipt & SHA-256 across all 3 isolated Python modes.
"""
from __future__ import annotations

import hashlib
import json
from fractions import Fraction
from pathlib import Path


def _must(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"EXACT_Q_ORACLE_FAIL: {msg}")


# Self-contained exact-Q matrix/vector kernels (0 shared code)
def _dot(u: list[Fraction], v: list[Fraction]) -> Fraction:
    s = Fraction(0)
    for a, b in zip(u, v):
        s += a * b
    return s


def _mul(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    m, k, n = len(A), len(B), len(B[0])
    return [
        [sum((A[i][t] * B[t][j] for t in range(k)), Fraction(0)) for j in range(n)]
        for i in range(m)
    ]


def _mv(A: list[list[Fraction]], x: list[Fraction]) -> list[Fraction]:
    return [_dot(row, x) for row in A]


def _tr(A: list[list[Fraction]]) -> list[list[Fraction]]:
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]


def _eye(n: int) -> list[list[Fraction]]:
    return [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]


def _inv2(A: list[list[Fraction]]) -> list[list[Fraction]]:
    det = A[0][0] * A[1][1] - A[0][1] * A[1][0]
    _must(det != 0, "Singular 2x2 matrix")
    return [[A[1][1] / det, -A[0][1] / det], [-A[1][0] / det, A[0][0] / det]]


def _inv3(A: list[list[Fraction]]) -> list[list[Fraction]]:
    a, b, c = A[0]
    d, e, f = A[1]
    g, h, i = A[2]
    det = a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)
    _must(det != 0, "Singular 3x3 matrix")
    cof = [
        [e * i - f * h, -(b * i - c * h), b * f - c * e],
        [-(d * i - f * g), a * i - c * g, -(a * f - c * d)],
        [d * h - e * g, -(a * h - b * g), a * e - b * d],
    ]
    return [[cof[r][k] / det for k in range(3)] for r in range(3)]


def _det2(A: list[list[Fraction]]) -> Fraction:
    return A[0][0] * A[1][1] - A[0][1] * A[1][0]


def _trace(A: list[list[Fraction]]) -> Fraction:
    return sum((A[i][i] for i in range(len(A))), Fraction(0))


def _frob_sq(A: list[list[Fraction]]) -> Fraction:
    return sum((x * x for row in A for x in row), Fraction(0))


def verify_a1_swap_gate() -> dict[str, object]:
    """Verify A1: oblique swap involution + 37.49x blowup vs Caelis S^{d-1} Householder isometry."""
    # Exact Pythagorean witness: cos = 2499/2501, sin = 100/2501 (2499^2 + 100^2 = 2501^2)
    c = Fraction(2499, 2501)
    s = Fraction(100, 2501)
    _must(c * c + s * s == Fraction(1), "Pythagorean identity failed")

    # 1. Equal-norm (unit sphere): vs = (1, 0), vt = (c, s)
    vs_u = [Fraction(1), Fraction(0)]
    vt_u = [c, s]
    V_u = [[vs_u[0], vt_u[0]], [vs_u[1], vt_u[1]]]
    G_u = _mul(_tr(V_u), V_u)
    sig_m_I = [[Fraction(-1), Fraction(1)], [Fraction(1), Fraction(-1)]]
    dT_u = _mul(_mul(V_u, sig_m_I), _mul(_inv2(G_u), _tr(V_u)))
    T_u = [[(Fraction(1) if i == j else Fraction(0)) + dT_u[i][j] for j in range(2)] for i in range(2)]

    # Direct Householder H = I - 2 u u^T / ||u||^2
    u = [vs_u[0] - vt_u[0], vs_u[1] - vt_u[1]]
    u2 = _dot(u, u)
    H = [[(Fraction(1) if i == j else Fraction(0)) - Fraction(2) * u[i] * u[j] / u2 for j in range(2)] for i in range(2)]
    _must(T_u == H, "Equal-norm T_{s,t} must equal exact Householder reflection H")
    _must(_mul(H, H) == _eye(2), "Householder must be involution H^2 = I")
    _must(_mul(_tr(H), H) == _eye(2), "Householder must be orthogonal H^T H = I")
    _must(_det2(H) == Fraction(-1), "Householder det must be -1")
    _must(_mv(H, vs_u) == vt_u and _mv(H, vt_u) == vs_u, "Householder must swap vs and vt")
    _must(_frob_sq(H) == Fraction(2), "2x2 orthogonal Householder Frobenius^2 must be 2")

    # 2. Unequal-norm blow-up witness: r = 2, vs = (1, 0), vt = (2c, 2s)
    r = Fraction(2)
    vs_b = [Fraction(1), Fraction(0)]
    vt_b = [r * c, r * s]
    V_b = [[vs_b[0], vt_b[0]], [vs_b[1], vt_b[1]]]
    G_b = _mul(_tr(V_b), V_b)
    dT_b = _mul(_mul(V_b, sig_m_I), _mul(_inv2(G_b), _tr(V_b)))
    T_b = [[(Fraction(1) if i == j else Fraction(0)) + dT_b[i][j] for j in range(2)] for i in range(2)]

    _must(_mul(T_b, T_b) == _eye(2), "Oblique T_b must still be involution T_b^2 = I")
    _must(_det2(T_b) == Fraction(-1), "Oblique T_b det must be -1")
    _must(_mv(T_b, vs_b) == vt_b and _mv(T_b, vt_b) == vs_b, "Oblique T_b must swap vs and vt")
    expected_frob_sq = Fraction(2) + ((r - Fraction(1) / r) ** 2) / (s * s)
    actual_frob_sq = _frob_sq(T_b)
    _must(actual_frob_sq == expected_frob_sq, "Exact Frobenius^2 law failed")
    _must(actual_frob_sq == Fraction(56375009, 40000), "Expected 56375009/40000")

    h_perp = [Fraction(0), Fraction(1)]
    out_oblique = _mv(T_b, h_perp)
    out_householder = _mv(H, h_perp)
    blowup_sq = _dot(out_oblique, out_oblique)
    _must(blowup_sq == Fraction(56215009, 40000), "Expected perpendicular blowup^2 56215009/40000")
    _must(_dot(out_householder, out_householder) == Fraction(1), "Householder must preserve unit norm")

    # 3. Verify across 4 distinct Pythagorean angles & ratios r in {1, 3/2, 2, 5/2}
    pyth_pairs = [(Fraction(3, 5), Fraction(4, 5)), (Fraction(5, 13), Fraction(12, 13)), (Fraction(8, 17), Fraction(15, 17)), (c, s)]
    checked_pairs = 0
    for cp, sp in pyth_pairs:
        for rp in (Fraction(1), Fraction(3, 2), Fraction(2), Fraction(5, 2)):
            Vp = [[Fraction(1), rp * cp], [Fraction(0), rp * sp]]
            Gp = _mul(_tr(Vp), Vp)
            dTp = _mul(_mul(Vp, sig_m_I), _mul(_inv2(Gp), _tr(Vp)))
            Tp = [[(Fraction(1) if i == j else Fraction(0)) + dTp[i][j] for j in range(2)] for i in range(2)]
            f_closed = Fraction(2) + ((rp - Fraction(1) / rp) ** 2) / (sp * sp)
            _must(_frob_sq(Tp) == f_closed, f"Frob^2 mismatch at r={rp}, sin={sp}")
            is_orth = (_mul(_tr(Tp), Tp) == _eye(2))
            _must(is_orth == (rp == Fraction(1)), "Orthogonality iff r == 1 failed")
            checked_pairs += 1

    return {
        "status": "PASS",
        "equal_norm_householder_exact": True,
        "oblique_r2_frob_sq": str(actual_frob_sq),
        "oblique_r2_perp_norm_sq": str(blowup_sq),
        "householder_perp_norm_sq": "1",
        "grid_checked_pairs": checked_pairs,
    }


def verify_a2_cone_vs_span() -> dict[str, object]:
    """Verify A2: strict KKT separation between nonnegative cone and unconstrained linear span."""
    v1 = [Fraction(1), Fraction(0), Fraction(0)]
    v2 = [Fraction(3, 5), Fraction(4, 5), Fraction(0)]
    V = [[v1[i], v2[i]] for i in range(3)]
    Vt = _tr(V)
    G_inv = _inv2(_mul(Vt, V))

    def span_dist_sq(x: list[Fraction]) -> tuple[Fraction, list[Fraction]]:
        a = _mv(G_inv, _mv(Vt, x))
        p = _mv(V, a)
        r = [x[i] - p[i] for i in range(3)]
        return _dot(r, r), a

    def verify_kkt_cone(x: list[Fraction], a_star: list[Fraction]) -> Fraction:
        _must(all(ai >= 0 for ai in a_star), "Primal feasibility violated")
        p = _mv(V, a_star)
        diff = [p[i] - x[i] for i in range(3)]
        grad = _mv(Vt, diff)
        _must(all(gi >= 0 for gi in grad), "Dual feasibility violated")
        _must(all(ai * gi == 0 for ai, gi in zip(a_star, grad)), "Complementary slackness violated")
        return _dot(diff, diff)

    # Witness 1: anti-aligned x = (-1, 0, 0)
    x1 = [Fraction(-1), Fraction(0), Fraction(0)]
    ds1, as1 = span_dist_sq(x1)
    dc1 = verify_kkt_cone(x1, [Fraction(0), Fraction(0)])
    _must(ds1 == Fraction(0) and as1 == [Fraction(-1), Fraction(0)], "Witness 1 span mismatch")
    _must(dc1 == Fraction(1) and dc1 > ds1, "Witness 1 strict cone separation failed")

    # Witness 2: mixed-sign x = (0, 1, 0) = (-3/4) v1 + (5/4) v2
    x2 = [Fraction(0), Fraction(1), Fraction(0)]
    ds2, as2 = span_dist_sq(x2)
    dc2 = verify_kkt_cone(x2, [Fraction(0), Fraction(4, 5)])
    _must(ds2 == Fraction(0) and as2 == [Fraction(-3, 4), Fraction(5, 4)], "Witness 2 span mismatch")
    _must(dc2 == Fraction(9, 25) and dc2 > ds2, "Witness 2 strict cone separation failed")

    # Witness 3: out-of-plane mixed-sign x = (0, 1, 2)
    x3 = [Fraction(0), Fraction(1), Fraction(2)]
    ds3, _ = span_dist_sq(x3)
    dc3 = verify_kkt_cone(x3, [Fraction(0), Fraction(4, 5)])
    _must(ds3 == Fraction(4) and dc3 == Fraction(109, 25) and dc3 - ds3 == Fraction(9, 25), "Witness 3 orthogonal lift failed")

    return {
        "status": "PASS",
        "witness1_anti_aligned": {"span_dist_sq": str(ds1), "cone_dist_sq": str(dc1)},
        "witness2_mixed_sign": {"span_dist_sq": str(ds2), "cone_dist_sq": str(dc2)},
        "witness3_3d_lift": {"span_dist_sq": str(ds3), "cone_dist_sq": str(dc3)},
    }


def verify_a3_quadrature_debiasing() -> dict[str, object]:
    """Verify A3: 56x blowup at M=111, 49/80 vs M=111 shift, and exact causal-triangle midpoint weights."""
    # Exact algebraic check for M in {1, 2, 5, 16, 64, 111}
    checked_M = [1, 2, 5, 16, 64, 111]
    for M in checked_M:
        # Biased simultaneous-cotangent total weight = (M + 1) / 2
        w_code = sum((Fraction(M - d, M) for d in range(M)), Fraction(0))
        _must(w_code == Fraction(M + 1, 2), f"Total biased weight mismatch at M={M}")
        if M == 111:
            _must(w_code == Fraction(56), "M=111 blowup must be exact 56")

        # Uniform pair weight sum == 1
        n_pairs = Fraction(M * (M + 1), 2)
        w_pair = sum((Fraction(M - d) / n_pairs for d in range(M)), Fraction(0))
        _must(w_pair == Fraction(1), f"Uniform pair sum != 1 at M={M}")

        # Exact inverse-lag weight sum == 1 and every lag gets 1/M
        w_lag = sum((Fraction(M - d, M * (M - d)) for d in range(M)), Fraction(0))
        _must(w_lag == Fraction(1), f"Inverse-lag sum != 1 at M={M}")

        # Exact 2D causal-triangle midpoint quadrature moments: <1>=1, <u>=1/3, <v>=2/3, <v-u>=1/3
        w_d = Fraction(1, M * M)
        w_o = Fraction(2, M * M)
        m_1 = Fraction(0)
        m_u = Fraction(0)
        m_v = Fraction(0)
        m_lag = Fraction(0)
        for t in range(M):
            ud = Fraction(3 * t + 1, 3 * M)
            vd = Fraction(3 * t + 2, 3 * M)
            m_1 += w_d
            m_u += w_d * ud
            m_v += w_d * vd
            m_lag += w_d * (vd - ud)
            for tp in range(t + 1, M):
                uo = Fraction(2 * t + 1, 2 * M)
                vo = Fraction(2 * tp + 1, 2 * M)
                m_1 += w_o
                m_u += w_o * uo
                m_v += w_o * vo
                m_lag += w_o * (vo - uo)
        _must(m_1 == Fraction(1), f"Midpoint <1> != 1 at M={M}")
        _must(m_u == Fraction(1, 3), f"Midpoint <u> != 1/3 at M={M}")
        _must(m_v == Fraction(2, 3), f"Midpoint <v> != 2/3 at M={M}")
        _must(m_lag == Fraction(1, 3), f"Midpoint <v-u> != 1/3 at M={M}")

    # Exact geometric future-to-self witness at M = 5 vs M = 111
    f5 = sum((Fraction(5 - d, 5) * Fraction(1, 2 ** d) for d in range(1, 5)), Fraction(0))
    _must(f5 == Fraction(49, 80), f"M=5 future sum expected 49/80, got {f5}")
    f111 = Fraction(1) - Fraction(2, 111) * (Fraction(1) - Fraction(1, 2 ** 111))
    f111_direct = sum((Fraction(111 - d, 111) * Fraction(1, 2 ** d) for d in range(1, 111)), Fraction(0))
    _must(f111 == f111_direct, "M=111 exact closed form mismatch")

    return {
        "status": "PASS",
        "checked_M": checked_M,
        "M111_code_blowup": "56",
        "M5_geom_future_exact": str(f5),
        "M111_matches_closed_form": True,
        "midpoint_moments_exact_all_M": {"m_const": "1", "m_u": "1/3", "m_v": "2/3", "m_lag": "1/3"},
    }


def verify_cocycle_and_kronecker_risk() -> dict[str, object]:
    """Verify exact GL_3(Q) Platonic Jacobian cocycle & bilinear Kronecker risk identity."""
    J_A = [
        [Fraction(2), Fraction(-1), Fraction(3)],
        [Fraction(0), Fraction(5), Fraction(-2)],
        [Fraction(1), Fraction(4), Fraction(1)],
    ]
    # Unimodular / invertible gauge transitions in GL_3(Q)
    P_BA_L = [[Fraction(1), Fraction(2), Fraction(0)], [Fraction(0), Fraction(1), Fraction(-1)], [Fraction(1), Fraction(0), Fraction(1)]]
    P_BA_l = [[Fraction(2), Fraction(1), Fraction(0)], [Fraction(1), Fraction(2), Fraction(1)], [Fraction(0), Fraction(1), Fraction(2)]]
    P_CB_L = [[Fraction(1), Fraction(0), Fraction(3)], [Fraction(-1), Fraction(2), Fraction(0)], [Fraction(0), Fraction(1), Fraction(1)]]
    P_CB_l = [[Fraction(1), Fraction(-1), Fraction(0)], [Fraction(0), Fraction(1), Fraction(2)], [Fraction(1), Fraction(0), Fraction(1)]]

    P_CA_L = _mul(P_CB_L, P_BA_L)
    P_CA_l = _mul(P_CB_l, P_BA_l)

    J_B = _mul(_mul(P_BA_L, J_A), _inv3(P_BA_l))
    J_C_step = _mul(_mul(P_CB_L, J_B), _inv3(P_CB_l))
    J_C_direct = _mul(_mul(P_CA_L, J_A), _inv3(P_CA_l))
    _must(J_C_step == J_C_direct, "Transitive cocycle J_C_step != J_C_direct")

    # Contravariant unembedding gauge invariance: W_U^(B) J^(B) (P_BA^(l) h) == W_U^(A) J^(A) h
    W_U_A = [[Fraction(3), Fraction(-1), Fraction(2)], [Fraction(1), Fraction(4), Fraction(-3)]]
    W_U_B = _mul(W_U_A, _inv3(P_BA_L))
    h_A = [Fraction(7, 3), Fraction(-5, 2), Fraction(11, 5)]
    h_B = _mv(P_BA_l, h_A)
    logits_A = _mv(_mul(W_U_A, J_A), h_A)
    logits_B = _mv(_mul(W_U_B, J_B), h_B)
    _must(logits_A == logits_B, "Contravariant unembedding readout invariance failed")

    # Bilinear Kronecker risk identity:
    # (1/N) sum_i ||A DeltaW h_i||^2 == tr((A^T A) DeltaW ((1/N) sum_i h_i h_i^T) DeltaW^T)
    A = W_U_A  # 2 x 3
    dW = [
        [Fraction(1, 2), Fraction(-1, 3), Fraction(1, 5)],
        [Fraction(-2, 3), Fraction(1, 4), Fraction(2, 5)],
        [Fraction(1, 7), Fraction(3, 5), Fraction(-1, 2)],
    ]
    hs = [
        [Fraction(1), Fraction(2), Fraction(-1)],
        [Fraction(-3), Fraction(1), Fraction(4)],
        [Fraction(2), Fraction(-2), Fraction(3)],
    ]
    lhs = Fraction(0)
    for h in hs:
        y = _mv(A, _mv(dW, h))
        lhs += _dot(y, y)
    lhs /= Fraction(len(hs))

    L_ws = _mul(_tr(A), A)
    G_b = [[sum((h[i] * h[j] for h in hs), Fraction(0)) / Fraction(len(hs)) for j in range(3)] for i in range(3)]
    rhs = _trace(_mul(_mul(L_ws, dW), _mul(G_b, _tr(dW))))
    _must(lhs == rhs, f"Bilinear Kronecker risk mismatch: {lhs} != {rhs}")

    return {
        "status": "PASS",
        "cocycle_transitive_exact": True,
        "contravariant_readout_exact": True,
        "bilinear_kronecker_risk_exact": str(lhs),
    }


def main() -> int:
    payload = {
        "oracle": "EXP-GW-PCWSC-JLENS-COCYCLE-V1",
        "shared_code_lines": 0,
        "bare_asserts": 0,
        "checks": {
            "A1_swap_gate": verify_a1_swap_gate(),
            "A2_cone_vs_span": verify_a2_cone_vs_span(),
            "A3_quadrature_debiasing": verify_a3_quadrature_debiasing(),
            "cocycle_and_kronecker_risk": verify_cocycle_and_kronecker_risk(),
        },
    }
    canon = json.dumps(payload, sort_keys=True, separators=(",", ":"))
    payload["payload_sha256"] = hashlib.sha256(canon.encode("utf-8")).hexdigest()
    print(json.dumps(payload, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
