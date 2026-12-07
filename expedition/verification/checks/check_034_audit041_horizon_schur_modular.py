#!/usr/bin/env python3
"""
check_034_audit041_horizon_schur_modular.py
Independent zero-shared-code SymPy verification for AUDIT-041 (Round 3B Arm H1:
symbiosis/round3/hawking-bridge/horizon_schur_modular/).

Verifies:
  1. JSON artifact contains ZERO floats and passes exact schema/R3 checks.
  2. Part 1 (H1-A1): Independent Descartes-sign-change symmetric inertia + SymPy pinv()
     for G_psd, G_IB, S_E, Krein couplings (r_cross=1,2 + unseen dense rank-2 coupling),
     M_hyp, and fresh unseen GL(2,Q) x GL(3,Q) x GL(2,Q) congruence invariance.
  3. Part 2 (H1-A2): Independent SymPy Householder construction of N=6 pure-Q state,
     matrix-reshaped partial trace rho_E/rho_I, Schmidt moments m=1..4, exact match of
     all 7 JSON curve rows (R_opt, R_H4, rank, ceil, thermal breach), strict turnaround,
     and fresh unseen O(8,Q) local gauge invariance at t=3.
  4. Part 3 (H1-B):
     - SYMBOLIC SymPy proof of classical diagonal Plucker Schur gap for arbitrary p00..p11.
     - SYMBOLIC SymPy proof of ALL 3 Werner closed forms for arbitrary symbolic q AND
       arbitrary symbolic O(2) pointer rotation U(t) (rational stereographic parametrization):
       O_clock(q), reciprocal su(2) duality D_AA = lam(q) I_3 / S_mod = lam(q)^{-1} I_3,
       and C_GKSL(q, U) == (32/3) O_clock(q) identically independent of U in O(2).
     - Exact SymPy verification of Regime 4 generic non-commuting entangled holonomy
       C_schur + fresh unseen O(2,Q) x O(2,Q) gauge invariance ((8,15,17) x (7,24,25)).
     - SYMBOLIC SymPy proof of the 16x16 GKSL Lindblad-Zeno Schur complement over Q(i)
       for arbitrary symbolic (g, gamma): -S_Zeno[ZI,ZI] == 2*g^2/gamma, -S_Zeno[IX,IX] == 0.
"""
from __future__ import annotations

import json
from pathlib import Path
from typing import Any

import sympy as sp

RESULTS_PATH = Path(
    "[REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/round3/hawking-bridge/"
    "horizon_schur_modular/probe_h1_horizon_schur_modular_results.json"
)


def must(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"AUDIT-041 CHECK FAILED: {msg}")


def has_any_float(obj: Any) -> bool:
    if isinstance(obj, float):
        return True
    if isinstance(obj, dict):
        return any(has_any_float(v) for v in obj.values())
    if isinstance(obj, list):
        return any(has_any_float(v) for v in obj)
    return False


def symmetric_inertia_descartes(M: sp.Matrix) -> tuple[int, int, int]:
    """Exact inertia (n_pos, n_zero, n_neg) of a real rational symmetric matrix
    via Descartes' rule of signs on det(xI - M), which is EXACT because all
    eigenvalues of a real symmetric matrix are real. Zero shared code with Bunch-Kaufman.
    """
    must(M.rows == M.cols and M == M.T, "Matrix must be square symmetric for Descartes inertia")
    x = sp.Symbol("_x_inertia")
    poly = sp.Poly(M.charpoly(x).as_expr(), x, domain="QQ")
    coeffs = poly.all_coeffs()  # descending powers of x: c_n, ..., c_0
    # Strip trailing zeros for multiplicity of eigenvalue 0
    n_zero = 0
    while coeffs and coeffs[-1] == 0:
        coeffs.pop()
        n_zero += 1

    def sign_changes(seq: list[sp.Rational]) -> int:
        nz = [1 if c > 0 else -1 for c in seq if c != 0]
        return sum(1 for a, b in zip(nz, nz[1:]) if a * b < 0)

    n_pos = sign_changes(coeffs)
    # p(-x): flip signs of odd-degree terms in deflated polynomial
    deg = len(coeffs) - 1
    alt_coeffs = [c * ((-1) ** (deg - idx)) for idx, c in enumerate(coeffs)]
    n_neg = sign_changes(alt_coeffs)
    must(n_pos + n_zero + n_neg == M.rows, f"Descartes sum mismatch: {(n_pos, n_zero, n_neg)}")
    return (n_pos, n_zero, n_neg)


def frob2_sp(M: sp.Matrix) -> sp.Expr:
    return sp.simplify(sum(M[i, j] ** 2 for i in range(M.rows) for j in range(M.cols)))


def parse_rat(s: str) -> sp.Rational:
    return sp.Rational(s)


def verify_part1(res_p1: dict[str, Any]) -> dict[str, Any]:
    L = sp.Matrix([
        [2, 1, 1, 0, 0, 0, 0],
        [0, 1, -1, 0, 0, 0, 0],
        [0, 0, 1, 0, 0, 2, 1],
        [0, 0, -1, 0, 0, 0, 1],
        [0, 0, 1, 0, 0, 0, 0],
    ])
    G_psd = L.T * L
    idx_I, idx_B, idx_E = [0, 1], [2, 3, 4], [5, 6]
    idx_IB = idx_I + idx_B

    G_IE = G_psd.extract(idx_I, idx_E)
    must(G_IE == sp.zeros(2, 2), "G_IE not zero")

    G_II = G_psd.extract(idx_I, idx_I)
    G_IB = G_psd.extract(idx_I, idx_B)
    G_BI = G_psd.extract(idx_B, idx_I)
    G_BB = G_psd.extract(idx_B, idx_B)
    G_BE = G_psd.extract(idx_B, idx_E)
    G_EB = G_psd.extract(idx_E, idx_B)
    G_EE = G_psd.extract(idx_E, idx_E)
    G_IB_IB = G_psd.extract(idx_IB, idx_IB)
    G_E_IB = G_psd.extract(idx_E, idx_IB)
    G_IB_E = G_psd.extract(idx_IB, idx_E)

    k_soft = 3 - G_BB.rank()
    must(k_soft == 2, f"Expected k_soft=2, got {k_soft}")

    in_G = symmetric_inertia_descartes(G_psd)
    in_IB = symmetric_inertia_descartes(G_IB_IB)
    G_BB_eff = G_BB - G_BI * G_II.inv() * G_IB
    S_E_iter = G_EE - G_EB * G_BB_eff.pinv() * G_BE
    S_E_direct = G_EE - G_E_IB * G_IB_IB.pinv() * G_IB_E
    must(S_E_iter == S_E_direct, "Iterated vs direct SymPy pinv Schur mismatch")
    in_SE = symmetric_inertia_descartes(S_E_direct)

    must(in_G == (5, 2, 0), f"in_G={in_G}")
    must(in_IB == (3, 2, 0), f"in_IB={in_IB}")
    must(in_SE == (2, 0, 0), f"in_SE={in_SE}")
    must(tuple(in_IB[i] + in_SE[i] for i in range(3)) == in_G, "Haynsworth additivity failed")

    # Match JSON
    psd_json = res_p1["psd_screened_horizon"]
    must(psd_json["inertia_G_psd"] == list(in_G), "JSON inertia_G_psd mismatch")
    must(psd_json["inertia_G_IB"] == list(in_IB), "JSON inertia_G_IB mismatch")
    must(psd_json["inertia_S_E"] == list(in_SE), "JSON inertia_S_E mismatch")
    must(psd_json["k_soft_dim_ker_G_BB"] == k_soft, "JSON k_soft mismatch")

    # Soft-charge shadow rank
    J_bulk_B = sp.Matrix([[1, 0, 0]])
    J_soft_B = sp.Matrix([[1, 2, 0], [0, 1, 3]])
    S_soft = J_soft_B * J_soft_B.T - (J_soft_B * J_bulk_B.T) * (J_bulk_B * J_bulk_B.T).inv() * (J_bulk_B * J_soft_B.T)
    must(S_soft.rank() == k_soft, "S_soft rank != k_soft")

    # Fresh UNSEEN GL(2,Q) x GL(3,Q) x GL(2,Q) gauge transformation
    T_I = sp.Matrix([[5, -3], [2, 7]])
    T_B = sp.Matrix([[2, 1, -3], [1, -4, 2], [3, 0, 5]])
    T_E = sp.Matrix([[-7, 4], [3, -5]])
    must(T_I.det() != 0 and T_B.det() != 0 and T_E.det() != 0, "Fresh gauge blocks singular")
    T_full = sp.diag(T_I, T_B, T_E)
    G_gauged = T_full.T * G_psd * T_full
    must(symmetric_inertia_descartes(G_gauged) == in_G, "Fresh GL gauge changed inertia")
    must(3 - G_gauged.extract(idx_B, idx_B).rank() == k_soft, "Fresh GL gauge changed k_soft")
    S_E_gauged = (
        G_gauged.extract(idx_E, idx_E)
        - G_gauged.extract(idx_E, idx_IB) * G_gauged.extract(idx_IB, idx_IB).pinv() * G_gauged.extract(idx_IB, idx_E)
    )
    must(S_E_gauged == T_E.T * S_E_direct * T_E, "Fresh GL(V_E) covariance mismatch")

    # Krein r_cross = 1, 2 + fresh GL invariance
    for r_cross in (1, 2):
        G_lor = G_psd.copy()
        G_lor[3, 5] = G_lor[5, 3] = sp.Rational(3, 2)
        if r_cross == 2:
            G_lor[4, 6] = G_lor[6, 4] = sp.Rational(-5, 4)
        in_lor = symmetric_inertia_descartes(G_lor)
        in_lor_g = symmetric_inertia_descartes(T_full.T * G_lor * T_full)
        must(in_lor == (5, 2 - r_cross, r_cross), f"Krein inertia r_cross={r_cross}: {in_lor}")
        must(in_lor_g == in_lor, f"Fresh GL changed Krein inertia at r_cross={r_cross}")
        must(res_p1["lorentzian_krein_horizon_coupling"][f"r_cross_{r_cross}"]["inertia_exact"] == list(in_lor), "JSON Krein mismatch")

    # Unseen dense non-diagonal rank-2 null coupling on (b1,b2) <-> (e0,e1)
    G_lor_unseen = G_psd.copy()
    C_unseen = sp.Matrix([[sp.Rational(7, 3), sp.Rational(-2, 5)], [sp.Rational(11, 7), sp.Rational(13, 11)]])
    must(C_unseen.rank() == 2, "Unseen coupling rank != 2")
    for a in range(2):
        for b in range(2):
            G_lor_unseen[3 + a, 5 + b] = C_unseen[a, b]
            G_lor_unseen[5 + b, 3 + a] = C_unseen[a, b]
    in_unseen = symmetric_inertia_descartes(G_lor_unseen)
    must(in_unseen == (5, 0, 2), f"Unseen dense rank-2 Krein inertia={in_unseen}")

    # Pure null-to-null M_hyp
    M_hyp = sp.Matrix([
        [0, 0, sp.Rational(3, 2), 0],
        [0, 0, 0, sp.Rational(-5, 4)],
        [sp.Rational(3, 2), 0, 0, 0],
        [0, sp.Rational(-5, 4), 0, 0],
    ])
    must(symmetric_inertia_descartes(M_hyp) == (2, 0, 2), "M_hyp inertia != (2,0,2)")

    return {
        "in_G_psd": list(in_G),
        "in_S_E": list(in_SE),
        "fresh_GL_covariance": True,
        "unseen_dense_krein_r2_inertia": list(in_unseen),
    }


def verify_part2(res_p2: dict[str, Any]) -> dict[str, Any]:
    N = 6
    dim = 1 << N
    psi = sp.Matrix([1 if i == 0 else 0 for i in range(dim)])

    def apply_hh(x: sp.Matrix, v: sp.Matrix) -> sp.Matrix:
        return x - (sp.Rational(2) * (v.T * x)[0] / (v.T * v)[0]) * v

    v1 = sp.Matrix([(1 if ((i & 1) ^ ((i >> 2) & 1) ^ ((i >> 4) & 1)) else -1) + ((i % 3) - 1) for i in range(dim)])
    v2 = sp.Matrix([(2 if ((i >> 1) & 1) and ((i >> 3) & 1) else -1) + (((i * 7) % 5) - 2) for i in range(dim)])
    v3 = sp.Matrix([((i * 11 + 3) % 7) - 3 for i in range(dim)])
    psi = apply_hh(apply_hh(apply_hh(psi, v1), v2), v3)
    must((psi.T * psi)[0] == 1, "Pure state norm^2 != 1")

    curve = res_p2["curve"]
    must(len(curve) == N + 1, "Curve length != 7")
    r_opts: list[sp.Rational] = []

    for t in range(N + 1):
        d_E = 1 << t
        d_I = 1 << (N - t)
        Psi = sp.Matrix(d_E, d_I, list(psi))
        rho_E = Psi * Psi.T
        rho_I = Psi.T * Psi

        must(rho_E.trace() == 1 and rho_I.trace() == 1, f"Trace != 1 at t={t}")
        rho_E2 = rho_E * rho_E
        rho_I2 = rho_I * rho_I
        tr2_E, tr2_I = rho_E2.trace(), rho_I2.trace()
        tr3_E, tr3_I = (rho_E2 * rho_E).trace(), (rho_I2 * rho_I).trace()
        tr4_E, tr4_I = (rho_E2 * rho_E2).trace(), (rho_I2 * rho_I2).trace()
        must(tr2_E == tr2_I and tr3_E == tr3_I and tr4_E == tr4_I, f"Schmidt duality m=2..4 failed at t={t}")

        r_opt = sp.Rational(1) / tr2_E
        r_h4 = (tr2_E * tr2_E) / tr4_E
        rk = rho_E.rank()
        row = curve[t]
        must(parse_rat(row["R_opt_exact"]) == r_opt, f"R_opt mismatch at t={t}")
        must(parse_rat(row["R_H4_exact"]) == r_h4, f"R_H4 mismatch at t={t}")
        must(row["exact_rank_rho_E"] == rk, f"Rank mismatch at t={t}")
        must(sp.ceiling(r_opt) == row["R_opt_ceil_lower_bound"], f"Ceil mismatch at t={t}")
        must(1 <= r_opt <= rk <= min(d_E, d_I), f"R_opt bound violated at t={t}")
        must(1 <= r_h4 <= rk, f"R_H4 bound violated at t={t}")
        must(row["thermal_breaches_interior_wall"] == (d_E > d_I), f"Thermal breach flag wrong at t={t}")
        r_opts.append(r_opt)

        if t == 3:
            # Fresh UNSEEN O(8, Q) Householder rotation
            v_fresh = sp.Matrix([5, -3, 7, 1, -2, 4, -6, 3])
            U_fresh = sp.eye(8) - sp.Rational(2) * (v_fresh * v_fresh.T) / (v_fresh.T * v_fresh)[0]
            must(U_fresh.T * U_fresh == sp.eye(8), "Fresh U_fresh not orthogonal")
            rho_rot = U_fresh * rho_E * U_fresh.T
            rho_rot2 = rho_rot * rho_rot
            must(rho_rot2.trace() == tr2_E, "Fresh O(8,Q) broke m=2")
            must((rho_rot2 * rho_rot).trace() == tr3_E, "Fresh O(8,Q) broke m=3")
            must((rho_rot2 * rho_rot2).trace() == tr4_E, "Fresh O(8,Q) broke m=4")

    must(r_opts[0] == 1 and r_opts[6] == 1, "Start/end R_opt != 1")
    must(r_opts[0] < r_opts[1] < r_opts[2] < r_opts[3], "Rise phase failed")
    must(r_opts[3] > r_opts[4] > r_opts[5] > r_opts[6], "Fall phase failed")
    return {
        "N_qubits": N,
        "peak_t3_R_opt": str(r_opts[3]),
        "peak_t3_R_opt_lt_8": bool(r_opts[3] <= 8),
        "fresh_O8Q_m2_m3_m4_invariant": True,
    }


def build_basis16_sympy() -> list[sp.Matrix]:
    I2 = sp.eye(2)
    Z2 = sp.Matrix([[1, 0], [0, -1]])
    X2 = sp.Matrix([[0, 1], [1, 0]])
    A2 = sp.Matrix([[0, 1], [-1, 0]])
    E2s = [
        sp.Matrix([[1, 0], [0, 0]]),
        sp.Matrix([[0, 1], [0, 0]]),
        sp.Matrix([[0, 0], [1, 0]]),
        sp.Matrix([[0, 0], [0, 1]]),
    ]
    return [sp.kronecker_product(e, op) for op in (I2, Z2, X2, A2) for e in E2s]


def modular_diag_sympy(rho: sp.Matrix, basis16: list[sp.Matrix]) -> dict[str, Any]:
    rho_inv = rho.inv()
    D = sp.zeros(16, 16)
    for c in range(16):
        DB = rho * basis16[c] * rho_inv
        for r in range(16):
            D[r, c] = sp.simplify((basis16[r].T * DB).trace() / 2)
    D_AA = D[:4, :4]
    D_Ap = D[:4, 4:]
    D_pA = D[4:, :4]
    D_pp = D[4:, 4:]
    S_mod = sp.simplify(D_AA - D_Ap * D_pp.inv() * D_pA)

    # Exact Schur-inverse duality S_mod == ([D^{-1}]_AA)^{-1}
    D_inv_AA = D.inv()[:4, :4]
    must(sp.simplify(S_mod - D_inv_AA.inv()) == sp.zeros(4, 4), "Symbolic/exact Schur-inverse duality failed")

    # Reduced rho_A and Delta_A
    rho_A = sp.Matrix([
        [rho[0, 0] + rho[1, 1], rho[0, 2] + rho[1, 3]],
        [rho[2, 0] + rho[3, 1], rho[2, 2] + rho[3, 3]],
    ])
    ra_inv = rho_A.inv()
    E2s = [
        sp.Matrix([[1, 0], [0, 0]]),
        sp.Matrix([[0, 1], [0, 0]]),
        sp.Matrix([[0, 0], [1, 0]]),
        sp.Matrix([[0, 0], [0, 1]]),
    ]
    Delta_A = sp.zeros(4, 4)
    for c in range(4):
        dE = rho_A * E2s[c] * ra_inv
        for r in range(4):
            Delta_A[r, c] = sp.simplify((E2s[r].T * dE).trace())

    comm = sp.simplify(S_mod * Delta_A - Delta_A * S_mod)
    gap = sp.simplify(D_AA - S_mod)
    return {
        "D_AA": D_AA,
        "S_mod": S_mod,
        "Delta_A": Delta_A,
        "O_clock": frob2_sp(D_pA),
        "G_schur": frob2_sp(gap),
        "C_schur": frob2_sp(comm),
    }


def gksl_comm_norm2_sympy(rho: sp.Matrix, M_ext: sp.Matrix) -> sp.Expr:
    must(sp.simplify(M_ext * M_ext - sp.eye(2)) == sp.zeros(2, 2), "M_ext^2 != I2")
    rho_inv = rho.inv()
    L = sp.kronecker_product(M_ext, sp.eye(2))
    tot = sp.Integer(0)
    for r in range(4):
        for c in range(4):
            E = sp.zeros(4, 4)
            E[r, c] = 1
            DE = rho * E * rho_inv
            L_DE = L * DE * L - DE
            LE = L * E * L - E
            D_LE = rho * LE * rho_inv
            diff = sp.simplify(L_DE - D_LE)
            tot += sum(diff[i, j] ** 2 for i in range(4) for j in range(4))
    return sp.simplify(tot)


def verify_part3(res_p3: dict[str, Any]) -> dict[str, Any]:
    basis16 = build_basis16_sympy()

    # 1. SYMBOLIC PROOF: Classical diagonal Plucker Schur gap for arbitrary symbolic p00..p11
    p00, p01, p10, p11 = sp.symbols("p00 p01 p10 p11", positive=True)
    rho_diag_sym = sp.diag(p00, p01, p10, p11)
    d_sym = modular_diag_sympy(rho_diag_sym, basis16)
    plucker_sym = (p00 * p11 - p01 * p10) ** 2 / (2 * p10 * p11 * (p00 * p11 + p01 * p10))
    must(
        sp.simplify((d_sym["D_AA"][1, 1] - d_sym["S_mod"][1, 1]) - plucker_sym) == 0,
        "Symbolic classical Plucker Schur gap proof failed",
    )
    must(sp.simplify(d_sym["C_schur"]) == 0, "Symbolic diagonal C_schur != 0")

    # Verify Regime 2 JSON numbers
    subs_cl = {p00: sp.Rational(4, 10), p01: sp.Rational(1, 10), p10: sp.Rational(1, 10), p11: sp.Rational(4, 10)}
    r2_json = res_p3["regime_2_classical_correlated"]
    must(sp.simplify(d_sym["O_clock"].subs(subs_cl)) == parse_rat(r2_json["O_clock"]), "Regime 2 O_clock mismatch")
    must(sp.simplify(d_sym["G_schur"].subs(subs_cl)) == parse_rat(r2_json["G_schur"]), "Regime 2 G_schur mismatch")
    must(sp.simplify(plucker_sym.subs(subs_cl)) == parse_rat(r2_json["plucker_gap_01_exact_match"]), "Regime 2 Plucker gap mismatch")
    rho_cl = rho_diag_sym.subs(subs_cl)
    Z2 = sp.Matrix([[1, 0], [0, -1]])
    X2 = sp.Matrix([[0, 1], [1, 0]])
    must(gksl_comm_norm2_sympy(rho_cl, Z2) == 0, "Regime 2 C_gksl(Z) != 0")
    must(gksl_comm_norm2_sympy(rho_cl, X2) == parse_rat(r2_json["C_gksl_X_wrong_basis_nonzero"]), "Regime 2 C_gksl(X) mismatch")

    # 2. SYMBOLIC PROOF: Isotropic Werner rho_W(q) for arbitrary symbolic q & arbitrary O(2) U(t)!
    q = sp.Symbol("q")
    a = (1 - q) / 4
    h = q / 2
    rho_W = sp.Matrix([
        [a + h, 0, 0, h],
        [0, a, 0, 0],
        [0, 0, a, 0],
        [h, 0, 0, a + h],
    ])
    dw = modular_diag_sympy(rho_W, basis16)
    cf_clock = 24 * q**2 * (1 + 2 * q + 3 * q**2) / ((1 - q) ** 2 * (1 + 3 * q) ** 2)
    cf_gksl = 256 * q**2 * (1 + 2 * q + 3 * q**2) / ((1 - q) ** 2 * (1 + 3 * q) ** 2)
    lam_q = (1 + q) ** 2 / ((1 - q) * (1 + 3 * q))

    must(sp.simplify(dw["O_clock"] - cf_clock) == 0, "Symbolic Werner O_clock closed form failed")
    must(sp.simplify(dw["C_schur"]) == 0, "Symbolic Werner C_schur != 0")

    # Exact su(2) subspace (3 traceless vectors in {E00, E01, E10, E11} basis):
    # v_1 = E01 = [0,1,0,0], v_2 = E10 = [0,0,1,0], v_3 = E00 - E11 = [1,0,0,-1], plus identity [1,0,0,1]
    B_su2 = sp.Matrix([
        [1, 0, 0, 1],
        [0, 1, 0, 0],
        [0, 0, 1, 0],
        [1, 0, 0, -1],
    ]).T  # columns are [I, E01, E10, Z]
    D_AA_su2 = sp.simplify(B_su2.inv() * dw["D_AA"] * B_su2)
    S_mod_su2 = sp.simplify(B_su2.inv() * dw["S_mod"] * B_su2)
    must(
        sp.simplify(D_AA_su2 - sp.diag(1, lam_q, lam_q, lam_q)) == sp.zeros(4, 4),
        f"D_AA on I+su(2) mismatch: {D_AA_su2}",
    )
    must(
        sp.simplify(S_mod_su2 - sp.diag(1, 1 / lam_q, 1 / lam_q, 1 / lam_q)) == sp.zeros(4, 4),
        f"S_mod on I+su(2) mismatch: {S_mod_su2}",
    )

    # Arbitrary symbolic orthogonal rotation U(t) in SO(2) via stereographic t (covers ALL rotations + Z reflection):
    t_sym = sp.Symbol("t")
    c_t = (1 - t_sym**2) / (1 + t_sym**2)
    s_t = (2 * t_sym) / (1 + t_sym**2)
    U_t = sp.Matrix([[c_t, -s_t], [s_t, c_t]])
    M_ext_t = sp.simplify(U_t * Z2 * U_t.T)
    c_gksl_sym = gksl_comm_norm2_sympy(rho_W, M_ext_t)
    must(sp.simplify(c_gksl_sym - cf_gksl) == 0, f"Symbolic Werner C_gksl(q, U(t)) mismatch: {c_gksl_sym}")
    must(sp.simplify(c_gksl_sym - sp.Rational(32, 3) * dw["O_clock"]) == 0, "Symbolic 32/3 proportionality failed")
    # Also check improper reflection U_refl = U(t) * X2 -> U_refl Z U_refl^T = -M_ext_t (identical D[-L] == D[L])
    must(sp.simplify(gksl_comm_norm2_sympy(rho_W, -M_ext_t) - cf_gksl) == 0, "Improper O(2) reflection failed")

    # Verify all 5 JSON Werner rows against symbolic formulas
    for row in res_p3["regime_3_werner_entangled_closed_forms"]["rows_verified_pure_Q"]:
        qv = parse_rat(row["q"])
        must(sp.simplify(cf_clock.subs(q, qv)) == parse_rat(row["O_clock_exact"]), f"Werner row O_clock q={qv}")
        must(sp.simplify(cf_gksl.subs(q, qv)) == parse_rat(row["C_gksl_constant_over_O2Q_exact"]), f"Werner row C_gksl q={qv}")
        must(sp.simplify(lam_q.subs(q, qv)) == parse_rat(row["D_AA_su2_eig_lam_q"]), f"Werner row lam_q q={qv}")
        must(sp.simplify((1 / lam_q).subs(q, qv)) == parse_rat(row["S_mod_su2_eig_inv_lam_q"]), f"Werner row 1/lam_q q={qv}")

    # 3. Regime 4 Generic Non-Commuting Entangled State + FRESH UNSEEN O(2,Q) x O(2,Q) invariance
    v1 = sp.Matrix([2, 0, 0, 1])
    v2 = sp.Matrix([0, 1, 2, 1])
    rho_gen = (
        sp.Rational(2, 5) * (v1 * v1.T) / 5
        + sp.Rational(2, 5) * (v2 * v2.T) / 6
        + sp.Rational(1, 20) * sp.eye(4)
    )
    dg = modular_diag_sympy(rho_gen, basis16)
    r4_json = res_p3["regime_4_generic_noncommuting_entangled"]
    must(dg["O_clock"] == parse_rat(r4_json["O_clock"]), "Regime 4 O_clock mismatch")
    must(dg["G_schur"] == parse_rat(r4_json["G_schur"]), "Regime 4 G_schur mismatch")
    must(dg["C_schur"] == parse_rat(r4_json["C_schur_nonzero_holonomy"]), "Regime 4 C_schur mismatch")
    must(dg["C_schur"] > 0, "Regime 4 C_schur not positive")

    # Fresh UNSEEN Pythagorean O(2,Q) x O(2,Q): (8,15,17) and (7,24,25) (with reflection!)
    U_A_fresh = sp.Matrix([[sp.Rational(8, 17), sp.Rational(15, 17)], [sp.Rational(15, 17), sp.Rational(-8, 17)]])
    U_B_fresh = sp.Matrix([[sp.Rational(7, 25), sp.Rational(-24, 25)], [sp.Rational(24, 25), sp.Rational(7, 25)]])
    U_loc = sp.kronecker_product(U_A_fresh, U_B_fresh)
    must(U_loc.T * U_loc == sp.eye(4), "Fresh U_loc not orthogonal")
    dg_rot = modular_diag_sympy(U_loc * rho_gen * U_loc.T, basis16)
    must(
        dg_rot["O_clock"] == dg["O_clock"]
        and dg_rot["G_schur"] == dg["G_schur"]
        and dg_rot["C_schur"] == dg["C_schur"],
        "Fresh O(2,Q) x O(2,Q) gauge invariance failed on Regime 4",
    )

    # 4. SYMBOLIC PROOF: 16x16 GKSL Lindblad-Zeno Schur Bridge over Q(i) for arbitrary symbolic (g, gamma)
    g_sym, gam_sym = sp.symbols("g gamma", positive=True)
    pI = sp.eye(2)
    pX = sp.Matrix([[0, 1], [1, 0]])
    pY = sp.Matrix([[0, -sp.I], [sp.I, 0]])
    pZ = sp.Matrix([[1, 0], [0, -1]])
    paulis = [("I", pI), ("X", pX), ("Y", pY), ("Z", pZ)]
    slow_b = [(f"{na}{nb}", sp.kronecker_product(ma, mb)) for na, ma in [("I", pI), ("Z", pZ)] for nb, mb in paulis]
    fast_b = [(f"{na}{nb}", sp.kronecker_product(ma, mb)) for na, ma in [("X", pX), ("Y", pY)] for nb, mb in paulis]
    pbasis = slow_b + fast_b

    H_hor = g_sym * sp.kronecker_product(pX, pX)
    L_mon = sp.kronecker_product(pZ, pI)
    L_mat = sp.zeros(16, 16)
    for c, (_, Bc) in enumerate(pbasis):
        tot_op = -sp.I * (H_hor * Bc - Bc * H_hor) + gam_sym * (L_mon * Bc * L_mon - Bc)
        for r, (_, Br) in enumerate(pbasis):
            L_mat[r, c] = sp.simplify((Br.H * tot_op).trace() / 4)

    L_ss = L_mat[:8, :8]
    L_sf = L_mat[:8, 8:]
    L_fs = L_mat[8:, :8]
    L_ff = L_mat[8:, 8:]
    S_zeno = sp.simplify(L_ss - L_sf * L_ff.inv() * L_fs)
    slow_names = [nm for nm, _ in slow_b]
    idx_ZI = slow_names.index("ZI")
    idx_IX = slow_names.index("IX")
    zi_rate_sym = sp.simplify(-S_zeno[idx_ZI, idx_ZI])
    ix_rate_sym = sp.simplify(-S_zeno[idx_IX, idx_IX])
    must(zi_rate_sym == 2 * g_sym**2 / gam_sym, f"Symbolic ZI Zeno rate={zi_rate_sym}")
    must(ix_rate_sym == 0, f"Symbolic IX Zeno rate={ix_rate_sym}")
    # Evaluate at g=3/2, gamma=25
    zi_val = zi_rate_sym.subs({g_sym: sp.Rational(3, 2), gam_sym: sp.Rational(25)})
    gk_json = res_p3["gksl_zeno_schur_bridge_Qi"]
    must(zi_val == parse_rat(gk_json["ZI_zeno_schur_decay_rate_exact"]) == sp.Rational(9, 50), "ZI Zeno numeric mismatch")
    must(parse_rat(gk_json["IX_commuting_sector_rate_exact"]) == 0, "IX Zeno numeric mismatch")

    return {
        "symbolic_plucker_gap_proved": True,
        "symbolic_werner_O_clock_proved": True,
        "symbolic_werner_su2_reciprocal_proved": True,
        "symbolic_werner_C_gksl_O2_constant_and_32_over_3_proved": True,
        "regime4_C_schur_exact": str(dg["C_schur"]),
        "regime4_fresh_O2QxO2Q_invariant": True,
        "symbolic_gksl_zeno_16x16_proved": True,
        "symbolic_zeno_slow_diag": {slow_names[i]: str(sp.simplify(-S_zeno[i, i])) for i in range(8)},
    }


def main() -> None:
    data = json.loads(RESULTS_PATH.read_text(encoding="utf-8"))
    must(not has_any_float(data), "Float detected in probe_h1_horizon_schur_modular_results.json!")
    must(data["oracle_class"] == "exact", "Unexpected oracle_class")
    must(data["honest_novelty_claim"] == "N1", "Unexpected honest_novelty_claim")
    must(data["zero_floats_pure_Q_Qi"] is True, "zero_floats_pure_Q_Qi not True")
    must(data["r3_negative_controls"]["all_r3_rejected"] is True, "R3 not all rejected")
    must(data["r3_negative_controls"]["count"] == 8, "R3 count != 8")

    p1 = verify_part1(data["part1_tripartite_singular_horizon_haynsworth_krein"])
    p2 = verify_part2(data["part2_unitary_page_turnaround_r_opt_r_h4"])
    p3 = verify_part3(data["part3_four_regime_modular_schur_gksl"])

    summary = {
        "audit": "AUDIT-041",
        "zero_floats_in_json": True,
        "part1": p1,
        "part2": p2,
        "part3": p3,
        "verdict": "ALL_INDEPENDENT_SYMBOLIC_AND_EXACT_CHECKS_PASSED",
    }
    print(json.dumps(summary, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
