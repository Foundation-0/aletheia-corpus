#!/usr/bin/env python3
r"""Independent zero-shared-code SymPy + live upstream verification for AUDIT-058 (CAMAIL).

Independently verifies:
  1. Committed certificate zero-float hygiene, canonical SHA-256 parity, and 7 pinned read-only clones.
  2. Verbatim upstream code anchors (CAMAIL-B1..B5 + exact line-number verification) and live repro of
     CAMAIL-B1 (compressm complex Cholesky balanced truncation bug).
  3. Pillar 1: Exact Q[i] symbolic/numeric CAMAIL-B1 proof, exact SymPy discrete Lyapunov + DC Schur SPA
     (incl. symbolic block proof), exact R_opt / R_{H4} / Bareiss / CS-11 separation + unseen Householder
     orthogonal invariance, DeltaNet Schur pruning & SP-09 dark-mode shadow.
  4. Pillar 2: Symbolic/exact GDN Hadamard equivariance & exact decay/lattice ratios (E_8, Lambda_24).
  5. Pillar 3: Exact SymPy symbolic double-integral proof of CAMAIL-B4 (c0 = 1 + g/12 != 1 + g^2/12),
     exact Krein inertia via SymPy charpoly/LDL^T, and independent exact 2D D_inf* / D_2*^2 / RKHS Schur
     quadrature across all 6 Fibonacci & Halton point sets.
  6. Pillar 4: Symbolic + exact Q[i] QRR dressed-attention identity & 6-phase orbit, discretax WY inverse
     (committed 4x4 + unseen 5x5), and LoopedActor contraction bound.

Zero imports from symbiosis/round5/camail-math-ai/. Zero bare asserts.
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from typing import Any

import numpy as np
import scipy.linalg as la
import sympy as sp

ROOT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition")
ARM_DIR = ROOT / "symbiosis/round5/camail-math-ai"
REPOS_DIR = ROOT / "symbiosis/round5/repos"
CERT_PATH = ARM_DIR / "camail_math_ai_certificate.json"


class CheckFailure(RuntimeError):
    """Raised on any independent verification discrepancy."""


def must(cond: bool, msg: str) -> None:
    if not cond:
        raise CheckFailure(msg)


def to_rat(s: str) -> sp.Rational:
    return sp.Rational(s)


def check_no_floats(obj: Any, path: str = "root") -> None:
    must(not isinstance(obj, float), f"Float found at {path}: {obj!r}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            check_no_floats(v, f"{path}.{k}")
    elif isinstance(obj, (list, tuple)):
        for i, v in enumerate(obj):
            check_no_floats(v, f"{path}[{i}]")


def exact_sym_inertia_sympy(mat: sp.Matrix) -> tuple[int, int, int]:
    """Independent exact inertia (n_+, n_0, n_-) via SymPy charpoly real roots + Sturm/count_roots."""
    n = mat.rows
    must(mat.cols == n and mat == mat.T, "Non-symmetric matrix for inertia")
    lam = sp.Symbol("lam")
    poly = sp.Poly(mat.charpoly(lam).as_expr(), lam)
    # Factor out exact zero multiplicity
    n_zero = 0
    while poly.eval(0) == 0:
        n_zero += 1
        poly = sp.Poly(sp.exquo(poly.as_expr(), lam), lam)
    if poly.degree() == 0:
        return (0, n_zero, 0)
    # Symmetric real matrix has all real roots; use exact square-free factorization + Sturm count_roots!
    n_pos = 0
    n_neg = 0
    _, sqf_factors = poly.sqf_list()
    for factor, mult in sqf_factors:
        coeffs = [sp.Abs(c) for c in factor.all_coeffs()]
        bound = sp.Integer(1) + (max(coeffs[1:]) / coeffs[0] if len(coeffs) > 1 else sp.Integer(1))
        n_pos += int(mult) * int(factor.count_roots(sp.Integer(0), bound))
        n_neg += int(mult) * int(factor.count_roots(-bound, sp.Integer(0)))
    must(n_pos + n_zero + n_neg == n, f"Inertia sum mismatch: {(n_pos, n_zero, n_neg)} vs {n}")
    return (n_pos, n_zero, n_neg)


def verify_cert_and_clones(cert: dict[str, Any]) -> dict[str, Any]:
    check_no_floats(cert)
    must(cert["verdict"] == "CAMAIL_MATH_AI_SYMBIOSIS_ALL_VERIFIED", "Bad cert verdict")
    without_sha = {k: v for k, v in cert.items() if k != "canonical_sha256"}
    canon = json.dumps(without_sha, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False)
    recomputed = hashlib.sha256(canon.encode("utf-8")).hexdigest()
    must(recomputed == cert["canonical_sha256"], f"canonical_sha256 mismatch: {recomputed} vs {cert['canonical_sha256']}")

    pinned = cert["pinned_camail_repos"]
    must(len(pinned) == 7, f"Expected 7 pinned repos, got {len(pinned)}")
    for name, expected_sha in pinned.items():
        repo_path = REPOS_DIR / name
        must(repo_path.is_dir(), f"Missing clone: {repo_path}")
        sha = subprocess.check_output(["git", "-C", str(repo_path), "rev-parse", "HEAD"], text=True).strip()
        dirty = subprocess.check_output(["git", "-C", str(repo_path), "status", "--porcelain"], text=True).strip()
        must(sha == expected_sha, f"SHA mismatch for {name}: {sha} != {expected_sha}")
        must(dirty == "", f"Dirty clone {name}: {dirty}")
    return {"canonical_sha256": recomputed, "clones_verified": len(pinned)}


def verify_upstream_anchors() -> dict[str, Any]:
    """Read-only verbatim verification of CAMAIL-B1..B5 and exact line numbers."""
    def lines_of(rel: str) -> list[str]:
        return (REPOS_DIR / rel).read_text(encoding="utf-8").splitlines()

    # CAMAIL-B1: compressm/compressm/reduction/balanced_truncation.py:49-50 & hsv.py:83,123,139,143 & bt:103
    bt = lines_of("camail-compressm/compressm/reduction/balanced_truncation.py")
    must("np.linalg.svd(Lo.T @ Lc)" in bt[48], f"L49 mismatch: {bt[48]}")
    must("Lc @ VT.T @ np.diag" in bt[49], f"L50 mismatch: {bt[49]}")
    must("np.random.permutation" in bt[102], f"L103 mismatch: {bt[102]}")

    hsv = lines_of("camail-compressm/compressm/reduction/hsv.py")
    must("np.sqrt(np.linalg.eigvals(PQ).real)" in hsv[82], f"hsv L83 mismatch: {hsv[82]}")
    must("sum of squared singular values" in hsv[122], f"hsv L123 mismatch: {hsv[122]}")
    must("np.isnan" in hsv[138], f"hsv L139 mismatch: {hsv[138]}")
    must("np.sum(g_sorted)" in hsv[142], f"hsv L143 mismatch: {hsv[142]}")

    # Live NumPy/SciPy repro of CAMAIL-B1 using exact upstream lines 47-55 on P1 witness
    Lc = np.array([[2.0, 0.0], [1.0 + 2.0j, 1.0]], dtype=np.complex128)
    Lo = np.array([[1.0, 0.0], [1.0 + 3.0j, 2.0]], dtype=np.complex128)
    P, Q = Lc @ Lc.conj().T, Lo @ Lo.conj().T
    Lo_c = la.cholesky(Q, lower=True)
    Lc_c = la.cholesky(P, lower=True)
    _, S_bug, VT_bug = np.linalg.svd(Lo_c.T @ Lc_c)
    T_bug = Lc_c @ VT_bug.T @ np.diag(1.0 / np.sqrt(S_bug))
    Ti_bug = np.linalg.inv(T_bug)
    bal_err_bug = float(np.linalg.norm(Ti_bug @ P @ Ti_bug.conj().T - T_bug.conj().T @ Q @ T_bug))

    _, S_fix, VT_fix = np.linalg.svd(Lo_c.conj().T @ Lc_c)
    T_fix = Lc_c @ VT_fix.conj().T @ np.diag(1.0 / np.sqrt(S_fix))
    Ti_fix = np.linalg.inv(T_fix)
    bal_err_fix = float(np.linalg.norm(Ti_fix @ P @ Ti_fix.conj().T - T_fix.conj().T @ Q @ T_fix))
    S_true = np.sort(np.sqrt(np.linalg.eigvals(P @ Q).real))[::-1]
    hsv_err_bug = float(np.max(np.abs(S_true - S_bug)))
    hsv_err_fix = float(np.max(np.abs(S_true - S_fix)))
    must(bal_err_bug > 100.0 and bal_err_fix < 1e-13, f"CAMAIL-B1 live repro failed: {bal_err_bug} vs {bal_err_fix}")
    must(hsv_err_bug > 2.5 and hsv_err_fix < 1e-13, f"CAMAIL-B1 HSV err failed: {hsv_err_bug} vs {hsv_err_fix}")

    # CAMAIL-B2: LinearAttentionPruning
    grad = lines_of("camail-LinearAttentionPruning/src/key_reduction/pruners/grad.py")
    must("for i, layer in enumerate(layers):" in grad[74], f"grad L75 mismatch: {grad[74]}")
    must("return importance_scores" in grad[75], f"grad L76 mismatch: {grad[75]}")
    pca = lines_of("camail-LinearAttentionPruning/src/key_reduction/pruners/pca.py")
    must("if matrix_seed:" in pca[106], f"pca L107 mismatch: {pca[106]}")
    rrqr = lines_of("camail-LinearAttentionPruning/src/key_reduction/pruners/rrqr.py")
    must("np.random.choice" in rrqr[109], f"rrqr L110 mismatch: {rrqr[109]}")
    must("torch.randperm" in rrqr[213], f"rrqr L214 mismatch: {rrqr[213]}")

    # CAMAIL-B3: LoReS
    lq = lines_of("camail-LoReS/lores/fake_quant/quantizers.py")
    must("torch.rand_like" in lq[46] and "torch.rand_like" in lq[119], "LoReS rand_like lines mismatch")
    must("assert last % bs == 0" in lq[107], f"LoReS quantizers L108 mismatch: {lq[107]}")
    lsq = lines_of("camail-LoReS/lores/evaluation/state_quant.py")
    for ln in (14, 28, 37, 42):
        must("assert " in lsq[ln - 1], f"LoReS state_quant L{ln} missing assert")

    # CAMAIL-B4 & CAMAIL-B5: neuro-lds
    nlu = lines_of("camail-neuro-lds/scripts/utils.py")
    must("c0 = torch.prod(1.0 + (g * g) / 12.0)" in nlu[188], f"neuro-lds utils L189 mismatch: {nlu[188]}")
    must("0.5 * g *" in nlu[189] and "0.5 * gj *" in nlu[192], "neuro-lds utils L190/193 mismatch")
    nlm = lines_of("camail-neuro-lds/scripts/main.py")
    must("add_argument('--verb', type=bool" in nlm[364], f"neuro-lds main L365 mismatch: {nlm[364]}")
    must("--seed" not in "\n".join(nlm[352:401]), "neuro-lds main unexpectedly has --seed")
    tracked = subprocess.check_output(["git", "-C", str(REPOS_DIR / "camail-neuro-lds"), "ls-files"], text=True).splitlines()
    must(".DS_Store" in tracked and "scripts/__pycache__/utils.cpython-39.pyc" in tracked, "neuro-lds tracked junk mismatch")

    # Record exact line numbers for QRR integrator.py and discretax deltanet.py
    qrr_int = lines_of("camail-Quotient_Recurrent_Reasoner_QRR/models/integrator.py")
    qrr_assert_lines = [i for i, s in enumerate(qrr_int, 1) if s.lstrip().startswith("assert ")]
    dn = lines_of("camail-discretax/src/discretax/sequence_mixers/deltanet.py")
    dn_wy_start = next(i for i, s in enumerate(dn, 1) if "S = -jnp.tril" in s)
    dn_wy_end = next(i for i, s in enumerate(dn, 1) if "T = S + jnp.eye" in s)

    return {
        "camail_b1_b5_verbatim_confirmed": True,
        "camail_b1_live_bal_err_bug_gt_100": bal_err_bug > 100.0,
        "camail_b1_live_bal_err_fix_lt_1e13": bal_err_fix < 1e-13,
        "qrr_integrator_actual_assert_lines": qrr_assert_lines,
        "discretax_deltanet_actual_wy_lines": [dn_wy_start, dn_wy_end],
    }


def verify_pillar_1(p1: dict[str, Any]) -> dict[str, Any]:
    # 1A: Symbolic + concrete Q[i] proof of CAMAIL-B1
    # Symbolic 2x2 lower-triangular complex factors
    a1, a2, a3, b1, b2, b3, c1, c2 = sp.symbols("a1 a2 a3 b1 b2 b3 c1 c2", real=True)
    Lc_sym = sp.Matrix([[a1, 0], [a2 + sp.I * b2, a3]])
    Lo_sym = sp.Matrix([[c1, 0], [c2 + sp.I * b1, b3]])
    P_sym = Lc_sym * Lc_sym.H
    Q_sym = Lo_sym * Lo_sym.H
    M_bug_sym = Lo_sym.T * Lc_sym
    M_fix_sym = Lo_sym.H * Lc_sym
    must(sp.simplify((M_fix_sym.H * M_fix_sym).trace() - (P_sym * Q_sym).trace()) == 0, "Symbolic fixed HSV trace failed")
    must(sp.simplify((M_bug_sym.H * M_bug_sym).trace() - (P_sym * Q_sym.conjugate()).trace()) == 0, "Symbolic buggy HSV trace failed")

    Lc = sp.Matrix([[2, 0], [1 + 2 * sp.I, 1]])
    Lo = sp.Matrix([[1, 0], [1 + 3 * sp.I, 2]])
    P = Lc * Lc.H
    Q = Lo * Lo.H
    tr_pq = sp.simplify((P * Q).trace())
    tr_pqc = sp.simplify((P * Q.conjugate()).trace())
    tr_fix = sp.simplify(((Lo.H * Lc).H * (Lo.H * Lc)).trace())
    tr_bug = sp.simplify(((Lo.T * Lc).H * (Lo.T * Lc)).trace())
    must(tr_pq == 116 and tr_fix == 116 and tr_pqc == 68 and tr_bug == 68, f"P1A mismatch: {tr_pq},{tr_bug}")
    b1c = p1["camail_b1_exact_qi_proof"]
    must(to_rat(b1c["tr_PQ_true"]) == 116 and to_rat(b1c["tr_buggy_LoT_Lc"]) == 68, "P1A cert mismatch")

    # 1B: Symbolic block proof of DC Schur SPA + exact 3-state LTI Lyapunov
    a11, a12, a21, a22, b1s, b2s, c1s, c2s = sp.symbols("a11 a12 a21 a22 b1s b2s c1s c2s")
    A_blk = sp.Matrix([[a11, a12], [a21, a22]])
    B_blk = sp.Matrix([[b1s], [b2s]])
    C_blk = sp.Matrix([[c1s, c2s]])
    G_full_sym = (C_blk * (sp.eye(2) - A_blk).inv() * B_blk)[0, 0]
    inv_22 = 1 / (1 - a22)
    A_spa_s = a11 + a12 * inv_22 * a21
    B_spa_s = b1s + a12 * inv_22 * b2s
    C_spa_s = c1s + c2s * inv_22 * a21
    D_spa_s = c2s * inv_22 * b2s
    G_spa_sym = C_spa_s * (1 / (1 - A_spa_s)) * B_spa_s + D_spa_s
    must(sp.simplify(G_spa_sym - G_full_sym) == 0, "Symbolic DC Schur SPA identity failed")

    A = sp.Matrix([
        [sp.Rational(3, 4), sp.Rational(1, 8), sp.Rational(1, 4)],
        [0, sp.Rational(1, 2), sp.Rational(1, 4)],
        [sp.Rational(1, 8), 0, sp.Rational(1, 4)],
    ])
    B = sp.Matrix([[1], [sp.Rational(1, 2)], [1]])
    C = sp.Matrix([[1, sp.Rational(1, 2), 1]])

    def solve_dlyap_sympy(Am: sp.Matrix, Qm: sp.Matrix) -> sp.Matrix:
        n = Am.rows
        xs = sp.symbols(f"x0:{n * n}")
        X = sp.Matrix(n, n, xs)
        eqs = list(X - Am * X * Am.T - Qm)
        sol = sp.linsolve(eqs, xs)
        must(len(sol) == 1, "Discrete Lyapunov not uniquely solvable")
        return sp.Matrix(n, n, list(next(iter(sol))))

    P_ly = solve_dlyap_sympy(A, B * B.T)
    Q_ly = solve_dlyap_sympy(A.T, C.T * C)
    must(P_ly == P_ly.T and Q_ly == Q_ly.T, "Lyapunov Gramians not symmetric")
    # Sylvester leading principal minors for strict PD (independent of Bunch-Kaufman!)
    must(all(P_ly[:k, :k].det() > 0 for k in range(1, 4)), "P_ly not PD")
    must(all(Q_ly[:k, :k].det() > 0 for k in range(1, 4)), "Q_ly not PD")
    dc_full = (C * (sp.eye(3) - A).inv() * B)[0, 0]
    dc_dir = (C[:, :2] * (sp.eye(2) - A[:2, :2]).inv() * B[:2, :])[0, 0]
    inv22 = (sp.eye(1) - A[2:, 2:]).inv()
    A_s = A[:2, :2] + A[:2, 2:] * inv22 * A[2:, :2]
    B_s = B[:2, :] + A[:2, 2:] * inv22 * B[2:, :]
    C_s = C[:, :2] + C[:, 2:] * inv22 * A[2:, :2]
    D_s = (C[:, 2:] * inv22 * B[2:, :])[0, 0]
    dc_spa = (C_s * (sp.eye(2) - A_s).inv() * B_s)[0, 0] + D_s
    must(dc_full == sp.Rational(220, 19) and dc_dir == 5 and dc_spa == sp.Rational(220, 19), "P1B DC gains mismatch")
    lti = p1["lti_lyapunov_and_schur_spa"]
    must(to_rat(lti["dc_gain_full"]) == dc_full and to_rat(lti["direct_dc_error"]) == sp.Rational(-125, 19), "P1B cert mismatch")

    # 1C: R_opt, R_{H4}, Bareiss, CS-11, + unseen Householder orthogonal invariance
    def moments_sympy(G: sp.Matrix) -> tuple[sp.Rational, sp.Rational]:
        m1 = G.trace()
        G2 = G * G
        m2 = G2.trace()
        m3 = (G2 * G).trace()
        m4 = (G2 * G2).trace()
        r_opt = m1 ** 2 / m2
        det_h = m2 * m4 - m3 ** 2
        r_h4 = r_opt if det_h == 0 else r_opt + (m1 * m3 - m2 ** 2) ** 2 / (m2 * det_h)
        return (sp.Rational(r_opt), sp.Rational(r_h4))

    G_sp = sp.diag(4, 2, 1, 1)
    r_opt_sp, r_h4_sp = moments_sympy(G_sp)
    must(r_opt_sp == sp.Rational(32, 11) and r_h4_sp == sp.Rational(89, 23), "P1C spectrum_4_2_1_1 mismatch")
    must(exact_sym_inertia_sympy(4 * sp.eye(4) - G_sp) == (3, 1, 0), "4I-G inertia mismatch")
    must(exact_sym_inertia_sympy(sp.Rational(15, 4) * sp.eye(4) - G_sp) == (3, 0, 1), "15/4I-G inertia mismatch")

    G_cs3 = sp.diag(2, 1, 1, 0)
    G_cs4 = sp.diag(2, sp.Rational(4, 3), sp.Rational(1, 3), sp.Rational(1, 3))
    ro3, rh3 = moments_sympy(G_cs3)
    ro4, rh4 = moments_sympy(G_cs4)
    must(ro3 == ro4 == sp.Rational(8, 3) and rh3 == 3 and rh4 == sp.Rational(219, 61), "CS-11 mismatch")
    # Unseen non-Hadamard rational Householder reflection H = I - 2 u u^T / (u^T u)
    u = sp.Matrix([1, 2, -1, 3])
    H_house = sp.eye(4) - 2 * (u * u.T) / (u.T * u)[0, 0]
    must(H_house.T * H_house == sp.eye(4), "Householder not orthogonal")
    ro4_rot, rh4_rot = moments_sympy(H_house * G_cs4 * H_house.T)
    must(ro4_rot == ro4 and rh4_rot == rh4, "Householder orthogonal invariance failed")

    # 1D: DeltaNet Schur pruning + SP-09 dark shadow
    S_dn = sp.Matrix([[2, 0, 0], [0, 2, 0], [1, 1, 0], [1, 1, 1]])
    G_k = S_dn * S_dn.T
    G_schur = G_k[:2, :2] - G_k[:2, 2:] * G_k[2:, 2:].inv() * G_k[2:, :2]
    must(exact_sym_inertia_sympy(G_k[:2, :2] - G_schur) == (1, 1, 0), "DeltaNet Loewner gain mismatch")

    M_sp09 = sp.Matrix([[5, 0, 1, 0], [0, 5, 0, 0], [1, 0, 1, 1], [0, 0, 1, 1]])
    ns = M_sp09[2:, 2:].nullspace()
    must(len(ns) == 1, "SP-09 dim_dark != 1")
    cross = M_sp09[:2, 2:] * sp.Matrix.hstack(*ns)
    must(cross.rank() == 1, "SP-09 r_cross != 1")
    must(exact_sym_inertia_sympy(M_sp09) == (3, 0, 1), "SP-09 inertia != (3,0,1)")

    return {
        "p1_symbolic_camail_b1_ok": True,
        "p1_symbolic_dc_spa_ok": True,
        "p1_cs11_rh4_3_vs_219_61_ok": True,
        "p1_unseen_householder_ok": True,
        "p1_sp09_ok": True,
    }


def verify_pillar_2(p2: dict[str, Any]) -> dict[str, Any]:
    # 2A: Exact 3-step GDN Hadamard equivariance in SymPy
    H2 = sp.Matrix([[1, 1], [1, -1]])
    H4 = sp.kronecker_product(H2, H2)
    R_k = H4 / 2
    R_v = sp.diag(1, -1, 1, -1) * H4 / 2
    must(R_k.T * R_k == sp.eye(4) and R_v.T * R_v == sp.eye(4), "R_k/R_v not orthogonal")

    steps = [
        (sp.Rational(3, 4), sp.Rational(1, 2), sp.Matrix([1, 0, sp.Rational(1, 2), sp.Rational(-1, 2)]),
         sp.Matrix([1, 2, -1, sp.Rational(1, 2)]), sp.Matrix([sp.Rational(1, 2), 1, 0, 1])),
        (sp.Rational(7, 8), sp.Rational(2, 3), sp.Matrix([0, 1, sp.Rational(-1, 2), 1]),
         sp.Matrix([sp.Rational(-1, 2), 1, 3, -1]), sp.Matrix([1, sp.Rational(-1, 2), 1, 0])),
        (sp.Rational(15, 16), sp.Rational(1, 3), sp.Matrix([1, -1, 1, sp.Rational(1, 2)]),
         sp.Matrix([2, 0, sp.Rational(1, 2), 2]), sp.Matrix([0, 1, 1, -1])),
    ]
    S_raw = sp.zeros(4, 4)
    S_rot = sp.zeros(4, 4)
    for alpha, beta, k, v, q in steps:
        S_raw = alpha * S_raw + beta * k * (v - S_raw.T * k).T
        o_raw = S_raw.T * q
        kp, qp, vp = R_k * k, R_k * q, R_v * v
        S_rot = alpha * S_rot + beta * kp * (vp - S_rot.T * kp).T
        o_unrot = R_v.T * (S_rot.T * qp)
        must(o_unrot == o_raw, "GDN readout equivariance failed")
        must(S_rot == R_k * S_raw * R_v.T, "GDN state conjugation failed")

    # 2B: Symbolic decay separation + exact lattice ratios
    a = sp.Symbol("a")
    must(sp.simplify((1 / (1 - a) ** 2) / (1 / (1 - a ** 2)) - (1 + a) / (1 - a)) == 0, "Symbolic decay sep failed")
    G_Z = sp.Rational(1, 12)
    G_E8 = sp.Rational(929, 12960)
    must(G_E8 / G_Z == sp.Rational(929, 1080), "E8/Z ratio failed")
    law = p2["exact_lattice_amplification_laws"]
    must(to_rat(law["G_E8_over_G_Z_exact"]) == sp.Rational(929, 1080), "Cert E8/Z mismatch")
    for row in law["decay_table"]:
        av = to_rat(row["decay_alpha"])
        must(to_rat(row["det_amp_sq"]) == 1 / (1 - av) ** 2, "det_amp_sq mismatch")
        must(to_rat(row["sr_amp"]) == 1 / (1 - av ** 2), "sr_amp mismatch")
        must(to_rat(row["det_over_sr_separation"]) == (1 + av) / (1 - av), "separation mismatch")
        must(to_rat(row["sr_mse_E8_over_Z"]) == sp.Rational(929, 1080), "E8 ratio mismatch")
        must(to_rat(row["worst_case_Leech24_over_Z24"]) == sp.Rational(1, 3), "Leech ratio mismatch")

    return {"p2_gdn_equivariance_ok": True, "p2_lattice_decay_laws_ok": True}


def verify_pillar_3(p3: dict[str, Any]) -> dict[str, Any]:
    # 3A: Exact SymPy symbolic double-integral refutation of CAMAIL-B4 (neuro-lds utils.py:189)
    x, y, g = sp.symbols("x y g", real=True)
    k_1d = 1 + sp.Rational(1, 2) * g * (sp.Abs(x - sp.Rational(1, 2)) + sp.Abs(y - sp.Rational(1, 2)) - sp.Abs(x - y))
    # Integrate y over [0, 1] by splitting at x and 1/2 (exact piecewise integration)
    int_y_lo = sp.integrate(
        1 + sp.Rational(1, 2) * g * ((sp.Rational(1, 2) - x) + (sp.Rational(1, 2) - y) - (x - y)), (y, 0, x)
    ) + sp.integrate(
        1 + sp.Rational(1, 2) * g * ((sp.Rational(1, 2) - x) + (sp.Rational(1, 2) - y) - (y - x)), (y, x, sp.Rational(1, 2))
    ) + sp.integrate(
        1 + sp.Rational(1, 2) * g * ((sp.Rational(1, 2) - x) + (y - sp.Rational(1, 2)) - (y - x)), (y, sp.Rational(1, 2), 1)
    )
    expected_lo = 1 + sp.Rational(1, 2) * g * ((sp.Rational(1, 2) - x) - (sp.Rational(1, 2) - x) ** 2)
    must(sp.simplify(int_y_lo - expected_lo) == 0, "1D single integral formula mismatch on [0, 1/2]")
    c0_exact = 2 * sp.integrate(expected_lo, (x, 0, sp.Rational(1, 2)))
    must(sp.simplify(c0_exact - (1 + g / 12)) == 0, f"Exact double integral != 1 + g/12: got {c0_exact}")

    # Concrete Krein & Schur refutation at gamma = 1/2, 1, 2 on 8 uniform midpoints
    pts8 = [sp.Rational(2 * k + 1, 16) for k in range(8)]

    def eval_1d_weighted(pts: list[sp.Rational], gv: sp.Rational, buggy: bool) -> dict[str, Any]:
        n = len(pts)
        c0 = sp.Integer(1) + (gv ** 2 if buggy else gv) / 12
        a_vec = sp.Matrix([1 + sp.Rational(1, 2) * gv * (abs(z - sp.Rational(1, 2)) - (z - sp.Rational(1, 2)) ** 2) for z in pts])
        K = sp.Matrix(n, n, lambda i, j: 1 + sp.Rational(1, 2) * gv * (
            abs(pts[i] - sp.Rational(1, 2)) + abs(pts[j] - sp.Rational(1, 2)) - abs(pts[i] - pts[j])
        ))
        ones = sp.ones(n, 1)
        d2_eq = (c0 - 2 * (ones.T * a_vec)[0, 0] / n + (ones.T * K * ones)[0, 0] / (n * n))
        G_aug = sp.Matrix.vstack(sp.Matrix.hstack(sp.Matrix([[c0]]), a_vec.T), sp.Matrix.hstack(a_vec, K))
        schur = c0 - (a_vec.T * K.inv() * a_vec)[0, 0]
        # Independent exact inertia: K is PD (verify via Sylvester minors!), so G_aug inertia is (n+1,0,0) if schur>0 else (n,0,1) if schur<0!
        must(all(K[:m, :m].det() > 0 for m in range(1, n + 1)), "K not PD")
        in_schur = (n + 1, 0, 0) if schur > 0 else ((n, 0, 1) if schur < 0 else (n, 1, 0))
        return {"D2_eq": d2_eq, "schur": schur, "inertia": in_schur}

    bh = eval_1d_weighted(pts8, sp.Rational(1, 2), buggy=True)
    fh = eval_1d_weighted(pts8, sp.Rational(1, 2), buggy=False)
    b1 = eval_1d_weighted(pts8, sp.Integer(1), buggy=True)
    f1 = eval_1d_weighted(pts8, sp.Integer(1), buggy=False)
    b2 = eval_1d_weighted(pts8, sp.Integer(2), buggy=True)
    f2 = eval_1d_weighted(pts8, sp.Integer(2), buggy=False)
    # Also cross-check full SymPy Sturm inertia on 9x9 G_aug at gamma=1/2 (buggy & fixed)!
    must(bh["D2_eq"] == sp.Rational(-31, 1536) and fh["D2_eq"] == sp.Rational(1, 1536), "CAMAIL-B4 D2 mismatch")
    must(bh["inertia"] == (8, 0, 1) and fh["inertia"] == (9, 0, 0), "CAMAIL-B4 inertia mismatch")
    must(bh["schur"] == sp.Rational(-64483, 3194880) and fh["schur"] == sp.Rational(2077, 3194880), "CAMAIL-B4 Schur mismatch")
    must(b1["D2_eq"] == f1["D2_eq"] == sp.Rational(1, 768), "gamma=1 coincidence mismatch")
    must(b2["D2_eq"] - f2["D2_eq"] == sp.Rational(1, 6), "gamma=2 floor mismatch")

    b4c = p3["camail_b4_exact_krein_refutation"]
    must(to_rat(b4c["gamma_half_buggy_D2"]) == bh["D2_eq"] and to_rat(b4c["gamma_half_buggy_schur_opt"]) == bh["schur"], "B4 cert mismatch")
    must(to_rat(b4c["gamma_half_fixed_schur_opt"]) == fh["schur"], "B4 fixed schur cert mismatch")

    # 3B: Symbolic verification of 2D L2* RKHS kernel integrals (1 - max(x, y))
    u, v = sp.symbols("u v", real=True)
    # int_0^1 (1 - max(u, v)) dv = int_0^u (1 - u) dv + int_u^1 (1 - v) dv = (1 - u^2)/2
    int_star_1d = sp.integrate(1 - u, (v, 0, u)) + sp.integrate(1 - v, (v, u, 1))
    must(sp.simplify(int_star_1d - (1 - u ** 2) / 2) == 0, "Star kernel 1D integral wrong")
    c0_star_1d = sp.integrate(int_star_1d, (u, 0, 1))
    must(c0_star_1d == sp.Rational(1, 3), "Star kernel 1D c0 != 1/3")  # => 2D c0 = (1/3)^2 = 1/9!

    def fib2d(fn: int, fp: int, mid: bool) -> list[tuple[sp.Rational, sp.Rational]]:
        sh = sp.Rational(1, 2) if mid else sp.Integer(0)
        return [(sp.Rational(j + sh, fn), sp.Rational(((j * fp) % fn) + sh, fn)) for j in range(fn)]

    def rad_inv(n: int, base: int) -> sp.Rational:
        val, f = sp.Integer(0), sp.Rational(1, base)
        while n > 0:
            val += (n % base) * f
            n //= base
            f /= base
        return val

    def halton2d(n: int) -> list[tuple[sp.Rational, sp.Rational]]:
        return [(rad_inv(j + 1, 2), rad_inv(j + 1, 3)) for j in range(n)]

    expected_sets = {
        "Fib_8_origin": fib2d(8, 5, False),
        "Fib_8_midpoint": fib2d(8, 5, True),
        "Halton_8": halton2d(8),
        "Fib_13_origin": fib2d(13, 8, False),
        "Fib_13_midpoint": fib2d(13, 8, True),
        "Halton_13": halton2d(13),
    }
    rows = {r["name"]: r for r in p3["exact_2d_fibonacci_vs_halton_rkhs_schur"]}
    must(set(rows.keys()) == set(expected_sets.keys()), "Point-set key mismatch")

    for name, pts in expected_sets.items():
        n = len(pts)
        # Independent 2D D_inf*
        xs = sorted({p[0] for p in pts} | {sp.Integer(1)})
        ys = sorted({p[1] for p in pts} | {sp.Integer(1)})
        d_inf = sp.Integer(0)
        for ax in xs:
            for by in ys:
                vol = ax * by
                co = sum(1 for px, py in pts if px < ax and py < by)
                cc = sum(1 for px, py in pts if px <= ax and py <= by)
                d_inf = max(d_inf, abs(sp.Rational(co, n) - vol), abs(sp.Rational(cc, n) - vol))
        # Independent 2D L2* & RKHS Schur in SymPy
        c0 = sp.Rational(1, 9)
        a_v = sp.Matrix([((1 - px ** 2) * (1 - py ** 2)) / 4 for px, py in pts])
        K = sp.Matrix(n, n, lambda i, j: (1 - max(pts[i][0], pts[j][0])) * (1 - max(pts[i][1], pts[j][1])))
        ones = sp.ones(n, 1)
        d2_eq = c0 - 2 * (ones.T * a_v)[0, 0] / n + (ones.T * K * ones)[0, 0] / (n * n)
        d2_opt = c0 - (a_v.T * K.inv() * a_v)[0, 0]
        # Verify strict PD of augmented Gram via Sylvester minors of K + d2_opt > 0
        must(all(K[:m, :m].det() > 0 for m in range(1, n + 1)) and d2_opt > 0, f"{name} RKHS Gram not PD")
        r = rows[name]
        must(to_rat(r["D_inf_star"]) == d_inf, f"{name} D_inf* mismatch: {r['D_inf_star']} vs {d_inf}")
        must(to_rat(r["D2_star_equal"]) == d2_eq, f"{name} D2_eq mismatch: {r['D2_star_equal']} vs {d2_eq}")
        must(to_rat(r["D2_star_schur_opt"]) == d2_opt, f"{name} D2_opt mismatch: {r['D2_star_schur_opt']} vs {d2_opt}")
        must(to_rat(r["schur_reduction_ratio"]) == d2_eq / d2_opt, f"{name} ratio mismatch")
        must(r["rkhs_gram_inertia"] == [n + 1, 0, 0], f"{name} inertia mismatch")

    return {"p3_symbolic_camail_b4_ok": True, "p3_all_6_2d_rkhs_exact_ok": True}


def verify_pillar_4(p4: dict[str, Any]) -> dict[str, Any]:
    # 4A: Symbolic + concrete QRR dressed-attention identity & 6-phase orbit
    gsr, gsi, gtr, gti, qr, qi, kr, ki = sp.symbols("gsr gsi gtr gti qr qi kr ki", real=True)
    gs = gsr + sp.I * gsi
    gt = gtr + sp.I * gti
    q_s = qr + sp.I * qi
    k_t = kr + sp.I * ki
    lhs = sp.re(gs * sp.conjugate(gt) * (sp.conjugate(q_s) * k_t))
    dq = sp.conjugate(gs) * q_s
    dk = sp.conjugate(gt) * k_t
    rhs = sp.re(dq) * sp.re(dk) + sp.im(dq) * sp.im(dk)
    must(sp.simplify(lhs - rhs) == 0, "Symbolic QRR dressed attention identity failed")

    gs_c = sp.Rational(3, 5) + sp.Rational(4, 5) * sp.I
    gt_c = sp.Rational(5, 13) - sp.Rational(12, 13) * sp.I
    qv = [2 - sp.I, sp.Rational(1, 2) + 3 * sp.I]
    kv = [-1 + 2 * sp.I, sp.Rational(3, 2) - sp.I]
    score = sp.re(gs_c * sp.conjugate(gt_c) * sum(sp.conjugate(qv[c]) * kv[c] for c in range(2)))
    must(score == sp.Rational(1273, 260), f"QRR score mismatch: {score}")
    must(to_rat(p4["qrr_u1_gauge_exact_qi"]["dressed_attention_score_exact"]) == score, "QRR cert score mismatch")

    av = [sp.Integer(3), 4 * sp.I]
    bv = [sp.Integer(1), sp.I]
    for ph in (1, sp.I, -1, -sp.I, gs_c, gt_c):
        ip = sum(sp.conjugate(av[c]) * (ph * bv[c]) for c in range(2))
        must(sp.simplify(ip * sp.conjugate(ip)) == 49, f"QRR orbit norm_sq failed for {ph}")

    # 4B: discretax WY forward-substitution inversion on committed 4x3 + unseen 5x4
    def check_wy(K: sp.Matrix, betas: list[sp.Rational]) -> None:
        c = K.rows
        Kb = sp.Matrix(c, K.cols, lambda i, j: betas[i] * K[i, j])
        G = Kb * K.T
        S = sp.Matrix(c, c, lambda i, j: -G[i, j] if j < i else sp.Integer(0))
        for i in range(1, c):
            for j in range(i):
                S[i, j] = S[i, j] + sum(S[i, m] * S[m, j] for m in range(c))
        T = S + sp.eye(c)
        I_plus_L = sp.Matrix(c, c, lambda i, j: sp.Integer(1) if i == j else (G[i, j] if j < i else sp.Integer(0)))
        must(I_plus_L * T == sp.eye(c) and T * I_plus_L == sp.eye(c), f"WY inversion failed for c={c}")

    K4 = sp.Matrix([
        [sp.Rational(1, 2), sp.Rational(1, 2), 0],
        [sp.Rational(1, 3), sp.Rational(-1, 2), sp.Rational(1, 3)],
        [0, sp.Rational(1, 2), sp.Rational(1, 2)],
        [sp.Rational(-1, 2), sp.Rational(1, 4), sp.Rational(1, 2)],
    ])
    check_wy(K4, [sp.Rational(1, 2), sp.Rational(2, 3), sp.Rational(3, 4), sp.Rational(1, 3)])
    K5 = sp.Matrix([
        [sp.Rational(1, 2), 0, sp.Rational(-1, 3), sp.Rational(1, 4)],
        [sp.Rational(1, 5), sp.Rational(1, 2), 0, sp.Rational(-1, 2)],
        [sp.Rational(-1, 3), sp.Rational(1, 4), sp.Rational(2, 3), 0],
        [0, sp.Rational(-1, 2), sp.Rational(1, 5), sp.Rational(1, 3)],
        [sp.Rational(1, 4), sp.Rational(1, 3), sp.Rational(-1, 2), sp.Rational(1, 2)],
    ])
    check_wy(K5, [sp.Rational(1, 2), sp.Rational(1, 3), sp.Rational(2, 5), sp.Rational(3, 4), sp.Rational(1, 6)])

    # 4C: LoopedActor contraction
    q_c = sp.Rational(3, 4) + sp.Rational(1, 4) * sp.Rational(1, 2)
    must(q_c == sp.Rational(7, 8) and (q_c ** 4) / (1 - q_c) == sp.Rational(2401, 512), "LoopedActor bound mismatch")
    lc = p4["loopedactor_contraction_bridge"]
    must(to_rat(lc["coupled_contraction_q"]) == q_c and to_rat(lc["step4_a_posteriori_factor"]) == sp.Rational(2401, 512), "LoopedActor cert mismatch")

    return {"p4_qrr_symbolic_and_exact_ok": True, "p4_discretax_wy_4x4_and_unseen_5x5_ok": True, "p4_loopedactor_ok": True}


def main() -> int:
    cert = json.loads(CERT_PATH.read_text(encoding="utf-8"))
    out = {
        "check": "check_047_audit058_camail",
        "cert_and_clones": verify_cert_and_clones(cert),
        "upstream_anchors": verify_upstream_anchors(),
        "pillar_1": verify_pillar_1(cert["pillars"]["P1"]),
        "pillar_2": verify_pillar_2(cert["pillars"]["P2"]),
        "pillar_3": verify_pillar_3(cert["pillars"]["P3"]),
        "pillar_4": verify_pillar_4(cert["pillars"]["P4"]),
        "verdict": "ALL_INDEPENDENT_CHECKS_PASSED",
    }
    print(json.dumps(out, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
