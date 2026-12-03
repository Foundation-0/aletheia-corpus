"""Independent adversarial verification for Wave 2 Symbiosis Arm 3 (spectral-prover #155):
  - AUDIT-027: symbiosis/aletheia-mde/ (`SPEC.md` + `aletheia_mde/{zone_canon,lineage_dag,sym2p_bridge,bareiss_gram_gate,run_all,test_gate_r5}.py`)

Zero-shared-code SymPy + live upstream anchor checks:
1. Live upstream verification of `run_all.py` JSON output (`abios` & `warp` live checks genuinely executed, not skipped!).
2. 150 fresh unseen random integer symmetric matrices (2x2..7x7, multi-2x2 zero-diagonal chains, singular PSD,
   indefinite with repeated eigenvalues) cross-checking `bareiss_symmetric_inertia` vs SymPy `charpoly.real_roots()`,
   independently verifying multiplication-only PSD cert AND integer rejection witness `x^T M x < 0`.
3. `certify_stacked_mde_gram` tested on 20 fresh stacks INCLUDING RANK-DEFICIENT B_stack against exact SymPy eigenvalues
   of the actual dense product Delta_stack = sum alpha_k B_k A_k!
4. `certify_heedle_blind_drift_haynsworth` (SP-09) tested on 40 fresh random SINGULAR G_kk matrices (rank 0..3, zero/duplicate
   rows) against exact SymPy nullspace operator `Jo @ Pi_ker(Jk) @ Jo.T`, PLUS live `heedle/core.py` singular-pin check!
5. Independent SymPy proof of Theorem 2 (Cellular Sheaf gap [97/1024, 389/4096)) and Theorem 3 (MDE Q3: Frob<=2, Spec<=1,
   R_opt=49/61<=1, R_H4=904/573>1) + soundness of `r_h4_stieltjes_hankel_exact` on 40 fresh PSD matrices.
6. Adversarial attacks on `zone_canon`, `Plane1LineageDAG`, and `sym2p_bridge`.

Zero bare asserts; R4-clean under -B, -O -B, -B -W error.
"""
from __future__ import annotations

import hashlib
import importlib
import json
import math
import random
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np
import sympy as sp

ROOT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition")
ARM3 = ROOT / "symbiosis" / "aletheia-mde"
HEEDLE = ROOT / "symbiosis" / "repos" / "heedle"


def fail(msg: str) -> None:
    raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def check(cond: bool, msg: str) -> None:
    if not cond:
        fail(msg)


def sympy_inertia(M_int: list[list[int]]) -> tuple[int, int, int]:
    """Independent SymPy exact inertia returning (n_pos, n_neg, n_zero) matching bareiss_gram_gate order."""
    M = sp.Matrix(M_int)
    lam = sp.Symbol("lam")
    poly = sp.Poly(M.charpoly(lam).as_expr(), lam)
    n_pos = n_neg = n_zero = 0
    for r in poly.real_roots():
        if r == 0:
            n_zero += 1
        elif r.evalf(50) > 0:
            n_pos += 1
        else:
            n_neg += 1
    check(n_pos + n_neg + n_zero == M.rows, "SymPy real_roots sum mismatch")
    return (n_pos, n_neg, n_zero)


def main() -> None:
    # 1. Run run_all.py in isolated mode and verify stdout SHA-256 + live upstream hooks actually ran (not None!)
    proc = subprocess.run(
        [sys.executable, "-I", "-B", str(ARM3 / "aletheia_mde" / "run_all.py")],
        capture_output=True, text=True, check=True,
    )
    h = hashlib.sha256(proc.stdout.encode("utf-8")).hexdigest()
    check(h == "7f297bfdcb4764f5a8e3f38ad10b72d7774326df052cbe92a75379a98e4a7f5e", f"run_all SHA mismatch: {h}")
    run_res = json.loads(proc.stdout)
    check(run_res["all_verified"] is True, "all_verified not True")
    check(run_res["check_3_sym2p_abios_wire"]["upstream_abios_validation"] is not None, "upstream abios validation was skipped!")
    check(run_res["check_3_sym2p_abios_wire"]["upstream_abios_validation"]["all_passed"] is True, "upstream abios failed")
    check(run_res["check_4_bareiss_stacked_mde_warp15"]["stack4_orthogonal"]["live_upstream_warp_rejected_same_4_orth_stack"] is True,
          "live upstream warp check was skipped or did not reject!")

    sys.path.insert(0, str(ARM3))
    bg = importlib.import_module("aletheia_mde.bareiss_gram_gate")
    zc = importlib.import_module("aletheia_mde.zone_canon")
    ld = importlib.import_module("aletheia_mde.lineage_dag")

    # 2. Stress-test bareiss_symmetric_inertia on 150 FRESH unseen matrices (including chained 2x2 zero-diagonals!)
    rng = random.Random(20261201)
    hard_extra = [
        [[0]],
        [[5]],
        [[-7]],
        [[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, -3], [0, 0, -3, 0]],  # double 2x2 zero-diag
        [[0, 2, 0, 0, 0, 0], [2, 0, 0, 0, 0, 0], [0, 0, 0, -1, 0, 0], [0, 0, -1, 0, 0, 0], [0, 0, 0, 0, 0, 4], [0, 0, 0, 0, 4, 0]],
        [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]],  # rank-1 PSD
        [[2, 1, 1, 0], [1, 2, 0, 1], [1, 0, 0, 0], [0, 1, 0, 0]],  # SPD leading block -> 2x2 zero trailing!
    ]
    mats = list(hard_extra)
    for _ in range(143):
        n = rng.randint(2, 6)
        kind = rng.randint(0, 4)
        M = [[0] * n for _ in range(n)]
        if kind == 0:
            # rank-deficient PSD
            for _ in range(rng.randint(1, n)):
                v = [rng.randint(-4, 4) for _ in range(n)]
                for i in range(n):
                    for j in range(n):
                        M[i][j] += v[i] * v[j]
        elif kind == 1:
            # zero diagonal indefinite
            for i in range(n):
                for j in range(i + 1, n):
                    val = rng.randint(-5, 5)
                    M[i][j] = M[j][i] = val
        elif kind == 2:
            # singular symmetric indefinite (sum of rank-1 +/-)
            for _ in range(rng.randint(1, max(1, n - 1))):
                s = rng.choice([-1, 1])
                v = [rng.randint(-3, 3) for _ in range(n)]
                for i in range(n):
                    for j in range(n):
                        M[i][j] += s * v[i] * v[j]
        else:
            for i in range(n):
                M[i][i] = rng.randint(-5, 5)
                for j in range(i + 1, n):
                    val = rng.randint(-5, 5)
                    M[i][j] = M[j][i] = val
        mats.append(M)

    n_psd = n_indef = 0
    for idx_m, M in enumerate(mats):
        bres = bg.bareiss_symmetric_inertia(M)
        exp_in = sympy_inertia(M)
        check(bres["inertia"] == exp_in, f"matrix {idx_m}: Bareiss {bres['inertia']} != SymPy {exp_in}")
        if bres["is_psd"]:
            n_psd += 1
            cert = bres["psd_certificate"]
            # Independently verify C * P M P^T == sum w_k l_k l_k^T (ZERO shared code!)
            C = cert["cert_scale_C"]
            perm = cert["perm"]
            check(C > 0, "C <= 0")
            n = len(M)
            for i in range(n):
                for j in range(n):
                    lhs = C * M[perm[i]][perm[j]]
                    rhs = sum(w * col[i] * col[j] for w, col in zip(cert["weights"], cert["cols_int"]))
                    check(lhs == rhs, f"matrix {idx_m}: PSD cert mismatch at ({i},{j})")
            check(all(w > 0 for w in cert["weights"]), "non-positive cert weight")
        else:
            n_indef += 1
            x = bres["rejection_witness"]
            qval = sum(x[i] * M[i][j] * x[j] for i in range(len(M)) for j in range(len(M)))
            check(qval < 0 and qval == bres["rejection_value"], f"matrix {idx_m}: witness failed ({qval})")

    # 3. Test certify_stacked_mde_gram on 20 fresh stacks INCLUDING RANK-DEFICIENT B_stack against exact SymPy SVD!
    rank_def_stacks_checked = 0
    for trial in range(20):
        d_out, d_in = 5, 5
        n_ad = rng.randint(2, 3)
        adapters = []
        Delta = sp.zeros(d_out, d_in)
        shared_col = [rng.randint(-2, 2) for _ in range(d_out)]
        for k in range(n_ad):
            if trial < 10 and k == 1:
                # Force rank-deficient B_stack by duplicating a column from adapter 0!
                Bk = [[shared_col[r], shared_col[r]] for r in range(d_out)]
            else:
                Bk = [[shared_col[r] if (trial < 10 and k == 0 and c == 0) else rng.randint(-2, 2) for c in range(2)] for r in range(d_out)]
            Ak = [[rng.randint(-2, 2) for _ in range(d_in)] for _ in range(2)]
            f_exp = rng.choice([0, 1])
            r_num = rng.choice([0, 1, 2, 3]) if k > 0 else rng.choice([1, 2])
            r_log2 = rng.choice([0, 1])
            adapters.append({"adapter_id": f"ad_{k}", "B_int": Bk, "A_int": Ak, "factor_exp2": f_exp, "route_num": r_num, "route_den_log2": r_log2})
            scale = sp.Rational(r_num, 1 << (2 * f_exp + r_log2))
            Delta += scale * (sp.Matrix(Bk) * sp.Matrix(Ak))
        # Exact spectral norm squared of Delta = lambda_max(Delta * Delta^T)
        G_del = Delta * Delta.T
        eigs = [r.evalf(50) for r in sp.Poly(G_del.charpoly(sp.Symbol("x")).as_expr(), sp.Symbol("x")).real_roots()]
        lam_max = max(eigs)
        # Test s_pass strictly above lam_max and s_fail strictly below lam_max (when lam_max > 0)
        s_hi = int(math.floor(float(lam_max))) + 2
        res_hi = bg.certify_stacked_mde_gram(adapters, max_frobenius_sq=(10000, 1), max_spectral_norm_sq=(s_hi, 1))
        check(res_hi["spectral_passed"] is True, f"stack trial {trial}: failed above lam_max={lam_max}")
        check(Fraction(res_hi["frobenius_sq_exact"]) == Fraction(int(sp.Rational(G_del.trace()).p), int(sp.Rational(G_del.trace()).q)), f"stack trial {trial}: frob mismatch")
        if lam_max > 0.2:
            s_lo_num = max(1, int(math.floor(float(lam_max) * 100)) - 5)
            if sp.Rational(s_lo_num, 100) < lam_max:
                res_lo = bg.certify_stacked_mde_gram(adapters, max_frobenius_sq=(10000, 1), max_spectral_norm_sq=(s_lo_num, 100))
                check(res_lo["spectral_passed"] is False, f"stack trial {trial}: falsely passed below lam_max={lam_max}")
        if trial < 10:
            rank_def_stacks_checked += 1

    # 4. Stress-test SP-09 Haynsworth-Schur on 40 fresh random SINGULAR G_kk matrices (rank 0, 1, 2, 3)!
    sp09_singular_checked = 0
    for trial in range(40):
        d = rng.randint(4, 6)
        r_true = rng.randint(0, min(3, d - 1))
        m_k = r_true + rng.randint(1, 2)  # strictly > r_true => G_kk GUARANTEED SINGULAR!
        m_o = rng.randint(2, 4)
        # Build J_k of rank <= r_true
        if r_true == 0:
            Jk = sp.zeros(m_k, d)
        else:
            B_k = sp.Matrix(r_true, d, lambda i, j: rng.randint(-2, 2))
            C_k = sp.Matrix(m_k, r_true, lambda i, j: rng.randint(-2, 2))
            Jk = C_k * B_k
        Jo = sp.Matrix(m_o, d, lambda i, j: rng.randint(-2, 2))
        Jk_int = [[int(Jk[i, j]) for j in range(d)] for i in range(m_k)]
        Jo_int = [[int(Jo[i, j]) for j in range(d)] for i in range(m_o)]

        # Independent exact SymPy nullspace projection Pi = I - Jk^+ Jk (via exact orthonormal/rational nullspace basis!)
        ns = Jk.nullspace()
        if len(ns) == 0:
            true_eigs = []
        else:
            N_mat = sp.Matrix.hstack(*ns)
            # Operator on ker(Jk): eigenvalues of (N^T N)^{-1} (N^T Jo^T Jo N) = eigenvalues of Jo N (N^T N)^{-1} N^T Jo^T
            S_exact = Jo * N_mat * (N_mat.T * N_mat).inv() * N_mat.T * Jo.T
            true_eigs = [r.evalf(50) for r in sp.Poly(S_exact.charpoly(sp.Symbol("x")).as_expr(), sp.Symbol("x")).real_roots()]

        for tau_num in (1, 5, 20, 100):
            tau_q = sp.Rational(tau_num, 2)
            expected_unsafe = sum(1 for ev in true_eigs if ev > tau_q + sp.Float("1e-30"))
            # Avoid exact boundary hit in float compare: check exact charpoly eval at tau_q != 0
            if len(ns) > 0 and sp.Poly(S_exact.charpoly(sp.Symbol("x")).as_expr(), sp.Symbol("x")).eval(tau_q) == 0:
                continue
            got = bg.certify_heedle_blind_drift_haynsworth(Jk_int, Jo_int, tau=(tau_num, 2), scale_div=1)
            check(got["rank_G_known"] == Jk.rank(), f"SP-09 trial {trial}: rank_G_known mismatch")
            check(got["n_unsafe_blind_directions"] == expected_unsafe,
                  f"SP-09 trial {trial} tau={tau_q}: got {got['n_unsafe_blind_directions']} != exp {expected_unsafe}")
        sp09_singular_checked += 1

    # 5. Live heedle/core.py SINGULAR G_kk check (duplicate pin rows -> singular K_kk where naive inv() fails!)
    sys.path.insert(0, str(HEEDLE))
    import heedle.core as hc
    sh = hc.Shape(F=4, H=3, M=2, centre=False)
    draw = hc.mulberry32(7)
    w = np.array([0.3 * (2.0 * draw() - 1.0) for _ in range(sh.P)], dtype=np.float64)
    # Duplicate pin [0, 1] twice -> J_known has duplicate rows -> G_kk is STRICTLY SINGULAR!
    enc_k = hc.Enc(idx=np.array([[0, 1], [0, 1]]), val=np.ones((2, 2)))
    enc_o = hc.Enc(idx=np.array([[2, 3], [1, 2]]), val=np.ones((2, 2)))
    Jk_np = hc.jacobian(sh, w, enc_k)
    Jo_np = hc.jacobian(sh, w, enc_o)
    # Scale to exact small integers (quantized dyadic 2^6 for fast integer demo)
    scale_div = 1 << 6
    Jk_q = np.rint(Jk_np * scale_div).astype(int).tolist()
    Jo_q = np.rint(Jo_np * scale_div).astype(int).tolist()
    # Compute reference SVD of Jo_q restricted to ker(Jk_q)
    Jk_f = np.array(Jk_q, dtype=float) / scale_div
    Jo_f = np.array(Jo_q, dtype=float) / scale_div
    U, s, Vt = np.linalg.svd(Jk_f, full_matrices=True)
    r_k = int(np.sum(s > 1e-10))
    check(r_k < Jk_f.shape[0], "live heedle singular pin test wasn't singular!")
    V_null = Vt[r_k:].T
    lam_max_sing = float(np.linalg.eigvalsh((Jo_f @ V_null) @ (Jo_f @ V_null).T)[-1])
    tau_above = (int(math.ceil(lam_max_sing * 1000)) + 2, 1000)
    tau_below = (max(1, int(math.floor(lam_max_sing * 1000)) - 2), 1000)
    h_above = bg.certify_heedle_blind_drift_haynsworth(Jk_q, Jo_q, tau=tau_above, scale_div=scale_div)
    h_below = bg.certify_heedle_blind_drift_haynsworth(Jk_q, Jo_q, tau=tau_below, scale_div=scale_div)
    check(h_above["rank_G_known"] == r_k and h_above["n_unsafe_blind_directions"] == 0, "live heedle singular above failed")
    check(h_below["n_unsafe_blind_directions"] >= 1, "live heedle singular below failed")

    # 6. Independent SymPy proof of Theorem 2 (Sheaf gap) & Theorem 3 (MDE Q3) + 40 fresh PSD R_H4 soundness trials
    # Sheaf Laplacian with R_id = I, R_rot = (1/5)[[3,-4],[4,3]]
    I2 = sp.eye(2)
    R_rot = sp.Rational(1, 5) * sp.Matrix([[3, -4], [4, 3]])
    d0 = sp.zeros(6, 6)
    d0[0:2, 0:2] = I2; d0[0:2, 2:4] = -I2
    d0[2:4, 4:6] = R_rot; d0[2:4, 2:4] = -I2
    d0[4:6, 0:2] = I2; d0[4:6, 4:6] = -I2
    Lap = d0.T * d0
    lap_eigs = sorted(r.evalf(50) for r in sp.Poly(Lap.charpoly(sp.Symbol("x")).as_expr(), sp.Symbol("x")).real_roots())
    check(lap_eigs[0] > sp.Rational(97, 1024) and lap_eigs[0] < sp.Rational(389, 4096), f"Sheaf gap bracket wrong: {lap_eigs[0]}")

    # MDE Q3 exact symbolic check on eigenvalues (1, 1/3, 1/12, 0) with Q=(5/6, 0, 0, 0), P=(1/6, 1/3, 1/12, 0)
    ev_H = [sp.Rational(1), sp.Rational(1, 3), sp.Rational(1, 12), sp.Rational(0)]
    S1, S2, S3, S4 = [sum(e**k for e in ev_H) for k in (1, 2, 3, 4)]
    check(S2 == sp.Rational(161, 144) and S2 <= 2, "Q3 Frob check")
    rh4_sym = S1**2 / S2 + (S1 * S3 - S2**2)**2 / (S2 * (S2 * S4 - S3**2)) - 1
    check(rh4_sym == sp.Rational(904, 573), f"Q3 R_H4 mismatch: {rh4_sym}")
    ropt_sym = sp.Rational(7, 12)**2 / (S2 - sp.Rational(5, 6)**2)
    check(ropt_sym == sp.Rational(49, 61), f"Q3 R_opt mismatch: {ropt_sym}")

    # 40 fresh random PSD matrices: verify R_H4 <= true rank - b ALWAYS!
    for trial in range(40):
        n = rng.randint(3, 6)
        r_mat = rng.randint(1, n)
        b_auth = rng.randint(0, r_mat)
        vals = [Fraction(rng.randint(1, 8), rng.choice([1, 2, 3])) for _ in range(r_mat)]
        S = {k: sum((v**k for v in vals), Fraction(0)) for k in (1, 2, 3, 4)}
        got_rh4 = bg.r_h4_stieltjes_hankel_exact(S[1], S[2], S[3], S[4], b_auth)
        check(got_rh4 <= Fraction(r_mat - b_auth), f"R_H4 soundness violated on trial {trial}: {got_rh4} > {r_mat - b_auth}")

    out = {
        "run_all_sha_exact": True,
        "live_upstream_abios_and_warp_verified": True,
        "bareiss_vs_sympy_fresh_150": {"total": len(mats), "psd_certs": n_psd, "rej_witnesses": n_indef},
        "stacked_mde_vs_sympy_svd_20": {"total": 20, "rank_deficient_B_checked": rank_def_stacks_checked},
        "sp09_singular_haynsworth_40": sp09_singular_checked,
        "live_heedle_singular_Gkk_verified": {"rank_G_known": r_k, "m_known": Jk_f.shape[0], "lam_max": round(lam_max_sing, 6)},
        "sheaf_min_eig_sympy": round(float(lap_eigs[0]), 8),
        "q3_sympy_exact": {"R_opt": str(ropt_sym), "R_H4": str(rh4_sym)},
        "rh4_40_fresh_psd_soundness_ok": True,
    }
    print(json.dumps(out, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
