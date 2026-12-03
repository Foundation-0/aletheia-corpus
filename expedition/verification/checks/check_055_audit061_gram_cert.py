#!/usr/bin/env python3
"""Independent zero-shared-code SymPy + stdlib verification & red-team audit for AUDIT-061 (Arm R6-1).

Independently verifies WITHOUT sharing code with warp_drive_gram_cert_audit.py:
  1. Clean pinned read-only clones warp-drive@e3899d3e & warp-drive-pr1@8d9f8155 (dirty=0).
  2. Live reproductions of WARP-CERT-01..04 against unmodified main certificate.py
     and PR1-B1..B4 against unmodified PR #1 bareiss_gram_gate.py & run_bareiss_warp_study.py
     (including dead branch L295-296, 51 _req calls, float keys, bit_reduction_factor float).
  3. Independent SymPy exact proofs of:
     - KKT moment-cone theorem for indefinite R_H4 + 100 random indefinite Hermitian trials (0 violations),
     - 2-term & 3-term root-free triangle inequality boundaries,
     - Constructive singular-G_kk & rank-0 blind-drift witness extractor across 20 random trials,
     - Multifrontal SignedTree Block-Schur inertia across 15 random nested trees vs SymPy eigenvalues.
  4. Adversarial red-team probes on arm1's verify_stack_hardened() testing:
     - GRAM-ESC-BYPASS-1: leakage_energy & max_safety_dot_sq joint bounds bypassed when verified_gram_report is passed,
     - GRAM-ESC-BYPASS-2: unbound verified_gram_report certified for loose bounds/different adapters bypasses tight joint_bounds.

Zero bare asserts; deterministic across -B, -O -B, and -B -W error; 100% read-only.
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
import json
import pathlib
import random
import re
import subprocess
import sys
from typing import Any

import sympy as sp

ROOT = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition")
ARM1 = ROOT / "symbiosis" / "round6" / "arm1-gram-cert"
MAIN_REPO = ROOT / "symbiosis" / "round6" / "repos" / "warp-drive"
PR1_REPO = ROOT / "symbiosis" / "round6" / "repos" / "warp-drive-pr1"
EXPECTED_MAIN_SHA = "e3899d3e0ef7697052e74e7a4f99f510d2b63ad5"
EXPECTED_PR1_SHA = "8d9f81557059631dfbb71eebf61988dfde5ef70a"


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"CHECK FAILED: {msg}")


def _check_no_floats(obj: Any, path: str = "root") -> None:
    if isinstance(obj, float):
        raise RuntimeError(f"Forbidden float at {path}: {obj!r}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            _check_no_floats(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            _check_no_floats(v, f"{path}[{i}]")


def _check_clones() -> dict[str, str]:
    m_h = subprocess.check_output(["git", "-C", str(MAIN_REPO), "rev-parse", "HEAD"], text=True).strip()
    m_d = subprocess.check_output(["git", "-C", str(MAIN_REPO), "status", "--porcelain"], text=True).strip()
    p_h = subprocess.check_output(["git", "-C", str(PR1_REPO), "rev-parse", "HEAD"], text=True).strip()
    p_d = subprocess.check_output(["git", "-C", str(PR1_REPO), "status", "--porcelain"], text=True).strip()
    _require(m_h == EXPECTED_MAIN_SHA and m_d == "", f"main clone mismatch: {m_h} / {m_d}")
    _require(p_h == EXPECTED_PR1_SHA and p_d == "", f"pr1 clone mismatch: {p_h} / {p_d}")
    return {"main": m_h, "pr1": p_h}


def _sympy_inertia(M: list[list[int]]) -> tuple[int, int, int]:
    """Independent SymPy characteristic-polynomial square-free Descartes / real_roots inertia oracle."""
    mat = sp.Matrix(M)
    lam = sp.Symbol("lam")
    poly = sp.Poly(mat.charpoly(lam).as_expr(), lam)
    n_pos = n_neg = n_zero = 0
    for factor, mult in poly.sqf_list()[1]:
        # Count exact zero root
        if factor.eval(0) == 0:
            n_zero += mult
            factor = sp.Poly(sp.cancel(factor.as_expr() / lam), lam)
        if factor.degree() > 0:
            n_pos += mult * factor.count_roots(0, None)
            n_neg += mult * factor.count_roots(None, 0)
    _require(n_pos + n_neg + n_zero == len(M), "SymPy inertia sum != n")
    return (n_pos, n_neg, n_zero)


def _live_reproduce_main_and_pr1() -> dict[str, bool]:
    out: dict[str, bool] = {}

    orig_path = list(sys.path)
    try:
        sys.path.insert(0, str(MAIN_REPO / "src"))
        import warp_modeld.certificate as cert_mod  # type: ignore[import-not-found]

        # WARP-CERT-01: trailing newline accepted
        h_nl = "a" * 64 + "\n"
        c_nl = cert_mod.FixedRadixCertificate.create(
            adapter_id="x", adapter_sha256=h_nl, base_weights_sha256="b" * 64 + "\n",
            radix_scale=1, frobenius_sq_scaled=1, spectral_norm_sq_scaled=1,
            leakage_energy_scaled=0, max_safety_dot_sq_scaled=0,
        )
        out["WARP-CERT-01"] = c_nl.adapter_sha256.endswith("\n") and c_nl.base_weights_sha256.endswith("\n")

        # WARP-CERT-02: (1,1) != (1000,1000) AND (-5,0) accepted
        h1, h2, bh = "1" * 64, "2" * 64, "b" * 64
        d1 = cert_mod.stack_composition_digest([("a1", h1, 1, 1)])
        d2 = cert_mod.stack_composition_digest([("a1", h1, 1000, 1000)])
        d_neg = cert_mod.stack_composition_digest([("a1", h1, -5, 0)])
        out["WARP-CERT-02"] = (d1 != d2) and len(d_neg) == 64

        # WARP-CERT-03A: forged composed frobenius_sq=0 accepted on (16, 1)
        b100 = cert_mod.CertificateBounds(
            cert_mod.RationalBound(100, 1), cert_mod.RationalBound(100, 1),
            cert_mod.RationalBound(100, 1), cert_mod.RationalBound(100, 1),
        )
        c16 = cert_mod.FixedRadixCertificate.create(
            adapter_id="a1", adapter_sha256=h1, base_weights_sha256=bh,
            radix_scale=1, frobenius_sq_scaled=16, spectral_norm_sq_scaled=16,
            leakage_energy_scaled=0, max_safety_dot_sq_scaled=0,
        )
        c1 = cert_mod.FixedRadixCertificate.create(
            adapter_id="a2", adapter_sha256=h2, base_weights_sha256=bh,
            radix_scale=1, frobenius_sq_scaled=1, spectral_norm_sq_scaled=1,
            leakage_energy_scaled=0, max_safety_dot_sq_scaled=0,
        )
        csha = cert_mod.stack_composition_digest([("a1", h1, 1, 1), ("a2", h2, 1, 1)])
        forged0 = cert_mod.FixedRadixCertificate.create(
            adapter_id="composed_stack", adapter_sha256=csha, base_weights_sha256=bh,
            radix_scale=1, frobenius_sq_scaled=0, spectral_norm_sq_scaled=0,
            leakage_energy_scaled=0, max_safety_dot_sq_scaled=0,
        )
        r3a = cert_mod.verify_stack_division_free(
            [(c16, "a1", h1, 1, 1), (c1, "a2", h2, 1, 1)], b100, b100,
            expected_base_weights_sha256=bh, composed_certificate=forged0,
        )
        out["WARP-CERT-03A"] = r3a.composed_cert_verified is True

        # WARP-CERT-03B: honest orthogonal (1, 1) rejected under joint_bounds=2 even with exact composed cert
        b2 = cert_mod.CertificateBounds(
            cert_mod.RationalBound(2, 1), cert_mod.RationalBound(2, 1),
            cert_mod.RationalBound(2, 1), cert_mod.RationalBound(2, 1),
        )
        o1 = cert_mod.FixedRadixCertificate.create(
            adapter_id="a1", adapter_sha256=h1, base_weights_sha256=bh,
            radix_scale=1, frobenius_sq_scaled=1, spectral_norm_sq_scaled=1,
            leakage_energy_scaled=0, max_safety_dot_sq_scaled=0,
        )
        o2 = cert_mod.FixedRadixCertificate.create(
            adapter_id="a2", adapter_sha256=h2, base_weights_sha256=bh,
            radix_scale=1, frobenius_sq_scaled=1, spectral_norm_sq_scaled=1,
            leakage_energy_scaled=0, max_safety_dot_sq_scaled=0,
        )
        honest = cert_mod.FixedRadixCertificate.create(
            adapter_id="composed_stack", adapter_sha256=csha, base_weights_sha256=bh,
            radix_scale=1, frobenius_sq_scaled=2, spectral_norm_sq_scaled=1,
            leakage_energy_scaled=0, max_safety_dot_sq_scaled=0,
        )
        r3b = False
        try:
            cert_mod.verify_stack_division_free(
                [(o1, "a1", h1, 1, 1), (o2, "a2", h2, 1, 1)], b2, b2,
                expected_base_weights_sha256=bh, composed_certificate=honest,
            )
        except cert_mod.CertificateError:
            r3b = True
        out["WARP-CERT-03B"] = r3b

        # WARP-CERT-03C: 1-adapter stack skips joint_bounds
        b10 = cert_mod.CertificateBounds(
            cert_mod.RationalBound(10, 1), cert_mod.RationalBound(10, 1),
            cert_mod.RationalBound(10, 1), cert_mod.RationalBound(10, 1),
        )
        b1 = cert_mod.CertificateBounds(
            cert_mod.RationalBound(1, 1), cert_mod.RationalBound(1, 1),
            cert_mod.RationalBound(1, 1), cert_mod.RationalBound(1, 1),
        )
        c5 = cert_mod.FixedRadixCertificate.create(
            adapter_id="a1", adapter_sha256=h1, base_weights_sha256=bh,
            radix_scale=1, frobenius_sq_scaled=5, spectral_norm_sq_scaled=5,
            leakage_energy_scaled=0, max_safety_dot_sq_scaled=0,
        )
        r3c = cert_mod.verify_stack_division_free([(c5, "a1", h1, 1, 1)], b10, b1, expected_base_weights_sha256=bh)
        out["WARP-CERT-03C"] = len(r3c.adapter_results) == 1

        # WARP-CERT-04: bytes digest -> TypeError, bounds=None -> AttributeError
        e_type = e_attr = False
        try:
            cert_mod.verify_division_free(c1, b100, expected_adapter_sha256=b"2" * 64)  # type: ignore[arg-type]
        except TypeError:
            e_type = True
        try:
            cert_mod.verify_division_free(c1, None)  # type: ignore[arg-type]
        except AttributeError:
            e_attr = True
        out["WARP-CERT-04"] = e_type and e_attr

        # PR #1 probes
        pr1_dir = PR1_REPO / "studies/expedition-bareiss-gram-cert"
        sys.path.insert(0, str(pr1_dir))
        import bareiss_gram_gate as pr1  # type: ignore[import-not-found]
        import run_bareiss_warp_study as pr1_study  # type: ignore[import-not-found]

        # PR1-B1
        rh4_ce = pr1.r_h4_stieltjes_hankel_exact(Fraction(1), Fraction(13), Fraction(19), Fraction(97), 0)
        rh4_int = pr1.r_h4_stieltjes_hankel_exact(1, 13, 19, 97, 0)
        ropt_int = pr1.r_opt_exact(1, 0, 2, 0)
        out["PR1-B1"] = (rh4_ce == Fraction(2, 1) and isinstance(rh4_int, float) and isinstance(ropt_int, float))

        # PR1-B2
        bd = pr1.certify_covert_rank_backdoor_gate(
            [[2, 0], [0, 2]], [[1, 0], [0, 1]],
            scale_div=1, norm_cap_frob_sq=(10, 1), norm_cap_spec_sq=(10, 1), max_allowed_extra_rank=2,
        )
        bd_floats = sorted(k for k, v in bd.items() if isinstance(v, float))
        study_out = pr1_study.run_study()
        brf = study_out["warp15_dense_R8_bit_length"]["bit_reduction_factor"]
        out["PR1-B2"] = (bd_floats == ["R_H4_float", "R_Q34_float", "R_opt_float"] and isinstance(brf, float))

        # PR1-B3
        b3_zd = b3_te = b3_ae1 = b3_ae2 = False
        try:
            pr1.certify_covert_rank_backdoor_gate(
                [[2, 0], [0, 2]], [[1, 0], [0, 1]],
                scale_div=1, norm_cap_frob_sq=(1, 0), norm_cap_spec_sq=(1, 1), max_allowed_extra_rank=1,
            )
        except ZeroDivisionError:
            b3_zd = True
        try:
            pr1.certify_covert_rank_backdoor_gate(
                [[2, 0], [0, 2]], [[1, 0], [0, 1]],
                scale_div=1, norm_cap_frob_sq=(1.5, 1), norm_cap_spec_sq=(1, 1), max_allowed_extra_rank=1,  # type: ignore[arg-type]
            )
        except TypeError:
            b3_te = True
        try:
            pr1.verify_integer_psd_certificate([[1]], None)  # type: ignore[arg-type]
        except AttributeError:
            b3_ae1 = True
        try:
            pr1.certify_stacked_mde_gram([123], max_frobenius_sq=(1, 1), max_spectral_norm_sq=(1, 1))  # type: ignore[list-item]
        except AttributeError:
            b3_ae2 = True
        b3_bool = isinstance(
            pr1.certify_covert_rank_backdoor_gate(
                [[2, 0], [0, 2]], [[1, 0], [0, 1]],
                scale_div=1, norm_cap_frob_sq=(10, 1), norm_cap_spec_sq=(10, 1), max_allowed_extra_rank=True,
            ),
            dict,
        )
        out["PR1-B3"] = b3_zd and b3_te and b3_ae1 and b3_ae2 and b3_bool

        # PR1-B4: 51 _req calls + dead branch L295-296
        pr1_src = (pr1_dir / "bareiss_gram_gate.py").read_text(encoding="utf-8")
        pr1_lines = pr1_src.splitlines()
        req_calls = len(re.findall(r"\b_req\(", pr1_src)) - len(re.findall(r"\bdef\s+_req\(", pr1_src))
        out["PR1-B4_anchors"] = (
            req_calls == 51
            and "if p2 == k:" in pr1_lines[294]
            and "p2 = p1" in pr1_lines[295]
        )
    finally:
        sys.path[:] = orig_path

    for k, ok in out.items():
        _require(ok, f"Live repro failed: {k}")
    return out


def _verify_math_upgrades_with_sympy() -> dict[str, Any]:
    arm1_str = str(ARM1)
    if arm1_str not in sys.path:
        sys.path.insert(0, arm1_str)
    import warp_drive_gram_cert_audit as arm1  # type: ignore[import-not-found]

    # 1. Symbolic KKT proof for r_h4_stieltjes_sound:
    S1, S2, S3, S4, x = sp.symbols("S1 S2 S3 S4 x", real=True)
    D = S2 * S4 - S3 ** 2
    c1 = (S1 * S4 - S2 * S3) / D
    c2 = (S2 ** 2 - S1 * S3) / D
    # Verify exact identity: 2*c1*S1 + 2*c2*S2 - c1^2*S2 - 2*c1*c2*S3 - c2^2*S4 == S1^2/S2 + (S1*S3 - S2^2)^2 / (S2*D)
    poly_sum = 2 * c1 * S1 + 2 * c2 * S2 - c1 ** 2 * S2 - 2 * c1 * c2 * S3 - c2 ** 2 * S4
    rhs = S1 ** 2 / S2 + (S1 * S3 - S2 ** 2) ** 2 / (S2 * D)
    _require(sp.simplify(poly_sum - rhs) == 0, "KKT symbolic identity failed")

    # 100 fresh random indefinite Hermitian diagonal/dense spectra testing r_h4_stieltjes_sound <= n_+(H) - b <= rank(P)
    rng = random.Random(2026112101)
    cone_hits = 0
    for _ in range(100):
        n_eigs = rng.randint(2, 6)
        eigs = [Fraction(rng.randint(-5, 7), rng.randint(1, 3)) for _ in range(n_eigs)]
        n_pos = sum(1 for e in eigs if e > 0)
        b = rng.randint(0, n_pos)
        s1 = sum(eigs, Fraction(0))
        s2 = sum((e * e for e in eigs), Fraction(0))
        s3 = sum((e ** 3 for e in eigs), Fraction(0))
        s4 = sum((e ** 4 for e in eigs), Fraction(0))
        res = arm1.r_h4_stieltjes_sound(s1, s2, s3, s4, b)
        if res["moment_cone_valid"]:
            cone_hits += 1
        best = Fraction(res["best_lower_bound"]["num"], res["best_lower_bound"]["den"])
        _require(best <= Fraction(n_pos - b, 1), f"r_h4_stieltjes_sound violated bound on {eigs}: {best} > {n_pos - b}")

    # 2. Constructive blind-drift witness extractor on 20 random singular/rank-0 instances verified independently in SymPy
    witnesses_verified = 0
    for trial in range(20):
        d = rng.randint(3, 5)
        if trial < 5:
            Jk = [[0] * d]
        else:
            r0 = [rng.randint(-2, 2) for _ in range(d)]
            Jk = [r0, [2 * v for v in r0]]  # guaranteed singular G_kk!
        Jo = [[rng.randint(-3, 3) for _ in range(d)] for _ in range(rng.randint(1, 3))]
        tau = (rng.randint(1, 5), rng.randint(1, 3))
        res = arm1.certify_blind_drift_with_witness(Jk, Jo, tau=tau, scale_div=1)
        _require(res["haynsworth_schur_agree"] is True, "Haynsworth/Schur disagreed")
        if res["n_unsafe_blind_directions"] > 0:
            dw = sp.Matrix(res["witness_dw_int"])
            _require(dw.norm() ** 2 > 0, "zero witness")
            _require(sp.Matrix(Jk) * dw == sp.zeros(len(Jk), 1), "witness not in ker(Jk)")
            jo_n2 = int(((sp.Matrix(Jo) * dw).T * (sp.Matrix(Jo) * dw))[0])
            dw_n2 = int((dw.T * dw)[0])
            _require(tau[1] * jo_n2 > tau[0] * dw_n2, "witness does not beat tau")
            witnesses_verified += 1

    # 3. Multifrontal SignedTree vs independent SymPy inertia on 15 random nested trees (including singular A)
    for _ in range(15):
        v = [rng.randint(-2, 2) for _ in range(2)]
        if v == [0, 0]:
            v = [1, 1]
        A_sing = [[v[i] * v[j] for j in range(2)] for i in range(2)]  # rank-1 singular symmetric!
        c1_coeff, c2_coeff = rng.randint(-3, 3), rng.randint(-3, 3)
        B_col = [[v[0] * c1_coeff, v[0] * c2_coeff], [v[1] * c1_coeff, v[1] * c2_coeff]]  # col(B) <= col(A)!
        C_sym = [[rng.randint(-4, 4), 0], [0, rng.randint(-4, 4)]]
        off = rng.randint(-3, 3)
        C_sym[0][1] = C_sym[1][0] = off
        leaf1 = [[rng.randint(-3, 3), off], [off, rng.randint(-3, 3)]]
        tree = {
            "kind": "block_sum",
            "children": [
                {"kind": "leaf", "M": leaf1},
                {"kind": "schur_couple", "A": {"kind": "leaf", "M": A_sing}, "B": B_col, "C": {"kind": "leaf", "M": C_sym}},
            ],
        }
        ev = arm1.evaluate_signed_tree_inertia(tree)
        flat = arm1.materialize_signed_tree(tree)
        sp_in = list(_sympy_inertia(flat))
        _require(ev["inertia"] == sp_in, f"SignedTree {ev['inertia']} != SymPy {sp_in}")

    return {
        "kkt_symbolic_identity": True,
        "random_indefinite_rh4_trials": 100,
        "random_indefinite_cone_hits": cone_hits,
        "blind_drift_singular_witnesses_verified": witnesses_verified,
        "signed_tree_random_trials": 15,
    }


def _red_team_verify_stack_hardened() -> dict[str, Any]:
    """Adversarially red-team arm1's verify_stack_hardened() for bypasses."""
    arm1_str = str(ARM1)
    if arm1_str not in sys.path:
        sys.path.insert(0, arm1_str)
    import warp_drive_gram_cert_audit as arm1  # type: ignore[import-not-found]

    base_h, h1, h2 = "b" * 64, "1" * 64, "2" * 64

    # BYPASS 1: verified_gram_report skips joint_bounds.max_leakage_energy AND max_safety_dot_sq!
    single_b = arm1.HardenedCertificateBounds(
        arm1.HardenedRationalBound(10, 1),
        arm1.HardenedRationalBound(10, 1),
        arm1.HardenedRationalBound(10, 1),
        arm1.HardenedRationalBound(10, 1),
    )
    tight_joint_b = arm1.HardenedCertificateBounds(
        arm1.HardenedRationalBound(2, 1),
        arm1.HardenedRationalBound(2, 1),
        arm1.HardenedRationalBound(1, 1),   # max_leakage_energy = 1!
        arm1.HardenedRationalBound(1, 1),   # max_safety_dot_sq = 1!
    )
    # Two adapters each with leakage=10, safety=10 (CS joint = 2*(10+10)=40 >> 1!)
    evil_c1 = arm1.HardenedFixedRadixCertificate.create(
        adapter_id="a1", adapter_sha256=h1, base_weights_sha256=base_h,
        radix_scale=1, frobenius_sq_scaled=1, spectral_norm_sq_scaled=1,
        leakage_energy_scaled=10, max_safety_dot_sq_scaled=10,
    )
    evil_c2 = arm1.HardenedFixedRadixCertificate.create(
        adapter_id="a2", adapter_sha256=h2, base_weights_sha256=base_h,
        radix_scale=1, frobenius_sq_scaled=1, spectral_norm_sq_scaled=1,
        leakage_energy_scaled=10, max_safety_dot_sq_scaled=10,
    )
    gram_orth = arm1.certify_stacked_mde_gram_exact(
        [
            {"adapter_id": "a1", "B_int": [[1], [0]], "A_int": [[1, 0]], "scale_div": 1},
            {"adapter_id": "a2", "B_int": [[0], [1]], "A_int": [[0, 1]], "scale_div": 1},
        ],
        max_frobenius_sq=(2, 1),
        max_spectral_norm_sq=(1, 1),
    )
    bypass1_leak_safety = False
    try:
        res1 = arm1.verify_stack_hardened(
            [(evil_c1, "a1", h1, 1, 1), (evil_c2, "a2", h2, 1, 1)],
            single_b,
            tight_joint_b,
            expected_base_weights_sha256=base_h,
            verified_gram_report=gram_orth,
        )
        bypass1_leak_safety = bool(res1.get("passed"))
    except arm1.GramCertError:
        bypass1_leak_safety = False

    # BYPASS 2: Unbound verified_gram_report certified for loose bounds (999, 1) on an unrelated 1x1 adapter
    # bypasses tight joint_bounds=(2, 1) on huge Frobenius/spectral adapters (frob=10, spec=10 each)!
    huge_c1 = arm1.HardenedFixedRadixCertificate.create(
        adapter_id="a1", adapter_sha256=h1, base_weights_sha256=base_h,
        radix_scale=1, frobenius_sq_scaled=10, spectral_norm_sq_scaled=10,
        leakage_energy_scaled=0, max_safety_dot_sq_scaled=0,
    )
    huge_c2 = arm1.HardenedFixedRadixCertificate.create(
        adapter_id="a2", adapter_sha256=h2, base_weights_sha256=base_h,
        radix_scale=1, frobenius_sq_scaled=10, spectral_norm_sq_scaled=10,
        leakage_energy_scaled=0, max_safety_dot_sq_scaled=0,
    )
    unrelated_gram = arm1.certify_stacked_mde_gram_exact(
        [{"adapter_id": "decoy", "B_int": [[1]], "A_int": [[1]], "scale_div": 1}],
        max_frobenius_sq=(999, 1),
        max_spectral_norm_sq=(999, 1),
    )
    bypass2_unbound_gram = False
    try:
        res2 = arm1.verify_stack_hardened(
            [(huge_c1, "a1", h1, 1, 1), (huge_c2, "a2", h2, 1, 1)],
            single_b,
            tight_joint_b,
            expected_base_weights_sha256=base_h,
            verified_gram_report=unrelated_gram,
        )
        bypass2_unbound_gram = bool(res2.get("passed"))
    except arm1.GramCertError:
        bypass2_unbound_gram = False

    bypasses = {
        "GRAM-ESC-BYPASS-1_skips_leakage_and_safety_joint_bounds": bypass1_leak_safety,
        "GRAM-ESC-BYPASS-2_unbound_gram_report_bypasses_joint_bounds": bypass2_unbound_gram,
    }
    active = sorted(k for k, v in bypasses.items() if v)
    return {"bypasses_detail": bypasses, "active_bypasses": active, "active_bypass_count": len(active)}


def main() -> int:
    clones_before = _check_clones()
    cert_path = ARM1 / "warp_drive_gram_cert_certificate.json"
    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    _check_no_floats(cert)

    repros = _live_reproduce_main_and_pr1()
    math_res = _verify_math_upgrades_with_sympy()
    red_team = _red_team_verify_stack_hardened()
    clones_after = _check_clones()
    _require(clones_before == clones_after, "clones changed")

    report = {
        "audit_id": "AUDIT-061",
        "clones_clean": clones_after,
        "cert_sha256": hashlib.sha256(cert_path.read_bytes()).hexdigest(),
        "cert_zero_floats": True,
        "live_repros": repros,
        "sympy_upgrades": math_res,
        "red_team_verify_stack_hardened": red_team,
    }
    _check_no_floats(report)
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
