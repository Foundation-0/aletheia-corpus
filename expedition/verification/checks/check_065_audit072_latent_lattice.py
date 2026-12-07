#!/usr/bin/env python3
"""Independent zero-shared-code SymPy + anchor + adversarial red-team check for AUDIT-072.

Target: [REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/round8/arm1-latent-lattice/
Read-only sources:
  - [REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/round8/repos/latent-lattice/
  - [REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/round6/repos/warp-drive/
  - [REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/round7/repos/magnitude/
Zero bare asserts, zero floats in emitted JSON, 3-mode R4 deterministic.
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
import importlib.util
import json
from pathlib import Path
import sys
import tempfile
from typing import Any

import sympy as sp

ARM1_DIR = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/round8/arm1-latent-lattice")
STAGING_DIR = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/round8/repos/latent-lattice")
WARP_DIR = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/round6/repos/warp-drive")
MAG_COMP = Path(
    "[REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/round7/repos/magnitude/"
    "inference/seismic/runtime/src/native/comparison.rs"
)


def _load_mod(name: str, path: Path) -> Any:
    spec = importlib.util.spec_from_file_location(name, path)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Cannot load {path}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def _has_any_float(obj: Any) -> bool:
    if isinstance(obj, float):
        return True
    if isinstance(obj, dict):
        return any(_has_any_float(k) or _has_any_float(v) for k, v in obj.items())
    if isinstance(obj, (list, tuple)):
        return any(_has_any_float(v) for v in obj)
    return False


def _frac(x: Any) -> Fraction:
    return Fraction(x["num"], x["den"])


def _verify_sympy_pillars(cert: dict[str, Any]) -> dict[str, Any]:
    # ------------------------------------------------------------------
    # Pillar 1: 2D Block-Schur elimination + Krein inertia + transient overshoot
    # ------------------------------------------------------------------
    g = sp.Rational(3, 4)
    I_m_V = sp.Matrix([[1, 0, 0], [-1, 1, 0], [0, -1, 1]])
    B_shift = sp.Matrix([[0, 0, 0], [1, 0, 0], [0, 1, 0]])
    G = sp.diag(g, g, g)

    def _p1_case(u_val: sp.Rational) -> dict[str, Any]:
        C_eff = sp.Matrix(
            [[1 if i == j else (u_val if i > j else 0) for j in range(3)] for i in range(3)]
        )
        S = sp.eye(3) - B_shift * I_m_V.inv() * C_eff
        T = S.inv() * G
        # Contraction defect I - T^T T inertia via exact SymPy Sturm root counting (zero float!)
        D = sp.eye(3) - T.T * T
        lam = sp.Symbol("lam")
        p_char = sp.Poly(D.charpoly(lam).as_expr(), lam)
        n_zero = 0
        rem = p_char
        while rem.eval(0) == 0:
            n_zero += 1
            rem = sp.Poly(sp.exquo(rem.as_expr(), lam), lam)
        n_pos = int(rem.count_roots(0, sp.oo))
        n_neg = int(rem.count_roots(-sp.oo, 0))

        v = sp.Matrix([1, 0, 0])
        t1 = t2 = peak = sp.Rational(1)
        peak_step = 0
        for step in range(1, 16):
            v = T * v
            n2 = sp.simplify((v.T * v)[0, 0])
            if step == 1:
                t1 = n2
            if step == 2:
                t2 = n2
            if n2 > peak:
                peak = n2
                peak_step = step
        return {
            "S_inv": S.inv(),
            "T": T,
            "inertia": [n_pos, n_neg, n_zero],
            "t1": t1,
            "t2": t2,
            "peak_step": peak_step,
            "peak": peak,
        }

    p1_base = _p1_case(sp.Rational(0))
    p1_vs = _p1_case(sp.Rational(1, 2))
    c_p1 = cert["pillar_1_block_schur_and_vstream"]
    c_base = c_p1["j0_base"]
    c_vs = c_p1["j0_with_vstream_half"]
    p1_ok = (
        c_base["inertia_I_minus_TtT_bareiss"] == p1_base["inertia"] == [2, 1, 0]
        and c_base["inertia_I_minus_TtT_faddeev"] == [2, 1, 0]
        and _frac(c_base["unit_bottom_taint_t1_norm2"]) == Fraction(p1_base["t1"].p, p1_base["t1"].q)
        and _frac(c_base["unit_bottom_taint_t2_norm2"]) == Fraction(p1_base["t2"].p, p1_base["t2"].q)
        and c_base["unit_bottom_taint_peak_step"] == p1_base["peak_step"] == 6
        and _frac(c_base["unit_bottom_taint_peak_norm2"]) == Fraction(p1_base["peak"].p, p1_base["peak"].q)
        and c_vs["inertia_I_minus_TtT_bareiss"] == p1_vs["inertia"] == [2, 1, 0]
        and _frac(c_vs["unit_bottom_taint_t1_norm2"]) == Fraction(p1_vs["t1"].p, p1_vs["t1"].q)
        and _frac(c_vs["unit_bottom_taint_t2_norm2"]) == Fraction(p1_vs["t2"].p, p1_vs["t2"].q)
        and c_vs["unit_bottom_taint_peak_step"] == p1_vs["peak_step"] == 5
        and _frac(c_vs["unit_bottom_taint_peak_norm2"]) == Fraction(p1_vs["peak"].p, p1_vs["peak"].q)
    )

    # ------------------------------------------------------------------
    # Pillar 2: Symbolic J3 companion loop det(I - T_seq(f)) = (1 - 80f)/64 & t=4 diff = 384 f^6
    # ------------------------------------------------------------------
    f_sym = sp.Symbol("f")
    S_inv = p1_base["S_inv"]
    T_J0 = p1_base["T"]
    u_vec = S_inv[:, 0]
    M_f = sp.Matrix([[g, 0, f_sym], [0, g, 0], [0, 0, g]])
    T_seq = S_inv * M_f
    det_expr = sp.simplify((sp.eye(3) - T_seq).det())
    det_closed_ok = sp.simplify(det_expr - (1 - 80 * f_sym) / 64) == 0

    seq_sym = [sp.Matrix([0, 0, 0])]
    for _ in range(4):
        seq_sym.append(sp.expand(T_seq * seq_sym[-1] + u_vec))
    sw = [sp.Matrix([0, 0, 0])]
    for _ in range(4):
        sw.append(sp.expand(T_J0 * sw[-1] + u_vec))
    for _ in range(2):
        nxt = [sp.Matrix([0, 0, 0])]
        for t in range(1, 5):
            nxt.append(sp.expand(T_J0 * nxt[-1] + u_vec + f_sym * sw[t - 1][2] * u_vec))
        sw = nxt
    diffs = [sp.simplify(((seq_sym[t] - sw[t]).T * (seq_sym[t] - sw[t]))[0, 0]) for t in range(1, 5)]
    t1_3_zero = all(d == 0 for d in diffs[:3])
    t4_exact_384_f6 = sp.simplify(diffs[3] - 384 * f_sym**6) == 0

    c_p2 = cert["pillar_2_j3_feedback_stability_and_divergence"]
    p2_ok = (
        det_closed_ok
        and t1_3_zero
        and t4_exact_384_f6
        and _frac(c_p2["f_crit_exact"]) == Fraction(1, 80)
        and _frac(c_p2["det_I_minus_T_at_f_crit"]) == Fraction(0, 1)
        and _frac(c_p2["subcritical_rollout"]["t4_divergence_norm2"]) == Fraction(384, 1) * Fraction(1, 100) ** 6
        and _frac(c_p2["supercritical_rollout"]["t4_divergence_norm2"]) == Fraction(384, 1) * Fraction(1, 40) ** 6
    )

    # ------------------------------------------------------------------
    # Pillar 3: 4-Regime Rollback & Learned r0
    # ------------------------------------------------------------------
    r0 = sp.Matrix([sp.Rational(1, 2), sp.Rational(1, 2), sp.Rational(1, 2)])
    r_clean = T_J0 * r0 + u_vec
    err_A = T_J0 * sp.Matrix([1, 0, 1])
    err_B = sp.Rational(1, 40) * u_vec
    err_C = -T_J0 * r0
    c_p3 = cert["pillar_3_4regime_rollback_and_learned_r0"]
    p3_ok = (
        _frac(c_p3["regime_a_kv_ssm_only_err2"]) == Fraction((err_A.T * err_A)[0, 0].p, (err_A.T * err_A)[0, 0].q)
        and _frac(c_p3["regime_b_leaked_jacobi_buf_err2"]) == Fraction((err_B.T * err_B)[0, 0].p, (err_B.T * err_B)[0, 0].q)
        and _frac(c_p3["regime_c_zero_fill_forgets_r0_err2"]) == Fraction((err_C.T * err_C)[0, 0].p, (err_C.T * err_C)[0, 0].q)
        and _frac(c_p3["regime_d_atomic_4bank_r0_restore_err2"]) == Fraction(0, 1)
    )

    # ------------------------------------------------------------------
    # Pillar 4: Quantization + EXACT Magnitude Rust comparison.rs / 12 check!
    # ------------------------------------------------------------------
    # Check BF16 (511/512)^512 < 37/100 and rel err > 170%
    p512 = sp.Rational(511, 512) ** 512
    bf16_512_ok = bool(p512 < sp.Rational(37, 100) and (1 - p512) / p512 > sp.Rational(17, 10))
    # Global RMSNorm & FiLM
    c_p4 = cert["pillar_4_siliquant_horizontal_quantization"]
    rmsnorm_ok = _frac(c_p4["global_vs_per_bank_rmsnorm"]["global_rmsnorm_scale_sq"]) == Fraction(9, 16)
    film_leak_ok = (
        _frac(c_p4["asymmetric_film_factor_leakage"]["quantized_B_exact_A_leak_sq"]) == Fraction(0, 1)
        and _frac(c_p4["asymmetric_film_factor_leakage"]["exact_B_quantized_A_leak_sq"]) == Fraction(61, 256)
    )
    # Magnitude Rust comparison.rs:15-16,62 exact formula: step_power = sum(w^2) / 12!
    w_out = sp.Rational(8)       # 1536 is not a power of 2: ULP_bf16(1536) = 2^(10-7) = 8
    w_norm = sp.Rational(3, 512) # 1 = 2^0: RoundingCells::width = (3/4)*ULP = (3/4)*(1/128) = 3/512
    err2 = sp.Rational(255)
    step_power_rust_total = (w_out**2 + 255 * w_norm**2) / 12
    step_power_rust_bulk = (255 * w_norm**2) / 12
    rust_naive_ratio_sq = err2 / step_power_rust_total
    rust_bulk_ratio_sq = err2 / step_power_rust_bulk

    c_h4 = c_p4["horizontal_dr256_outlier_masking"]
    arm1_naive = _frac(c_h4["naive_rms_ratio_sq"])
    arm1_bulk = _frac(c_h4["siliquant_bulk_split_ratio_sq"])
    rust_naive_f = Fraction(rust_naive_ratio_sq.p, rust_naive_ratio_sq.q)
    rust_bulk_f = Fraction(rust_bulk_ratio_sq.p, rust_bulk_ratio_sq.q)

    return {
        "pillar1_sympy_ok": p1_ok,
        "pillar2_sympy_ok": p2_ok,
        "pillar3_sympy_ok": p3_ok,
        "pillar4_bf16_rmsnorm_film_ok": bool(bf16_512_ok and rmsnorm_ok and film_leak_ok),
        "p4_arm1_naive_ratio_sq": f"{arm1_naive.numerator}/{arm1_naive.denominator}",
        "p4_rust_comparison_rs_naive_ratio_sq": f"{rust_naive_f.numerator}/{rust_naive_f.denominator}",
        "p4_rust_naive_still_admitted_under_alpha8": bool(rust_naive_f < Fraction(64, 1)),
        "p4_arm1_bulk_ratio_sq": f"{arm1_bulk.numerator}/{arm1_bulk.denominator}",
        "p4_rust_comparison_rs_bulk_ratio_sq": f"{rust_bulk_f.numerator}/{rust_bulk_f.denominator}",
        "p4_missing_div12_factor_exact_12x_discrepancy": bool(
            rust_naive_f / arm1_naive == Fraction(12, 1) and rust_bulk_f / arm1_bulk == Fraction(12, 1)
        ),
        "magnitude_comparison_rs_confirms_div_12": ("step_power_T = Σ w_T(d)² / 12" in MAG_COMP.read_text(encoding="utf-8")),
    }


def _verify_anchors_and_tables(cert: dict[str, Any]) -> dict[str, Any]:
    pdf_sha = hashlib.sha256((STAGING_DIR / "arxiv_2611.21608.pdf").read_bytes()).hexdigest()
    html_txt = (STAGING_DIR / "repo" / "index.html").read_text(encoding="utf-8")
    arxiv_txt = (STAGING_DIR / "arxiv_2611.21608.txt").read_text(encoding="utf-8")
    fp_txt = (WARP_DIR / "src/warp_modeld/fingerprint.py").read_text(encoding="utf-8")
    sb_txt = (WARP_DIR / "src/warp_modeld/state_banks.py").read_text(encoding="utf-8")
    lc_txt = (WARP_DIR / "src/warp_modeld/llama_client.py").read_text(encoding="utf-8")

    # Verify Table 1/2/5 exact arithmetic
    t1_fw = (sp.Rational("14.733") - sp.Rational("14.026")) / sp.Rational("14.026")
    t1_ls = (sp.Rational("68.398") - sp.Rational("62.923")) / sp.Rational("62.923")
    t2_rent = (sp.Rational("33.418") - sp.Rational("37.915")) / sp.Rational("37.915")
    t2_rstab = (sp.Rational("2.128") - sp.Rational("2.504")) / sp.Rational("2.504")
    t2_g1 = (sp.Rational("13.321") - sp.Rational("7.957")) / sp.Rational("7.957")
    c_t = cert["arxiv_table_exact_arithmetic"]

    tables_ok = (
        _frac(c_t["table1_j3_to_seq_fw_degradation"]) == Fraction(t1_fw.p, t1_fw.q)
        and _frac(c_t["table1_j3_to_seq_lambada_std_degradation"]) == Fraction(t1_ls.p, t1_ls.q)
        and _frac(c_t["table2_256k_gdn_rent_change"]) == Fraction(t2_rent.p, t2_rent.q)
        and _frac(c_t["table2_256k_gdn_rstable_change"]) == Fraction(t2_rstab.p, t2_rstab.q)
        and _frac(c_t["table2_256k_gdn_g1_gain"]) == Fraction(t2_g1.p, t2_g1.q)
    )

    return {
        "cert_zero_floats": not _has_any_float(cert),
        "pdf_sha256_matches_cert": (pdf_sha == cert["live_staging_audit"]["arxiv_pdf_sha256"]),
        "html_code_coming_soon": ("Code <em>(coming soon)</em>" in html_txt),
        "fig3_1376_vs_1361_confirmed": (
            "reaches 13.76, the best overall" in arxiv_txt
            and "HC + x0 from 14.22 to 13.61" in arxiv_txt
            and "v: 13.613" in html_txt
        ),
        "10b_1549_vs_1543_confirmed": ("15.49" in arxiv_txt and "v: 15.43" in html_txt),
        "fig6_fig7_swap_confirmed": (
            "shown in Fig. 6, spending 200 M more parameters on Transformer width (15.98)" in arxiv_txt
            and "Figure 7 examines the mechanisms in the hardest regime, a highly compressed 256-dimensional" in arxiv_txt
        ),
        "paper_fp32_and_r0_confirmed": (
            "carry scan and its FiLM application are computed in" in arxiv_txt
            and "is a learned initial state before the first token" in arxiv_txt
        ),
        "warp_drive_gaps_confirmed": (
            "jacobi" not in fp_txt.lower()
            and "jacobi" not in sb_txt.lower()
            and "r0" not in sb_txt.lower()
            and "scan_precision" not in fp_txt.lower()
            and 'int(entry.get("lattice_layers_tainted", 0))' in lc_txt
        ),
        "tables_exact_ok": tables_ok,
    }


def _red_team_arm1(mod: Any) -> dict[str, Any]:
    r0_sha = "a" * 64
    bypasses: dict[str, bool] = {}

    # 1. LLLM-BYPASS-01: verify_4bank_lattice_flush ignores extra TAINTED bank in slot["state_banks"]!
    req_3 = [mod.STATE_BANK_KV, mod.STATE_BANK_SSM, mod.STATE_BANK_LATTICE]
    post_slot_extra_taint = [
        {
            "id": 0,
            "is_processing": False,
            "banks_confirmed": list(req_3),
            "state_banks": {
                mod.STATE_BANK_KV: {"tainted": False, "tokens_or_layers": 0, "active_lora_ids": []},
                mod.STATE_BANK_SSM: {"tainted": False, "tokens_or_layers": 0, "active_lora_ids": []},
                mod.STATE_BANK_LATTICE: {
                    "tainted": False,
                    "tokens_or_layers": 0,
                    "active_lora_ids": [],
                    "reset_mode": "learned_r0_restore",
                    "r0_sha256": r0_sha,
                },
                # Extra unrequested Jacobi bank is ACTIVELY TAINTED with live LoRA adapter!
                mod.STATE_BANK_JACOBI: {"tainted": True, "tokens_or_layers": 99, "active_lora_ids": [7]},
            },
        }
    ]
    try:
        res = mod.verify_4bank_lattice_flush(req_3, [0], post_slot_extra_taint, expected_r0_sha256=r0_sha)
        bypasses["flush_verifier_ignores_extra_tainted_state_bank"] = bool(res.get("verified_clean"))
    except mod.LatticeAuditError:
        bypasses["flush_verifier_ignores_extra_tainted_state_bank"] = False

    # 2. LLLM-BYPASS-02: validate_hardened_lattice_contract ignores non-bool allow_jacobi_sequential_mismatch in parallel_sweeps
    ckpt_j3 = {
        "has_ssm_recurrent": False,
        "has_horizontal_lattice": True,
        "lattice_early_layers": 1,
        "lattice_layers": 20,
        "lattice_late_layers": 1,
        "lattice_width": 256,
        "has_vstream": True,
        "has_input_injection": True,
        "has_jacobi_refiner": True,
        "jacobi_train_sweeps": 3,
        "n_capability_banks": 2,
        "r0_sha256": r0_sha,
    }
    flags_bad_waiver = {
        "has_horizontal_lattice": True,
        "lattice_flush_supported": True,
        "jacobi_infer_mode": "parallel_sweeps",
        "jacobi_infer_sweeps": 3,
        "lattice_scan_precision": "fp32",
        "lattice_norm_mode": "per_bank_rmsnorm",
        "allow_jacobi_sequential_mismatch": "not-a-bool",
    }
    try:
        res2 = mod.validate_hardened_lattice_contract(ckpt_j3, flags_bad_waiver)
        bypasses["contract_accepts_nonbool_waiver_in_parallel_sweeps"] = bool(res2.get("valid"))
    except mod.LatticeAuditError:
        bypasses["contract_accepts_nonbool_waiver_in_parallel_sweeps"] = False

    # 3. LLLM-BYPASS-03: _resolve_git_head_readonly follows `ref: ../secret.txt` path traversal outside .git/
    with tempfile.TemporaryDirectory() as td:
        root = Path(td)
        (root / "secret.txt").write_text("LEAKED_OUTSIDE_GIT_DIR\n", encoding="utf-8")
        git_dir = root / ".git"
        git_dir.mkdir()
        (git_dir / "HEAD").write_text("ref: ../secret.txt\n", encoding="utf-8")
        leaked = mod._resolve_git_head_readonly(git_dir)
        bypasses["resolve_git_head_path_traversal_reads_outside_git"] = (leaked == "LEAKED_OUTSIDE_GIT_DIR")

    return {
        "bypass_count": sum(1 for v in bypasses.values() if v),
        "bypasses": bypasses,
    }


def main() -> int:
    mod = _load_mod("arm1_lllm", ARM1_DIR / "latent_lattice_audit.py")
    raw_cert = json.loads((ARM1_DIR / "latent_lattice_certificate.json").read_text(encoding="utf-8"))
    cert = raw_cert["certificate"]
    out = {
        "check_id": "check_065_audit072_latent_lattice",
        "sympy_pillars": _verify_sympy_pillars(cert),
        "anchors_and_tables": _verify_anchors_and_tables(cert),
        "red_team": _red_team_arm1(mod),
    }
    if _has_any_float(out):
        raise RuntimeError("Float leaked in output")
    sys.stdout.write(json.dumps(out, sort_keys=True, indent=2) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
