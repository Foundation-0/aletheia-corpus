#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""EXP-PC-WSC-SEQ Unit Tests & 21 Domain-Valid R5 Planted-Fault Mutants.

Pure Python stdlib unittest suite (0 bare asserts, 0 floats in exact-Q tests,
3x -I bit-exact, 0 B stderr). Independently verifies the exact-Q oracle,
Lean 4 nested-comment/interpolated-string/raw-string lexer & theorem-manifest
auditor, pure-Q AST gate on BOTH oracle & cert emitter, strict finite JSON
loaders, workspace hygiene gate, a-priori cert emitter & R5 negative controls,
and all kill gates.
"""
from __future__ import annotations

from fractions import Fraction
import hashlib
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

_SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
if _SCRIPT_DIR not in sys.path:
    sys.path.insert(0, _SCRIPT_DIR)

import pcwsc_seq_cert_emitter as emitter
import pcwsc_seq_oracle as oracle
import pcwsc_seq_verify as verifier


def _build_arm_cert(
    *,
    lams: list[int],
    eps: list[int],
    cal_r: list[int],
    emp_id: list[int],
    emp_ood: list[int],
    budget_s: int,
    cal_split: str = "cal",
    mode: str = "apriori_cal_only_zero_eval_access",
    uses_eval: bool = False,
) -> dict:
    scale_d = 10000
    q_lam = [Fraction(v, scale_d) for v in lams]
    q_eps = [Fraction(v, scale_d) for v in eps]
    q_cal = [Fraction(v, scale_d) for v in cal_r]
    q_id = [Fraction(v, scale_d) for v in emp_id]
    q_ood = [Fraction(v, scale_d) for v in emp_ood]
    v_cal = oracle.q_verify_depth_certificate(q_cal, q_lam, q_eps)
    v_id = oracle.q_verify_depth_certificate(q_id, q_lam, q_eps)
    v_ood = oracle.q_verify_depth_certificate(q_ood, q_lam, q_eps)
    fb_q = oracle.parse_exact_rational_str(v_id["final_bound_q"])
    b_q = Fraction(budget_s, scale_d)
    budget_ok = bool(fb_q <= b_q and q_id[-1] <= b_q)
    gate_pass = bool(v_id["all_layers_satisfied"] and budget_ok)
    return {
        "cert_derivation_mode": mode,
        "uses_eval_hidden_states": uses_eval,
        "calibration_split": cal_split,
        "scale_denom": scale_d,
        "lambdas_scaled": lams,
        "epsilons_scaled": eps,
        "cal_rms_scaled": cal_r,
        "empirical_rms_scaled": emp_id,
        "empirical_ood_rms_scaled": emp_ood,
        "base_final_cal_rms_scaled": budget_s,
        "apriori_budget_rms_scaled": budget_s,
        "apriori_budget_q": oracle.format_q(b_q),
        "apriori_budget_satisfied": budget_ok,
        "cert_gate_pass": gate_pass,
        "verification_cal": v_cal,
        "verification": v_id,
        "verification_ood": v_ood,
    }


def _minimal_real_payload(
    *,
    s2_bits: int = 81500160,
    s3_bits: int = 81500160,
    s2_id_ppl: float = 15.0,
    s3_id_ppl: float = 14.0,
    s2_ood_ppl: float = 20.0,
    s3_ood_ppl: float = 19.0,
    s2_id_drift: float = 0.20,
    s3_id_drift: float = 0.15,
    s2_id_kl: float = 0.18,
    s3_id_kl: float = 0.14,
    s3_emp_override: list[int] | None = None,
    s1_budget_pass: bool = False,
    ov_cert_pass: bool = False,
    cert_mode: str = "apriori_cal_only_zero_eval_access",
    uses_eval: bool = False,
) -> dict:
    depth = 8
    budget_s = 5000
    lams = [10500] * depth
    eps_good = [200] * depth
    cal_good = [180, 360, 540, 720, 900, 1080, 1260, 1440]
    emp_s2 = [185, 370, 555, 740, 925, 1110, 1295, 1480]
    emp_s3 = s3_emp_override if s3_emp_override is not None else [180, 360, 540, 720, 900, 1080, 1260, 1440]

    # S1: catastrophic arm (exceeds budget unless s1_budget_pass=True for mutant testing!)
    eps_s1 = [200] * depth if s1_budget_pass else [1500] * depth
    cal_s1 = cal_good if s1_budget_pass else [1400, 2800, 4200, 5600, 7000, 8400, 9800, 11200]
    emp_s1 = emp_s2 if s1_budget_pass else [1400, 2800, 4200, 5600, 7000, 8400, 9800, 11200]

    # S3_overfit: overfits tiny cal_ov => held-out ID breaks its bound unless ov_cert_pass=True!
    eps_ov = [200] * depth if ov_cert_pass else [50] * depth
    cal_ov = cal_good if ov_cert_pass else [40, 80, 120, 160, 200, 240, 280, 320]
    emp_ov = emp_s2 if ov_cert_pass else [500, 1000, 1500, 2000, 2500, 3000, 3500, 4000]

    cert_s1 = _build_arm_cert(
        lams=lams, eps=eps_s1, cal_r=cal_s1, emp_id=emp_s1, emp_ood=emp_s1,
        budget_s=budget_s, cal_split="cal", mode=cert_mode, uses_eval=uses_eval,
    )
    cert_s2 = _build_arm_cert(
        lams=lams, eps=eps_good, cal_r=cal_good, emp_id=emp_s2, emp_ood=emp_s2,
        budget_s=budget_s, cal_split="cal", mode=cert_mode, uses_eval=uses_eval,
    )
    cert_s3 = _build_arm_cert(
        lams=lams, eps=eps_good, cal_r=cal_good, emp_id=emp_s3, emp_ood=emp_s3,
        budget_s=budget_s, cal_split="cal", mode=cert_mode, uses_eval=uses_eval,
    )
    cert_ov = _build_arm_cert(
        lams=lams, eps=eps_ov, cal_r=cal_ov, emp_id=emp_ov, emp_ood=emp_ov,
        budget_s=budget_s, cal_split="cal_overfit", mode=cert_mode, uses_eval=uses_eval,
    )

    arm_base = {
        "effective_bpw_o_proj_q": "1453/480",
        "effective_bpw_down_proj_q": "3853/1280",
        "eval_id_nll": 2.6,
        "eval_id_ppl": s2_id_ppl,
        "eval_id_kl_vs_s0": s2_id_kl,
        "eval_id_final_rel_drift": s2_id_drift,
        "eval_id_final_rms_drift": 0.148,
        "eval_id_rel_drift_curve": [0.02 * (i + 1) for i in range(depth)],
        "eval_id_rms_drift_curve": [0.0185 * (i + 1) for i in range(depth)],
        "eval_ood_nll": 3.0,
        "eval_ood_ppl": s2_ood_ppl,
        "eval_ood_kl_vs_s0": 0.25,
        "eval_ood_final_rel_drift": 0.22,
        "eval_ood_final_rms_drift": 0.148,
        "eval_ood_rel_drift_curve": [0.025 * (i + 1) for i in range(depth)],
        "eval_ood_rms_drift_curve": [0.0185 * (i + 1) for i in range(depth)],
        "target_steering_cos": 0.85,
    }
    s1 = dict(arm_base, arm="S1_Naive_RTN", total_bits=s2_bits - 100, eval_id_ppl=s2_id_ppl + 8.0, telescopic_cert=cert_s1)
    s2 = dict(arm_base, arm="S2_PCWSC_Static", total_bits=s2_bits, telescopic_cert=cert_s2)
    s3 = dict(
        arm_base,
        arm="S3_PCWSC_Seq",
        total_bits=s3_bits,
        eval_id_ppl=s3_id_ppl,
        eval_id_kl_vs_s0=s3_id_kl,
        eval_id_final_rel_drift=s3_id_drift,
        eval_ood_ppl=s3_ood_ppl,
        eval_ood_final_rel_drift=0.19,
        telescopic_cert=cert_s3,
    )
    s3ov = dict(
        arm_base,
        arm="S3_Overfit_Probe",
        total_bits=s3_bits,
        eval_id_ppl=s2_id_ppl + 12.0,
        eval_ood_ppl=s2_ood_ppl + 18.0,
        telescopic_cert=cert_ov,
    )
    body = {
        "schema": "pc_wsc_seq.smollm2_real_cascade.v1",
        "model_id": "HuggingFaceTB/SmolLM2-360M",
        "config": {
            "num_compiled_layers": depth,
            "total_model_layers": 32,
            "compiled_projections": ["self_attn.o_proj", "mlp.down_proj"],
            "model_storage_dtype": "bfloat16",
            "t_bits": 6,
            "max_seq_len": 64,
            "cal_tokens": 738,
        },
        "runtime": {"elapsed_seconds": 12.5, "peak_rss_mib": 1600.0, "rss_limit_mib": 2560.0},
        "s0_base": {"eval_id_nll": 2.4, "eval_id_ppl": 11.0, "eval_ood_nll": 2.8, "eval_ood_ppl": 16.0},
        "arms": {"S1": s1, "S2": s2, "S3": s3, "S3_overfit": s3ov},
        "comparisons": {},
    }
    body["payload_sha256"] = hashlib.sha256(oracle.canonical_json_bytes(body)).hexdigest()
    return body


def _minimal_synth_payload(
    *,
    l8_s2: float = 0.24,
    l8_s3: float = 0.14,
    l16_s2: float = 0.32,
    l16_s3: float = 0.16,
) -> dict:
    by_depth = {}
    for d, s2v, s3v in ((4, 0.18, 0.12), (8, l8_s2, l8_s3), (16, l16_s2, l16_s3)):
        by_depth[f"L{d}"] = {
            "depth": d,
            "num_seeds": 10,
            "effective_bpw_q": "39/16",
            "total_bits_per_arm": d * 19968,
            "cert_derivation_mode": "apriori_cal_only_zero_eval_access",
            "mean_id_rel_drift": {"S1": s2v + 0.15, "S2": s2v, "S3": s3v, "S4": s2v + 0.25, "S3_overfit": s2v + 0.2},
            "mean_ood_rel_drift": {"S1": s2v + 0.18, "S2": s2v + 0.08, "S3": s3v + 0.09, "S4": s2v + 0.28, "S3_overfit": s2v + 0.35},
            "mean_ood_orth_rel_drift": {"S1": s2v + 0.2, "S2": s2v + 0.14, "S3": s3v + 0.14, "S4": s2v + 0.3, "S3_overfit": s2v + 0.45},
            "mean_target_steering_cos": {"S1": 0.12, "S2": 0.13, "S3": 0.11, "S4": 0.08},
            "s2_over_s3_id_reduction_x": round(s2v / s3v, 6),
            "s2_over_s3_ood_reduction_x": round((s2v + 0.08) / (s3v + 0.09), 6),
            "s2_over_s3_orth_reduction_x": round((s2v + 0.14) / (s3v + 0.14), 6),
            "s4_over_s3_id_reduction_x": round((s2v + 0.25) / s3v, 6),
            "s3_beats_s2_id_seeds": 10 if s3v < s2v else 0,
            "s3_beats_s2_ood_seeds": 10 if (s3v + 0.09) < (s2v + 0.08) else 0,
            "exact_perm_p_id_s3_vs_s2": 0.0009765625 if s3v < s2v else 0.99,
            "exact_perm_p_ood_s3_vs_s2": 0.0009765625,
            "exact_perm_p_id_s3_vs_s4": 0.0009765625,
            "overfit_probe_worsens_ood_seeds": 10,
            "cert_s3_id_100pct_seeds": 10,
            "cert_s3_gate_pass_seeds": 10,
            "cert_s3_ood_100pct_seeds": 0,
            "cert_s1_gate_pass_seeds": 0 if d >= 8 else 5,
            "cert_s4_gate_pass_seeds": 0 if d >= 8 else 5,
            "cert_s3_overfit_id_100pct_seeds": 0,
            "cert_s3_overfit_gate_pass_seeds": 0,
            "cert_all_seeds_100pct": True,
        }
    body = {
        "schema": "pc_wsc_seq.synthetic_lab.v1",
        "cert_derivation_mode": "apriori_cal_only_zero_eval_access",
        "overfit_obstruction_probe_validated": True,
        "cert_r5_negative_control_pass": True,
        "by_depth": by_depth,
    }
    body["payload_sha256"] = hashlib.sha256(oracle.canonical_json_bytes(body)).hexdigest()
    return body


class TestPCWSCSeqCore(unittest.TestCase):
    def test_exact_q_oracle_suite(self) -> None:
        res = oracle.run_exact_q_oracle_suite()
        self.assertTrue(res["zero_float_exact_q"])
        self.assertTrue(res["had163_orthog_verified"])
        self.assertTrue(res["feistel_bijection_verified"])
        self.assertEqual(res["bf16_first_break_129_decoded"], 130)
        self.assertTrue(res["stale_vs_recal_witness"]["strict_leakage_reduction"])
        self.assertTrue(res["error_absorption_witness"]["exact_zero_cancellation"])
        self.assertTrue(res["overfit_obstruction_witness"]["orth_ood_zero_absorption"])
        self.assertTrue(res["overfit_obstruction_witness"]["active_overfit_worsening_proved"])
        self.assertTrue(res["overfit_obstruction_witness"]["ridge_damping_cuts_inflation"])
        self.assertTrue(res["depth16_telescopic_witness"]["exact_2x_transfer"])

    def test_telescopic_identity_multiple_depths(self) -> None:
        for depth in (1, 4, 8, 16, 30):
            lams = [Fraction(10 + (i % 3), 10) for i in range(depth)]
            eps = [Fraction(i + 1, 50) for i in range(depth)]
            d0 = Fraction(3, 100)
            traj = oracle.q_telescopic_recursive(d0, lams, eps)
            closed = oracle.q_telescopic_closed_form(d0, lams, eps)
            self.assertEqual(traj[-1], closed)
            self.assertEqual(len(traj), depth + 1)

    def test_exact_effective_bpw_values(self) -> None:
        b_syn, bpw_syn = oracle.exact_effective_bpw(64, 64, t_bits=4)
        self.assertEqual(b_syn, 64 * (16 + 4 * 31 + 16))
        self.assertEqual(bpw_syn, Fraction(39, 16))
        b_o, bpw_o = oracle.exact_effective_bpw(960, 960, t_bits=6)
        self.assertEqual(b_o, 960 * (16 + 6 * 479 + 16))
        self.assertEqual(bpw_o, Fraction(1453, 480))
        b_d, bpw_d = oracle.exact_effective_bpw(960, 2560, t_bits=6)
        self.assertEqual(b_d, 960 * (16 + 6 * 1279 + 16))
        self.assertEqual(bpw_d, Fraction(3853, 1280))

    def test_strict_json_eq_type_discipline(self) -> None:
        self.assertFalse(verifier._strict_json_eq(True, 1))
        self.assertFalse(verifier._strict_json_eq(False, 0))
        self.assertFalse(verifier._strict_json_eq(0.0, -0.0))
        self.assertTrue(verifier._strict_json_eq({"k": [1, True, 0.5]}, {"k": [1, True, 0.5]}))

    def test_nested_lean_comment_and_string_lexer(self) -> None:
        src = (
            "theorem ok (a' : Nat) : a' = a' := rfl "
            "/- outer /- nested sorry omega -/ still comment -/\n"
            "-- axiom bad\n"
            'def raw1 : String := r#" " sorry axiom "#\n'
            "def ch1 : Char := '\\''\n"
        )
        cleaned = verifier.clean_lean_source(src)
        self.assertNotIn("sorry", cleaned)
        self.assertNotIn("omega", cleaned)
        self.assertNotIn("axiom", cleaned)
        self.assertIn("theorem ok (a' : Nat)", cleaned)

    def test_pure_q_ast_audit_on_oracle_and_emitter(self) -> None:
        res_o = verifier.audit_pure_q_ast(Path(_SCRIPT_DIR) / "pcwsc_seq_oracle.py", profile="oracle")
        self.assertTrue(res_o["pure_q_ast_ok"])
        res_e = verifier.audit_pure_q_ast(Path(_SCRIPT_DIR) / "pcwsc_seq_cert_emitter.py", profile="emitter")
        self.assertTrue(res_e["pure_q_ast_ok"])

    def test_oracle_boundary_and_error_guards(self) -> None:
        self.assertEqual(oracle.require_nonneg_int(0, "z"), 0)
        with self.assertRaisesRegex(oracle.OracleError, r"\[NEGATIVE_INT\]"):
            oracle.require_nonneg_int(-1, "neg")
        self.assertEqual(oracle.require_pos_int(1, "p"), 1)
        with self.assertRaisesRegex(oracle.OracleError, r"\[NONPOS_INT\]"):
            oracle.require_pos_int(0, "zero")
        with self.assertRaisesRegex(oracle.OracleError, r"\[ZERO_DIV\]"):
            oracle.q_div(Fraction(1, 1), Fraction(0, 1))
        self.assertEqual(oracle.parse_exact_rational_str("3/4"), Fraction(3, 4))
        self.assertEqual(oracle.parse_exact_rational_str("1.25"), Fraction(5, 4))
        with self.assertRaisesRegex(oracle.OracleError, r"\[JSON_NEG_ZERO\]"):
            oracle.parse_exact_rational_str("-0.0")
        with self.assertRaisesRegex(oracle.OracleError, r"\[BAD_RAT_EXP\]"):
            oracle.parse_exact_rational_str("1e999")
        with self.assertRaisesRegex(oracle.OracleError, r"\[JSON_NONFINITE_CONST\]"):
            oracle.parse_exact_rational_str("NaN")
        with self.assertRaisesRegex(oracle.OracleError, r"\[BAD_RAT_STR\]"):
            oracle.parse_exact_rational_str(123)  # type: ignore[arg-type]
        with self.assertRaisesRegex(oracle.OracleError, r"\[BAD_RAT_STR\]"):
            oracle.parse_exact_rational_str("")
        with self.assertRaisesRegex(oracle.OracleError, r"\[BAD_RAT_STR\]"):
            oracle.parse_exact_rational_str("1/2/3")
        self.assertEqual(oracle.scaled_ceil_int(Fraction(0, 1), 100), 0)
        self.assertEqual(oracle.scaled_floor_int(Fraction(0, 1), 100), 0)
        with self.assertRaisesRegex(oracle.OracleError, r"\[NEG_SCALED\]"):
            oracle.scaled_ceil_int(Fraction(-1, 10), 100)
        with self.assertRaisesRegex(oracle.OracleError, r"\[NEG_SCALED\]"):
            oracle.scaled_floor_int(Fraction(-1, 10), 100)
        with self.assertRaisesRegex(oracle.OracleError, r"\[DIM_MISMATCH\]"):
            oracle.q_dot([Fraction(1, 1)], [Fraction(1, 1), Fraction(2, 1)])
        with self.assertRaisesRegex(oracle.OracleError, r"\[DIM_MISMATCH\]"):
            oracle.q_vadd([Fraction(1, 1)], [])
        with self.assertRaisesRegex(oracle.OracleError, r"\[DIM_MISMATCH\]"):
            oracle.q_vsub([Fraction(1, 1)], [])
        with self.assertRaisesRegex(oracle.OracleError, r"\[EMPTY_MAT\]"):
            oracle.q_transpose([])
        with self.assertRaisesRegex(oracle.OracleError, r"\[RAGGED_MAT\]"):
            oracle.q_transpose([[Fraction(1, 1)], [Fraction(1, 1), Fraction(2, 1)]])
        with self.assertRaisesRegex(oracle.OracleError, r"\[MATMUL_DIM\]"):
            oracle.q_matmul([[Fraction(1, 1)]], [[Fraction(1, 1)], [Fraction(2, 1)]])
        with self.assertRaisesRegex(oracle.OracleError, r"\[SINGULAR_MATRIX\]"):
            oracle.q_solve_linear([[Fraction(0, 1)]], [[Fraction(1, 1)]])
        with self.assertRaisesRegex(oracle.OracleError, r"\[ODD_K\]"):
            oracle.exact_effective_bpw(4, 3, t_bits=4)
        with self.assertRaisesRegex(oracle.OracleError, r"\[BF16_NONFINITE\]"):
            oracle.bf16_to_fraction(0x7F80)


class TestPCWSCSeqR5Mutants(unittest.TestCase):
    """21 Domain-Valid R5 Planted-Fault Mutants Covering Every Kill Gate & P0/P1 Fix."""

    def _populate_temp_study(self, tmp_dir: Path, synth_obj: dict, real_obj: dict) -> None:
        study_root = Path(_SCRIPT_DIR)
        (tmp_dir / "artifacts").mkdir()
        (tmp_dir / "lean").mkdir()
        for py_name in ("pcwsc_seq_oracle.py", "pcwsc_seq_cert_emitter.py"):
            (tmp_dir / py_name).write_bytes((study_root / py_name).read_bytes())
        (tmp_dir / "artifacts" / "pcwsc_seq_synthetic_results.json").write_bytes(oracle.canonical_json_bytes(synth_obj))
        (tmp_dir / "artifacts" / "pcwsc_seq_real_results.json").write_bytes(oracle.canonical_json_bytes(real_obj))
        for lf in ("lean-toolchain", "lakefile.toml", "lake-manifest.json", "PCWSCSeqDepthCert.lean", "VerifyAxioms.lean"):
            (tmp_dir / "lean" / lf).write_bytes((study_root / "lean" / lf).read_bytes())
        loaded_real = emitter.load_strict_exact_json(str(tmp_dir / "artifacts" / "pcwsc_seq_real_results.json"))
        emitter.emit_smollm2_lean_cert(loaded_real, str(tmp_dir / "artifacts" / "smollm2_seq_depth_cert.lean"))

    def test_r5_m01_uncounted_sidechannel_bit_caught(self) -> None:
        b2, bpw2 = oracle.exact_effective_bpw(960, 2560, t_bits=6, sidechannel_bits_total=0)
        b3, bpw3 = oracle.exact_effective_bpw(960, 2560, t_bits=6, sidechannel_bits_total=1)
        self.assertGreater(b3, b2)
        self.assertGreater(bpw3, bpw2)
        bad_real = _minimal_real_payload(s2_bits=100000, s3_bits=100001)
        with tempfile.TemporaryDirectory() as tmp:
            bad_json = Path(tmp) / "real.json"
            bad_json.write_bytes(oracle.canonical_json_bytes(bad_real))
            loaded = emitter.load_strict_exact_json(str(bad_json))
            with self.assertRaisesRegex(oracle.OracleError, r"\[EMIT_BPW_FAIL\]"):
                emitter.emit_smollm2_lean_cert(loaded, str(Path(tmp) / "cert.lean"))

    def test_r5_m02_empirical_drift_exceeds_bound_and_forgery_caught(self) -> None:
        lams = [Fraction(105, 100)] * 8
        eps = [Fraction(2, 100)] * 8
        traj = oracle.q_telescopic_recursive(Fraction(0, 1), lams, eps)[1:]
        bad_emp = traj[:-1] + [traj[-1] + Fraction(1, 10000)]
        chk = oracle.q_verify_depth_certificate(bad_emp, lams, eps)
        self.assertFalse(chk["all_layers_satisfied"])
        self.assertEqual(chk["satisfied_count"], 7)

        # Forged verification flag (claims all_layers_satisfied=True despite exceeding bound) caught!
        forged_real = _minimal_real_payload(s3_emp_override=[180, 360, 540, 720, 900, 1080, 1260, 99999])
        forged_real["arms"]["S3"]["telescopic_cert"]["verification"]["all_layers_satisfied"] = True
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "real.json"
            p.write_bytes(oracle.canonical_json_bytes(forged_real))
            loaded = emitter.load_strict_exact_json(str(p))
            with self.assertRaisesRegex(oracle.OracleError, r"\[CLAIMED_CERT_MISMATCH\]"):
                emitter.emit_smollm2_lean_cert(loaded, str(Path(tmp) / "cert.lean"))

    def test_r5_m03_vacuous_slack_gt_3x_caught(self) -> None:
        lams = [Fraction(1, 1)] * 8
        eps = [Fraction(1, 10)] * 8
        emp = [Fraction(i + 1, 50) for i in range(8)]
        chk = oracle.q_verify_depth_certificate(emp, lams, eps, max_slack=Fraction(3, 1))
        self.assertTrue(chk["all_layers_satisfied"])
        self.assertFalse(chk["median_slack_within_cap"])

    def test_r5_m04_pure_q_ast_planted_float_div_and_const_caught(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            p_div = Path(tmp) / "bad_div.py"
            p_div.write_text("def f(a, b):\n    return a / b\n", encoding="utf-8")
            with self.assertRaisesRegex(verifier.VerifyError, r"\[AST_FLOAT_DIV\]"):
                verifier.audit_pure_q_ast(p_div)
            p_flt = Path(tmp) / "bad_flt.py"
            p_flt.write_text("X = 0.25\n", encoding="utf-8")
            with self.assertRaisesRegex(verifier.VerifyError, r"\[AST_FLOAT_CONST\]"):
                verifier.audit_pure_q_ast(p_flt)

    def test_r5_m05_bare_assert_caught(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "bad_assert.py"
            p.write_text("def check(x):\n    assert x > 0\n", encoding="utf-8")
            with self.assertRaisesRegex(verifier.VerifyError, r"\[AST_BARE_ASSERT\]"):
                verifier.audit_pure_q_ast(p)

    def test_r5_m06_strict_json_dup_overflow_underflow_nan_inf_negzero_caught(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            p_dup = Path(tmp) / "dup.json"
            p_dup.write_text('{"a": 1, "a": 2}\n', encoding="utf-8")
            with self.assertRaisesRegex(oracle.OracleError, r"\[DUP_JSON_KEY\]"):
                verifier.load_strict_json(p_dup)
            with self.assertRaisesRegex(oracle.OracleError, r"\[DUP_JSON_KEY\]"):
                emitter.load_strict_exact_json(str(p_dup))

            p_ov = Path(tmp) / "ov.json"
            p_ov.write_text('{"x": 1e999}\n', encoding="utf-8")
            with self.assertRaisesRegex(verifier.VerifyError, r"\[JSON_NONFINITE_FLOAT\]"):
                verifier.load_strict_json(p_ov)
            with self.assertRaisesRegex(oracle.OracleError, r"\[BAD_RAT_EXP\]"):
                emitter.load_strict_exact_json(str(p_ov))

            p_un = Path(tmp) / "un.json"
            p_un.write_text('{"x": 1e-999}\n', encoding="utf-8")
            with self.assertRaisesRegex(verifier.VerifyError, r"\[JSON_FLOAT_UNDERFLOW\]"):
                verifier.load_strict_json(p_un)
            with self.assertRaisesRegex(oracle.OracleError, r"\[BAD_RAT_EXP\]"):
                emitter.load_strict_exact_json(str(p_un))

            p_nz = Path(tmp) / "nz.json"
            p_nz.write_text('{"x": -0.0}\n', encoding="utf-8")
            with self.assertRaisesRegex(verifier.VerifyError, r"\[JSON_NEG_ZERO\]"):
                verifier.load_strict_json(p_nz)
            with self.assertRaisesRegex(oracle.OracleError, r"\[JSON_NEG_ZERO\]"):
                emitter.load_strict_exact_json(str(p_nz))

            # P1-1 regression: NaN / Infinity / -Infinity rejected on BOTH loaders!
            for bad_tok in ("NaN", "Infinity", "-Infinity"):
                p_bad = Path(tmp) / f"const_{bad_tok}.json"
                p_bad.write_text(f'{{"x": {bad_tok}}}\n', encoding="utf-8")
                with self.assertRaisesRegex(verifier.VerifyError, r"\[JSON_NONFINITE_CONST\]"):
                    verifier.load_strict_json(p_bad)
                with self.assertRaisesRegex(oracle.OracleError, r"\[JSON_NONFINITE_CONST\]"):
                    emitter.load_strict_exact_json(str(p_bad))

    def test_r5_m07_sha256_tamper_caught(self) -> None:
        payload = _minimal_real_payload()
        payload["s0_base"]["eval_id_ppl"] = 9.999
        with self.assertRaisesRegex(verifier.VerifyError, r"\[SHA_MISMATCH\]"):
            verifier.verify_payload_sha256(payload, "tampered_real")

    def test_r5_m08_lean_banned_sorry_omega_mathlib_caught(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            p_sorry = Path(tmp) / "BadSorry.lean"
            p_sorry.write_text("theorem t : 1 = 1 := by sorry\n", encoding="utf-8")
            with self.assertRaisesRegex(verifier.VerifyError, r"\[LEAN_BANNED_TOKEN\]"):
                verifier.audit_lean_file_static(p_sorry, allow_local_imports=set())

            p_omega = Path(tmp) / "BadOmega.lean"
            p_omega.write_text("theorem t (n : Nat) : n ≤ n := by omega\n", encoding="utf-8")
            with self.assertRaisesRegex(verifier.VerifyError, r"\[LEAN_BANNED_TOKEN\]"):
                verifier.audit_lean_file_static(p_omega, allow_local_imports=set())

            p_ml = Path(tmp) / "BadMathlib.lean"
            p_ml.write_text("import Mathlib.Data.Rat.Basic\ntheorem t : 1 = 1 := rfl\n", encoding="utf-8")
            with self.assertRaisesRegex(verifier.VerifyError, r"\[LEAN_DISALLOWED_IMPORT\]"):
                verifier.audit_lean_file_static(p_ml, allow_local_imports=set())

    def test_r5_m09_nonempty_lake_manifest_packages_caught(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            ld = Path(tmp) / "lean"
            ld.mkdir()
            (ld / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")
            (ld / "lakefile.toml").write_text('name = "x"\nversion = "0.1.0"\n', encoding="utf-8")
            (ld / "lake-manifest.json").write_text('{"packages": [{"name": "mathlib"}]}\n', encoding="utf-8")
            with self.assertRaisesRegex(verifier.VerifyError, r"\[LEAN_PACKAGES_NONEMPTY\]"):
                verifier.audit_lake_config(ld)

    def test_r5_m10_workspace_hygiene_leaks_caught(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / ".lake").mkdir()
            (root / "__pycache__").mkdir()
            (root / "__pycache__" / "foo.pyc").write_bytes(b"abc")
            (root / "bad_bin").write_bytes(b"\x7fELF\x02\x01\x01\x00")
            (root / "leak.txt").write_text("path=" + "/ho" + "me/alice/secret\n", encoding="utf-8")
            hyg = verifier.audit_workspace_hygiene(root)
            self.assertFalse(hyg["hygiene_ok"])
            self.assertGreaterEqual(hyg["lake_dirs_remaining"], 1)
            self.assertGreaterEqual(hyg["pycache_count"], 1)
            self.assertEqual(hyg["elf_count"], 1)
            self.assertEqual(hyg["host_path_leak_count"], 1)

    def test_r5_m11_bool_as_int_trap_caught(self) -> None:
        with self.assertRaisesRegex(oracle.OracleError, r"\[NON_STRICT_INT\]"):
            oracle.exact_effective_bpw(True, 64, t_bits=4)  # type: ignore[arg-type]

    def test_r5_m12_kill_gate_overfit_partial_falsified_and_static_never_pass(self) -> None:
        """Build isolated temp study dirs using the real 237-thm Lean library to verify:
        - OVERFIT_OBSTRUCTION yields PARTIAL/FRAGILE,
        - failing S3 yields FALSIFIED,
        - --static-lean NEVER claims PASS (`KG-LEAN-LIVE=False`, `overall_integrity_pass=False`).
        """
        def _build_temp_study(tmp_dir: Path, synth_obj: dict, real_obj: dict) -> dict:
            self._populate_temp_study(tmp_dir, synth_obj, real_obj)
            return verifier.build_verdict(tmp_dir, run_live_lean=False)

        with tempfile.TemporaryDirectory() as tmp_a:
            v_a = _build_temp_study(
                Path(tmp_a),
                _minimal_synth_payload(),
                _minimal_real_payload(s2_ood_ppl=20.0, s3_ood_ppl=22.5),
            )
            self.assertEqual(v_a["h5_verdict"], "PARTIAL/FRAGILE")
            self.assertTrue(v_a["overfit_obstruction"]["s3_regularized_smollm2_ood_ppl_overfit"])
            self.assertEqual(v_a["lean_overall_status"], "UNVERIFIED_STATIC_ONLY")
            self.assertFalse(v_a["kill_gates"]["KG-LEAN-LIVE"])
            self.assertFalse(v_a["overall_integrity_pass"])

        with tempfile.TemporaryDirectory() as tmp_b:
            v_b = _build_temp_study(
                Path(tmp_b),
                _minimal_synth_payload(l8_s2=0.20, l8_s3=0.22, l16_s2=0.30, l16_s3=0.33),
                _minimal_real_payload(
                    s2_id_ppl=15.0, s3_id_ppl=17.0,
                    s2_id_drift=0.20, s3_id_drift=0.24,
                    s2_id_kl=0.18, s3_id_kl=0.25,
                    s3_emp_override=[180, 360, 540, 720, 900, 1080, 1260, 99999],
                ),
            )
            self.assertFalse(v_b["kill_gates"]["KG-SEQ-SYNTH"])
            self.assertFalse(v_b["kill_gates"]["KG-SEQ-REAL-ID"])
            self.assertFalse(v_b["kill_gates"]["KG-CERT-REAL"])

    def test_r5_m13_p0_1_eval_backfit_and_catastrophic_pass_rejected(self) -> None:
        # 1. Back-fitted cert (uses_eval_hidden_states=True or non-apriori mode) rejected!
        bad_mode = _minimal_real_payload(cert_mode="posthoc_eval_backfit")
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "real.json"
            p.write_bytes(oracle.canonical_json_bytes(bad_mode))
            loaded = emitter.load_strict_exact_json(str(p))
            with self.assertRaisesRegex(oracle.OracleError, r"\[NON_APRIORI_CERT\]"):
                emitter.emit_smollm2_lean_cert(loaded, str(Path(tmp) / "cert.lean"))
            with self.assertRaisesRegex(verifier.VerifyError, r"\[NON_APRIORI_CERT\]"):
                verifier._verify_real_arm_apriori_cert(bad_mode["arms"]["S3"], "S3")

        bad_eval = _minimal_real_payload(uses_eval=True)
        with self.assertRaisesRegex(verifier.VerifyError, r"\[EVAL_BACKFIT_FORBIDDEN\]"):
            verifier._verify_real_arm_apriori_cert(bad_eval["arms"]["S3"], "S3")

        # 2. Tautological cert allowing catastrophic S1 or S3_overfit to pass is REJECTED!
        s1_taut = _minimal_real_payload(s1_budget_pass=True)
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "s1_taut.json"
            p.write_bytes(oracle.canonical_json_bytes(s1_taut))
            loaded = emitter.load_strict_exact_json(str(p))
            with self.assertRaisesRegex(oracle.OracleError, r"\[R5_NEG_CTRL_S1_NOT_REJECTED\]"):
                emitter.emit_smollm2_lean_cert(loaded, str(Path(tmp) / "cert.lean"))

        ov_taut = _minimal_real_payload(ov_cert_pass=True)
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "ov_taut.json"
            p.write_bytes(oracle.canonical_json_bytes(ov_taut))
            loaded = emitter.load_strict_exact_json(str(p))
            with self.assertRaisesRegex(oracle.OracleError, r"\[R5_NEG_CTRL_OV_NOT_REJECTED\]"):
                emitter.emit_smollm2_lean_cert(loaded, str(Path(tmp) / "cert.lean"))

    def test_r5_m14_p1_2_emitter_shutil_import_caught(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "bad_emitter.py"
            p.write_text("import shutil\nX = 1\n", encoding="utf-8")
            with self.assertRaisesRegex(verifier.VerifyError, r"\[AST_BAD_IMPORT\]"):
                verifier.audit_pure_q_ast(p, profile="emitter")

    def test_r5_m15_p1_3_pow_neg_exp_dunder_and_dup_def_caught(self) -> None:
        cases = [
            ("X = 2 ** -1\n", "oracle", r"\[AST_POW_BYPASS\]"),
            ("X = 2 ** (-1)\n", "oracle", r"\[AST_POW_BYPASS\]"),
            ("def f(n):\n    return 2 ** n\n", "oracle", r"\[AST_POW_BYPASS\]"),
            ("from fractions import Fraction\nX = Fraction(1, 2) ** 2\n", "oracle", r"\[AST_POW_BYPASS\]"),
            ("X = pow(2, -1)\n", "oracle", r"\[AST_BANNED_NAME\]"),
            ("def f(x):\n    x **= 2\n    return x\n", "oracle", r"\[AST_POW_BYPASS\]"),
            ("def f(x):\n    return x.__class__\n", "oracle", r"\[AST_BANNED_ATTR\]"),
            ("def f(x):\n    return x.__dict__\n", "oracle", r"\[AST_BANNED_ATTR\]"),
            ("def f(x):\n    return x.__mro__\n", "oracle", r"\[AST_BANNED_ATTR\]"),
            ("def f(x):\n    return x.__bases__\n", "oracle", r"\[AST_BANNED_ATTR\]"),
            ("import sys\nX = sys.modules\n", "oracle", r"\[AST_BANNED_ATTR\]"),
            ("import os\nX = 1\n", "oracle", r"\[AST_BAD_IMPORT\]"),
            ("X = open('foo')\n", "oracle", r"\[AST_BANNED_NAME\]"),
            ("from math import sqrt\nX = 1\n", "oracle", r"\[AST_BAD_MATH_FUNC\]"),
            ("def f():\n    return 1\nif True:\n    def f():\n        return 2\n", "oracle", r"\[AST_DUP_DEF\]"),
        ]
        with tempfile.TemporaryDirectory() as tmp:
            for idx, (code, prof, err_rx) in enumerate(cases):
                p = Path(tmp) / f"case_{idx}.py"
                p.write_text(code, encoding="utf-8")
                with self.assertRaisesRegex(verifier.VerifyError, err_rx, msg=f"Failed to catch: {code!r}"):
                    verifier.audit_pure_q_ast(p, profile=prof)

    def test_r5_m16_p1_4_lean_interpolated_sorry_partial_attr_raw_str_caught(self) -> None:
        cases = [
            ('def s : String := s!"hello {sorry}"\n', r"\[LEAN_BANNED_TOKEN\]"),
            ('def s : String := s! "hello {axiom}"\n', r"\[LEAN_BANNED_TOKEN\]"),
            ('def s : String := f!"a {s!"b {sorry}"}"\n', r"\[LEAN_BANNED_TOKEN\]"),
            ('partial def loop (n : Nat) : Nat := loop n\n', r"\[LEAN_BANNED_TOKEN\]"),
            ('@[simp] theorem t : 1 = 1 := rfl\n', r"\[LEAN_BANNED_ATTR\]"),
            ('def r : String := r#" " "# sorry\n', r"\[LEAN_BANNED_TOKEN\]"),
            ('def r : String := r#"unclosed\n', r"\[LEAN_UNCLOSED_RAW_STRING\]"),
            ('theorem t : 1 = 1 := rfl -- \u202e hidden\n', r"\[LEAN_HIDDEN_UNICODE\]"),
            ('theorem a : 1 = 1 := rfl; theorem b : 1 = 1 := rfl\n', r"\[LEAN_SEMICOLON_DECL\]"),
        ]
        with tempfile.TemporaryDirectory() as tmp:
            for idx, (src, err_rx) in enumerate(cases):
                p = Path(tmp) / f"Bad_{idx}.lean"
                p.write_text(src, encoding="utf-8")
                with self.assertRaisesRegex(verifier.VerifyError, err_rx, msg=f"Failed to catch: {src!r}"):
                    verifier.audit_lean_file_static(p, allow_local_imports=set())

    def test_r5_m17_p1_5_fake_theorems_sig_tamper_and_static_write_rejected(self) -> None:
        # 1. 105 trivial dummy theorems no longer pass KG-LEAN-STATIC!
        with tempfile.TemporaryDirectory() as tmp:
            p_fake = Path(tmp) / "FakeLib.lean"
            thms = [f"theorem t_{i} (a : Nat) : a + 0 = a := Nat.add_zero a" for i in range(105)]
            p_fake.write_text("namespace PCWSCSeqDepthCert\n" + "\n".join(thms) + "\nend PCWSCSeqDepthCert\n", encoding="utf-8")
            fake_static = verifier.audit_lean_file_static(p_fake, allow_local_imports=set())
            with self.assertRaisesRegex(verifier.VerifyError, r"\[LEAN_THM_MANIFEST_MISMATCH\]"):
                verifier.verify_library_theorem_manifest(fake_static)

            # 2. Tampering a required theorem signature while keeping all 237 names is caught!
            real_lib = (Path(_SCRIPT_DIR) / "lean" / "PCWSCSeqDepthCert.lean").read_text(encoding="utf-8")
            tampered = real_lib.replace(
                "theorem driftRec_closed (d : Nat) (ls : List Layer) :\n    driftRec d ls = d * suffixProd ls + telescopicSum ls := by",
                "theorem driftRec_closed : 1 = 1 := rfl\n-- removed original:\n/-",
            )
            p_tamp = Path(tmp) / "TamperedLib.lean"
            # Instead of breaking comment balance, cleanly swap just the signature line
            tampered_clean = real_lib.replace(
                "driftRec d ls = d * suffixProd ls + telescopicSum ls",
                "driftRec d ls = driftRec d ls",
                1,
            )
            p_tamp.write_text(tampered_clean, encoding="utf-8")
            tamp_static = verifier.audit_lean_file_static(p_tamp, allow_local_imports=set())
            with self.assertRaisesRegex(verifier.VerifyError, r"\[LEAN_THM_SIG_MISMATCH\]"):
                verifier.verify_library_theorem_manifest(tamp_static)

        # 3. --static-lean --write is strictly refused!
        with self.assertRaisesRegex(verifier.VerifyError, r"\[STATIC_WRITE_FORBIDDEN\]"):
            verifier.main(["--static-lean", "--write"])

    def test_r5_m18_p1_1_lean_cert_json_array_parity_caught(self) -> None:
        """P1-1 regression: tampering any JSON or Lean cert array/comment must fail closed."""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            real_obj = _minimal_real_payload()
            self._populate_temp_study(root, _minimal_synth_payload(), real_obj)
            real_path = root / "artifacts" / "pcwsc_seq_real_results.json"
            cert_path = root / "artifacts" / "smollm2_seq_depth_cert.lean"
            orig_real_bytes = real_path.read_bytes()
            orig_cert_text = cert_path.read_text(encoding="utf-8")

            # 1. Tamper JSON S3 empirical_rms_scaled[0] + recompute SHA while leaving .lean stale
            tampered = dict(real_obj)
            tampered_arms = dict(real_obj["arms"])
            tampered_s3 = dict(tampered_arms["S3"])
            tampered_tc = dict(tampered_s3["telescopic_cert"])
            tampered_emp = list(tampered_tc["empirical_rms_scaled"])
            tampered_emp[0] = 175
            tampered_tc["empirical_rms_scaled"] = tampered_emp
            tampered_s3["telescopic_cert"] = tampered_tc
            tampered_arms["S3"] = tampered_s3
            tampered["arms"] = tampered_arms
            tampered_body = {k: v for k, v in tampered.items() if k != "payload_sha256"}
            tampered["payload_sha256"] = hashlib.sha256(oracle.canonical_json_bytes(tampered_body)).hexdigest()
            real_path.write_bytes(oracle.canonical_json_bytes(tampered))
            with self.assertRaisesRegex(verifier.VerifyError, r"\[CERT_JSON_PARITY_MISMATCH\]"):
                verifier.build_verdict(root, run_live_lean=False)

            # 2. Restore JSON; tamper a Lean cert array element directly (e.g. s1CalRmsScaled[0])
            real_path.write_bytes(orig_real_bytes)
            tampered_lean = orig_cert_text.replace(
                "def s1CalRmsScaled : List Nat := [1400,",
                "def s1CalRmsScaled : List Nat := [0,",
                1,
            )
            self.assertNotEqual(tampered_lean, orig_cert_text)
            cert_path.write_text(tampered_lean, encoding="utf-8")
            with self.assertRaisesRegex(verifier.VerifyError, r"\[CERT_JSON_PARITY_MISMATCH\]"):
                verifier.build_verdict(root, run_live_lean=False)

            # 3. Restore arrays; tamper Lean cert header comment -> caught by re-emit byte parity
            tampered_comment = orig_cert_text.replace("Zero Mathlib", "Tampered header", 1)
            cert_path.write_text(tampered_comment, encoding="utf-8")
            with self.assertRaisesRegex(verifier.VerifyError, r"\[CERT_EMIT_PARITY_MISMATCH\]"):
                verifier.build_verdict(root, run_live_lean=False)

    def test_r5_m19_p1_2_study_dir_split_brain_closed(self) -> None:
        """P1-2 regression: --study-dir must execute study_dir's own AST-audited oracle & emitter."""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self._populate_temp_study(root, _minimal_synth_payload(), _minimal_real_payload())
            oracle_path = root / "pcwsc_seq_oracle.py"
            emitter_path = root / "pcwsc_seq_cert_emitter.py"
            orig_oracle = oracle_path.read_text(encoding="utf-8")
            orig_emitter = emitter_path.read_text(encoding="utf-8")

            # 1. Tamper study_dir oracle's runtime suite (valid AST, False oracle flag)
            tampered_oracle = orig_oracle.replace('"zero_float_exact_q": True,', '"zero_float_exact_q": False,', 1)
            self.assertNotEqual(tampered_oracle, orig_oracle)
            oracle_path.write_text(tampered_oracle, encoding="utf-8")
            with self.assertRaisesRegex(verifier.VerifyError, r"\[ORACLE_SUITE_FAIL\]"):
                verifier.build_verdict(root, run_live_lean=False)

            # Also verify CLI --study-dir executes study_dir's oracle instead of _SCRIPT_DIR's
            cp = subprocess.run(
                [sys.executable, "-I", "-B", str(Path(_SCRIPT_DIR) / "pcwsc_seq_verify.py"), "--study-dir", str(root), "--static-lean"],
                capture_output=True,
                text=True,
                timeout=30,
            )
            self.assertNotEqual(cp.returncode, 0)
            self.assertIn("ORACLE_SUITE_FAIL", cp.stderr)

            # 2. Restore study_dir oracle; tamper study_dir emitter's output (valid AST)
            oracle_path.write_text(orig_oracle, encoding="utf-8")
            tampered_emitter = orig_emitter.replace('"Zero Mathlib,', '"Tampered emitter,', 1)
            self.assertNotEqual(tampered_emitter, orig_emitter)
            emitter_path.write_text(tampered_emitter, encoding="utf-8")
            with self.assertRaisesRegex(verifier.VerifyError, r"\[CERT_EMIT_PARITY_MISMATCH\]"):
                verifier.build_verdict(root, run_live_lean=False)

    def test_r5_m20_p1_3_ast_import_from_alias_and_sys_path_bypasses_caught(self) -> None:
        """P1-3 regression: close ImportFrom, module/variable alias, and sys.path/environ bypasses."""
        cases = [
            ("from json import loads as ld\nX = ld('1.5')\n", "oracle", r"\[AST_BAD_FROM_IMPORT\]"),
            ("import json as j\nX = j.loads('1.5')\n", "oracle", r"\[AST_BANNED_ATTR\]"),
            ("import json\nj = json\nX = j.loads('1.5')\n", "oracle", r"\[AST_MODULE_ALIAS\]"),
            ("import sys as s\nX = s.modules\n", "oracle", r"\[AST_BANNED_ATTR\]"),
            ("from sys import modules as m\nX = m\n", "oracle", r"\[AST_BAD_FROM_IMPORT\]"),
            ("from sys import exit as bye\n", "oracle", r"\[AST_BAD_FROM_IMPORT\]"),
            ("from os import system as run_cmd\n", "emitter", r"\[AST_BAD_FROM_IMPORT\]"),
            ("import os as o\no.spawnl(0, 'x', 'x')\n", "emitter", r"\[AST_BANNED_ATTR\]"),
            ("import sys\nsys.path.insert(0, '/tmp/evil')\n", "emitter", r"\[AST_SYS_PATH_MUTATION\]"),
            ("import sys as s\ns.path.insert(0, '/tmp/evil')\n", "emitter", r"\[AST_SYS_PATH_MUTATION\]"),
            ("import sys\np = sys.path\np.insert(0, '/tmp/evil')\n", "emitter", r"\[AST_SYS_PATH_MUTATION\]"),
            ("import os\nos.environ.update({'X': '1'})\n", "emitter", r"\[AST_ENV_MUTATION\]"),
            ("import json\nX = json.loads('1.5')\n", "emitter", r"\[AST_FLOAT_JSON_LOADS\]"),
            ("from json import loads as ld\nX = ld('1.5')\n", "emitter", r"\[AST_FLOAT_JSON_LOADS\]"),
            ("import subprocess\nsubprocess.run('id', shell=True)\n", "emitter", r"\[AST_SHELL_EXEC\]"),
            ("from pcwsc_seq_oracle import json as o_json\n", "emitter", r"\[AST_BAD_FROM_IMPORT\]"),
        ]
        with tempfile.TemporaryDirectory() as tmp:
            for idx, (code, prof, err_rx) in enumerate(cases):
                p = Path(tmp) / f"alias_bypass_{idx}.py"
                p.write_text(code, encoding="utf-8")
                with self.assertRaisesRegex(verifier.VerifyError, err_rx, msg=f"Failed to catch: {code!r}"):
                    verifier.audit_pure_q_ast(p, profile=prof)

    def test_r5_m21_r3_p1_1_nested_attr_oracle_unpack_path_stat_bypasses_caught(self) -> None:
        """R3 P1-1 regression: close nested attr chains, pcwsc_seq_oracle stdlib traversal,
        Call **kwargs/*args unpacking, json.loads hooks, alias shadowing, and Path.stat metadata.
        """
        bad_cases = [
            # 1. Local module (pcwsc_seq_oracle) stdlib traversal & nested Attribute chains
            ("import pcwsc_seq_oracle\nX = pcwsc_seq_oracle.json.loads('1.5')\n", "emitter", r"\[AST_BANNED_ATTR\]"),
            ("import pcwsc_seq_oracle as o\nX = o.json\n", "emitter", r"\[AST_BANNED_ATTR\]"),
            ("import pcwsc_seq_oracle\nX = pcwsc_seq_oracle.sys.modules['builtins'].float('1.5')\n", "emitter", r"\[AST_BANNED_ATTR\]"),
            ("import pcwsc_seq_oracle\nX = pcwsc_seq_oracle.sys.modules['subprocess'].run('id', shell=True)\n", "emitter", r"\[AST_BANNED_ATTR\]"),
            ("import pcwsc_seq_oracle\nX = pcwsc_seq_oracle.sys\n", "emitter", r"\[AST_BANNED_ATTR\]"),
            ("from pcwsc_seq_oracle import sys as o_sys\n", "emitter", r"\[AST_BAD_FROM_IMPORT\]"),
            ("from pcwsc_seq_oracle import OracleError\n", "emitter", r"\[AST_BAD_FROM_IMPORT\]"),
            ("from pcwsc_seq_oracle import main\n", "emitter", r"\[AST_BAD_FROM_IMPORT\]"),
            ("from pcwsc_seq_oracle import Fraction\n", "emitter", r"\[AST_BAD_FROM_IMPORT\]"),
            ("import pcwsc_seq_oracle\nX = pcwsc_seq_oracle.parse_exact_rational_str.__globals__\n", "emitter", r"\[AST_BANNED_ATTR\]"),
            ("import sys\nX = sys.modules.float\n", "oracle", r"\[AST_BANNED_ATTR\]"),
            ("import sys\nX = sys.stdout.buffer\n", "oracle", r"\[AST_BANNED_ATTR\]"),
            ("def f(x):\n    return x.a.b\n", "oracle", r"\[AST_NESTED_ATTR\]"),
            ("def f(x):\n    return x.a.b\n", "emitter", r"\[AST_NESTED_ATTR\]"),
            ("import os\nX = os.path.join.foo\n", "emitter", r"\[AST_BANNED_ATTR\]"),
            ("from fractions import Fraction\nX = Fraction.from_float(1)\n", "oracle", r"\[AST_BANNED_ATTR\]"),
            ("import json.decoder as jd\n", "emitter", r"\[AST_BAD_IMPORT\]"),
            ("from hashlib import sha256 as os\n", "emitter", r"\[AST_ALIAS_SHADOW\]"),
            ("X = __builtins__['float']('1.5')\n", "oracle", r"\[AST_BANNED_NAME\]"),
            # 2. Call **kwargs / *args unpacking & subprocess.run / json.loads hardening
            ("import subprocess\nkw = {'shell': True}\nsubprocess.run('id', **kw)\n", "emitter", r"\[AST_SHELL_EXEC\]"),
            ("import subprocess\nsubprocess.run(*['id'])\n", "emitter", r"\[AST_SHELL_EXEC\]"),
            ("import subprocess\nsubprocess.run(['id'], -1, None, None, None, None, None, True, True)\n", "emitter", r"\[AST_SHELL_EXEC\]"),
            ("import subprocess\nsubprocess.run(['id'], executable='/bin/sh')\n", "emitter", r"\[AST_SHELL_EXEC\]"),
            ("import json\nkw = {'parse_float': int}\nX = json.loads('1.5', **kw)\n", "emitter", r"\[AST_FLOAT_JSON_LOADS\]"),
            ("import json\ndef pf(s):\n    return 0\ndef rc(s):\n    return 0\nX = json.loads('1.5', parse_float=pf, parse_constant=rc)\n", "emitter", r"\[AST_FLOAT_JSON_LOADS\]"),
            ("import json\nfrom pcwsc_seq_oracle import parse_exact_rational_str, reject_json_constant\nX = json.loads('1', parse_int=int, parse_float=parse_exact_rational_str, parse_constant=reject_json_constant)\n", "emitter", r"\[AST_FLOAT_JSON_LOADS\]"),
            ("import json\ndef f(x, kw):\n    return json.dumps(x, **kw)\n", "oracle", r"\[AST_CALL_UNPACK\]"),
            ("def f(g, args):\n    return g(*args)\n", "emitter", r"\[AST_CALL_UNPACK\]"),
            # 3. Path.stat & filesystem metadata access bans
            ("from pathlib import Path\nX = Path('.').stat().st_mtime\n", "emitter", r"\[AST_BANNED_ATTR\]"),
            ("from pathlib import Path\np = Path('.')\nX = p.stat()\n", "emitter", r"\[AST_BANNED_ATTR\]"),
            ("from pathlib import Path\nX = Path.stat(Path('.'))\n", "emitter", r"\[AST_BANNED_ATTR\]"),
            ("from pathlib import Path\nX = Path('.').lstat()\n", "emitter", r"\[AST_BANNED_ATTR\]"),
            ("from pathlib import Path\nX = Path('.').exists()\n", "emitter", r"\[AST_BANNED_ATTR\]"),
            ("from pathlib import Path\np = Path('.').parent\nX = p.stat()\n", "emitter", r"\[AST_BANNED_ATTR\]"),
            ("from pathlib import Path\nX = Path('.').parent.stat()\n", "emitter", r"\[AST_BANNED_ATTR\]"),
            ("import os\nX = os.stat('.')\n", "emitter", r"\[AST_BANNED_ATTR\]"),
            ("import os\nX = os.path.getmtime('.')\n", "emitter", r"\[AST_BANNED_ATTR\]"),
            ("from os.path import getmtime\n", "emitter", r"\[AST_BAD_FROM_IMPORT\]"),
            # 4. Final P1-1: str.format / format_map / string.Formatter / strict exact-Q attr-call allowlist
            ('def fn():\n    return 1\nX = "{0.__globals__[__builtins__]}".format(fn)\n', "oracle", r"\[AST_BANNED_ATTR\]"),
            ('def fn():\n    return 1\nX = "{0.__globals__[__builtins__]}".format(fn)\n', "emitter", r"\[AST_BANNED_ATTR\]"),
            ('from pcwsc_seq_oracle import q_div\nX = "{0.__globals__[sys].modules[os].environ[HOME]}".format(q_div)\n', "emitter", r"\[AST_BANNED_ATTR\]"),
            ('X = "{x.__class__.__mro__}".format_map({"x": 1})\n', "oracle", r"\[AST_BANNED_ATTR\]"),
            ('X = "{x.__class__.__mro__}".format_map({"x": 1})\n', "emitter", r"\[AST_BANNED_ATTR\]"),
            ('def fn():\n    return 1\nX = str.format("{0.__globals__}", fn)\n', "oracle", r"\[AST_BANNED_ATTR\]"),
            ('def fn():\n    return 1\nX = str.format("{0.__globals__}", fn)\n', "emitter", r"\[AST_BANNED_ATTR\]"),
            ('X = str.format_map("{x.__class__}", {"x": 1})\n', "oracle", r"\[AST_BANNED_ATTR\]"),
            ('F = "{0.__globals__}".format\n', "oracle", r"\[AST_BANNED_ATTR\]"),
            ('F = str.format\n', "emitter", r"\[AST_BANNED_ATTR\]"),
            ('def fn():\n    return 1\nX = format(fn, "")\n', "oracle", r"\[AST_BANNED_NAME\]"),
            ('import string\nX = string.Formatter().format("{0.__globals__}", 1)\n', "emitter", r"\[AST_BAD_IMPORT\]"),
            ('from string import Formatter\nX = Formatter()\n', "oracle", r"\[AST_SHADOW_BUILTIN\]"),
            ('from string import capwords\n', "oracle", r"\[AST_BAD_FROM_IMPORT\]"),
            ('def fn():\n    return 1\nX = f"{fn.__globals__}"\n', "oracle", r"\[AST_BANNED_ATTR\]"),
            ('def f(x):\n    return "%s" % x\n', "oracle", r"\[AST_BANNED_FORMAT\]"),
            ('def f(x):\n    return f"{x:.2f}"\n', "oracle", r"\[AST_BANNED_FORMAT\]"),
            ('def f(x):\n    return x.maketrans("a", "b")\n', "oracle", r"\[AST_BANNED_ATTR_CALL\]"),
            ('def f(x):\n    return x.custom_evil_method()\n', "emitter", r"\[AST_BANNED_ATTR_CALL\]"),
        ]
        good_cases = [
            ("import pcwsc_seq_oracle\nX = pcwsc_seq_oracle.parse_exact_rational_str('1.5')\n", "emitter"),
            ("import json\nfrom pcwsc_seq_oracle import parse_exact_rational_str, reject_json_constant, reject_duplicate_keys\nX = json.loads('{}', object_pairs_hook=reject_duplicate_keys, parse_float=parse_exact_rational_str, parse_constant=reject_json_constant)\n", "emitter"),
            ("from pathlib import Path\np = Path('.')\nX = p.read_bytes()\nY = Path.home()\n", "emitter"),
            ("from math import gcd, isqrt\nX = gcd(12, 8)\nY = isqrt(16)\n", "oracle"),
        ]
        with tempfile.TemporaryDirectory() as tmp:
            for idx, (code, prof, err_rx) in enumerate(bad_cases):
                p = Path(tmp) / f"r3_bypass_{idx}.py"
                p.write_text(code, encoding="utf-8")
                with self.assertRaisesRegex(verifier.VerifyError, err_rx, msg=f"Failed to catch: {code!r}"):
                    verifier.audit_pure_q_ast(p, profile=prof)
            for idx, (code, prof) in enumerate(good_cases):
                p = Path(tmp) / f"r3_ok_{idx}.py"
                p.write_text(code, encoding="utf-8")
                res = verifier.audit_pure_q_ast(p, profile=prof)
                self.assertTrue(res["pure_q_ast_ok"])


if __name__ == "__main__":
    unittest.main()
