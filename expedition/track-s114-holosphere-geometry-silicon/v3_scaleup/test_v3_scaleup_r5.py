#!/usr/bin/env python3
"""Assertion-free R5 Verification Suite for Slot-4 (PREREG-S114-AMENDMENT1) & Slot-6 (HoloSphere-V3 G0-G6).

Dual-environment design:
  1. Pure-stdlib tests ALWAYS run under stock /usr/bin/python3 (-I -B, -I -O -B, -I -B -W error):
     - Exact CS-08 <= 0.5% non-embedding param parity at micro_cpu, 15M, and 50M (with Cure-F1 byte conv)
     - Row 3 zero token-embedding lookup table guarantee (0 input embedding params)
     - Exact 8 GiB GA104M T=8192 VRAM budgets (< 6.5 GiB) with strict FP32 S_ckpt (Cure F3 / Gate G2)
     - Exhaustive H_256 x bent4 orthogonality & 0/2048 constant warps + 23-bit finite Gumbel extrema
     - Council Gates G0 (H_4 / 2 orthonormal scaling), G2 (FP32 pow_gamma vs FP16 flush/round),
       and G5 (FP16 shadow <= 1% argmax desync vs int8 near-margin desync)
     - PREREG-S114-AMENDMENT1 SHA-256 lock + rational cayley_acute / cayley_decay invariants
     - Must-fail negative controls (non-div32 d_ff, invalid u32, bad PREREG hash/path, out-of-range clock)
  2. Full PyTorch CPU-only tests run automatically when torch is available (with CUDA_VISIBLE_DEVICES=""):
     - Slot-4 s114_amendment1_gpu_runner.py full 2-step CPU smoke across H14d-1/2 & H14e-1/2
     - Slot-6 holosphere_v3_ablation.py 4-row 2-step CPU smoke, exact instantiated 15M/50M CS-08
       parity, ALL live Council Gates G0/G2/G3/G4/G6 (CausalDepthwiseByteConv4 causality=0 & bigram
       probe >= 2x chance, (1+||w||^2)/2 Cayley preconditioner + ||w||<=8 + T S^3 tangent radial leak=0,
       A16Int8ErrorFeedbackAdamW beta_ef=0.99 & ||ef||_inf<=2s), Relational V_ring closure, and
       torch.compile(fullgraph=True) trace over H_256 + ByteConv4 + CayleyPrecond + Chunk32!

Zero bare asserts; zero unseeded RNG; zero /home/ leaks; strictly CPU-only (never calls CUDA).
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sys
import tempfile
import unittest

_HERE = Path(__file__).resolve().parent
if str(_HERE) not in sys.path:
    sys.path.insert(0, str(_HERE))

import holosphere_v3_ablation as v3  # noqa: E402
import s114_amendment1_gpu_runner as am1  # noqa: E402

try:
    import torch as _TORCH  # type: ignore[import-not-found]

    _HAS_TORCH = True
except Exception:
    _TORCH = None
    _HAS_TORCH = False


class TestV3ScaleupStdlib(unittest.TestCase):
    """Pure-stdlib exact checks that execute cleanly under stock /usr/bin/python3 -I."""

    def test_01_cs08_parity_and_zero_embedding_15m_50m(self) -> None:
        rep = v3.build_stdlib_budget_report()
        self.assertTrue(rep["passed"])
        for scale in ("micro_cpu", "15M", "50M"):
            tbl = rep["cs08_param_tables"][scale]
            self.assertTrue(tbl["all_rows_pass_le_0_5pct"])
            self.assertLessEqual(tbl["max_abs_cs08_diff_pct"], 0.5)
            r3 = tbl["rows"]["Row3_HoloSphereV3_UnifiedCellOp"]
            self.assertEqual(r3["input_embedding_params"], 0)
            self.assertEqual(r3["causal_byte_conv_params"], 4 * tbl["spec"]["D"])
            for rname in v3.ROW_NAMES:
                self.assertTrue(tbl["rows"][rname]["cs08_pass_le_0_5pct"])
                self.assertTrue(tbl["rows"][rname]["all_block_linears_in_div32"])

    def test_02_t8192_fp32_sckpt_vram_budgets_under_6_5_gib(self) -> None:
        rep = v3.build_stdlib_budget_report()
        budgets = rep["t8192_vram_budgets"]
        for key in (
            "15M_B4_T8192_FP32S",
            "S117_ref_D512_L12_B4_T8192_FP16S",
            "S117_ref_D512_L12_B4_T8192_FP32S",
            "50M_B2_T8192_FP32S",
            "50M_B4_T8192_FP32S",
            "50M_B1_T8192_FP32S",
        ):
            b = budgets[key]
            self.assertTrue(b["fits_under_6_5_gib_int8_ef"], msg=f"{key} exceeded 6.5 GiB")
            self.assertTrue(b["fits_under_6_5_gib_fp32_opt"], msg=f"{key} FP32 opt exceeded 6.5 GiB")
            self.assertEqual(b["row3_input_embed_vram_bytes"], 0)
            self.assertGreater(b["chunk32_act_compression_x"], 24.0)
            self.assertGreater(b["headroom_below_6_5_gib_mib"], 2000.0)
            self.assertGreater(b["inference_state_t8192"]["state_compression_x"], 100.0)
        # Verify FP32 S_ckpt explicitly enforced on all primary budgets
        for key in ("15M_B4_T8192_FP32S", "50M_B2_T8192_FP32S", "50M_B4_T8192_FP32S", "50M_B1_T8192_FP32S"):
            self.assertEqual(budgets[key]["s_ckpt_dtype"], "float32")
        # Exact S117 reference FP16 cross-check (naive=15360.0, chunk32=612.0, 25.1x)
        s117_b = budgets["S117_ref_D512_L12_B4_T8192_FP16S"]
        self.assertEqual(s117_b["naive_unchunked_act_mib"], 15360.0)
        self.assertEqual(s117_b["chunk32_ckpt_total_mib"], 612.0)

    def test_03_h256_gumbel_and_council_stdlib_gates_g0_g2_g5(self) -> None:
        h256 = v3.verify_h256_bent4_zero_const_warps_stdlib()
        self.assertEqual(h256["diag_errors"], 0)
        self.assertEqual(h256["off_diag_errors"], 0)
        self.assertEqual(h256["constant_warps_out_of_2048"], 0)
        self.assertEqual(h256["max_abs_warp_sign_sum"], 8)

        g_res = v3.verify_gumbel_23bit_bounds_stdlib()
        self.assertTrue(g_res["all_2p32_strictly_finite"])
        self.assertAlmostEqual(g_res["u32_min_0x00000000"], -2.811541, places=5)
        self.assertAlmostEqual(g_res["u32_max_0xFFFFFFFF"], 16.635532, places=5)

        g0 = v3.verify_gate_g0_h4_orthonormal_stdlib()
        self.assertTrue(g0["passed"])
        self.assertEqual(g0["h4_half_gram_err"], 0.0)
        self.assertGreaterEqual(g0["iter16_amax"], 0.5)
        self.assertLessEqual(g0["iter16_amax"], 2.0)

        g2 = v3.verify_gate_g2_fp32_pow_gamma_stdlib()
        self.assertTrue(g2["passed"])
        self.assertTrue(g2["gamma_0p5_t31_fp16_flushed_zero"])
        self.assertTrue(g2["gamma_0p99999_fp16_collapsed_to_1"])
        self.assertEqual(g2["s_ckpt_dtype"], "float32")
        self.assertEqual(g2["pow_gamma_dtype"], "float32")

        g5 = v3.verify_gate_g5_shadow_desync_stdlib()
        self.assertTrue(g5["passed"])
        self.assertLessEqual(g5["fp16_shadow_desync_rate"], 0.01)
        self.assertGreater(g5["int8_near_margin_desync_rate"], g5["fp16_shadow_desync_rate"])

    def test_04_amendment1_prereg_pin_and_safe_hopf_clocks(self) -> None:
        m = am1.verify_stdlib_math_invariants()
        self.assertTrue(m["passed"])
        self.assertTrue(m["prereg_pin"]["prereg_verified"])
        self.assertEqual(m["prereg_pin"]["prereg_sha256"], am1.PREREG_AMENDMENT1_SHA256)
        self.assertLess(m["coprime_cos_r5"], -0.95)
        self.assertGreater(m["cayley_acute_min_cos_r0_63"], m["cayley_floor_9_over_41"])
        self.assertGreater(m["cayley_decay_min_cos_r0_63"], m["cayley_floor_9_over_41"])
        self.assertTrue(m["cayley_decay_monotone_increasing"])

    def test_05_determinism_and_must_fail_negative_controls(self) -> None:
        r1 = v3.build_stdlib_budget_report()
        r2 = v3.build_stdlib_budget_report()
        self.assertEqual(r1["payload_sha256"], r2["payload_sha256"])

        m1 = am1.verify_stdlib_math_invariants()
        m2 = am1.verify_stdlib_math_invariants()
        self.assertEqual(m1["payload_sha256"], m2["payload_sha256"])

        with self.assertRaises(v3.HoloSphereV3Error):
            v3.gumbel_23bit_finite_scalar(True)  # type: ignore[arg-type]
        with self.assertRaises(v3.HoloSphereV3Error):
            v3.gumbel_23bit_finite_scalar(-1)
        with self.assertRaises(v3.HoloSphereV3Error):
            v3.gumbel_23bit_finite_scalar(1 << 32)

        bad_spec = v3.V3ScaleSpec("bad", 512, 16, 6, 960, 832, 801)
        with self.assertRaises(v3.HoloSphereV3Error):
            v3.analytical_row_param_counts(bad_spec)

        with self.assertRaises(v3.HoloSphereV3Error):
            v3.estimate_v3_vram_budget(scale_name="15M", batch_size=4, seq_len=8190, chunk_size=32)

        with tempfile.TemporaryDirectory() as tmpd:
            tampered = Path(tmpd) / "PREREG_TAMPERED.md"
            tampered.write_text("tampered content\n", encoding="utf-8")
            with self.assertRaises(am1.S114Amendment1Error):
                am1.verify_prereg_amendment1_pin(tampered)
            with self.assertRaises(am1.S114Amendment1Error):
                am1.verify_prereg_amendment1_pin(Path(tmpd) / "NONEXISTENT.md")

        with self.assertRaises(am1.S114Amendment1Error):
            am1.cayley_acute_cos_sin_stdlib(-1)
        with self.assertRaises(am1.S114Amendment1Error):
            am1.cayley_decay_cos_sin_stdlib(0, t_0=0.95)


@unittest.skipUnless(_HAS_TORCH, "PyTorch CPU smoke tests require torch environment")
class TestV3ScaleupTorchCPU(unittest.TestCase):
    """Strict CPU-only PyTorch verification for Slot-4 & Slot-6 (with Council G0-G6 cures)."""

    def test_06_slot4_amendment1_2step_cpu_smoke_all_4_probes(self) -> None:
        self.assertIsNotNone(_TORCH)
        self.assertFalse(bool(_TORCH.cuda.is_available()), msg="CPU-only suite must run with CUDA_VISIBLE_DEVICES=''")
        res = am1.run_cpu_smoke_suite()
        self.assertTrue(res["passed"])
        self.assertFalse(res["cuda_used"])
        self.assertTrue(res["h14d1"]["cs08_pass_le_0_5pct"])
        self.assertLessEqual(res["h14d1"]["max_cs08_diff_pct"], 0.5)
        self.assertTrue(res["h14d2"]["exact_zero_param_and_flop_diff"])
        self.assertLessEqual(abs(res["h14d2"]["spearman_eq_vs_permuted_eq"]), 0.30)
        self.assertTrue(res["h14e2"]["cs08_pass_le_0_5pct"])
        for mode, st in res["h14e1"]["chunker_modes_smoke"].items():
            self.assertLess(st["causality_leak_max"], 1e-6, msg=mode)
            self.assertTrue(st["two_step_smoke"]["finite_ok"], msg=mode)
        body = {k: val for k, val in res.items() if k != "payload_sha256"}
        canon = json.dumps(body, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False).encode("ascii")
        self.assertEqual(res["payload_sha256"], hashlib.sha256(canon).hexdigest())

    def test_07_slot6_holosphere_v3_council_g0_g6_cpu_smoke_and_compile(self) -> None:
        self.assertIsNotNone(_TORCH)
        self.assertFalse(bool(_TORCH.cuda.is_available()), msg="CPU-only suite must run with CUDA_VISIBLE_DEVICES=''")
        res = v3.run_cpu_smoke_and_compile_check()
        self.assertTrue(res["passed"])
        self.assertFalse(res["cuda_used"])

        # Council Live Pre-Gates G0, G2, G3, G4, G6
        cg = res["council_live_gates"]
        self.assertTrue(0.95 <= cg["G0_h4_quant_fp_rms_ratio"] <= 1.05)
        self.assertTrue(cg["G2_s_ckpt_fp32_verified"])
        self.assertEqual(cg["G3_beta_ef"], 0.99)
        self.assertEqual(cg["G3_hysteresis_frac"], 0.10)
        self.assertEqual(cg["G4_cayley_w_clamp_max"], 8.0)
        self.assertLess(cg["G4_precond_err"], 1e-5)
        self.assertLessEqual(cg["G4_s3_tangent_radial_leak_ratio"], 1e-3)
        self.assertLess(cg["G6_raw_h256_distinct_adj_cos"], 1e-6)
        self.assertGreater(cg["G6_byte_conv4_distinct_adj_cos"], 0.15)
        self.assertLess(cg["G6_byte_conv4_causality_leak"], 1e-7)
        self.assertTrue(cg["G6_bigram_probe_ge_2x_chance"])

        self.assertLess(res["h256_vector_vs_s117_max_err"]["d256"], 1e-6)
        self.assertLess(res["h256_vector_vs_s117_max_err"]["d512"], 1e-6)
        self.assertLess(res["h256_vector_vs_s117_max_err"]["d768_ortho"], 1e-4)
        self.assertLess(res["relational_v_ring_checks"]["left_action_closure_max_err"], 1e-6)
        self.assertLess(res["relational_v_ring_checks"]["s3_tangent_projection_orth_err"], 1e-6)
        self.assertTrue(res["torch_compile_fullgraph_check"]["passed"])
        self.assertLess(res["torch_compile_fullgraph_check"]["max_diff_vs_eager"], 1e-6)
        for scale in ("micro_cpu", "15M", "50M"):
            p = res["instantiated_module_cs08_parity"][scale]
            self.assertTrue(p["exact_match_analytical"])
            self.assertLessEqual(p["max_cs08_diff_pct"], 0.5)
            self.assertEqual(p["row3_input_embedding_params"], 0)
            self.assertGreater(p["row3_causal_byte_conv_params"], 0)
        for rname in v3.ROW_NAMES:
            sm = res["four_row_cpu_2step_smoke"][rname]
            self.assertTrue(sm["finite_ok"])
            self.assertEqual(len(sm["step_losses"]), 2)
        self.assertEqual(res["four_row_cpu_2step_smoke"]["Row3_HoloSphereV3_UnifiedCellOp"]["micro_input_emb_params"], 0)
        for ef_row in ("Row2_Step0_A16BlockH4_Int8EF", "Row3_HoloSphereV3_UnifiedCellOp"):
            recs = res["four_row_cpu_2step_smoke"][ef_row]["ef_step_receipts"]
            self.assertEqual(len(recs), 2)
            for rec in recs:
                self.assertEqual(rec["beta_ef"], 0.99)
                self.assertLessEqual(rec["max_ef_over_s_le_2"], 2.0 + 1e-5)


def main() -> int:
    suite = unittest.defaultTestLoader.loadTestsFromModule(sys.modules[__name__])
    runner = unittest.TextTestRunner(verbosity=2)
    res = runner.run(suite)
    return 0 if res.wasSuccessful() else 1


if __name__ == "__main__":
    raise SystemExit(main())
