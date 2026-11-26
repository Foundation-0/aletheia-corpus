#!/usr/bin/env python3
"""Assertion-free R5 Verification Suite for Slot-4 (PREREG-S114-AMENDMENT1) & Slot-6 (HoloSphere-V3).

Dual-environment design:
  1. Pure-stdlib tests ALWAYS run under stock /usr/bin/python3 (-I -B, -I -O -B, -I -B -W error):
     - Exact CS-08 <= 0.5% non-embedding param parity at micro_cpu, 15M, and 50M
     - Row 3 zero-embedding parameter guarantee (0 input embedding params)
     - Exact 8 GiB GA104M T=8192 VRAM budgets (< 6.5 GiB) for 15M (B=4), S117 ref, 50M (B=2 & B=1)
     - Exhaustive H_256 x bent4 orthogonality & 0/2048 constant warps
     - Exact 23-bit finite Gumbel extrema across uint32 boundaries + must-fail negative controls
     - PREREG-S114-AMENDMENT1 SHA-256 lock + rational cayley_acute / cayley_decay invariants
     - Must-fail negative controls (non-div32 d_ff, invalid u32, bad PREREG hash/path, out-of-range clock)
  2. Full PyTorch CPU-only tests run automatically when torch is available (with CUDA_VISIBLE_DEVICES=""):
     - Slot-4 s114_amendment1_gpu_runner.py full 2-step CPU smoke across H14d-1/2 & H14e-1/2
     - Slot-6 holosphere_v3_ablation.py 4-row 2-step CPU smoke, exact meta-instantiated 15M/50M CS-08
       parity, Relational V_ring left-action closure & S^3 tangent-space orthogonality, A16 int8
       error-feedback optimizer step, and torch.compile(fullgraph=True) trace on holosphere_s117::chunk32_fwd!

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
            for rname in v3.ROW_NAMES:
                self.assertTrue(tbl["rows"][rname]["cs08_pass_le_0_5pct"])
                self.assertTrue(tbl["rows"][rname]["all_block_linears_in_div32"])

    def test_02_t8192_vram_budgets_under_6_5_gib(self) -> None:
        rep = v3.build_stdlib_budget_report()
        budgets = rep["t8192_vram_budgets"]
        for key in ("15M_B4_T8192", "S117_ref_D512_L12_B4_T8192", "50M_B2_T8192", "50M_B1_T8192"):
            b = budgets[key]
            self.assertTrue(b["fits_under_6_5_gib_int8_ef"], msg=f"{key} exceeded 6.5 GiB")
            self.assertTrue(b["fits_under_6_5_gib_fp32_opt"], msg=f"{key} FP32 opt exceeded 6.5 GiB")
            self.assertEqual(b["row3_input_embed_vram_bytes"], 0)
            self.assertGreater(b["chunk32_act_compression_x"], 25.0)
            self.assertGreater(b["headroom_below_6_5_gib_mib"], 2000.0)
            self.assertGreater(b["inference_state_t8192"]["state_compression_x"], 100.0)
        # Cross-check exact S117 reference Chunk32 activation MiB (naive=15360.0, chunk32=612.0, 25.1x)
        s117_b = budgets["S117_ref_D512_L12_B4_T8192"]
        self.assertEqual(s117_b["naive_unchunked_act_mib"], 15360.0)
        self.assertEqual(s117_b["chunk32_ckpt_total_mib"], 612.0)

    def test_03_h256_bent4_and_23bit_gumbel_invariants(self) -> None:
        h256 = v3.verify_h256_bent4_zero_const_warps_stdlib()
        self.assertEqual(h256["diag_errors"], 0)
        self.assertEqual(h256["off_diag_errors"], 0)
        self.assertEqual(h256["constant_warps_out_of_2048"], 0)
        self.assertEqual(h256["max_abs_warp_sign_sum"], 8)

        g_res = v3.verify_gumbel_23bit_bounds_stdlib()
        self.assertTrue(g_res["all_2p32_strictly_finite"])
        self.assertAlmostEqual(g_res["u32_min_0x00000000"], -2.811541, places=5)
        self.assertAlmostEqual(g_res["u32_max_0xFFFFFFFF"], 16.635532, places=5)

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
        # Byte-identical deterministic receipts across repeated invocations
        r1 = v3.build_stdlib_budget_report()
        r2 = v3.build_stdlib_budget_report()
        self.assertEqual(r1["payload_sha256"], r2["payload_sha256"])

        m1 = am1.verify_stdlib_math_invariants()
        m2 = am1.verify_stdlib_math_invariants()
        self.assertEqual(m1["payload_sha256"], m2["payload_sha256"])

        # Must-fail: bool / out-of-range u32 rejected by 23-bit Gumbel
        with self.assertRaises(v3.HoloSphereV3Error):
            v3.gumbel_23bit_finite_scalar(True)  # type: ignore[arg-type]
        with self.assertRaises(v3.HoloSphereV3Error):
            v3.gumbel_23bit_finite_scalar(-1)
        with self.assertRaises(v3.HoloSphereV3Error):
            v3.gumbel_23bit_finite_scalar(1 << 32)

        # Must-fail: non-div32 d_ff rejected by analytical param checker
        bad_spec = v3.V3ScaleSpec("bad", 512, 16, 6, 960, 832, 801)
        with self.assertRaises(v3.HoloSphereV3Error):
            v3.analytical_row_param_counts(bad_spec)

        # Must-fail: seq_len not divisible by chunk_size rejected by VRAM budgeter
        with self.assertRaises(v3.HoloSphereV3Error):
            v3.estimate_v3_vram_budget(scale_name="15M", batch_size=4, seq_len=8190, chunk_size=32)

        # Must-fail: tampered or missing PREREG file fails closed
        with tempfile.TemporaryDirectory() as tmpd:
            tampered = Path(tmpd) / "PREREG_TAMPERED.md"
            tampered.write_text("tampered content\n", encoding="utf-8")
            with self.assertRaises(am1.S114Amendment1Error):
                am1.verify_prereg_amendment1_pin(tampered)
            with self.assertRaises(am1.S114Amendment1Error):
                am1.verify_prereg_amendment1_pin(Path(tmpd) / "NONEXISTENT.md")

        # Must-fail: invalid pass_idx / clock bounds rejected
        with self.assertRaises(am1.S114Amendment1Error):
            am1.cayley_acute_cos_sin_stdlib(-1)
        with self.assertRaises(am1.S114Amendment1Error):
            am1.cayley_decay_cos_sin_stdlib(0, t_0=0.95)


@unittest.skipUnless(_HAS_TORCH, "PyTorch CPU smoke tests require torch environment")
class TestV3ScaleupTorchCPU(unittest.TestCase):
    """Strict CPU-only PyTorch verification for Slot-4 & Slot-6."""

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
        # Recompute canonical payload_sha256
        body = {k: val for k, val in res.items() if k != "payload_sha256"}
        canon = json.dumps(body, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False).encode("ascii")
        self.assertEqual(res["payload_sha256"], hashlib.sha256(canon).hexdigest())

    def test_07_slot6_holosphere_v3_4row_cpu_smoke_and_compile(self) -> None:
        self.assertIsNotNone(_TORCH)
        self.assertFalse(bool(_TORCH.cuda.is_available()), msg="CPU-only suite must run with CUDA_VISIBLE_DEVICES=''")
        res = v3.run_cpu_smoke_and_compile_check()
        self.assertTrue(res["passed"])
        self.assertFalse(res["cuda_used"])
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
        for rname in v3.ROW_NAMES:
            sm = res["four_row_cpu_2step_smoke"][rname]
            self.assertTrue(sm["finite_ok"])
            self.assertEqual(len(sm["step_losses"]), 2)
        self.assertEqual(res["four_row_cpu_2step_smoke"]["Row3_HoloSphereV3_UnifiedCellOp"]["micro_input_emb_params"], 0)
        self.assertEqual(
            res["four_row_cpu_2step_smoke"]["Row2_Step0_A16BlockH4_Int8EF"]["optimizer"],
            "A16Int8ErrorFeedbackAdamW",
        )


def main() -> int:
    suite = unittest.defaultTestLoader.loadTestsFromModule(sys.modules[__name__])
    runner = unittest.TextTestRunner(verbosity=2)
    res = runner.run(suite)
    return 0 if res.wasSuccessful() else 1


if __name__ == "__main__":
    raise SystemExit(main())
