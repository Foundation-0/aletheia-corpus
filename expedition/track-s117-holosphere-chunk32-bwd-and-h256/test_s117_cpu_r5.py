#!/usr/bin/env python3
"""Track S117 R5 Verification & Adversarial Refusal Test Suite (100% Pure Python Stdlib).

Zero bare asserts. Runs in 3-mode isolated -I on stock /usr/bin/python3 (zero torch/numpy)
verifying all 10/10 sm_86 zero-spill kernels, W10-OBS-60 Choice A & Choice B closed-form
Woodbury backward, [16, 11, 4] A_16 SECDED BER canary, T=8192 VRAM budget, & refusal controls.
"""

from __future__ import annotations

import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

TRACK_DIR = Path(__file__).resolve().parent
if str(TRACK_DIR) not in sys.path:
    sys.path.insert(0, str(TRACK_DIR))

import s117_cpu_ref_and_gradcheck as ref  # noqa: E402
import s117_track_a_custom_op as track_a  # noqa: E402


class TestS117CpuR5(unittest.TestCase):
    """Comprehensive R5 verification & adversarial checks for Track S117 Phase-2."""

    def test_01_h256_bent4_256x256_orthogonal_and_zero_const_warps(self) -> None:
        res = ref.verify_h256_bent4_exhaustive()
        self.assertEqual(res["pairs_checked"], 32896)
        self.assertEqual(res["off_diag_errors"], 0)
        self.assertEqual(res["const_warp_pairs"], 0)
        self.assertEqual(res["max_abs_warp_sum"], 8)

    def test_02_gumbel_23bit_finite_over_0xFFFFFFFF_and_fmnmx_tiebreak(self) -> None:
        res = ref.verify_gumbel_23bit_finite()
        self.assertEqual(res["naive_32bit_0xFFFFFFFF_u"], 1.0)
        self.assertGreater(res["u23_min"], 0.0)
        self.assertLess(res["u23_max"], 1.0)
        self.assertAlmostEqual(res["gumbel_min"], -2.811541, places=5)
        self.assertAlmostEqual(res["gumbel_max"], 16.635532, places=4)

    def test_03_chunk32_t64_3stage_bwd_fp64_central_diff_gradcheck(self) -> None:
        res = ref.verify_chunk32_t64_fp64_gradcheck_stdlib()
        self.assertEqual(res["seq_len"], 64)
        self.assertEqual(res["num_chunks"], 2)
        self.assertLess(res["worst_err"], 1e-8)
        self.assertLess(res["boundary_tangent_max_radial"], 1e-12)
        for k in ("grad_x", "grad_w_su2", "grad_W_q", "grad_S_0", "grad_U_0"):
            self.assertLess(res["max_err_by_input"][k], 1e-8, f"{k} exceeded 1e-8")

    def test_04_spec8_woodbury_4shfl_gather_and_shadow_imma(self) -> None:
        res = ref.verify_spec8_woodbury_and_shadow_imma()
        self.assertEqual(res["gather_4shfl_errors"], 0)
        self.assertLess(res["woodbury_causal_fp32_max_err"], 1e-12)
        self.assertLess(res["woodbury_causal_fp16_max_err"], 1e-3)
        self.assertLess(res["woodbury_commit_fp32_max_err"], 1e-12)
        self.assertLess(res["su2_win_len_1_to_8_replay_max_err"], 1e-12)
        self.assertGreater(res["shadow_imma_cosine"], 0.9995)
        self.assertLessEqual(res["shadow_empirical_max_per_Mr"], res["shadow_cs_bound_per_Mr"])
        self.assertLess(res["shadow_empirical_rms_per_Mr"], 0.0030)
        self.assertLess(res["mask4816_s31_norm_err"], 1e-10)
        self.assertEqual(res["mask4816_cross_branch_bleed"], 0.0)

    def test_05_a16_secded_canary_w10_obs_60_and_fwht256_tied_lm_head(self) -> None:
        sec = ref.verify_a16_secded_canary()
        self.assertEqual(sec["valid_codewords"], 2048)
        self.assertEqual(sec["single_bit_flips_corrected"], 32768)
        self.assertEqual(sec["double_bit_flips_detected_ded"], 1920)

        w60 = ref.verify_w10_obs_60_woodbury_bwd_stdlib()
        self.assertTrue(w60["pow_gamma_zero_safe"])
        self.assertLess(w60["max_diff_vs_ref"]["choice_a_4224B"], 1e-13)
        self.assertLess(w60["max_diff_vs_ref"]["choice_b_6336B"], 1e-13)

        fwht = ref.verify_fwht256_tied_lm_head_and_swar_lsb4()
        self.assertEqual(fwht["swar_lsb4_patterns_verified"], 16)
        self.assertLess(fwht["fwht256_vs_dense_max_err"], 1e-12)
        self.assertEqual(fwht["lm_head_weight_vram_bytes"], 0)

    def test_06_track_a_t8192_vram_budget_blueprint_and_refusals(self) -> None:
        bud = track_a.estimate_t8192_vram_budget()
        self.assertTrue(bud["fits_8gib_ga104m"])
        self.assertGreater(bud["vram_compression_ratio"], 20.0)
        self.assertEqual(bud["w10_obs_60_smem"]["choice_a_smem_per_warp_bytes"], 4224)
        self.assertEqual(bud["w10_obs_60_smem"]["choice_b_smem_per_warp_bytes"], 6336)
        self.assertEqual(bud["w10_obs_60_smem"]["choice_a_smem_reduction_x"], 6.0)
        self.assertLessEqual(bud["w10_obs_60_smem"]["choice_b_16warps_smem_bytes"], 102400)

        bp = track_a.TORCH_LIBRARY_CPP_BLUEPRINT
        for tok in ("TORCH_LIBRARY(holosphere_s117", "c10::cuda::CUDAGuard", "is_contiguous()", "at::kFloat"):
            self.assertIn(tok, bp)

        for t in range(32):
            self.assertAlmostEqual(track_a.pow_gamma_u5_py(0.9, t), 0.9 ** t, places=12)
        self.assertEqual(track_a.pow_gamma_u5_py(0.0, 0), 1.0)

        with self.assertRaises(track_a.S117TrackAError) as ctx_s:
            track_a.estimate_t8192_vram_budget(d_model=30)
        self.assertEqual(ctx_s.exception.code, "BAD_SHAPE")

        with self.assertRaises(track_a.S117TrackAError) as ctx_c:
            track_a.estimate_t8192_vram_budget(seq_len=100, chunk_size=32)
        self.assertEqual(ctx_c.exception.code, "BAD_CHUNK")

    def test_07_ptxas_11_kernel_zero_spill_receipt_and_refusal_controls(self) -> None:
        res = ref.verify_ptxas_receipt(TRACK_DIR)
        self.assertEqual(res["total_kernels"], 11)
        self.assertEqual(res["zero_spill_kernels"], 11)
        self.assertLessEqual(res["fused_4imma_registers"], 64)
        self.assertEqual(res["fused_4imma_smem_bytes"], 1056)
        self.assertLessEqual(res["bwd_choice_a_registers"], 128)
        self.assertEqual(res["bwd_choice_a_smem_bytes"], 4224)
        self.assertLessEqual(res["bwd_choice_b_registers"], 128)
        self.assertEqual(res["bwd_choice_b_smem_bytes"], 6336)
        self.assertLessEqual(res["uniform_cell_16warp_d512_registers"], 75)
        self.assertLessEqual(res["uniform_cell_16warp_d512_smem_bytes"], 10240)
        self.assertEqual(res["uniform_cell_16warp_d512_red_sys"], 1)
        self.assertLessEqual(res["uniform_cell_16warp_d512_v2_registers"], 75)
        self.assertLessEqual(res["uniform_cell_16warp_d512_v2_smem_bytes"], 16384)
        self.assertEqual(res["uniform_cell_16warp_d512_v2_idp4a"], 16)
        self.assertEqual(res["uniform_cell_16warp_d512_v2_red_sys"], 1)
        self.assertEqual(res["sass_LDL"], 0)
        self.assertEqual(res["sass_STL"], 0)
        self.assertEqual(res["sass_ATOMG_GPU"], 0)
        self.assertEqual(res["sass_MEMBAR_GL"], 0)
        self.assertEqual(res["sass_RED_SYS"], 2)
        self.assertEqual(res["sass_IDP4A"], 16)
        self.assertGreaterEqual(res["sass_IMMA_16832"], 6)
        self.assertGreaterEqual(res["sass_FMNMX"], 8)
        self.assertGreaterEqual(res["sass_MUFU_LG2"], 2)

        # Must-fail refusal controls on tampered ptxas receipt
        td = Path(tempfile.mkdtemp(prefix="s117_r5_"))
        self.addCleanup(lambda: shutil.rmtree(td, ignore_errors=True))
        shutil.copy2(TRACK_DIR / ref.CU_FILENAME, td / ref.CU_FILENAME)
        rec_src = json.loads((TRACK_DIR / ref.PTXAS_FILENAME).read_text(encoding="utf-8"))

        for code, mut in (
            ("PTXAS_CU_SHA", lambda r: r.__setitem__("cu_sha256", "0" * 64)),
            ("PTXAS_NONZERO", lambda r: r.__setitem__("nonzero_spill_kernels", 1)),
            ("PTXAS_SPILL", lambda r: r["kernels"][0].__setitem__("stack_frame_bytes", 16)),
            ("SASS_LOCAL_MEM", lambda r: r["sass_instruction_counts"].__setitem__("LDL", 1)),
            ("SASS_CROSS_CTA_BAR", lambda r: r["sass_instruction_counts"].__setitem__("MEMBAR_GL", 1)),
        ):
            rec = json.loads(json.dumps(rec_src))
            mut(rec)
            (td / ref.PTXAS_FILENAME).write_text(json.dumps(rec), encoding="utf-8")
            with self.assertRaises(ref.S117Error) as ctx:
                ref.verify_ptxas_receipt(td)
            self.assertEqual(ctx.exception.code, code)

    def test_08_hygiene_zero_weights_zero_elf_zero_crlf_zero_leaks(self) -> None:
        bad = ("/" + "home/", "~" + "/", "/" + "dev/" + "null", "4" + "-mode")
        for p in sorted(TRACK_DIR.iterdir()):
            if not p.is_file():
                continue
            self.assertNotIn(p.suffix.lower(), (".so", ".o", ".a", ".pt", ".pth", ".ckpt", ".safetensors", ".bin"))
            raw = p.read_bytes()
            self.assertNotEqual(raw[:4], b"\x7fELF", p.name)
            self.assertNotIn(b"\r", raw, p.name)
            low = raw.decode("utf-8").lower()
            for tok in bad:
                self.assertNotIn(tok, low, f"forbidden token {tok!r} in {p.name}")


if __name__ == "__main__":
    unittest.main()
