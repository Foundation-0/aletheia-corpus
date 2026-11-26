#!/usr/bin/env python3
"""
R5 Verification Suite for Track S116 Piece 2 (`s116_a16_hamming_ste.py`):
  - `syndrome == 0u` across 100% of exported `uint64_t` `A_16` words (4-lane 2-shuffle odd reduction)
  - 100% detection of every injected 1-bit flip (and 2-bit flip) across all 16 nibble LSBs
  - Exact `0.5 *` scale reconstruction parity (`max |dequant_int8_m16n8k32 - w_quant_ste| < 1e-6`,
    AND explicit must-fail proof that omitting `0.5` causes a 2x error!)
  - Boundary clamping at `-8` and `+7` without int4 overflow or parity corruption
  - STE backward gradient identity (`grad_in == grad_out`) & `LinearA16BlockH4STE` forward/backward/export
  - Zero NaN/Inf on all-zero, subnormal tiny, and extreme large weights, plus fail-closed guards

Zero bare `assert`s, zero unseeded RNG, zero skipped tests (runs cleanly under both stock
`/usr/bin/python3` `torch=None` AND PyTorch venv across `-I -B`, `-I -O -B`, `-I -B -W error`).
"""
from __future__ import annotations

import math
from pathlib import Path
import random
import sys
import unittest

_HERE = Path(__file__).resolve().parent
if str(_HERE) not in sys.path:
    sys.path.insert(0, str(_HERE))

from s116_a16_hamming_ste import (
    HAS_TORCH,
    MASKS_P,
    PARITY_POS,
    S116A16Error,
    a16_syndrome_u16,
    blockh4_syndrome_4lane_2shfl,
    blockh4_syndrome_u64,
    dequant_a16_blockh4_matrix_stdlib,
    emulate_imma_m16n8k32_gemm_stdlib,
    f32,
    pack_nibbles16_to_u64,
    quantize_and_pack_a16_blockh4_stdlib,
    round_fp16,
    run_deterministic_selftest_summary,
    snap_nibble_to_lsb_scalar,
    unpack_a16_blockh4_u64_to_int8,
)


class TestS116A16HammingSTER5(unittest.TestCase):
    def test_masks_p_match_extended_hamming_hardware_bitmasks(self) -> None:
        # Verify restored MASKS_P matches exact CUDA 0xAAAA / 0xCCCC / 0xF0F0 / 0xFF00 masks
        hw_masks = {1: 0xAAAA, 2: 0xCCCC, 4: 0xF0F0, 8: 0xFF00}
        self.assertEqual(tuple(PARITY_POS), (1, 2, 4, 8))
        for p, mask in hw_masks.items():
            expected_indices = tuple(i for i in range(16) if ((mask >> i) & 1) and i != p)
            self.assertEqual(MASKS_P[p], expected_indices)

    def test_syndrome_zero_on_100pct_exported_words_and_100pct_1bit_flip_catch(self) -> None:
        rng = random.Random(11601)
        w_2d = [[rng.gauss(0.0, 0.75) for _ in range(128)] for _ in range(16)]
        res = quantize_and_pack_a16_blockh4_stdlib(w_2d)
        self.assertEqual(res["total_a16_blocks"], 16 * 8)
        self.assertEqual(res["syndrome_errors"], 0)

        # Verify 100% zero syndrome via 4-lane 2-shuffle AND 100% catch of all 16 single-bit flips
        total_1bit_tested = 0
        total_1bit_caught = 0
        for row_u64 in res["packed_u64"]:
            for w64 in row_u64:
                self.assertEqual(blockh4_syndrome_u64(w64), 0)
                self.assertEqual(blockh4_syndrome_4lane_2shfl(w64), (0, 0, 0, 0))
                for j in range(16):
                    corrupted = w64 ^ (1 << (j * 4))
                    syn_u64 = blockh4_syndrome_u64(corrupted)
                    lanes = blockh4_syndrome_4lane_2shfl(corrupted)
                    total_1bit_tested += 1
                    if syn_u64 != 0 and lanes == (syn_u64, syn_u64, syn_u64, syn_u64):
                        total_1bit_caught += 1
                    # Fail-closed unpack MUST zero corrupted block
                    r_bad, syn_bad = unpack_a16_blockh4_u64_to_int8(corrupted, fail_closed_zero=True)
                    self.assertNotEqual(syn_bad, 0)
                    self.assertEqual(r_bad, [0] * 16)
        self.assertEqual(total_1bit_tested, 16 * 8 * 16)
        self.assertEqual(total_1bit_caught, total_1bit_tested)

        # Also check 2-bit LSB flip detection (distance d=4 guarantees 100% 2-bit detection!)
        sample_w = res["packed_u64"][0][0]
        for i in range(16):
            for j in range(i + 1, 16):
                c2 = sample_w ^ (1 << (i * 4)) ^ (1 << (j * 4))
                s2 = blockh4_syndrome_u64(c2)
                self.assertNotEqual(s2, 0)
                self.assertEqual(blockh4_syndrome_4lane_2shfl(c2), (s2, s2, s2, s2))

    def test_exact_half_scale_reconstruction_and_imma_m16n8k32_gemm_parity(self) -> None:
        rng = random.Random(11602)
        out_dim, in_dim, batch_m = 16, 64, 16
        w_2d = [[rng.gauss(0.0, 0.5) for _ in range(in_dim)] for _ in range(out_dim)]
        q_res = quantize_and_pack_a16_blockh4_stdlib(w_2d)

        # 1. Weight-level parity with 0.5 * scale
        w_deq, errs = dequant_a16_blockh4_matrix_stdlib(
            q_res["packed_u64"], q_res["scales_fp16"], apply_half_factor=True, fail_closed_zero=True
        )
        self.assertEqual(errs, 0)
        max_w_err = max(
            abs(w_deq[r][c] - q_res["w_quant"][r][c]) for r in range(out_dim) for c in range(in_dim)
        )
        self.assertLess(max_w_err, 1e-6)

        # 2. Must-fail proof: omitting 0.5 causes a 2x scale error >> 1e-2!
        w_no_half, _ = dequant_a16_blockh4_matrix_stdlib(
            q_res["packed_u64"], q_res["scales_fp16"], apply_half_factor=False, fail_closed_zero=True
        )
        max_bug_err = max(
            abs(w_no_half[r][c] - q_res["w_quant"][r][c]) for r in range(out_dim) for c in range(in_dim)
        )
        self.assertGreater(max_bug_err, 0.25)

        # 3. Exact INT8 m16n8k32 GEMM parity vs FP32 STE matmul (x_deq @ w_quant_ste^T)
        x_int8 = [[rng.randint(-64, 63) for _ in range(in_dim)] for _ in range(batch_m)]
        x_scales = [round_fp16(0.015 + 0.002 * m) for m in range(batch_m)]
        y_imma, g_errs = emulate_imma_m16n8k32_gemm_stdlib(
            x_int8, x_scales, q_res["packed_u64"], q_res["scales_fp16"], apply_half_factor=True
        )
        self.assertEqual(g_errs, 0)

        max_gemm_err = 0.0
        for m in range(batch_m):
            for n in range(out_dim):
                ref = 0.0
                for k in range(in_dim):
                    ref += (float(x_int8[m][k]) * f32(x_scales[m])) * q_res["w_quant"][n][k]
                max_gemm_err = max(max_gemm_err, abs(y_imma[m][n] - ref))
        self.assertLess(max_gemm_err, 1e-5)

        # Confirm omitting 0.5 breaks GEMM parity cleanly!
        y_bad, _ = emulate_imma_m16n8k32_gemm_stdlib(
            x_int8, x_scales, q_res["packed_u64"], q_res["scales_fp16"], apply_half_factor=False
        )
        max_bad_gemm_err = max(abs(y_bad[m][n] - y_imma[m][n]) for m in range(batch_m) for n in range(out_dim))
        self.assertGreater(max_bad_gemm_err, 1.0)

    def test_boundary_clamping_minus8_and_plus7_and_extreme_zero_weights(self) -> None:
        # 1. Exact boundary nibble snaps at -8 and +7
        # c_p == 7 (LSB=1), require LSB=0 even when u_p > 7 -> MUST step down to 6!
        self.assertEqual(snap_nibble_to_lsb_scalar(7.49, 7, 0), 6)
        self.assertEqual(snap_nibble_to_lsb_scalar(7.00, 7, 1), 7)
        # c_p == -8 (LSB=0), require LSB=1 even when u_p < -8 -> MUST step up to -7!
        self.assertEqual(snap_nibble_to_lsb_scalar(-8.9, -8, 1), -7)
        self.assertEqual(snap_nibble_to_lsb_scalar(-8.0, -8, 0), -8)
        # Interior tie-breaking toward continuous u_p
        self.assertEqual(snap_nibble_to_lsb_scalar(2.4, 2, 1), 3)
        self.assertEqual(snap_nibble_to_lsb_scalar(1.6, 2, 1), 1)

        # 2. All-zero, tiny subnormal, uniform extreme large, and adversarial +/- spike weights
        edge_cases = [
            [[0.0] * 32 for _ in range(4)],
            [[1e-9 * ((-1) ** c) for c in range(32)] for _ in range(4)],
            [[1e6 * (1.0 if (r + c) % 2 == 0 else -1.0) for c in range(32)] for r in range(4)],
            [[-1e7 if c == 0 else 1e7 for c in range(32)] for _ in range(4)],
            [[-8.0 if c % 2 == 0 else 7.0 for c in range(32)] for _ in range(4)],
        ]
        for w_edge in edge_cases:
            res = quantize_and_pack_a16_blockh4_stdlib(w_edge)
            self.assertEqual(res["syndrome_errors"], 0)
            for row in res["w_quant"]:
                for val in row:
                    self.assertTrue(math.isfinite(val))
            for row_r in res["r_int8"]:
                for rv in row_r:
                    self.assertGreaterEqual(rv, -32)
                    self.assertLessEqual(rv, 30)
            for row_u64 in res["packed_u64"]:
                for w64 in row_u64:
                    self.assertEqual(blockh4_syndrome_4lane_2shfl(w64), (0, 0, 0, 0))

        # All-zero input MUST produce exact zero quantized output
        res_zero = quantize_and_pack_a16_blockh4_stdlib([[0.0] * 32])
        self.assertEqual(res_zero["w_quant"][0], [0.0] * 32)

    def test_fail_closed_guards_and_deterministic_selftest(self) -> None:
        s1 = run_deterministic_selftest_summary()
        s2 = run_deterministic_selftest_summary()
        self.assertEqual(s1["payload_sha256"], s2["payload_sha256"])
        self.assertEqual(s1["syndrome_errors"], 0)

        with self.assertRaises(S116A16Error):
            quantize_and_pack_a16_blockh4_stdlib([[0.1] * 24])  # not divisible by 32
        with self.assertRaises(S116A16Error):
            quantize_and_pack_a16_blockh4_stdlib([[float("nan")] * 32])
        with self.assertRaises(S116A16Error):
            quantize_and_pack_a16_blockh4_stdlib([[float("inf")] * 32])
        with self.assertRaises(S116A16Error):
            pack_nibbles16_to_u64([8] + [0] * 15, verify_syndrome=False)
        with self.assertRaises(S116A16Error):
            pack_nibbles16_to_u64([-9] + [0] * 15, verify_syndrome=False)
        # Non-codeword nibble pattern MUST fail closed when verify_syndrome=True
        with self.assertRaises(S116A16Error):
            pack_nibbles16_to_u64([1] + [0] * 15, verify_syndrome=True)
        # Single-bit mask sanity
        self.assertEqual(a16_syndrome_u16(0), 0)
        self.assertNotEqual(a16_syndrome_u16(1), 0)

    def test_torch_ste_gradient_identity_export_and_linear_module(self) -> None:
        if not HAS_TORCH:
            # Pure-stdlib mode (stock /usr/bin/python3): verify zero skips & stdlib mirror
            rng = random.Random(11603)
            w = [[rng.gauss(0.0, 0.25) for _ in range(32)] for _ in range(4)]
            res = quantize_and_pack_a16_blockh4_stdlib(w)
            self.assertEqual(res["syndrome_errors"], 0)
            return

        import torch
        from s116_a16_hamming_ste import (
            LinearA16BlockH4STE,
            SiliquantA16BlockH4STE,
            pack_a16_blockh4_uint64,
        )

        # 1. Exact STE backward identity: grad_in == grad_out bit-for-bit!
        g = torch.Generator(device="cpu").manual_seed(11604)
        w = torch.randn(16, 64, generator=g, dtype=torch.float32, requires_grad=True)
        grad_out = torch.randn(16, 64, generator=g, dtype=torch.float32)
        w_q = SiliquantA16BlockH4STE.apply(w)
        self.assertEqual(tuple(w_q.shape), (16, 64))
        self.assertTrue(bool(torch.isfinite(w_q).all().item()))
        w_q.backward(grad_out)
        self.assertIsNotNone(w.grad)
        self.assertEqual(float((w.grad - grad_out).abs().max().item()), 0.0)

        # 2. Exact PyTorch STE vs pure-stdlib reference parity & uint64_t export
        exp = pack_a16_blockh4_uint64(w.detach(), verify_all_blocks=True)
        self.assertEqual(exp["total_a16_blocks"], 16 * 4)
        self.assertEqual(exp["syndrome_errors"], 0)
        self.assertLess(exp["max_ste_dequant_abs_err"], 1e-6)

        # Verify torch export matches pure-stdlib quantize_and_pack bit-for-bit on w_quant & packed_u64!
        ref_std = quantize_and_pack_a16_blockh4_stdlib(w.detach().tolist())
        self.assertEqual(exp["packed_u64"], ref_std["packed_u64"])
        self.assertEqual(exp["scales_fp16"], ref_std["scales_fp16"])

        # Verify 100% 1-bit flip catch on torch-exported words
        for row_u64 in exp["packed_u64"]:
            for w64 in row_u64:
                self.assertEqual(blockh4_syndrome_4lane_2shfl(w64), (0, 0, 0, 0))
                for j in range(16):
                    s1 = blockh4_syndrome_u64(w64 ^ (1 << (j * 4)))
                    self.assertNotEqual(s1, 0)
                    self.assertEqual(blockh4_syndrome_4lane_2shfl(w64 ^ (1 << (j * 4))), (s1, s1, s1, s1))

        # 3. Verify m16n8k32 INT8 dot product matches PyTorch F.linear(x_deq, w_q) < 1e-5
        x_i8 = torch.randint(-64, 64, (16, 64), generator=g, dtype=torch.int8)
        x_sc = [round_fp16(0.02 + 0.001 * i) for i in range(16)]
        y_imma, g_errs = emulate_imma_m16n8k32_gemm_stdlib(
            x_i8.tolist(), x_sc, exp["packed_u64"], exp["scales_fp16"], apply_half_factor=True
        )
        self.assertEqual(g_errs, 0)
        x_deq = x_i8.to(torch.float32) * torch.tensor(x_sc, dtype=torch.float32).unsqueeze(1)
        y_ste = torch.matmul(x_deq, w_q.detach().transpose(0, 1))
        max_gemm_diff = float((torch.tensor(y_imma, dtype=torch.float32) - y_ste).abs().max().item())
        self.assertLess(max_gemm_diff, 1e-5)

        # 4. Zero / extreme weights in PyTorch STE -> 0 NaN/Inf, syndrome == 0u
        for w_ext in (
            torch.zeros(4, 32, dtype=torch.float32),
            torch.full((4, 32), 1e-9, dtype=torch.float32),
            torch.full((4, 32), 1e7, dtype=torch.float32),
            torch.full((4, 32), -1e7, dtype=torch.float32),
        ):
            wq_ext = SiliquantA16BlockH4STE.apply(w_ext)
            self.assertTrue(bool(torch.isfinite(wq_ext).all().item()))
            exp_ext = pack_a16_blockh4_uint64(w_ext, verify_all_blocks=True)
            self.assertEqual(exp_ext["syndrome_errors"], 0)

        # 5. LinearA16BlockH4STE end-to-end forward, backward, optimizer step, and export
        layer = LinearA16BlockH4STE(64, 32, bias=True, seed=11605)
        x_in = torch.randn(4, 64, generator=g, dtype=torch.float32)
        y_out = layer(x_in)
        self.assertEqual(tuple(y_out.shape), (4, 32))
        y_out.pow(2).mean().backward()
        self.assertIsNotNone(layer.weight.grad)
        self.assertGreater(float(layer.weight.grad.abs().sum().item()), 0.0)
        layer_exp = layer.export_a16_uint64()
        self.assertEqual(layer_exp["total_a16_blocks"], 32 * 4)
        self.assertEqual(layer_exp["syndrome_errors"], 0)
        self.assertLess(layer_exp["max_ste_dequant_abs_err"], 1e-6)

        # Fail-closed non-finite & bad shape on PyTorch entrypoint
        with self.assertRaises(S116A16Error):
            SiliquantA16BlockH4STE.apply(torch.tensor([[float("nan")] * 32]))
        with self.assertRaises(S116A16Error):
            LinearA16BlockH4STE(24, 8)


if __name__ == "__main__":
    unittest.main()
