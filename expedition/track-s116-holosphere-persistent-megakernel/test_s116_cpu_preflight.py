#!/usr/bin/env python3
"""Pure-stdlib CPU preflight unittest suite for Track S116 (`PREREG-S116` + `AMENDMENT1`).

Zero third-party dependencies, zero bare `assert`s, zero skips, zero GPU touch.
Runs bit-identically under `/usr/bin/python3` `-I -B`, `-I -O -B`, and `-I -B -W error`.
"""

from __future__ import annotations

import json
import math
import os
import sys
import tempfile
import unittest
from pathlib import Path

TRACK_DIR = Path(__file__).resolve().parent
if str(TRACK_DIR) not in sys.path:
    sys.path.insert(0, str(TRACK_DIR))

from s116_megakernel_ref import (
    HostMappedByteRing,
    S116CellOp,
    S116Inst,
    S116MegakernelVM,
    S116Opcode,
    S116UniformCellVM,
    S116VMError,
    S116_CELL_CKPT_ROLLBACK,
    S116_CELL_CKPT_SAVE,
    S116_CELL_FAIL_CLOSED_ZERO,
    S116_CELL_IS_KV_RING,
    a16_dequant_block_bf16,
    a16_encode_11bit,
    a16_syndrome_u16,
    bf16_u16_to_f32,
    blockh4_syndrome_2shfl_ref,
    blockh4_syndrome_u64,
    blockh4_unpack_s8_16,
    build_default_vm_program,
    cayley2x2_quad,
    compute_ga104m_residency_budget,
    cvt_rni_sat_s8,
    dequant_int4_block_bf16,
    dp4a_s32_ref,
    f32,
    f32_to_bf16_u16,
    measure_cross_bank_bleed,
    mma_m16n8k16_bf16_f32_warp_ref,
    mma_m16n8k32_s8_s32_warp_ref,
    pack_a16_blockh4_u64,
    pack_int4_block_16,
    pack_int4_mma_b_tile,
    q_mul,
    q_norm_safe,
    round_bf16,
    run_deterministic_preflight_summary,
    sample_argmax_256,
    su2_cayley_unit,
    unpack_int4_mma_b_tile,
    validate_program,
    verify_ptxas_receipt,
    warp_norm_and_quant_s8_absmax,
    warp_norm_s3_s15_s31,
)


class TestS116MegakernelPreflight(unittest.TestCase):
    def test_2shfl_distributed_syndrome_matches_u64_reference(self) -> None:
        # 4-thread-group 2-shuffle distributed [16,11,4] syndrome MUST agree across all 4 lanes
        # and match full 64-bit syndrome on valid, single-bit, and double-bit corrupted blocks!
        for seed in range(12):
            w64 = pack_a16_blockh4_u64([((seed * 7 + j * 5) % 15) - 7 for j in range(16)])
            lanes = blockh4_syndrome_2shfl_ref(w64)
            self.assertEqual(lanes, [0, 0, 0, 0])
            self.assertEqual(blockh4_syndrome_u64(w64), 0)

            for bit in range(16):
                c1 = w64 ^ (1 << (bit * 4))
                ref1 = blockh4_syndrome_u64(c1)
                lanes1 = blockh4_syndrome_2shfl_ref(c1)
                self.assertNotEqual(ref1, 0)
                self.assertEqual(lanes1, [ref1, ref1, ref1, ref1])

            c2 = w64 ^ (1 << 0) ^ (1 << 20)
            ref2 = blockh4_syndrome_u64(c2)
            self.assertNotEqual(ref2, 0)
            self.assertEqual(blockh4_syndrome_2shfl_ref(c2), [ref2] * 4)

    def test_fused_warp_absmax_s31_to_s8_full_dynamic_range(self) -> None:
        # On S^{31}, RMS coord is 1/sqrt(32) ~= 0.177 -> naive round(127*x) wastes >3 bits!
        # Fused warp_absmax quantization MUST hit max(|q|) == 127 and cut RMSE >= 2.0x!
        vec = [math.sin(i * 0.61 + 0.3) for i in range(32)]
        normed, q_fused, scales = warp_norm_and_quant_s8_absmax(vec, norm_group=32, eps=1e-6)
        self.assertEqual(len(scales), 1)
        self.assertEqual(max(abs(q) for q in q_fused), 127)

        q_naive = [cvt_rni_sat_s8(127.0 * x) for x in normed]
        self.assertLess(max(abs(q) for q in q_naive), 50)

        rmse_fused = math.sqrt(
            sum((q * scales[0] - x) ** 2 for q, x in zip(q_fused, normed)) / 32.0
        )
        rmse_naive = math.sqrt(
            sum((q / 127.0 - x) ** 2 for q, x in zip(q_naive, normed)) / 32.0
        )
        self.assertGreaterEqual(rmse_naive / rmse_fused, 2.0)

    def test_branchless_kv_ring_1_in_8_exact_lean_identifier_copy(self) -> None:
        # flags & 1 (S116_CELL_IS_KV_RING) aliases 128/256 B canonical s8 KV-ring bytes onto the
        # EXACT same IMMA.16832 pipeline to retrieve exact verbatim Lean identifiers!
        vm = S116UniformCellVM(n_slots=4)
        ring = HostMappedByteRing(capacity=8)
        target_ident = b"Nat.add_comm"
        vm.write_kv_ring_identifier("kv_lean_ring", target_ident)

        # Build one-hot s8 query rows [0..len-1] probing exact byte positions k=0..11 in col 0
        query_a = [0] * 512
        for r in range(len(target_ident)):
            query_a[r * 32 + r] = 1
        vm.act_s8_slots[0] = query_a

        d_s32 = vm.execute_cell_op(
            S116CellOp("kv_lean_ring", in_slot=0, out_slot=1, norm_group=32, flags=S116_CELL_IS_KV_RING),
            ring,
        )
        recovered = bytes(d_s32[r * 8 + 0] for r in range(len(target_ident)))
        self.assertEqual(recovered, target_ident)
        self.assertEqual(ring.syndrome_errors, 0)

    def test_blockh4_exact_s8_bound_and_imma_m16n8k32_bit_exact_parity(self) -> None:
        w_sym = pack_a16_blockh4_u64([7, 7, 7, 7, -7, -7, -7, -7, 7, -7, 7, -7, -7, 7, -7, 7])
        vals_sym, syn_sym = blockh4_unpack_s8_16(w_sym, fail_closed_zero=True)
        self.assertEqual(syn_sym, 0)
        self.assertLessEqual(max(abs(v) for v in vals_sym), 28)

        w_min = pack_a16_blockh4_u64([-8] * 16)
        vals_min, syn_min = blockh4_unpack_s8_16(w_min, fail_closed_zero=True)
        self.assertEqual(syn_min, 0)
        self.assertLessEqual(max(abs(v) for v in vals_min), 32)

        for j in range(16):
            corrupted = w_sym ^ (1 << (j * 4))
            z_vals, z_syn = blockh4_unpack_s8_16(corrupted, fail_closed_zero=True)
            self.assertNotEqual(z_syn, 0)
            self.assertEqual(z_vals, [0] * 16)

        a_s8 = [((r * 7 + k * 5) % 25) - 12 for r in range(16) for k in range(32)]
        b_blocks_u64 = [
            pack_a16_blockh4_u64([((c * 11 + b * 3 + j * 5) % 15) - 7 for j in range(16)])
            for c in range(8)
            for b in range(2)
        ]
        b_col_s8 = []
        for u64 in b_blocks_u64:
            u_vals, syn = blockh4_unpack_s8_16(u64, fail_closed_zero=True)
            self.assertEqual(syn, 0)
            b_col_s8.extend(u_vals)
        c_s32 = [(r * 3 - n * 2) for r in range(16) for n in range(8)]

        d_imma = mma_m16n8k32_s8_s32_warp_ref(a_s8, b_col_s8, c_s32)
        for r in range(16):
            for n in range(8):
                expected = c_s32[r * 8 + n] + sum(
                    a_s8[r * 32 + k] * b_col_s8[n * 32 + k] for k in range(32)
                )
                self.assertEqual(d_imma[r * 8 + n], expected)

        acc = 0
        for g in range(8):
            acc = dp4a_s32_ref(a_s8[g * 4 : (g + 1) * 4], b_col_s8[g * 4 : (g + 1) * 4], acc)
        self.assertEqual(acc, d_imma[0] - c_s32[0])

    def test_uniform_cellop_specialist_pointer_swap_and_16b_pi_t0_rollback(self) -> None:
        vm = S116UniformCellVM(n_slots=4)
        ring = HostMappedByteRing(capacity=8)
        vm.execute_cell_op(
            S116CellOp("scribe", 0, 1, norm_group=4, flags=S116_CELL_CKPT_SAVE | S116_CELL_FAIL_CLOSED_ZERO),
            ring,
        )
        saved_pi_t0 = list(vm.su2_ckpt_t0)

        vm.execute_cell_op(
            S116CellOp("weaver", 1, 2, norm_group=16, flags=S116_CELL_FAIL_CLOSED_ZERO),
            ring,
        )
        drift_without_rollback = max(
            math.sqrt(sum((a - b) ** 2 for a, b in zip(u_now, u_ref)))
            for u_now, u_ref in zip(vm.su2_holonomy, saved_pi_t0)
        )
        self.assertGreater(drift_without_rollback, 1e-3)

        vm.execute_cell_op(
            S116CellOp("prover", 2, 3, norm_group=32, flags=S116_CELL_CKPT_ROLLBACK | S116_CELL_FAIL_CLOSED_ZERO),
            ring,
        )
        drift_after_rollback = max(
            math.sqrt(sum((a - b) ** 2 for a, b in zip(u_now, u_ref)))
            for u_now, u_ref in zip(vm.su2_holonomy, saved_pi_t0)
        )
        self.assertEqual(drift_after_rollback, 0.0)
        self.assertEqual(ring.syndrome_errors, 0)

    def test_bf16_roundtrip_and_mma_m16n8k16_fragment_parity(self) -> None:
        for val in (0.0, 1.0, -1.0, 0.375, -2.5, 3.14159265):
            u16 = f32_to_bf16_u16(val)
            self.assertEqual(bf16_u16_to_f32(u16), round_bf16(val))

        a_row = [round_bf16(((r * 7 + k * 3) % 13 - 6) * 0.125) for r in range(16) for k in range(16)]
        b_col = [round_bf16(((n * 5 + k * 11) % 9 - 4) * 0.25) for n in range(8) for k in range(16)]
        c_row = [f32(((r * 3 + n) % 7 - 3) * 0.1) for r in range(16) for n in range(8)]
        d_warp = mma_m16n8k16_bf16_f32_warp_ref(a_row, b_col, c_row)
        max_err = 0.0
        for r in range(16):
            for n in range(8):
                acc = c_row[r * 8 + n]
                for k in range(16):
                    acc = f32(acc + f32(a_row[r * 16 + k] * b_col[n * 16 + k]))
                max_err = max(max_err, abs(d_warp[r * 8 + n] - acc))
        self.assertLessEqual(max_err, 1e-6)

    def test_siliquant_a16_syndrome_and_fail_closed_zero_clamp(self) -> None:
        for msg in range(0, 2048, 7):
            cw = a16_encode_11bit(msg)
            self.assertEqual(a16_syndrome_u16(cw), 0)
            deq, syn = a16_dequant_block_bf16(cw, 0.25, fail_closed_zero=True)
            self.assertEqual(syn, 0)
            self.assertTrue(all(abs(x) == 0.25 for x in deq))

        valid_cw = a16_encode_11bit(0x5A3)
        for bit in range(16):
            deq, syn = a16_dequant_block_bf16(valid_cw ^ (1 << bit), 0.5, fail_closed_zero=True)
            self.assertNotEqual(syn, 0)
            self.assertEqual(deq, [0.0] * 16)

    def test_int4_mma_swizzle_pack_unpack_exact_roundtrip(self) -> None:
        b_16x8 = [[((k * 5 + n * 3) % 16) - 8 for n in range(8)] for k in range(16)]
        scales = [0.125 * (n + 1) for n in range(8)]
        b_col_flat = unpack_int4_mma_b_tile(pack_int4_mma_b_tile(b_16x8), scales)
        for n in range(8):
            for k in range(16):
                self.assertEqual(b_col_flat[n * 16 + k], round_bf16(f32(float(b_16x8[k][n]) * scales[n])))
        full_range = list(range(-8, 8))
        w0, w1 = pack_int4_block_16(full_range)
        self.assertEqual(dequant_int4_block_bf16(w0, w1, 1.0), [float(v) for v in full_range])

    def test_warp_norm_s3_s15_s31_and_zero_cross_bank_bleed(self) -> None:
        vec = [math.sin(i * 0.37 + 0.2) * 2.0 for i in range(64)]
        for grp in (4, 16, 32):
            normed = warp_norm_s3_s15_s31(vec, norm_group=grp, eps=1e-6)
            for start in range(0, 64, grp):
                l2 = math.sqrt(sum(x * x for x in normed[start : start + grp]))
                self.assertAlmostEqual(l2, 1.0, places=5)
        self.assertEqual(measure_cross_bank_bleed(vec, norm_group=4), 0.0)
        self.assertGreater(measure_cross_bank_bleed(vec, norm_group=16), 0.0)
        self.assertGreater(measure_cross_bank_bleed(vec, norm_group=32), 0.0)

    def test_su2_holonomy_cayley_and_cayley2x2_orthogonality(self) -> None:
        self.assertEqual(q_norm_safe((0.0, 0.0, 0.0, 0.0), eps=1e-6), (1.0, 0.0, 0.0, 0.0))
        u = (1.0, 0.0, 0.0, 0.0)
        for step in range(1, 25):
            du = su2_cayley_unit(0.15 * step, -0.07 * step, 0.05 * step)
            self.assertAlmostEqual(math.sqrt(sum(c * c for c in du)), 1.0, places=5)
            u = q_norm_safe(q_mul(u, du), eps=1e-6)
            self.assertAlmostEqual(math.sqrt(sum(c * c for c in u)), 1.0, places=5)
        x = (1.25, -0.75, 0.5, 2.0)
        y = cayley2x2_quad(x, (0.85, -1.4))
        self.assertAlmostEqual(x[0] ** 2 + x[1] ** 2, y[0] ** 2 + y[1] ** 2, places=5)
        self.assertAlmostEqual(x[2] ** 2 + x[3] ** 2, y[2] ** 2 + y[3] ** 2, places=5)

    def test_mapped_byte_ring_wraparound_and_backpressure(self) -> None:
        ring = HostMappedByteRing(capacity=8)
        vm = S116MegakernelVM(d_model=64)
        prog = build_default_vm_program(norm_group=4, use_int4=False)
        for i in range(8):
            self.assertTrue(ring.host_push_byte(65 + i))
        self.assertFalse(ring.host_push_byte(99))
        total_out = 0
        for burst in range(5):
            while ring.in_count() > 0:
                self.assertTrue(vm.step_one_byte(ring, prog))
                self.assertIsNotNone(ring.host_pop_byte())
                total_out += 1
            if burst < 4:
                for i in range(8):
                    self.assertTrue(ring.host_push_byte((burst * 17 + i) & 0xFF))
        self.assertEqual(total_out, 40)
        self.assertEqual(ring.tokens_processed, 40)
        ring.stop_flag = 1
        self.assertEqual(ring.device_try_poll_byte(), ("stop", 0))
        self.assertFalse(vm.step_one_byte(ring, prog))

    def test_full_vm_end_to_end_determinism_and_syndrome_counting(self) -> None:
        s1 = run_deterministic_preflight_summary(TRACK_DIR)
        s2 = run_deterministic_preflight_summary(TRACK_DIR)
        self.assertEqual(s1["payload_sha256"], s2["payload_sha256"])
        self.assertEqual(s1["tokens_streamed"], 16)
        self.assertEqual(s1["syndrome_errors"], 0)
        self.assertTrue(s1["cellop_16b_rollback_exact"])
        self.assertEqual(s1["bleed_s3"], 0.0)
        logits = [0.0] * 256
        logits[17] = 3.5
        logits[99] = 3.5
        self.assertEqual(sample_argmax_256(logits), 17)

    def test_ga104m_sram_l2_residency_budget(self) -> None:
        budget = compute_ga104m_residency_budget()
        self.assertEqual(budget["total_unique_params"], 2_621_440)
        self.assertAlmostEqual(budget["int4_4p5bpp_mib"], 1.40625, places=5)
        self.assertAlmostEqual(budget["a16_2p0bpp_mib"], 0.625, places=5)
        self.assertAlmostEqual(budget["total_onchip_sram_mib"], 20.6875, places=4)
        self.assertTrue(budget["int4_fits_l2"])
        self.assertTrue(budget["a16_fits_l2"])
        self.assertTrue(budget["int4_plus_kv_fits_l2"])
        self.assertEqual(budget["super_hbm_threshold_gb_s"], 356.6)

    def test_ptxas_zero_spill_and_fixed_envelope_receipt_verified(self) -> None:
        receipt_path = TRACK_DIR / "ptxas_s116_zero_spill_receipt.json"
        cu_path = TRACK_DIR / "holosphere_megakernel_sm86.cu"
        verified = verify_ptxas_receipt(receipt_path, cu_path)
        self.assertTrue(verified["verified"])
        self.assertEqual(verified["total_spill_bytes"], 0)
        self.assertEqual(verified["kernel_count"], 10)
        self.assertLess(verified["uniform_cell_registers"], verified["switch_vm_registers"])
        for m in ("IMMA.16832", "HMMA.16816", "IDP", "LDGSTS", "SHFL", "POPC", "SEL", "FMNMX", "MEMBAR"):
            self.assertGreater(verified["sass_instruction_counts"][m], 0)

    def test_r1_r5_fail_closed_guards(self) -> None:
        with self.assertRaises(S116VMError):
            validate_program([S116Inst(99, 0, 0, 0), S116Inst(S116Opcode.OP_HALT)], 4, 2, 2)
        with self.assertRaises(S116VMError):
            validate_program([S116Inst(S116Opcode.OP_EMBED_BYTE, 0, 0, 0)], 4, 2, 2)
        with self.assertRaises(S116VMError):
            warp_norm_s3_s15_s31([1.0] * 8, norm_group=8)
        with self.assertRaises(S116VMError):
            warp_norm_s3_s15_s31([1.0] * 4, norm_group=4, eps=0.0)
        with self.assertRaises(S116VMError):
            warp_norm_s3_s15_s31([float("nan"), 1.0, 1.0, 1.0], norm_group=4)
        with self.assertRaises(S116VMError):
            HostMappedByteRing(capacity=6)
        with self.assertRaises(S116VMError):
            S116UniformCellVM().execute_cell_op(S116CellOp("nonexistent_specialist"), HostMappedByteRing(4))

        cu_path = TRACK_DIR / "holosphere_megakernel_sm86.cu"
        base_receipt = json.loads((TRACK_DIR / "ptxas_s116_zero_spill_receipt.json").read_text("utf-8"))
        with tempfile.TemporaryDirectory() as tmp:
            tmp_dir = Path(tmp)
            for tag, payload_bytes in (
                ("dup.json", b'{"schema": "a", "schema": "b"}\n'),
                ("nan.json", b'{"schema": NaN}\n'),
                ("crlf.json", (json.dumps(base_receipt) + "\r\n").encode("utf-8")),
            ):
                p = tmp_dir / tag
                p.write_bytes(payload_bytes)
                with self.assertRaises(S116VMError):
                    verify_ptxas_receipt(p, cu_path)

            bad_spill = json.loads(json.dumps(base_receipt))
            bad_spill["kernels"][0]["spill_stores_bytes"] = 4
            p_spill = tmp_dir / "spill.json"
            p_spill.write_text(json.dumps(bad_spill) + "\n", encoding="utf-8")
            with self.assertRaises(S116VMError):
                verify_ptxas_receipt(p_spill, cu_path)

            bad_sha = json.loads(json.dumps(base_receipt))
            bad_sha["source_sha256"] = "0" * 64
            p_sha = tmp_dir / "sha.json"
            p_sha.write_text(json.dumps(bad_sha) + "\n", encoding="utf-8")
            with self.assertRaises(S116VMError):
                verify_ptxas_receipt(p_sha, cu_path)

            p_link = tmp_dir / "link.json"
            os.symlink(TRACK_DIR / "ptxas_s116_zero_spill_receipt.json", p_link)
            with self.assertRaises(S116VMError):
                verify_ptxas_receipt(p_link, cu_path)


if __name__ == "__main__":
    unittest.main()
