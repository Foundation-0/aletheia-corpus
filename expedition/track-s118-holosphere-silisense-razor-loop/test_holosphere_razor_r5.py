#!/usr/bin/env python3
"""Track S118 (HoloSphere-Razor) R1-R5 pure-stdlib test suite (zero bare asserts, 100% mutant kill)."""

from __future__ import annotations

import ast
from fractions import Fraction
import json
from pathlib import Path
import subprocess
import sys
import unittest

HERE = Path(__file__).resolve().parent
if (Path.cwd() / "holosphere_razor_controller.py").is_file():
    sys.path.insert(0, str(Path.cwd()))
elif str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import holosphere_razor_controller as rz


def _make_clean_nibbles(data11: int = 0x5A3) -> tuple[int, ...]:
    w16 = rz.a16_encode_lsb16(data11)
    out = []
    for i in range(16):
        base = ((i % 7) - 3) & 0xE
        raw4 = base | ((w16 >> i) & 1)
        out.append(raw4 - 16 if raw4 >= 8 else raw4)
    return tuple(out)


class TestHoloSphereRazorR5(unittest.TestCase):
    def test_01_a16_secded_all_2048_codewords_16_sec_120_ded_and_48_upper_bit_boundary(self) -> None:
        # All 2,048 11-bit payloads encode cleanly to syndrome == 0
        for payload in range(2048):
            w16 = rz.a16_encode_lsb16(payload)
            self.assertEqual(rz.a16_secded_syndrome(w16), 0)
            self.assertEqual(rz.a16_secded_classify(0), ("CLEAN", None))

        clean = _make_clean_nibbles(0x3C7)
        crc16 = rz.block_crc16_ccitt(clean)
        clean_res = rz.a16_inline_secded_step(clean, expected_crc16=crc16)
        self.assertEqual(clean_res["status"], "CLEAN")
        self.assertEqual(clean_res["pcie_atomic_writes"], 0)
        self.assertEqual(clean_res["healed_nibbles"], clean)

        # Tier 1: all 16 single-bit LSB flips healed inline BEFORE IMMA.16832 (0 LSB error!)
        for lane in range(16):
            flipped = rz.inject_nibble_bit_flip(clean, lane, 0)
            self.assertNotEqual(flipped, clean)
            res = rz.a16_inline_secded_step(flipped, expected_crc16=crc16)
            self.assertEqual(res["status"], "SEC")
            self.assertEqual(res["fixed_lane"], lane)
            self.assertEqual(res["healed_nibbles"], clean)
            self.assertEqual(res["sec_delta"], 1)
            self.assertEqual(res["ded_delta"], 0)
            self.assertEqual(res["non_lsb_delta"], 0)
            self.assertEqual(res["pcie_atomic_writes"], 1)

        # Tier 2: all C(16, 2) = 120 distinct 2-bit LSB error pairs unambiguously detected as DED
        ded_count = 0
        for i in range(16):
            for j in range(i + 1, 16):
                c2 = rz.inject_nibble_bit_flip(rz.inject_nibble_bit_flip(clean, i, 0), j, 0)
                res = rz.a16_inline_secded_step(c2, expected_crc16=crc16)
                self.assertEqual(res["status"], "DED")
                self.assertIsNone(res["fixed_lane"])
                self.assertEqual(res["sec_delta"], 0)
                self.assertEqual(res["ded_delta"], 1)
                self.assertEqual(res["pcie_atomic_writes"], 1)
                ded_count += 1
        self.assertEqual(ded_count, 120)

        # Law-4/Law-5 honest boundary: bits 1..3 escape LSB-only [16,11,4], caught 48/48 by CRC-16-CCITT
        for lane in range(16):
            for bp in (1, 2, 3):
                cu = rz.inject_nibble_bit_flip(clean, lane, bp)
                lsb_only = rz.a16_inline_secded_step(cu, expected_crc16=None)
                self.assertEqual(lsb_only["status"], "CLEAN")
                self.assertEqual(lsb_only["pcie_atomic_writes"], 0)
                with_crc = rz.a16_inline_secded_step(cu, expected_crc16=crc16)
                self.assertEqual(with_crc["status"], "NON_LSB_FAULT")
                self.assertEqual(with_crc["non_lsb_delta"], 1)
                self.assertEqual(with_crc["pcie_atomic_writes"], 1)

    def test_02_canary64_wire_layout_and_exact_fail_closed_guards(self) -> None:
        c = rz.RazorCanary64(
            sec_count_u32=7,
            ded_count_u32=2,
            epoch_u32=5,
            rollback_token_u32=64,
            non_lsb_canary_u32=1,
            last_syndrome_u32=0x012B,
        )
        raw = c.to_bytes()
        self.assertEqual(len(raw), 64)
        self.assertEqual(rz.RazorCanary64.from_bytes(raw), c)
        self.assertEqual(len(c.canary_sha256()), 64)
        # Offset 0..23 exact little-endian words match razor_abi_4byte_sys.h
        self.assertEqual(int.from_bytes(raw[0:4], "little"), 7)
        self.assertEqual(int.from_bytes(raw[4:8], "little"), 2)
        self.assertEqual(int.from_bytes(raw[8:12], "little"), 5)
        self.assertEqual(int.from_bytes(raw[12:16], "little"), 64)
        self.assertEqual(int.from_bytes(raw[16:20], "little"), 1)
        self.assertEqual(int.from_bytes(raw[20:24], "little"), 0x012B)
        self.assertEqual(raw[24:64], b"\x00" * 40)

        # Fail-closed validation on length, padding, bounds, bools
        with self.assertRaises(rz.RazorError):
            rz.RazorCanary64.from_bytes(b"\x00" * 63)
        with self.assertRaises(rz.RazorError):
            rz.RazorCanary64.from_bytes(raw[:24] + b"\x01" + raw[25:])
        with self.assertRaises(rz.RazorError):
            rz.RazorCanary64(sec_count_u32=-1)
        with self.assertRaises(rz.RazorError):
            rz.RazorCanary64(sec_count_u32=rz.U32_MAX + 1)
        with self.assertRaises(rz.RazorError):
            rz.RazorCanary64(sec_count_u32=True)  # type: ignore[arg-type]
        with self.assertRaises(rz.RazorError):
            rz.RazorCanary64(reserved_u32=(0,) * 9)
        with self.assertRaises(rz.RazorError):
            rz.RazorCanary64(reserved_u32=(0,) * 9 + (1,))

    def test_03_three_tier_razor_state_machine_and_weft_16b_rollback_cures_w10_obs43(self) -> None:
        ctrl = rz.HoloSphereRazorController(
            base_profile=rz.HoloSphereStepProfile(backend="cuda_sm86", block_t=128),
            initial_margin_mv_q=Fraction(40, 1),
            initial_power_cap_w_q=Fraction(100, 1),
        )
        healthy = rz.SiliSenseHealthSnapshotQ(
            op1_leverage_q=Fraction(1, 5),
            op2_phi_asym_q=Fraction(1, 10),
            op3_neg_inertia=0,
            ratchet_accepted=True,
        )

        # Tier 0 healthy -> Razor descent (margin 40 -> 38, power_cap 100 -> 99, cooldown 0)
        r0 = ctrl.step(rz.RazorCanary64(sec_count_u32=0, ded_count_u32=0), healthy)
        self.assertEqual(r0["tier"], 0)
        self.assertEqual(r0["action"], "TIER0_NOMINAL_RAZOR_DESCENT")
        self.assertEqual(r0["margin_mv_q"], "38/1")
        self.assertEqual(r0["power_cap_w_q"], "99/1")
        self.assertEqual(r0["cooldown_ms_q"], "0/1")

        # Tier 0 unhealthy (ratchet rejected OR OP1/OP2/OP3 breach) -> NOMINAL_HOLD refuses descent!
        for bad_health in (
            rz.SiliSenseHealthSnapshotQ(Fraction(1, 5), Fraction(1, 10), 0, False),
            rz.SiliSenseHealthSnapshotQ(Fraction(3, 4), Fraction(1, 10), 0, True),
            rz.SiliSenseHealthSnapshotQ(Fraction(1, 5), Fraction(1, 2), 0, True),
            rz.SiliSenseHealthSnapshotQ(Fraction(1, 5), Fraction(1, 10), 1, True),
        ):
            rh = ctrl.step(rz.RazorCanary64(sec_count_u32=0, ded_count_u32=0), bad_health)
            self.assertEqual(rh["tier"], 0)
            self.assertEqual(rh["action"], "TIER0_NOMINAL_HOLD_HEALTH_GATE")
            self.assertEqual(rh["margin_mv_q"], "38/1")
            self.assertEqual(rh["cooldown_ms_q"], "1/2")

        # Tier 1 SEC detected -> immediate margin step UP (+12 mV -> 50 mV), zero rollback!
        r1 = ctrl.step(rz.RazorCanary64(sec_count_u32=1, ded_count_u32=0), healthy)
        self.assertEqual(r1["tier"], 1)
        self.assertEqual(r1["action"], "TIER1_SEC_INLINE_HEALED_MARGIN_UP")
        self.assertEqual(r1["margin_mv_q"], "50/1")
        self.assertIsNone(r1["rollback_receipt"])

        # Build exact-Q clean vs DED-poisoned SU(2) holonomy streams across 40 tokens (chunk=32)
        buf_clean = rz.WeftHolonomyRollbackBuffer(chunk_size=32)
        buf_razor = rz.WeftHolonomyRollbackBuffer(chunk_size=32)
        tokens_w = [
            (Fraction((t % 5) - 2, 7), Fraction((t % 3) - 1, 5), Fraction(1, 4), Fraction(t + 1, 16))
            for t in range(40)
        ]
        # Advance clean tokens 0..31 (chunk 0 committed cleanly) + 32..35
        for t in range(36):
            wx, wy, wz, sd = tokens_w[t]
            u_c = buf_clean.step_token(wx, wy, wz, sd)
            self.assertEqual(u_c.norm_sq(), Fraction(1))
            if t == 34:
                # Inject DED corruption at token 34 inside chunk 1 (tokens 32..35)
                err_q = rz.cayley_su2_q(Fraction(1, 2), Fraction(0), Fraction(0))
                buf_razor.step_token(wx, wy, wz, sd, corrupt_delta=err_q)
            else:
                buf_razor.step_token(wx, wy, wz, sd)

        # W10-OBS-43 proof: without rollback, right-coset error persists with exact norm > 0!
        self.assertGreater(buf_razor.u_state.diff_norm_sq(buf_clean.u_state), Fraction(0))

        # Tier 2 DED trips -> 16 B Pi_{t_0} rollback snaps to token 32, raises margin (+25 -> 75 mV), epoch -> 1!
        r2 = ctrl.step(
            rz.RazorCanary64(sec_count_u32=1, ded_count_u32=1, rollback_token_u32=32),
            healthy,
            rollback_buf=buf_razor,
        )
        self.assertEqual(r2["tier"], 2)
        self.assertEqual(r2["action"], "TIER2_DED_ROLLBACK_AND_MARGIN_UP")
        self.assertEqual(r2["margin_mv_q"], "75/1")
        self.assertEqual(r2["epoch_u32"], 1)
        self.assertIsNotNone(r2["rollback_receipt"])
        self.assertEqual(r2["rollback_receipt"]["rollback_token_u32"], 32)
        self.assertEqual(r2["rollback_receipt"]["rewound_tokens"], 4)
        self.assertEqual(r2["rollback_receipt"]["rollback_state_bytes"], 16)

        # Replay clean chunk tokens 32..39 -> EXACT Fraction(0) drift vs uncorrupted clean stream!
        for t in range(36, 40):
            buf_clean.step_token(*tokens_w[t])
        for t in range(32, 40):
            buf_razor.step_token(*tokens_w[t])
        self.assertEqual(buf_razor.u_state, buf_clean.u_state)
        self.assertEqual(buf_razor.u_state.diff_norm_sq(buf_clean.u_state), Fraction(0))
        self.assertEqual(buf_razor.s_fast_acc, buf_clean.s_fast_acc)

        # Tier 2 via non_lsb_canary_u32 (upper-bit CRC-16 fault) also triggers Tier 2 rollback!
        r2b = ctrl.step(
            rz.RazorCanary64(sec_count_u32=1, ded_count_u32=1, non_lsb_canary_u32=1),
            healthy,
            rollback_buf=buf_razor,
        )
        self.assertEqual(r2b["tier"], 2)
        self.assertEqual(r2b["margin_mv_q"], "100/1")
        self.assertEqual(r2b["epoch_u32"], 2)

        # Monotonic counter tampering fails closed!
        with self.assertRaises(rz.RazorError):
            ctrl.step(rz.RazorCanary64(sec_count_u32=0, ded_count_u32=1, non_lsb_canary_u32=1), healthy)
        with self.assertRaises(rz.RazorError):
            ctrl.step(rz.RazorCanary64(sec_count_u32=1, ded_count_u32=0, non_lsb_canary_u32=1), healthy)
        with self.assertRaises(rz.RazorError):
            ctrl.step(rz.RazorCanary64(sec_count_u32=1, ded_count_u32=1, non_lsb_canary_u32=0), healthy)

    def test_04_nvml_10hz_vs_razor_30khz_exact_3000x_latency_and_cross_repo_profile_sha256(self) -> None:
        lat = rz.compare_nvml_vs_razor_latency_q()
        self.assertEqual(lat["detection_speedup_exact_q"], "3000/1")
        self.assertEqual(lat["nvml_sample_hz_q"], "10/1")
        self.assertEqual(lat["razor_sample_hz_q"], "30000/1")
        self.assertEqual(lat["nvml_max_stable_ctrl_hz_q"], "5/3")
        self.assertEqual(lat["razor_max_stable_ctrl_hz_q"], "5000/1")
        self.assertEqual(lat["worst_case_blind_tokens_nvml_q"], "3000/1")
        self.assertEqual(lat["worst_case_blind_tokens_razor_q"], "1/1")

        # Canonical profile_sha256() invariance across 0, 0.0, -0.0, Fraction(0), from_dict
        p0 = rz.HoloSphereStepProfile(backend="cuda_sm86", block_t=128, inter_step_cooldown_ms=0)
        pf = rz.HoloSphereStepProfile(backend="cuda_sm86", block_t=128, inter_step_cooldown_ms=0.0)
        pn = rz.HoloSphereStepProfile(backend="cuda_sm86", block_t=128, inter_step_cooldown_ms=-0.0)
        pq = rz.HoloSphereStepProfile(backend="cuda_sm86", block_t=128, inter_step_cooldown_ms=Fraction(0, 1))
        pd = rz.HoloSphereStepProfile.from_dict({"backend": "cuda_sm86", "block_t": 128, "inter_step_cooldown_ms": 0})
        self.assertEqual(p0.profile_sha256(), pf.profile_sha256())
        self.assertEqual(p0.profile_sha256(), pn.profile_sha256())
        self.assertEqual(p0.profile_sha256(), pq.profile_sha256())
        self.assertEqual(p0.profile_sha256(), pd.profile_sha256())

        # Cross-verify bit-for-bit against live Moissanite-Labs/silisense & Moissanite-Labs/holosphere if present
        silisense_root = HERE.parent.parent / "silisense"
        holosphere_root = HERE.parent.parent / "holosphere"
        for ext_root, mod_name in (
            (silisense_root, "silisense.holosphere_bridge"),
            (holosphere_root, "holosphere.telemetry"),
        ):
            if ext_root.is_dir():
                probe = (
                    f"import sys; sys.modules['torch']=None; sys.path.insert(0, {str(ext_root)!r}); "
                    f"from {mod_name} import HoloSphereTuningProfile; "
                    "print(HoloSphereTuningProfile(backend='cuda_sm86', block_t=128, inter_step_cooldown_ms=0.0).profile_sha256())"
                )
                proc = subprocess.run([sys.executable, "-I", "-B", "-c", probe], capture_output=True, text=True, check=False)
                self.assertEqual(proc.returncode, 0, proc.stderr)
                self.assertEqual(proc.stdout.strip(), p0.profile_sha256())

    def test_05_five_gate_anti_goodhart_ratchet_tamper_kills_and_boundary_guards(self) -> None:
        latch = rz.ExactPreAdaptationLatch(
            op1_leverage_q=Fraction(1, 5),
            op2_phi_asym_q=Fraction(1, 10),
            op3_neg_inertia=0,
            mean_gpu_w_q=Fraction(95, 1),
        )
        ratchet = rz.FiveGateAntiGoodhartRatchetQ()
        good_kw = dict(
            base_effective_tokens=4096,
            cand_effective_tokens=4096,
            base_edp_q=Fraction(100, 1),
            cand_edp_q=Fraction(95, 1),  # 5% gain >= 2%
            base_throttle_frac_q=Fraction(1, 10),
            cand_throttle_frac_q=Fraction(1, 20),
            cand_edp_head_q=Fraction(94, 1),
            cand_edp_tail_q=Fraction(96, 1),  # 2/94 < 1/10
            pre_adapt_latch_sha256=latch.latch_sha256(),
            cand_max_shock_z_q=Fraction(3, 1),  # <= 7/2
            expected_latch=latch,
        )
        ok = ratchet.evaluate(**good_kw)
        self.assertTrue(ok["accepted"])
        self.assertEqual(ok["edp_rel_gain_exact_q"], "1/20")

        # Each of the 5 gates independently kills tampering!
        for mut_key, mut_val, gate_name in (
            ("cand_effective_tokens", 2048, "G1_CS08_effective_batch_parity"),
            ("cand_edp_q", Fraction(99, 1), "G2_sustained_edp_gain"),
            ("cand_edp_tail_q", Fraction(120, 1), "G3_no_thermal_or_throttle_gaming"),
            ("cand_throttle_frac_q", Fraction(1, 5), "G3_no_thermal_or_throttle_gaming"),
            ("pre_adapt_latch_sha256", "0" * 64, "G4_pre_adaptation_latch_pinned"),
            ("cand_max_shock_z_q", Fraction(4, 1), "G5_quotient_fork_shock_ceiling"),
        ):
            bad = dict(good_kw)
            bad[mut_key] = mut_val
            res = ratchet.evaluate(**bad)
            self.assertFalse(res["accepted"], f"Expected rejection on {mut_key}")
            self.assertFalse(res["gates"][gate_name])

        # Exact refusal checks across ALL guards (for 100% mutation kill!)
        with self.assertRaises(rz.RazorError):
            ratchet.evaluate(**{**good_kw, "base_edp_q": 100.0})  # type: ignore[arg-type]
        with self.assertRaises(rz.RazorError):
            ratchet.evaluate(**{**good_kw, "base_edp_q": Fraction(0, 1)})
        with self.assertRaises(rz.RazorError):
            ratchet.evaluate(**{**good_kw, "expected_latch": None})
        with self.assertRaises(rz.RazorError):
            rz.a16_secded_syndrome(-1)
        with self.assertRaises(rz.RazorError):
            rz.a16_secded_syndrome(0x10000)
        with self.assertRaises(rz.RazorError):
            rz.a16_encode_lsb16(-1)
        with self.assertRaises(rz.RazorError):
            rz.a16_encode_lsb16(2048)
        with self.assertRaises(rz.RazorError):
            rz.a16_secded_classify(-1)
        with self.assertRaises(rz.RazorError):
            rz.a16_secded_classify(32)
        with self.assertRaises(rz.RazorError):
            rz.block_crc16_ccitt([0] * 15)
        with self.assertRaises(rz.RazorError):
            rz.block_crc16_ccitt([8] + [0] * 15)
        with self.assertRaises(rz.RazorError):
            rz.block_crc16_ccitt([-9] + [0] * 15)
        with self.assertRaises(rz.RazorError):
            rz.a16_inline_secded_step(_make_clean_nibbles(), expected_crc16=-1)
        with self.assertRaises(rz.RazorError):
            rz.a16_inline_secded_step(_make_clean_nibbles(), expected_crc16=0x10000)
        with self.assertRaises(rz.RazorError):
            rz.inject_nibble_bit_flip(_make_clean_nibbles(), 16, 0)
        with self.assertRaises(rz.RazorError):
            rz.inject_nibble_bit_flip(_make_clean_nibbles(), 0, 4)
        with self.assertRaises(rz.RazorError):
            rz.QuatQ(1.0, Fraction(0), Fraction(0), Fraction(0))  # type: ignore[arg-type]
        with self.assertRaises(rz.RazorError):
            rz.QUAT_IDENTITY.mul("bad")  # type: ignore[arg-type]
        with self.assertRaises(rz.RazorError):
            rz.QUAT_IDENTITY.diff_norm_sq("bad")  # type: ignore[arg-type]
        self.assertEqual(rz.QUAT_IDENTITY.conj(), rz.QUAT_IDENTITY)
        with self.assertRaises(rz.RazorError):
            rz.WeftHolonomyRollbackBuffer(chunk_size=0)
        self.assertEqual(rz.WeftHolonomyRollbackBuffer(chunk_size=1).chunk_size, 1)
        with self.assertRaises(rz.RazorError) as ctx_corrupt:
            rz.WeftHolonomyRollbackBuffer().step_token(Fraction(0), Fraction(0), Fraction(0), Fraction(0), corrupt_delta="bad")  # type: ignore[arg-type]
        self.assertEqual(ctx_corrupt.exception.code, "ERR_CORRUPT_Q")
        self.assertEqual(rz.RazorCanary64(sec_count_u32=rz.U32_MAX).sec_count_u32, rz.U32_MAX)
        self.assertEqual(rz.a16_inline_secded_step(_make_clean_nibbles(), expected_crc16=0)["status"], "NON_LSB_FAULT")
        self.assertEqual(rz.a16_inline_secded_step(_make_clean_nibbles(), expected_crc16=0xFFFF)["status"], "NON_LSB_FAULT")
        with self.assertRaises(rz.RazorError) as ctx_nan:
            rz._canonical_wire_float(float("nan"), "x", "ERR_FINITE")
        self.assertEqual(ctx_nan.exception.code, "ERR_FINITE")
        self.assertEqual(rz.HoloSphereStepProfile(microbatch_size=1).microbatch_size, 1)
        self.assertEqual(rz.HoloSphereStepProfile(microbatch_size=rz.MAX_TOKEN_DIM).microbatch_size, rz.MAX_TOKEN_DIM)
        self.assertEqual(
            rz.HoloSphereStepProfile(inter_step_cooldown_ms=float(rz.MAX_COOLDOWN_MS_Q)).inter_step_cooldown_ms,
            float(rz.MAX_COOLDOWN_MS_Q),
        )
        self.assertEqual(rz.HoloSphereStepProfile(r_loops_override=1).r_loops_override, 1)
        self.assertEqual(rz.HoloSphereStepProfile(r_loops_override=65536).r_loops_override, 65536)
        self.assertEqual(rz.ExactPreAdaptationLatch(Fraction(0), Fraction(0), 3, Fraction(10)).op3_neg_inertia, 3)
        self.assertEqual(rz.SiliSenseHealthSnapshotQ(Fraction(0), Fraction(0), 0, True).op1_leverage_q, Fraction(0))
        self.assertEqual(rz.SiliSenseHealthSnapshotQ(Fraction(1), Fraction(1), 3, True).op3_neg_inertia, 3)
        self.assertEqual(
            rz.HoloSphereRazorController(
                min_margin_mv_q=Fraction(0), initial_margin_mv_q=Fraction(0), max_margin_mv_q=Fraction(0)
            ).margin_mv_q,
            Fraction(0),
        )
        self.assertEqual(
            rz.HoloSphereRazorController(
                min_power_cap_w_q=Fraction(80), initial_power_cap_w_q=Fraction(80), max_power_cap_w_q=Fraction(80)
            ).power_cap_w_q,
            Fraction(80),
        )
        with self.assertRaises(rz.RazorError):
            rz.HoloSphereRazorController(min_power_cap_w_q=Fraction(0), initial_power_cap_w_q=Fraction(70), max_power_cap_w_q=Fraction(100))
        with self.assertRaises(rz.RazorError):
            rz.HoloSphereStepProfile(backend="bad")
        with self.assertRaises(rz.RazorError):
            rz.HoloSphereStepProfile(block_t=96)
        with self.assertRaises(rz.RazorError):
            rz.HoloSphereStepProfile(schema="wrong")
        with self.assertRaises(rz.RazorError):
            rz.HoloSphereStepProfile(microbatch_size=0)
        with self.assertRaises(rz.RazorError):
            rz.HoloSphereStepProfile(r_loops_override=0)
        with self.assertRaises(rz.RazorError):
            rz.HoloSphereStepProfile(inter_step_cooldown_ms=-1.0)
        with self.assertRaises(rz.RazorError):
            rz.HoloSphereStepProfile(inter_step_cooldown_ms=float("nan"))
        with self.assertRaises(rz.RazorError):
            rz.HoloSphereStepProfile(inter_step_cooldown_ms=True)  # type: ignore[arg-type]
        with self.assertRaises(rz.RazorError):
            rz.HoloSphereStepProfile(backend=[])  # type: ignore[arg-type]
        with self.assertRaises(rz.RazorError):
            rz.HoloSphereStepProfile.from_dict("bad")  # type: ignore[arg-type]
        with self.assertRaises(rz.RazorError):
            rz.HoloSphereStepProfile.from_dict({"extra_key": 1})
        with self.assertRaises(rz.RazorError):
            rz.ExactPreAdaptationLatch(Fraction(0), Fraction(0), 4, Fraction(10))
        with self.assertRaises(rz.RazorError):
            rz.ExactPreAdaptationLatch(Fraction(0), Fraction(0), 0, Fraction(0))
        with self.assertRaises(rz.RazorError):
            rz.SiliSenseHealthSnapshotQ(Fraction(2), Fraction(0), 0, True)
        with self.assertRaises(rz.RazorError):
            rz.SiliSenseHealthSnapshotQ(Fraction(0), Fraction(2), 0, True)
        with self.assertRaises(rz.RazorError):
            rz.SiliSenseHealthSnapshotQ(Fraction(0), Fraction(0), 4, True)
        with self.assertRaises(rz.RazorError):
            rz.SiliSenseHealthSnapshotQ(Fraction(0), Fraction(0), 0, 1)  # type: ignore[arg-type]
        with self.assertRaises(rz.RazorError):
            rz.compare_nvml_vs_razor_latency_q(Fraction(0), Fraction(1))
        with self.assertRaises(rz.RazorError):
            rz.HoloSphereRazorController(initial_margin_mv_q=Fraction(120, 1))
        with self.assertRaises(rz.RazorError):
            rz.HoloSphereRazorController(max_power_cap_w_q=Fraction(110, 1))
        with self.assertRaises(rz.RazorError):
            rz.HoloSphereRazorController(tier0_descent_mv_q=Fraction(15, 1), tier1_step_up_mv_q=Fraction(12, 1))
        with self.assertRaises(rz.RazorError):
            rz.HoloSphereRazorController(tier1_cooldown_ms_q=Fraction(5, 1), tier2_cooldown_ms_q=Fraction(2, 1))
        with self.assertRaises(rz.RazorError):
            rz.HoloSphereRazorController().step("bad", rz.SiliSenseHealthSnapshotQ(Fraction(0), Fraction(0), 0, True))  # type: ignore[arg-type]
        with self.assertRaises(rz.RazorError):
            rz.HoloSphereRazorController().step(rz.RazorCanary64(), "bad")  # type: ignore[arg-type]

    def test_06_hygiene_zero_bare_asserts_zero_sensor_opens_and_cli_3mode(self) -> None:
        # AST check: 0 bare assert statements, 0 forbidden hardware/sensor imports or literals
        for pyf in sorted(HERE.glob("*.py")):
            src = pyf.read_text(encoding="utf-8")
            tree = ast.parse(src, filename=str(pyf))
            for node in ast.walk(tree):
                self.assertFalse(isinstance(node, ast.Assert), f"Bare assert in {pyf.name}")
                if isinstance(node, ast.Import):
                    for alias in node.names:
                        self.assertNotIn(alias.name.split(".")[0], {"torch", "numpy", "ctypes", "pynvml", "fcntl"})
                elif isinstance(node, ast.ImportFrom) and node.module:
                    self.assertNotIn(node.module.split(".")[0], {"torch", "numpy", "ctypes", "pynvml", "fcntl"})
            self.assertNotIn("/" + "dev/" + "video", src)
            self.assertNotIn("/" + "dev/" + "snd", src)

        # CLI standalone certificate passes cleanly
        cert = rz.run_standalone_certificate()
        self.assertTrue(cert["sec_16_of_16_inline_healed"])
        self.assertTrue(cert["ded_120_of_120_pairs_detected"])
        self.assertTrue(cert["upper_bits_1_3_lsb_only_missed_48_of_48"])
        self.assertTrue(cert["upper_bits_1_3_crc16_caught_48_of_48"])
        proc = subprocess.run(
            [sys.executable, "-I", "-B", str(HERE / "holosphere_razor_controller.py")],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertEqual(json.loads(proc.stdout), cert)


if __name__ == "__main__":
    unittest.main()
