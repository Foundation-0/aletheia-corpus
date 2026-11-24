#!/usr/bin/env python3
"""
Track S52 Comprehensive R5 Verification Suite (`test_aletheion_silicon_foundry_r5.py`).

Covers all 4 Optimization Pillars + User Add-Ons #1 & #2:
  1. Pillar 1 (sm_86 PTX/SASS): zero-spill verification, SASS opcodes (LDG.E.128, LOP3, PRMT,
     POPC, IDP.4A, SHFL, HFMA2), >1.0 TB/s FP16-equivalent effective bandwidth, 0 verify failures,
     0 syndrome errors, and ml-os Ring-0 Zone B receipt integrity.
  2. Pillar 2 (AVX-512 i9-11900H): verified hardware vpermb + vpopcntq + vpdpbusd ISA ops,
     0 syndrome errors, 0 bit-exact mismatches, 0.0 max_abs_err, speedup vs scalar & siliquant#77.
  3. Pillar 3 (Thermal Rosen Guard & Battery): pure-Z/Q Track S34 bifurcation discriminants,
     monotonic 8-point curves, battery 80% longevity invariant, fail-closed refusals.
  4. Pillar 4 (aletheion_fast_mutate.py): 1W vs 4W bit-identical verdict parity, private 0o700
     /dev/shm snap cleanup, fail-closed refusals, benchmark receipt parity vs serial aletheia mutate.
  5. Add-On #1 (aletheion_display.py): Lua injection refusal, primary eDP-1 disable refusal,
     brightness floor >= 20%, dry-run mode switching, manual_override state handshake.
  6. Add-On #2 (aletheion_therm_display_guard.py): Schmitt-trigger hysteresis, 15s shed hold,
     30s restore hold, deadband zero-flicker, GPU-temp timer reset, manual override respect,
     brightness floor >= 20%, and fail-closed invalid hysteresis config refusal.

Zero bare `assert`s, zero `/dev/null` writes, 100% Python 3 stdlib, 4-mode `-I` parity.
"""
from __future__ import annotations

import json
import os
from pathlib import Path
import secrets
import shutil
import sys
import tempfile
import unittest


HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import aletheion_display as disp  # noqa: E402
import aletheion_fast_mutate as fmut  # noqa: E402
import aletheion_therm_display_guard as tdg  # noqa: E402
import aletheion_thermal_rosen_guard as trg  # noqa: E402


class TestTrackS52SiliconFoundryR5(unittest.TestCase):
    def test_01_pillar1_sm86_ptx_sass_receipts(self) -> None:
        sass_path = HERE / "sm86_ptx_sass_inspection.json"
        res_path = HERE / "sm86_ptx_foundry_results.json"
        rec_path = HERE / "mlos_sm86_zone_b_receipt.json"
        self.assertTrue(sass_path.is_file(), "missing sm86_ptx_sass_inspection.json")
        self.assertTrue(res_path.is_file(), "missing sm86_ptx_foundry_results.json")
        self.assertTrue(rec_path.is_file(), "missing mlos_sm86_zone_b_receipt.json")

        sass = json.loads(sass_path.read_text(encoding="utf-8"))
        self.assertTrue(sass["zero_spill_verified"])
        self.assertEqual(sass["max_stack_frame_bytes"], 0)
        self.assertEqual(sass["max_spill_stores_bytes"], 0)
        self.assertEqual(sass["max_spill_loads_bytes"], 0)
        self.assertEqual(sass["total_sass_local_mem_ops"], 0)
        self.assertGreaterEqual(sass["kernels_compiled"], 10)

        # Verify key PTX/SASS instructions genuinely emitted in cubin (incl. Ampere LDGSTS + IMMA!)
        all_ops: dict[str, int] = {}
        for k in sass["kernels"]:
            for op, cnt in k["sass_op_counts"].items():
                all_ops[op] = all_ops.get(op, 0) + cnt
        for required_op in ("LDG_128", "LDGSTS", "IMMA", "LOP3", "PRMT", "POPC", "IDP_4A", "SHFL", "HFMA2"):
            self.assertGreater(all_ops.get(required_op, 0), 0, f"missing SASS opcode {required_op}")

        res = json.loads(res_path.read_text(encoding="utf-8"))
        self.assertEqual(res["total_verify_failures"], 0)
        self.assertEqual(res["warp_shuffle_zero_shmem"]["WHT8_shfl"]["bit_exact_mismatches"], 0)
        self.assertEqual(res["warp_shuffle_zero_shmem"]["H16_shfl"]["bit_exact_mismatches"], 0)

        best_fp16_tb = 0.0
        for shape_obj in res["fused_gemv_4_5_bpw"].values():
            gemm_b32 = shape_obj["batched_b32_cp_async_imma_gemm"]
            self.assertGreater(gemm_b32["int8_tops"], 10.0)
            self.assertLess(gemm_b32["rel_l2_err"], 1e-4)
            for arm in shape_obj["arms"].values():
                self.assertEqual(arm["syndrome_errors"], 0)
                self.assertLess(arm["rel_l2_err"], 1e-4)
                if arm["fp16_equiv_tb_s"] > best_fp16_tb:
                    best_fp16_tb = arm["fp16_equiv_tb_s"]
        self.assertGreater(best_fp16_tb, 1.0, "FP16-equivalent effective BW must exceed 1.0 TB/s")

        rec = json.loads(rec_path.read_text(encoding="utf-8"))
        self.assertEqual(rec["determinism_zone"], "B")
        self.assertTrue(rec["clean_hardware_run"])
        self.assertEqual(rec["execution"]["exit_code"], 0)

    def test_02_pillar2_avx512_receipts(self) -> None:
        isa_path = HERE / "avx512_isa_inspection.json"
        res_path = HERE / "avx512_a16_benchmark_results.json"
        self.assertTrue(isa_path.is_file(), "missing avx512_isa_inspection.json")
        self.assertTrue(res_path.is_file(), "missing avx512_a16_benchmark_results.json")

        isa = json.loads(isa_path.read_text(encoding="utf-8"))
        self.assertTrue(isa["vpermb_verified"])
        self.assertTrue(isa["vpopcntdq_verified"])
        self.assertTrue(isa["vnni_vpdpbusd_verified"])

        res = json.loads(res_path.read_text(encoding="utf-8"))
        self.assertEqual(res["total_verify_failures"], 0)
        self.assertEqual(res["bitpacked_a16_decode"]["syndrome_errors_avx512"], 0)
        self.assertEqual(res["bitpacked_a16_decode"]["bit_exact_mismatches"], 0)
        self.assertEqual(res["fused_vnni_gemv"]["a16_syndrome_errors"], 0)
        self.assertEqual(res["fused_vnni_gemv"]["a16_max_abs_err"], 0.0)
        self.assertEqual(res["fused_vnni_gemv"]["block_h2_max_abs_err"], 0.0)
        self.assertGreater(res["fused_vnni_gemv"]["a16_vnni_8t_gweights_s"], 20.0)
        hp = res["siliquant77_exact_enumerative_hampack"]
        self.assertEqual(hp["bit_exact_mismatches"], 0)
        self.assertEqual(hp["decode_errors_opt"], 0)
        self.assertGreater(hp["speedup_8t"], 5.0)

    def test_03_pillar3_thermal_rosen_guard_exact(self) -> None:
        st = trg.run_deterministic_self_test()
        self.assertTrue(st["all_passed"])
        self.assertEqual(st["cases_verified"], 7)
        self.assertEqual(st["fail_closed_refusals_verified"], 4)

        # Boundary checks at exact 78 C GPU and 85 C CPU knees
        at_gpu_knee = trg.evaluate_thermal_rosen_guard(
            t_gpu_c=78, t_cpu_c=70, throttle_bitmask=0, lid_open=True,
            cpu_fan_rpm=4000, gpu_fan_rpm=4000, battery_limit_pct=80, active_profile="Balanced",
        )
        self.assertEqual(at_gpu_knee["phase"], "AT_THERMAL_KNEE_MANIFOLD")
        self.assertEqual(at_gpu_knee["rosen_discriminant_num"], 0)

        over_gpu = trg.evaluate_thermal_rosen_guard(
            t_gpu_c=79, t_cpu_c=70, throttle_bitmask=0, lid_open=True,
            cpu_fan_rpm=4000, gpu_fan_rpm=4000, battery_limit_pct=80, active_profile="Performance",
        )
        self.assertEqual(over_gpu["phase"], "BIFURCATION_CLAMP_REQUIRED")
        self.assertIn("GPU_EXCEEDS_78C_SUSTAINED_KNEE", over_gpu["reason_codes"])

        over_cpu = trg.evaluate_thermal_rosen_guard(
            t_gpu_c=60, t_cpu_c=86, throttle_bitmask=0, lid_open=True,
            cpu_fan_rpm=3600, gpu_fan_rpm=3600, battery_limit_pct=80, active_profile="Performance",
        )
        self.assertEqual(over_cpu["phase"], "BIFURCATION_CLAMP_REQUIRED")
        self.assertEqual(over_cpu["recommended_profile"], "Balanced")

        # Type safety: reject float/bool/negative
        with self.assertRaises(trg.ThermalGuardError):
            trg.evaluate_thermal_rosen_guard(
                t_gpu_c=60, t_cpu_c=70, throttle_bitmask=0, lid_open=1,  # type: ignore[arg-type]
                cpu_fan_rpm=3000, gpu_fan_rpm=3000, battery_limit_pct=80, active_profile="Balanced",
            )
        with self.assertRaises(trg.ThermalGuardError):
            trg.decode_nvml_bitmask(-5)
        with self.assertRaises(trg.ThermalGuardError):
            trg.evaluate_thermal_rosen_guard(
                t_gpu_c=150, t_cpu_c=70, throttle_bitmask=0, lid_open=True,
                cpu_fan_rpm=3000, gpu_fan_rpm=3000, battery_limit_pct=80, active_profile="Balanced",
            )
        with self.assertRaises(trg.ThermalGuardError):
            trg.evaluate_thermal_rosen_guard(
                t_gpu_c=60, t_cpu_c=70, throttle_bitmask=0, lid_open=True,
                cpu_fan_rpm=-1, gpu_fan_rpm=3000, battery_limit_pct=80, active_profile="Balanced",
            )

    def test_04_pillar4_fast_mutate_parity_and_isolation(self) -> None:
        st = fmut.run_self_test()
        self.assertTrue(st["all_passed"])
        self.assertTrue(st["bit_identical_1w_vs_4w"])
        self.assertTrue(st["snap_cleaned"])
        self.assertTrue(st["refused_bad_workers"])
        self.assertEqual(st["mutants_killed"], st["total_mutants"])
        self.assertGreater(st["total_mutants"], 0)

        # Verify fail-closed on missing file, invalid workers, bad timeout, target outside work_root
        with self.assertRaises(fmut.FastMutateError):
            fmut.run_fast_mutation_suite(HERE / "nonexistent_xyz.py", "python3 -c pass", workers=2)
        with self.assertRaises(fmut.FastMutateError):
            fmut.run_fast_mutation_suite(HERE / "aletheion_fast_mutate.py", "python3 -c pass", workers=65)
        with self.assertRaises(fmut.FastMutateError):
            fmut.run_fast_mutation_suite(HERE / "aletheion_fast_mutate.py", "python3 -c pass", timeout=0)

    def test_05_addon1_display_controller_safety(self) -> None:
        st = disp.run_self_test()
        self.assertTrue(st["all_passed"])
        self.assertEqual(st["min_brightness_floor_pct"], 20)
        self.assertEqual(st["refusals_verified"], 5)

        # Dry-run mode transitions must never touch live displays or state file
        tmp_dir = Path(tempfile.mkdtemp(prefix="s52_disp_test_"))
        try:
            st_file = tmp_dir / "display_guard.json"
            for m in ("dual", "pad-half", "single", "compute"):
                r = disp.apply_mode(m, state_path=st_file, dry_run=True, notify=False)
                self.assertTrue(r["dry_run"])
                self.assertEqual(r["edp1_mode_policy"], "edid_native_safe_3840x2160")
                self.assertFalse(st_file.exists(), "dry_run must not write state file")

            # Invalid mode fails closed
            with self.assertRaises(disp.DisplayError):
                disp.apply_mode("invalid_mode", state_path=st_file, dry_run=True)

            # State save/load round-trip with 0o600 permissions
            disp.save_guard_state(st_file, {"manual_override": "pin-off", "shed_active": False})
            self.assertEqual(os.stat(st_file).st_mode & 0o777, 0o600)
            loaded = disp.load_guard_state(st_file)
            self.assertEqual(loaded["manual_override"], "pin-off")
        finally:
            shutil.rmtree(tmp_dir)

    def test_06_addon2_thermal_display_guard_hysteresis(self) -> None:
        st = tdg.run_self_test()
        self.assertTrue(st["all_passed"])
        self.assertEqual(st["checks_verified"], 7)
        self.assertEqual(st["min_brightness_floor_pct"], 20)

        # Exhaustive hysteresis, GPU-only trigger, manual override, and safety floor checks
        cfg = tdg.HysteresisConfig(
            shed_cpu_c=88, shed_gpu_c=80, shed_hold_s=15,
            restore_cpu_c=76, restore_gpu_c=70, restore_hold_s=30,
            shed_brightness_pct=35,
        )
        sm = tdg.ThermalDisplayStateMachine(cfg, shed_active=False)

        # GPU-only hot trigger (>= 80 C while CPU cool at 65 C)
        self.assertEqual(sm.step(now_s=0, t_cpu_c=65, t_gpu_c=80, manual_override=None)["decision"], "NONE")
        self.assertEqual(sm.step(now_s=14, t_cpu_c=65, t_gpu_c=81, manual_override=None)["decision"], "NONE")
        shed = sm.step(now_s=15, t_cpu_c=65, t_gpu_c=80, manual_override=None)
        self.assertEqual(shed["decision"], "SHED")
        self.assertEqual(shed["target_brightness_pct"], 35)

        # Manual override mid-shed pauses daemon and clears hold timers
        ov = sm.step(now_s=20, t_cpu_c=50, t_gpu_c=50, manual_override="pin-off")
        self.assertEqual(ov["decision"], "OVERRIDE_PAUSED")

        # After clearing override, full 30s sustained cool required (timer was reset!)
        self.assertEqual(sm.step(now_s=25, t_cpu_c=60, t_gpu_c=60, manual_override=None)["decision"], "NONE")
        self.assertEqual(sm.step(now_s=54, t_cpu_c=60, t_gpu_c=60, manual_override=None)["decision"], "NONE")
        rest = sm.step(now_s=55, t_cpu_c=76, t_gpu_c=70, manual_override=None)
        self.assertEqual(rest["decision"], "RESTORE")
        self.assertFalse(rest["shed_active"])

        # Brightness floor enforcement (>= 20%) & fail-closed config validation
        self.assertEqual(tdg.clamp_safe_brightness_pct(-10), 20)
        self.assertEqual(tdg.clamp_safe_brightness_pct(0), 20)
        self.assertEqual(tdg.clamp_safe_brightness_pct(19), 20)
        self.assertEqual(tdg.clamp_safe_brightness_pct(20), 20)
        self.assertEqual(tdg.clamp_safe_brightness_pct(35), 35)
        self.assertEqual(tdg.clamp_safe_brightness_pct(120), 100)

        with self.assertRaises(tdg.GuardDaemonError):
            tdg.clamp_safe_brightness_pct(False)  # type: ignore[arg-type]
        with self.assertRaises(tdg.GuardDaemonError):
            tdg.HysteresisConfig(shed_cpu_c=80, restore_cpu_c=80).validate()
        with self.assertRaises(tdg.GuardDaemonError):
            tdg.HysteresisConfig(shed_gpu_c=75, restore_gpu_c=76).validate()
        with self.assertRaises(tdg.GuardDaemonError):
            tdg.HysteresisConfig(shed_hold_s=0).validate()
        with self.assertRaises(tdg.GuardDaemonError):
            tdg.HysteresisConfig(shed_brightness_pct=19).validate()

        # Dry-run transition execution preserves brightness safety without touching live state
        tmp_dir = Path(tempfile.mkdtemp(prefix=f"s52_tdg_{secrets.token_hex(4)}_"))
        try:
            st_file = tmp_dir / "display_guard.json"
            act_shed = tdg.execute_transition("SHED", t_cpu_c=90, t_gpu_c=62, cfg=cfg, state_path=st_file, dry_run=True)
            self.assertFalse(act_shed["executed"])
            self.assertEqual(act_shed["target_brightness_pct"], 35)
            act_rest = tdg.execute_transition("RESTORE", t_cpu_c=70, t_gpu_c=60, cfg=cfg, state_path=st_file, dry_run=True)
            self.assertFalse(act_rest["executed"])
            self.assertGreaterEqual(act_rest["restore_brightness_pct"], 20)
        finally:
            shutil.rmtree(tmp_dir)


if __name__ == "__main__":
    unittest.main(verbosity=2)
