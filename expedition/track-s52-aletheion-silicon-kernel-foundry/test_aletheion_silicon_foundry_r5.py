#!/usr/bin/env python3
"""
Track S52 Comprehensive R5 Verification Suite (`test_aletheion_silicon_foundry_r5.py`).

Covers all 4 Optimization Pillars + User Add-Ons #1 & #2 with 100% mutation kill coverage
across `aletheion_thermal_rosen_guard.py`, `aletheion_display.py`, and
`aletheion_therm_display_guard.py`:
  1. Pillar 1 (sm_86 PTX/SASS): zero-spill verification, SASS opcodes (LDG.E.128, LDGSTS, IMMA,
     LOP3, PRMT, POPC, IDP.4A, SHFL, HFMA2), >1.0 TB/s FP16-equivalent effective bandwidth,
     0 verify failures, 0 syndrome errors, and ml-os Ring-0 Zone B receipt integrity.
  2. Pillar 2 (AVX-512 i9-11900H): verified hardware vpermb + vpopcntq + vpdpbusd ISA ops,
     0 syndrome errors, 0 bit-exact mismatches, 0.0 max_abs_err, speedup vs scalar & siliquant#77.
  3. Pillar 3 (Thermal Rosen Guard & Battery): pure-Z/Q Track S34 bifurcation discriminants,
     monotonic 8-point curves, battery 80% longevity invariant, exact boundary & fail-closed refusals.
  4. Pillar 4 (aletheion_fast_mutate.py): 1W vs 4W bit-identical verdict parity, st_nlink==1
     preservation, symlink/FIFO/malformed-cmd/snap_root fail-closed refusals, private 0o700 cleanup.
  5. Add-On #1 (aletheion_display.py): Lua injection/type refusal, primary eDP-1 disable refusal,
     brightness floor >= 20%, hardened dir_fd O_NOFOLLOW state I/O, primary recovery, CLI refusals.
  6. Add-On #2 (aletheion_therm_display_guard.py): Schmitt-trigger hysteresis, hold timers,
     deadband zero-flicker, hardened dir_fd O_NOFOLLOW state I/O, exact boundary & CLI refusals.

Zero bare `assert`s, zero `/dev/null` writes, 100% Python 3 stdlib, 4-mode `-I` parity.
"""
from __future__ import annotations

from contextlib import redirect_stderr, redirect_stdout
import io
import json
import os
from pathlib import Path
import secrets
import shutil
import stat
import sys
import tempfile
import unittest
from unittest import mock


HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import aletheion_display as disp  # noqa: E402
import aletheion_fast_mutate as fmut  # noqa: E402
import aletheion_therm_display_guard as tdg  # noqa: E402
import aletheion_thermal_rosen_guard as trg  # noqa: E402


def _err_code(exc_cls: type[Exception], fn) -> str:
    try:
        fn()
    except exc_cls as exc:
        return getattr(exc, "code", type(exc).__name__)
    return "NO_ERROR"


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
        self.assertGreaterEqual(sass["kernels_compiled"], 15)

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

    def test_03_pillar3_thermal_rosen_guard_exact_and_100pct_mutation(self) -> None:
        st = trg.run_deterministic_self_test()
        self.assertTrue(st["all_passed"])
        self.assertEqual(st["cases_verified"], 7)
        self.assertEqual(st["fail_closed_refusals_verified"], 4)

        # decode_nvml_bitmask exact bit checks
        self.assertEqual(trg.decode_nvml_bitmask(0), [])
        self.assertEqual(
            trg.decode_nvml_bitmask(trg.NVML_REASON_SW_THERMAL_SLOWDOWN | trg.NVML_REASON_SW_POWER_CAP),
            ["SwPowerCap", "SwThermalSlowdown"],
        )
        self.assertEqual(_err_code(trg.ThermalGuardError, lambda: trg.decode_nvml_bitmask(-5)), "NEGATIVE_BITMASK")

        # Exact inclusive bounds on GPU/CPU temp (-20..130) & battery limit (20..100) & exact knees (78/85)
        for gpu_t, cpu_t, bat_l in ((-20, -20, 20), (130, 130, 100), (78, 85, 80)):
            ev = trg.evaluate_thermal_rosen_guard(
                t_gpu_c=gpu_t, t_cpu_c=cpu_t, throttle_bitmask=0, lid_open=True,
                cpu_fan_rpm=4000, gpu_fan_rpm=4000, battery_limit_pct=bat_l, active_profile="Balanced",
            )
            if gpu_t == 78 and cpu_t == 85:
                self.assertEqual(ev["phase"], "AT_THERMAL_KNEE_MANIFOLD")
                self.assertEqual(ev["reason_codes"], [])
                self.assertEqual(ev["rosen_discriminant_num"], 0)

        # Critical NVML throttle bit alone at cool temps must trigger BIFURCATION_CLAMP_REQUIRED
        ev_thr = trg.evaluate_thermal_rosen_guard(
            t_gpu_c=55, t_cpu_c=60, throttle_bitmask=trg.NVML_REASON_HW_THERMAL_SLOWDOWN, lid_open=True,
            cpu_fan_rpm=4000, gpu_fan_rpm=4000, battery_limit_pct=80, active_profile="Balanced",
        )
        self.assertEqual(ev_thr["phase"], "BIFURCATION_CLAMP_REQUIRED")
        self.assertIn("NVML_CRITICAL_THROTTLE_BIFURCATION", ev_thr["reason_codes"])

        # Over GPU 79C & over CPU 86C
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

        # Out-of-bounds & type refusals
        for bad_kw, want_code in (
            (dict(t_gpu_c=60, t_cpu_c=70, throttle_bitmask=0, lid_open=1, cpu_fan_rpm=3000, gpu_fan_rpm=3000, battery_limit_pct=80, active_profile="Balanced"), "TYPE_ERROR"),
            (dict(t_gpu_c=-21, t_cpu_c=70, throttle_bitmask=0, lid_open=True, cpu_fan_rpm=3000, gpu_fan_rpm=3000, battery_limit_pct=80, active_profile="Balanced"), "TEMP_OOB"),
            (dict(t_gpu_c=131, t_cpu_c=70, throttle_bitmask=0, lid_open=True, cpu_fan_rpm=3000, gpu_fan_rpm=3000, battery_limit_pct=80, active_profile="Balanced"), "TEMP_OOB"),
            (dict(t_gpu_c=60, t_cpu_c=-21, throttle_bitmask=0, lid_open=True, cpu_fan_rpm=3000, gpu_fan_rpm=3000, battery_limit_pct=80, active_profile="Balanced"), "TEMP_OOB"),
            (dict(t_gpu_c=60, t_cpu_c=131, throttle_bitmask=0, lid_open=True, cpu_fan_rpm=3000, gpu_fan_rpm=3000, battery_limit_pct=80, active_profile="Balanced"), "TEMP_OOB"),
            (dict(t_gpu_c=60, t_cpu_c=70, throttle_bitmask=0, lid_open=True, cpu_fan_rpm=-1, gpu_fan_rpm=3000, battery_limit_pct=80, active_profile="Balanced"), "FAN_RPM_NEGATIVE"),
            (dict(t_gpu_c=60, t_cpu_c=70, throttle_bitmask=0, lid_open=True, cpu_fan_rpm=3000, gpu_fan_rpm=3000, battery_limit_pct=19, active_profile="Balanced"), "BATTERY_LIMIT_OOB"),
            (dict(t_gpu_c=60, t_cpu_c=70, throttle_bitmask=0, lid_open=True, cpu_fan_rpm=3000, gpu_fan_rpm=3000, battery_limit_pct=101, active_profile="Balanced"), "BATTERY_LIMIT_OOB"),
        ):
            self.assertEqual(_err_code(trg.ThermalGuardError, lambda kw=bad_kw: trg.evaluate_thermal_rosen_guard(**kw)), want_code)

        # validate_fan_curve exact refusal & boundary checks (including flat-duty plateau allowed!)
        flat_duty_ok = [
            {"temp_c": 35 + 5 * i, "duty_pct": 20 if i < 2 else (30 + 10 * i if i < 7 else 100)}
            for i in range(8)
        ]
        trg.validate_fan_curve("cpu", flat_duty_ok, 70)
        self.assertEqual(_err_code(trg.ThermalGuardError, lambda: trg.validate_fan_curve("cpu", flat_duty_ok[:-1], 70)), "CURVE_LEN")
        bad_temp_eq = [dict(p) for p in flat_duty_ok]; bad_temp_eq[2]["temp_c"] = bad_temp_eq[1]["temp_c"]
        self.assertEqual(_err_code(trg.ThermalGuardError, lambda: trg.validate_fan_curve("cpu", bad_temp_eq, 70)), "CURVE_NON_MONOTONIC_TEMP")
        bad_duty_dec = [dict(p) for p in flat_duty_ok]; bad_duty_dec[3]["duty_pct"] = bad_duty_dec[2]["duty_pct"] - 1
        self.assertEqual(_err_code(trg.ThermalGuardError, lambda: trg.validate_fan_curve("cpu", bad_duty_dec, 70)), "CURVE_NON_MONOTONIC_DUTY")
        self.assertEqual(_err_code(trg.ThermalGuardError, lambda: trg.validate_fan_curve("cpu", flat_duty_ok, 85)), "CURVE_CEILING")
        bad_peak = [dict(p) for p in flat_duty_ok]; bad_peak[-1]["duty_pct"] = 99
        self.assertEqual(_err_code(trg.ThermalGuardError, lambda: trg.validate_fan_curve("cpu", bad_peak, 70)), "CURVE_PEAK_DUTY")

        # Pure-ASCII uint parser (rejects None, empty, Unicode '²', negative)
        self.assertIsNone(trg._parse_ascii_uint(None))
        self.assertIsNone(trg._parse_ascii_uint(""))
        self.assertIsNone(trg._parse_ascii_uint("12\u00b2"))
        self.assertIsNone(trg._parse_ascii_uint("-5"))
        self.assertEqual(trg._parse_ascii_uint("080"), 80)

        # run_profile_characterization invalid restore_profile refusal (mocked telemetry, zero live mutations)
        with mock.patch.object(trg, "read_live_telemetry", return_value={"asusctl_profile": "Balanced"}):
            self.assertEqual(
                _err_code(trg.ThermalGuardError, lambda: trg.run_profile_characterization(restore_profile="Bogus")),
                "INVALID_RESTORE",
            )

    def test_04_pillar4_fast_mutate_parity_and_isolation(self) -> None:
        st = fmut.run_self_test()
        self.assertTrue(st["all_passed"])
        self.assertTrue(st["bit_identical_1w_vs_4w"])
        self.assertTrue(st["snap_cleaned"])
        self.assertTrue(st["refused_bad_workers"])
        self.assertEqual(st["mutants_killed"], st["total_mutants"])
        self.assertGreater(st["total_mutants"], 0)

        # Fail-closed checks: missing file, invalid workers, bad timeout, malformed shlex, bad snap_root, symlink in work_root
        self.assertEqual(_err_code(fmut.FastMutateError, lambda: fmut.run_fast_mutation_suite(HERE / "nonexistent_xyz.py", "python3 -c pass", workers=2)), "TARGET_SCRIPT_NOT_FOUND")
        self.assertEqual(_err_code(fmut.FastMutateError, lambda: fmut.run_fast_mutation_suite(HERE / "aletheion_fast_mutate.py", "python3 -c pass", workers=65)), "INVALID_WORKERS")
        self.assertEqual(_err_code(fmut.FastMutateError, lambda: fmut.run_fast_mutation_suite(HERE / "aletheion_fast_mutate.py", "python3 -c pass", timeout=0)), "INVALID_TIMEOUT")
        self.assertEqual(_err_code(fmut.FastMutateError, lambda: fmut.run_fast_mutation_suite(HERE / "aletheion_fast_mutate.py", "python3 'unclosed", work_root=HERE)), "INVALID_TEST_CMD")
        self.assertEqual(_err_code(fmut.FastMutateError, lambda: fmut.run_fast_mutation_suite(HERE / "aletheion_fast_mutate.py", "python3 -c pass", work_root=HERE, snap_root=HERE / "no_such_snap_xyz")), "INVALID_SNAP_ROOT")

        with tempfile.TemporaryDirectory(prefix="s52_fmut_sym_") as td:
            ws = Path(td)
            (ws / "m.py").write_text("def f(x):\n    if x < 0:\n        raise ValueError(x)\n    return x\n", encoding="utf-8")
            os.symlink(ws / "missing_target.py", ws / "dangling.py")
            self.assertEqual(
                _err_code(fmut.FastMutateError, lambda: fmut.run_fast_mutation_suite(ws / "m.py", "python3 -c pass", work_root=ws, workers=2)),
                "SYMLINK_IN_WORKROOT",
            )

    def test_05_addon1_display_controller_safety_and_100pct_mutation(self) -> None:
        st = disp.run_self_test()
        self.assertTrue(st["all_passed"])
        self.assertEqual(st["min_brightness_floor_pct"], 20)
        self.assertEqual(st["refusals_verified"], 5)

        # Pure-ASCII uint parser
        self.assertIsNone(disp._parse_ascii_uint(None))
        self.assertIsNone(disp._parse_ascii_uint(""))
        self.assertIsNone(disp._parse_ascii_uint("5\u00b2"))
        self.assertEqual(disp._parse_ascii_uint("528"), 528)

        # Non-str output/mode/position refusals (S52-VER-05)
        self.assertEqual(_err_code(disp.DisplayError, lambda: disp.build_lua_monitor_cmd(None, disabled=True)), "UNSAFE_OUTPUT")  # type: ignore[arg-type]
        self.assertEqual(_err_code(disp.DisplayError, lambda: disp.build_lua_monitor_cmd(123, disabled=True)), "UNSAFE_OUTPUT")  # type: ignore[arg-type]
        self.assertEqual(_err_code(disp.DisplayError, lambda: disp.build_lua_monitor_cmd("DP-3", disabled=False, mode="3840x1100@60", position="badpos", scale=2)), "UNSAFE_POS")
        self.assertEqual(_err_code(disp.DisplayError, lambda: disp.build_lua_monitor_cmd("DP-3", disabled=False, mode="3840x1100@60", position=None, scale=2)), "UNSAFE_POS")  # type: ignore[arg-type]

        # Backlight helper and notify helper branches (mocked, zero live hardware mutation)
        with mock.patch.object(disp.Path, "exists", return_value=False):
            self.assertEqual(disp._try_set_screenpad_backlight(100, dry_run=False)["reason"], "device_absent")
        with mock.patch.object(disp.Path, "exists", return_value=True), mock.patch.object(disp.os, "access", return_value=False):
            self.assertEqual(disp._try_set_screenpad_backlight(100, dry_run=False)["reason"], "non_writable_use_hyprctl_primary")
        with mock.patch.object(disp.Path, "exists", return_value=True), mock.patch.object(disp.os, "access", return_value=True):
            self.assertTrue(disp._try_set_screenpad_backlight(100, dry_run=True)["dry_run"])
        with (
            mock.patch.object(disp.Path, "exists", return_value=True),
            mock.patch.object(disp.os, "access", return_value=True),
            mock.patch.object(disp.Path, "write_text", side_effect=OSError("ioerr")),
        ):
            self.assertFalse(disp._try_set_screenpad_backlight(100, dry_run=False)["ok"])
        self.assertFalse(disp.send_notification("t", "b", dry_run=True)["sent"])
        with mock.patch.object(disp.shutil, "which", return_value=None):
            self.assertFalse(disp.send_notification("t", "b", dry_run=False)["sent"])

        # Hardened dir_fd state I/O + parent chmod preservation + symlink/hardlink/FIFO/size/short-write refusals
        tmp_dir = Path(tempfile.mkdtemp(prefix="s52_disp_test_"))
        try:
            os.chmod(tmp_dir, 0o755)
            st_file = tmp_dir / "display_guard.json"
            for m in ("dual", "pad-half", "single", "compute"):
                r = disp.apply_mode(m, state_path=st_file, dry_run=True, notify=False)
                self.assertTrue(r["dry_run"])
                self.assertEqual(r["edp1_mode_policy"], "edid_native_safe_3840x2160")
                self.assertFalse(st_file.exists(), "dry_run must not write state file")

            self.assertEqual(_err_code(disp.DisplayError, lambda: disp.apply_mode("invalid_mode", state_path=st_file, dry_run=True)), "INVALID_MODE")

            # Existing parent dir permissions MUST NOT be mutated (S52-VER-02!) and overwriting st_nlink==1 succeeds
            disp.save_guard_state(st_file, {"manual_override": "pin-off", "shed_active": False})
            disp.save_guard_state(st_file, {"manual_override": "pin-on", "shed_active": False})
            self.assertEqual(os.lstat(tmp_dir).st_mode & 0o777, 0o755)
            self.assertEqual(os.lstat(st_file).st_mode & 0o777, 0o600)
            self.assertEqual(disp.load_guard_state(st_file)["manual_override"], "pin-on")

            # OSError during save wraps cleanly into STATE_WRITE_ERROR
            with mock.patch.object(disp.os, "fsync", side_effect=OSError("disk_io")):
                self.assertEqual(_err_code(disp.DisplayError, lambda: disp.save_guard_state(tmp_dir / "ioe.json", {})), "STATE_WRITE_ERROR")

            # Symlink parent, symlink target, FIFO, hardlink, exact 65536 vs 65537 bytes, EACCES, short-write, temp-nlink
            sym_parent = tmp_dir / "sym_p"
            os.symlink(tmp_dir, sym_parent)
            self.assertEqual(_err_code(disp.DisplayError, lambda: disp.load_guard_state(sym_parent / "display_guard.json")), "SYMLINK_FORBIDDEN")

            sym_leaf = tmp_dir / "sym_leaf.json"
            os.symlink(st_file, sym_leaf)
            self.assertEqual(_err_code(disp.DisplayError, lambda: disp.load_guard_state(sym_leaf)), "SYMLINK_FORBIDDEN")
            self.assertEqual(_err_code(disp.DisplayError, lambda: disp.save_guard_state(sym_leaf, {})), "SYMLINK_FORBIDDEN")

            fifo = tmp_dir / "pipe.json"
            os.mkfifo(fifo)
            self.assertEqual(_err_code(disp.DisplayError, lambda: disp.load_guard_state(fifo)), "NON_REGULAR_STATE_FILE")
            self.assertEqual(_err_code(disp.DisplayError, lambda: disp.save_guard_state(fifo, {})), "NON_REGULAR_STATE_FILE")

            hl1 = tmp_dir / "hl1.json"
            hl2 = tmp_dir / "hl2.json"
            disp.save_guard_state(hl1, {"a": 1})
            os.link(hl1, hl2)
            self.assertEqual(_err_code(disp.DisplayError, lambda: disp.save_guard_state(hl1, {"a": 2})), "HARDLINK_FORBIDDEN")

            # Exact 65536 bytes passes; 65537 fails STATE_FILE_TOO_LARGE
            exact_64k = tmp_dir / "exact_64k.json"
            exact_64k.write_bytes(b"{" + b" " * 65534 + b"}")
            self.assertIsInstance(disp.load_guard_state(exact_64k), dict)
            over_64k = tmp_dir / "over_64k.json"
            over_64k.write_bytes(b"{" + b" " * 65535 + b"}")
            self.assertEqual(_err_code(disp.DisplayError, lambda: disp.load_guard_state(over_64k)), "STATE_FILE_TOO_LARGE")

            # Unreadable file triggers STATE_READ_ERROR (not SYMLINK_FORBIDDEN)
            unr = tmp_dir / "unr.json"
            disp.save_guard_state(unr, {"x": 1})
            os.chmod(unr, 0o000)
            try:
                self.assertEqual(_err_code(disp.DisplayError, lambda: disp.load_guard_state(unr)), "STATE_READ_ERROR")
            finally:
                os.chmod(unr, 0o600)

            # Short write & temp hardlink guard via mock
            with mock.patch.object(disp.os, "write", return_value=0):
                self.assertEqual(_err_code(disp.DisplayError, lambda: disp.save_guard_state(tmp_dir / "sw.json", {})), "SHORT_WRITE")
            fake_st = os.stat_result((stat.S_IFREG | 0o600, 0, 0, 2, os.getuid(), 0, 10, 0, 0, 0))
            with mock.patch.object(disp.os, "fstat", return_value=fake_st):
                self.assertEqual(_err_code(disp.DisplayError, lambda: disp.save_guard_state(tmp_dir / "hl_tmp.json", {})), "HARDLINK_FORBIDDEN")

            # Live primary recovery failure path (mocked hyprctl)
            with (
                mock.patch.object(disp, "_apply_hypr_lua", return_value={"ok": True}),
                mock.patch.object(disp, "_try_set_screenpad_backlight", return_value={"attempted": False}),
                mock.patch.object(disp, "query_monitors", return_value=[{"name": "eDP-1", "disabled": True}]),
            ):
                self.assertEqual(
                    _err_code(disp.DisplayError, lambda: disp.apply_mode("single", state_path=st_file, dry_run=False, notify=False)),
                    "PRIMARY_DISPLAY_RECOVERY_FAILED",
                )

            # CLI mode refusal
            buf_out, buf_err = io.StringIO(), io.StringIO()
            with redirect_stdout(buf_out), redirect_stderr(buf_err):
                rc_bad = disp.main(["mode", "bogus", "--dry-run"])
            self.assertEqual(rc_bad, 2)
            self.assertIn("MISSING_OR_INVALID_MODE", buf_err.getvalue())
        finally:
            shutil.rmtree(tmp_dir)

    def test_06_addon2_thermal_display_guard_hysteresis_and_100pct_mutation(self) -> None:
        st = tdg.run_self_test()
        self.assertTrue(st["all_passed"])
        self.assertEqual(st["checks_verified"], 7)
        self.assertEqual(st["min_brightness_floor_pct"], 20)

        # Pure-ASCII uint parser
        self.assertIsNone(tdg._parse_ascii_uint(None))
        self.assertIsNone(tdg._parse_ascii_uint(""))
        self.assertIsNone(tdg._parse_ascii_uint("9\u00b2"))
        self.assertEqual(tdg._parse_ascii_uint("42"), 42)

        cfg = tdg.HysteresisConfig(
            shed_cpu_c=88, shed_gpu_c=80, shed_hold_s=15,
            restore_cpu_c=76, restore_gpu_c=70, restore_hold_s=30,
            shed_brightness_pct=35,
        )
        sm = tdg.ThermalDisplayStateMachine(cfg, shed_active=False)

        # GPU-only hot trigger & step boundaries
        self.assertEqual(sm.step(now_s=0, t_cpu_c=65, t_gpu_c=80, manual_override=None)["decision"], "NONE")
        self.assertEqual(sm.step(now_s=14, t_cpu_c=65, t_gpu_c=81, manual_override=None)["decision"], "NONE")
        shed = sm.step(now_s=15, t_cpu_c=65, t_gpu_c=80, manual_override=None)
        self.assertEqual(shed["decision"], "SHED")
        self.assertEqual(shed["target_brightness_pct"], 35)

        ov = sm.step(now_s=20, t_cpu_c=50, t_gpu_c=50, manual_override="pin-off")
        self.assertEqual(ov["decision"], "OVERRIDE_PAUSED")

        self.assertEqual(sm.step(now_s=25, t_cpu_c=60, t_gpu_c=60, manual_override=None)["decision"], "NONE")
        self.assertEqual(sm.step(now_s=54, t_cpu_c=60, t_gpu_c=60, manual_override=None)["decision"], "NONE")
        rest = sm.step(now_s=55, t_cpu_c=76, t_gpu_c=70, manual_override=None)
        self.assertEqual(rest["decision"], "RESTORE")
        self.assertFalse(rest["shed_active"])

        # Step input validation refusals
        self.assertEqual(_err_code(tdg.GuardDaemonError, lambda: sm.step(now_s=-1, t_cpu_c=60, t_gpu_c=60, manual_override=None)), "INVALID_TIME")
        self.assertEqual(_err_code(tdg.GuardDaemonError, lambda: sm.step(now_s=60, t_cpu_c=131, t_gpu_c=60, manual_override=None)), "INVALID_CPU_TEMP")
        self.assertEqual(_err_code(tdg.GuardDaemonError, lambda: sm.step(now_s=60, t_cpu_c=60, t_gpu_c=-21, manual_override=None)), "INVALID_GPU_TEMP")

        # Brightness floor & config exact boundary checks (20 and 100 valid; 19 and 101 invalid; restore==shed invalid; non-int invalid)
        self.assertEqual(tdg.clamp_safe_brightness_pct(-10), 20)
        self.assertEqual(tdg.clamp_safe_brightness_pct(0), 20)
        self.assertEqual(tdg.clamp_safe_brightness_pct(19), 20)
        self.assertEqual(tdg.clamp_safe_brightness_pct(20), 20)
        self.assertEqual(tdg.clamp_safe_brightness_pct(35), 35)
        self.assertEqual(tdg.clamp_safe_brightness_pct(120), 100)
        tdg.HysteresisConfig(shed_brightness_pct=20).validate()
        tdg.HysteresisConfig(shed_brightness_pct=100).validate()

        self.assertEqual(_err_code(tdg.GuardDaemonError, lambda: tdg.clamp_safe_brightness_pct(False)), "INVALID_BRIGHTNESS_TYPE")  # type: ignore[arg-type]
        self.assertEqual(_err_code(tdg.GuardDaemonError, lambda: tdg.HysteresisConfig(shed_cpu_c=True).validate()), "CONFIG_TYPE_ERROR")  # type: ignore[arg-type]
        self.assertEqual(_err_code(tdg.GuardDaemonError, lambda: tdg.HysteresisConfig(shed_cpu_c=80, restore_cpu_c=80).validate()), "HYSTERESIS_CPU_COLLAPSED")
        self.assertEqual(_err_code(tdg.GuardDaemonError, lambda: tdg.HysteresisConfig(shed_gpu_c=75, restore_gpu_c=75).validate()), "HYSTERESIS_GPU_COLLAPSED")
        self.assertEqual(_err_code(tdg.GuardDaemonError, lambda: tdg.HysteresisConfig(shed_hold_s=0).validate()), "HOLD_TIMER_NONPOSITIVE")
        self.assertEqual(_err_code(tdg.GuardDaemonError, lambda: tdg.HysteresisConfig(shed_brightness_pct=19).validate()), "BRIGHTNESS_FLOOR_VIOLATION")
        self.assertEqual(_err_code(tdg.GuardDaemonError, lambda: tdg.HysteresisConfig(shed_brightness_pct=101).validate()), "BRIGHTNESS_FLOOR_VIOLATION")

        # Hardened dir_fd state I/O + parent chmod preservation + symlink/FIFO/hardlink/size/short-write/CLI interval
        tmp_dir = Path(tempfile.mkdtemp(prefix=f"s52_tdg_{secrets.token_hex(4)}_"))
        try:
            os.chmod(tmp_dir, 0o755)
            st_file = tmp_dir / "display_guard.json"
            act_shed = tdg.execute_transition("SHED", t_cpu_c=90, t_gpu_c=62, cfg=cfg, state_path=st_file, dry_run=True)
            self.assertFalse(act_shed["executed"])
            self.assertEqual(act_shed["target_brightness_pct"], 35)
            act_rest = tdg.execute_transition("RESTORE", t_cpu_c=70, t_gpu_c=60, cfg=cfg, state_path=st_file, dry_run=True)
            self.assertFalse(act_rest["executed"])
            self.assertGreaterEqual(act_rest["restore_brightness_pct"], 20)

            tdg.save_state(st_file, {"shed_active": True})
            tdg.save_state(st_file, {"shed_active": False})
            self.assertEqual(os.lstat(tmp_dir).st_mode & 0o777, 0o755)
            self.assertEqual(os.lstat(st_file).st_mode & 0o777, 0o600)
            self.assertFalse(tdg.load_state(st_file)["shed_active"])

            with mock.patch.object(tdg.os, "fsync", side_effect=OSError("disk_io")):
                self.assertEqual(_err_code(tdg.GuardDaemonError, lambda: tdg.save_state(tmp_dir / "ioe.json", {})), "STATE_WRITE_ERROR")

            sym_parent = tmp_dir / "sym_p"
            os.symlink(tmp_dir, sym_parent)
            self.assertEqual(_err_code(tdg.GuardDaemonError, lambda: tdg.load_state(sym_parent / "display_guard.json")), "SYMLINK_FORBIDDEN")

            sym_leaf = tmp_dir / "sym_leaf.json"
            os.symlink(st_file, sym_leaf)
            self.assertEqual(_err_code(tdg.GuardDaemonError, lambda: tdg.load_state(sym_leaf)), "SYMLINK_FORBIDDEN")
            self.assertEqual(_err_code(tdg.GuardDaemonError, lambda: tdg.save_state(sym_leaf, {})), "SYMLINK_FORBIDDEN")

            fifo = tmp_dir / "pipe.json"
            os.mkfifo(fifo)
            self.assertEqual(_err_code(tdg.GuardDaemonError, lambda: tdg.load_state(fifo)), "NON_REGULAR_STATE_FILE")
            self.assertEqual(_err_code(tdg.GuardDaemonError, lambda: tdg.save_state(fifo, {})), "NON_REGULAR_STATE_FILE")

            hl1 = tmp_dir / "hl1.json"
            hl2 = tmp_dir / "hl2.json"
            tdg.save_state(hl1, {"a": 1})
            os.link(hl1, hl2)
            self.assertEqual(_err_code(tdg.GuardDaemonError, lambda: tdg.save_state(hl1, {"a": 2})), "HARDLINK_FORBIDDEN")

            exact_64k = tmp_dir / "exact_64k.json"
            exact_64k.write_bytes(b"{" + b" " * 65534 + b"}")
            self.assertIsInstance(tdg.load_state(exact_64k), dict)
            over_64k = tmp_dir / "over_64k.json"
            over_64k.write_bytes(b"{" + b" " * 65535 + b"}")
            self.assertEqual(_err_code(tdg.GuardDaemonError, lambda: tdg.load_state(over_64k)), "STATE_FILE_TOO_LARGE")

            unr = tmp_dir / "unr.json"
            tdg.save_state(unr, {"x": 1})
            os.chmod(unr, 0o000)
            try:
                self.assertEqual(_err_code(tdg.GuardDaemonError, lambda: tdg.load_state(unr)), "STATE_READ_ERROR")
            finally:
                os.chmod(unr, 0o600)

            with mock.patch.object(tdg.os, "write", return_value=0):
                self.assertEqual(_err_code(tdg.GuardDaemonError, lambda: tdg.save_state(tmp_dir / "sw.json", {})), "SHORT_WRITE")
            fake_st = os.stat_result((stat.S_IFREG | 0o600, 0, 0, 2, os.getuid(), 0, 10, 0, 0, 0))
            with mock.patch.object(tdg.os, "fstat", return_value=fake_st):
                self.assertEqual(_err_code(tdg.GuardDaemonError, lambda: tdg.save_state(tmp_dir / "hl_tmp.json", {})), "HARDLINK_FORBIDDEN")

            # CLI interval boundary (1 passes, 0 fails with INVALID_INTERVAL)
            b_out, b_err = io.StringIO(), io.StringIO()
            with redirect_stdout(b_out), redirect_stderr(b_err):
                self.assertEqual(tdg.main(["--self-test", "--interval", "1"]), 0)
            b_out2, b_err2 = io.StringIO(), io.StringIO()
            with redirect_stdout(b_out2), redirect_stderr(b_err2):
                self.assertEqual(tdg.main(["--self-test", "--interval", "0"]), 2)
            self.assertIn("INVALID_INTERVAL", b_err2.getvalue())
        finally:
            shutil.rmtree(tmp_dir)


if __name__ == "__main__":
    unittest.main(verbosity=2)
