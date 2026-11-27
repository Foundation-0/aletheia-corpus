#!/usr/bin/env python3
"""Track S182b2 Stage-1 Verifier Suite: AST Purity, 3x -I Bit-Identity, Fix 1..3 & R5 Negative Controls."""

from __future__ import annotations

import ast
import json
import os
import re
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path
from typing import Any

sys.dont_write_bytecode = True

TRACK_DIR = Path(__file__).resolve().parent
SCRIPT_PATH = TRACK_DIR / "s182b2_gemma4_bos_fix.py"
PREREG_PATH = TRACK_DIR / "PREREG_W22_GEMMA4_BOS_FIX.json"

if str(TRACK_DIR) not in sys.path:
    sys.path.insert(0, str(TRACK_DIR))

os.environ.setdefault("CUDA_VISIBLE_DEVICES", "")

import s182b2_gemma4_bos_fix as s182b2  # noqa: E402


def _check_ast_and_hygiene() -> dict[str, Any]:
    files_to_scan = [SCRIPT_PATH, Path(__file__).resolve(), PREREG_PATH]
    bare_asserts = 0
    unseeded_rng = 0
    crlf_files = 0
    home_leaks = 0
    heavy_top_imports: list[str] = []
    slash = chr(47)
    rx_u = re.compile(slash + "ho" + "me" + slash + r"[A-Za-z0-9._-]+")
    rx_m = re.compile(slash + "Us" + "ers" + slash + r"[A-Za-z0-9._-]+")

    for fp in files_to_scan:
        raw_bytes = fp.read_bytes()
        if b"\r" in raw_bytes:
            crlf_files += 1
        txt = raw_bytes.decode("utf-8")
        if rx_u.search(txt) is not None or rx_m.search(txt) is not None:
            home_leaks += 1
        if fp.suffix == ".py":
            tree = ast.parse(txt, filename=str(fp))
            for node in ast.walk(tree):
                if isinstance(node, ast.Assert):
                    bare_asserts += 1
                if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute):
                    if isinstance(node.func.value, ast.Name) and node.func.value.id == "random":
                        if node.func.attr != "Random":
                            unseeded_rng += 1
            if fp == SCRIPT_PATH:
                top_imports: set[str] = set()
                for stmt in tree.body:
                    if isinstance(stmt, ast.Import):
                        top_imports.update(a.name.split(".")[0] for a in stmt.names)
                    elif isinstance(stmt, ast.ImportFrom) and stmt.module:
                        top_imports.add(stmt.module.split(".")[0])
                bad = sorted({"torch", "transformers", "safetensors", "pyarrow", "numpy"} & top_imports)
                heavy_top_imports.extend(bad)

    for item in TRACK_DIR.rglob("*"):
        if item.is_symlink() or item.name == "__pycache__" or item.suffix in (".pyc", ".pyo"):
            raise RuntimeError(f"Disallowed symlink or bytecode artifact: {item}")

    if bare_asserts != 0 or unseeded_rng != 0 or crlf_files != 0 or home_leaks != 0 or heavy_top_imports:
        raise RuntimeError(
            f"Hygiene failure: bare_asserts={bare_asserts}, unseeded_rng={unseeded_rng}, "
            f"crlf_files={crlf_files}, home_leaks={home_leaks}, heavy_top_imports={heavy_top_imports}"
        )
    return {
        "bare_asserts": 0,
        "unseeded_rng": 0,
        "crlf_files": 0,
        "home_leaks": 0,
        "heavy_top_imports": 0,
    }


def _check_cli_help_guardrail() -> dict[str, Any]:
    env = {**os.environ, "CUDA_VISIBLE_DEVICES": ""}
    proc = subprocess.run(
        [sys.executable, "-I", "-B", str(SCRIPT_PATH), "--help"],
        capture_output=True,
        text=True,
        timeout=30,
        env=env,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"--help failed: {proc.stderr}")
    required_tokens = (
        "host_resource_guard.py",
        "--min-mem-gib 12",
        "--require-gpu-idle",
        "--exec",
    )
    for tok_s in required_tokens:
        if tok_s not in proc.stdout:
            raise RuntimeError(f"Missing required guard token {tok_s!r} in --help output")
    return {"help_guardrail": "PRESENT"}


def _check_3x_isolated_cpu_selftest() -> dict[str, Any]:
    modes = (["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"])
    outputs: list[str] = []
    env = {**os.environ, "CUDA_VISIBLE_DEVICES": ""}
    for flags in modes:
        proc = subprocess.run(
            [sys.executable, *flags, str(SCRIPT_PATH), "--cpu-selftest"],
            capture_output=True,
            text=True,
            timeout=60,
            env=env,
        )
        if proc.returncode != 0:
            raise RuntimeError(f"cpu-selftest failed under {flags}: rc={proc.returncode}\n{proc.stderr}")
        outputs.append(proc.stdout)
    if not (outputs[0] == outputs[1] == outputs[2]):
        raise RuntimeError("3x -I cpu-selftest outputs are NOT bit-identical")
    parsed = json.loads(outputs[0])
    if parsed.get("status") != "PASS":
        raise RuntimeError(f"Unexpected cpu-selftest status: {parsed}")
    return {"modes": 3, "bit_identical": True, "prereg_sha256": parsed["prereg_sha256"]}


def _check_fix1_bos_controls() -> dict[str, Any]:
    class _TokNoBos:
        bos_token_id = 2

        def encode(self, text: str, add_special_tokens: bool = True) -> list[int]:
            return [31, 42, 53]

    class _TokHasBos:
        bos_token_id = 2

        def encode(self, text: str, add_special_tokens: bool = True) -> list[int]:
            return [2, 31, 42, 53]

    class _TokWrongBos:
        bos_token_id = 99

        def encode(self, text: str, add_special_tokens: bool = True) -> list[int]:
            return [99, 31, 42]

    ids_a = s182b2.encode_gemma4_with_bos(_TokNoBos(), "abc")
    ids_b = s182b2.encode_gemma4_with_bos(_TokHasBos(), "abc")
    if ids_a != [2, 31, 42, 53] or ids_b != [2, 31, 42, 53]:
        raise RuntimeError(f"BOS normalization mismatch: {ids_a}, {ids_b}")

    caught_empty = False
    try:
        s182b2.assert_sequence_has_bos([], bos_id=2)
    except ValueError:
        caught_empty = True
    caught_nobos = False
    try:
        s182b2.assert_sequence_has_bos([31, 42, 53], bos_id=2)
    except ValueError:
        caught_nobos = True
    caught_wrong_tok = False
    try:
        s182b2.encode_gemma4_with_bos(_TokWrongBos(), "abc")
    except ValueError:
        caught_wrong_tok = True
    if not (caught_empty and caught_nobos and caught_wrong_tok):
        raise RuntimeError("Negative control failed: invalid BOS sequence did not raise ValueError")

    wins, raw0 = s182b2.tokenize_wt2_windows_with_bos(
        list(range(100, 500)), n_chunks=4, seq_len=32, seed=175003
    )
    if len(wins) != 4 or any(len(w) != 32 or w[0] != 2 for w in wins) or len(raw0) != 32 or raw0[0] == 2:
        raise RuntimeError("WT2 window BOS enforcement check failed")

    return {"bos_fix_controls": "PASS"}


def _check_r5_negative_controls() -> dict[str, Any]:
    # 1. A_16 single-bit corruption must trigger syndrome != 0
    cw0 = list(s182b2.encode_hamming16_from_info11(777))
    if s182b2.check_a16_syndrome_bits_py(cw0) != 0:
        raise RuntimeError("Valid codeword failed syndrome check")
    corrupt = list(cw0)
    corrupt[5] ^= 1
    if s182b2.check_a16_syndrome_bits_py(corrupt) == 0:
        raise RuntimeError("Negative control failed: single-bit flip escaped A_16 syndrome")

    # 2. Countdown verifier must reject dup number, extra number, div-by-zero, code injection
    for bad_txt in (
        "10 + 10 + 10 = 30",
        "10 + 20 = 30",
        "10 / (5 - 5) = 0",
        "__import__('os').system('id')",
        "10 + 5 = 15",
    ):
        ok, _ = s182b2.verify_countdown_completion(bad_txt, [10, 5, 2, 7], 30)
        if ok:
            raise RuntimeError(f"Negative control failed: accepted invalid completion {bad_txt!r}")

    # 3. GSM8K annotation verifier catches corrupted arithmetic
    n_tot, n_ok = s182b2.gsm8k_verify_annotations("Step <<12+8=25>>25\n#### 25")
    if n_tot != 1 or n_ok != 0:
        raise RuntimeError(f"Negative control failed: corrupted GSM8K annotation yielded {n_ok}/{n_tot}")
    ok_g, _ = s182b2.verify_gsm8k_completion("#### 999", Fraction(42, 1))
    if ok_g:
        raise RuntimeError("Negative control failed: wrong GSM8K number accepted")

    # 4. KL cap refusal & OOD clamp action vs record-only
    fit_bad = s182b2.mixed_maxrl_fitness_py(
        delta_nll_cd=-1.0, delta_nll_gsm=-1.0, maxrl_surrogate_cd=1.0, maxrl_surrogate_gsm=1.0, kl_cd=0.20, kl_gsm=0.20
    )
    if fit_bad > -1e5:
        raise RuntimeError("Negative control failed: KL > trust cap was not rejected")
    d_rec, _ = s182b2.ood_clamp_decision(
        step_idx=2, base_wt2_val=2.0, cur_wt2_val=2.5, best_cd_cal=0.5, cur_cd_cal=0.9, best_gsm_cal=0.5, cur_gsm_cal=0.9
    )
    d_act_wt2, _ = s182b2.ood_clamp_decision(
        step_idx=3, base_wt2_val=2.0, cur_wt2_val=2.11, best_cd_cal=0.5, cur_cd_cal=0.5, best_gsm_cal=0.5, cur_gsm_cal=0.5
    )
    d_act_gsm, _ = s182b2.ood_clamp_decision(
        step_idx=3, base_wt2_val=2.0, cur_wt2_val=2.0, best_cd_cal=0.5, cur_cd_cal=0.5, best_gsm_cal=0.5, cur_gsm_cal=0.503
    )
    if d_rec != "KEEP_UNCLAMPED" or d_act_wt2 != "ROLLBACK_OOD_CLAMP" or d_act_gsm != "ROLLBACK_OOD_CLAMP":
        raise RuntimeError("Negative control failed: OOD clamp decision table error")

    # 5. Kill-Gate evaluator R5 negative controls (covering Fix 1 BOS, Fix 2 1x-only, Fix 3 <5.8GiB & <=600s)
    prereg = s182b2.read_json_nofollow(PREREG_PATH)
    base_qc = {
        "G0_Base_A16": {
            "wt2_test_nll": 4.70,
            "cd_test_gt_nll": 0.60,
            "gsm8k_ood_gold_nll": 0.70,
            "global_fro_mse": 1e-5,
            "secded_errors": 0,
            "oob_groups": 0,
            "peak_vram_mib": 2916.0,
        },
        "G0_RTN45_q11": {"wt2_test_nll": 4.85, "cd_test_gt_nll": 0.65, "global_fro_mse": 2e-5},
        "G0_RTN45_q09": {"wt2_test_nll": 5.10, "cd_test_gt_nll": 0.70, "global_fro_mse": 4e-5},
    }
    base_bos = {
        "bos_token_id": 2,
        "bos_enforced_all_inputs": True,
        "wt2_test_chunk0_no_bos_nll": 11.31,
        "wt2_test_chunk0_with_bos_nll": 4.69,
        "wt2_test_chunk0_bos_nll_delta": -6.62,
    }
    base_hb = {
        "n_perts_per_trial": 8,
        "hoist_mode": "1x_exact_only",
        "mode3_2x_dropped": True,
        "max_abs_err_1x": 0.0,
        "max_abs_err_1x_perturbed": 0.0,
        "ab_ba_median_speedup_x": 1.568,
    }

    def _mk_runs(cd_vals: list[float], wt2_val: float = 4.72, gsm_val: float = 0.701, sidecar: int = 0) -> list[dict[str, Any]]:
        return [
            {
                "cd_test_gt_nll": cv,
                "cd_test_pass_rate": 0.25,
                "wt2_test_nll": wt2_val,
                "gsm8k_ood_gold_nll": gsm_val,
                "cal_selected_gsm8k_ood_gold_nll": gsm_val,
                "sidecar_bytes": sidecar,
            }
            for cv in cd_vals
        ]

    base_arms = {
        "G1_Naive_L10_27": _mk_runs([0.59, 0.59, 0.59]),
        "G2_Valley_L16_33_QO": _mk_runs([0.52, 0.52, 0.52]),
        "G3_Sanctuary_Auto_QO_Down_PLE": _mk_runs([0.48, 0.48, 0.48]),
    }
    base_boot = {
        "g2_vs_g0_cd_nll": {"ci95_lo": 0.05},
        "g3_vs_g0_cd_nll": {"ci95_lo": 0.08},
    }
    base_gov = {
        "backprop_bytes": 0,
        "sidecar_bytes": 0,
        "total_secded_errors": 0,
        "total_oob_groups": 0,
        "overall_peak_allocated_mib": 5120.0,
        "overall_peak_reserved_mib": 5600.0,
        "overall_peak_vram_mib": 5600.0,
        "gpu_wall_clock_s": 680.0,
        "weights_stored_in_expedition": 0,
        "no_claude_on_rl_or_inference": True,
        "staging_reload_max_diff": 0.0,
        "staging_secded_errors": 0,
        "upload_authorized": False,
    }
    ev_pass = s182b2.evaluate_stage1_kill_gates(
        prereg=prereg,
        quant_comp=base_qc,
        bos_sanity=base_bos,
        hoist_bench=base_hb,
        arm_seed_metrics=base_arms,
        arm_bootstrap=base_boot,
        governance=base_gov,
    )
    if ev_pass["overall_stage1_verdict"] != "PROMOTE_TO_STAGE2" or ev_pass["winning_deep_arm"] != "G3_Sanctuary_Auto_QO_Down_PLE":
        raise RuntimeError(f"Expected synthetic PASS, got {ev_pass}")

    # Inject single-gate failures across KG-GD1..GD3:
    qc_bad = json.loads(json.dumps(base_qc))
    qc_bad["G0_RTN45_q11"]["wt2_test_nll"] = 4.65
    if s182b2.evaluate_stage1_kill_gates(
        prereg=prereg, quant_comp=qc_bad, bos_sanity=base_bos, hoist_bench=base_hb, arm_seed_metrics=base_arms, arm_bootstrap=base_boot, governance=base_gov
    )["KG-GD1"]["verdict"] != "KILL_FALSIFIED":
        raise RuntimeError("Negative control failed: KG-GD1 allowed RTN-q11 beating A_16")

    bos_bad = dict(base_bos, wt2_test_chunk0_with_bos_nll=10.50)
    if s182b2.evaluate_stage1_kill_gates(
        prereg=prereg, quant_comp=base_qc, bos_sanity=bos_bad, hoist_bench=base_hb, arm_seed_metrics=base_arms, arm_bootstrap=base_boot, governance=base_gov
    )["KG-GD1"]["verdict"] != "KILL_FALSIFIED":
        raise RuntimeError("Negative control failed: KG-GD1 allowed unrestored BOS chunk0")

    for hb_mut in (
        dict(base_hb, max_abs_err_1x=2e-5),
        dict(base_hb, max_abs_err_1x_perturbed=2e-5),
        dict(base_hb, mode3_2x_dropped=False),
        dict(base_hb, ab_ba_median_speedup_x=1.45),
    ):
        if s182b2.evaluate_stage1_kill_gates(
            prereg=prereg, quant_comp=base_qc, bos_sanity=base_bos, hoist_bench=hb_mut, arm_seed_metrics=base_arms, arm_bootstrap=base_boot, governance=base_gov
        )["KG-GD2"]["verdict"] != "KILL_FALSIFIED":
            raise RuntimeError(f"Negative control failed: KG-GD2 passed with {hb_mut}")

    arms_bad_g1 = dict(base_arms, G2_Valley_L16_33_QO=_mk_runs([0.52, 0.52, 0.60]), G3_Sanctuary_Auto_QO_Down_PLE=_mk_runs([0.48, 0.48, 0.595]))
    if s182b2.evaluate_stage1_kill_gates(
        prereg=prereg, quant_comp=base_qc, bos_sanity=base_bos, hoist_bench=base_hb, arm_seed_metrics=arms_bad_g1, arm_bootstrap=base_boot, governance=base_gov
    )["KG-GD3"]["verdict"] != "KILL_FALSIFIED":
        raise RuntimeError("Negative control failed: KG-GD3 passed despite losing to G1 on seed 3")

    arms_bad_gsm = dict(base_arms, G2_Valley_L16_33_QO=_mk_runs([0.52, 0.52, 0.52], gsm_val=0.710), G3_Sanctuary_Auto_QO_Down_PLE=_mk_runs([0.48, 0.48, 0.48], gsm_val=0.706))
    if s182b2.evaluate_stage1_kill_gates(
        prereg=prereg, quant_comp=base_qc, bos_sanity=base_bos, hoist_bench=base_hb, arm_seed_metrics=arms_bad_gsm, arm_bootstrap=base_boot, governance=base_gov
    )["KG-GD3"]["verdict"] != "KILL_FALSIFIED":
        raise RuntimeError("Negative control failed: KG-GD3 passed despite >0.005 GSM8K drift")

    for gov_mut in (
        dict(base_gov, overall_peak_allocated_mib=6050.0),
        dict(base_gov, overall_peak_reserved_mib=6700.0),
        dict(base_gov, gpu_wall_clock_s=910.0),
        dict(base_gov, upload_authorized=True),
    ):
        if s182b2.evaluate_stage1_kill_gates(
            prereg=prereg, quant_comp=base_qc, bos_sanity=base_bos, hoist_bench=base_hb, arm_seed_metrics=base_arms, arm_bootstrap=base_boot, governance=gov_mut
        )["KG-GD3"]["verdict"] != "KILL_FALSIFIED":
            raise RuntimeError(f"Negative control failed: KG-GD3 passed with {gov_mut}")

    # 6. Strict JSON / symlink / preflight R5 negative controls
    with tempfile.TemporaryDirectory() as td:
        td_p = Path(td)
        real_f = td_p / "real.json"
        real_f.write_text('{"x": 1}\n', encoding="utf-8")
        sym_f = td_p / "sym.json"
        os.symlink(real_f, sym_f)
        caught_sym = False
        try:
            s182b2.read_json_nofollow(sym_f)
        except RuntimeError:
            caught_sym = True
        dup_f = td_p / "dup.json"
        dup_f.write_text('{"a": 1, "a": 2}\n', encoding="utf-8")
        caught_dup = False
        try:
            s182b2.read_json_nofollow(dup_f)
        except ValueError:
            caught_dup = True
        nan_f = td_p / "nan.json"
        nan_f.write_text('{"a": NaN}\n', encoding="utf-8")
        caught_nan = False
        try:
            s182b2.read_json_nofollow(nan_f)
        except ValueError:
            caught_nan = True
        if not (caught_sym and caught_dup and caught_nan):
            raise RuntimeError("Negative control failed: symlink/dup-key/NaN read succeeded")

        # Preflight low-memory refusal
        mem_low = td_p / "mem_low"
        mem_low.write_text("MemTotal: 32535272 kB\nMemAvailable: 4194304 kB\n", encoding="utf-8")
        lock_tmp = td_p / "heavy.lock"
        caught_mem = False
        try:
            s182b2.enforce_heavy_resource_preflight(
                require_gpu_idle=False, min_mem_gib=12.0, meminfo_path=mem_low, lock_path=lock_tmp
            )
        except RuntimeError:
            caught_mem = True
        if not caught_mem:
            raise RuntimeError("Negative control failed: low host memory did not fail preflight")

    return {"negative_controls": "ALL_7_GROUPS_REFUSED_CLEANLY"}


def main() -> int:
    hygiene = _check_ast_and_hygiene()
    cli_guard = _check_cli_help_guardrail()
    cpu_3x = _check_3x_isolated_cpu_selftest()
    bos_ctrl = _check_fix1_bos_controls()
    neg = _check_r5_negative_controls()
    out = {
        "schema": "aletheia.s182b2.stage1_test.v1",
        "hygiene": hygiene,
        "cli_guardrail": cli_guard,
        "cpu_selftest_3x_I": cpu_3x,
        "fix1_bos_controls": bos_ctrl,
        "r5_negative_controls": neg,
        "status": "PASS",
    }
    sys.stdout.write(json.dumps(out, indent=2, sort_keys=True, allow_nan=False) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
