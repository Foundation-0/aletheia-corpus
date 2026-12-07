#!/usr/bin/env python3
"""Track S182b4 Stage-1 Verifier Suite: AST Purity, 3x -I Bit-Identity, Calm-Valve Pin, BOS & R5 Controls."""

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
SCRIPT_PATH = TRACK_DIR / "s182b4_gemma4_forma_final.py"
PREREG_PATH = TRACK_DIR / "PREREG_W22_GEMMA4_FORMA_FINAL.json"

if str(TRACK_DIR) not in sys.path:
    sys.path.insert(0, str(TRACK_DIR))

os.environ.setdefault("CUDA_VISIBLE_DEVICES", "")

import s182b4_gemma4_forma_final as s182b4  # noqa: E402


def _check_ast_and_hygiene() -> dict[str, Any]:
    files_to_scan = [SCRIPT_PATH, Path(__file__).resolve(), PREREG_PATH]
    bare_asserts = 0
    unseeded_rng = 0
    crlf_files = 0
    home_leaks = 0
    heavy_top_imports: list[str] = []
    unbound_lazy_names: list[str] = []
    lazy_names = {
        "torch",
        "nn",
        "F",
        "safe_open",
        "load_file",
        "save_file",
        "AutoTokenizer",
        "Gemma4TextConfig",
        "Gemma4TextModel",
        "Gemma4TextRotaryEmbedding",
        "KVSharingDict",
        "create_causal_mask",
        "create_sliding_window_causal_mask",
        "DynamicCache",
        "pq",
    }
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

                for fn in [n for n in tree.body if isinstance(n, ast.FunctionDef)]:
                    bound_local = {a.arg for a in fn.args.posonlyargs + fn.args.args + fn.args.kwonlyargs}
                    for sub in ast.walk(fn):
                        if isinstance(sub, ast.Import):
                            for al in sub.names:
                                bound_local.add(al.asname or al.name.split(".")[0])
                        elif isinstance(sub, ast.ImportFrom):
                            for al in sub.names:
                                bound_local.add(al.asname or al.name)
                        elif isinstance(sub, ast.Assign):
                            for tgt in sub.targets:
                                if isinstance(tgt, ast.Name):
                                    bound_local.add(tgt.id)
                        elif isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Store):
                            bound_local.add(sub.id)
                    for sub in ast.walk(fn):
                        if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Load) and sub.id in lazy_names:
                            if sub.id not in bound_local:
                                unbound_lazy_names.append(f"{fn.name}:{sub.id}")

    for item in TRACK_DIR.rglob("*"):
        if item.is_symlink() or item.name == "__pycache__" or item.suffix in (".pyc", ".pyo"):
            raise RuntimeError(f"Disallowed symlink or bytecode artifact: {item}")

    if (
        bare_asserts != 0
        or unseeded_rng != 0
        or crlf_files != 0
        or home_leaks != 0
        or heavy_top_imports
        or unbound_lazy_names
    ):
        raise RuntimeError(
            f"Hygiene failure: bare_asserts={bare_asserts}, unseeded_rng={unseeded_rng}, "
            f"crlf_files={crlf_files}, home_leaks={home_leaks}, heavy_top_imports={heavy_top_imports}, "
            f"unbound_lazy_names={unbound_lazy_names}"
        )
    return {
        "bare_asserts": 0,
        "unseeded_rng": 0,
        "crlf_files": 0,
        "home_leaks": 0,
        "heavy_top_imports": 0,
        "unbound_lazy_names": 0,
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
        "--micro-budget-check",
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


def _check_arm_geometry_and_bos_controls() -> dict[str, Any]:
    if abs(s182b4.SIGMA_VALVE - 0.0005) > 1e-12:
        raise RuntimeError(f"Unexpected SIGMA_VALVE={s182b4.SIGMA_VALVE} != 0.0005")
    if abs(s182b4.MAX_WALL_S - 600.0) > 1e-12:
        raise RuntimeError(f"Unexpected MAX_WALL_S={s182b4.MAX_WALL_S} != 600.0")

    h1_paths = s182b4.arm_expected_linear_paths("H1_L10_27_Anchor")
    h2_paths = s182b4.arm_expected_linear_paths("H2_KVHub_Sanctuary_CalmValves")
    h1_lora, h1_valve = s182b4.compute_arm_subspace_dim_py("H1_L10_27_Anchor")
    h2_lora, h2_valve = s182b4.compute_arm_subspace_dim_py("H2_KVHub_Sanctuary_CalmValves")
    if len(h1_paths) != 46 or h1_lora != 638976 or h1_valve != 0:
        raise RuntimeError(f"Unexpected H1 dims: {len(h1_paths)}, {h1_lora}, {h1_valve}")
    if len(h2_paths) != 47 or h2_lora != 572416 or h2_valve != 107534:
        raise RuntimeError(f"Unexpected H2 dims: {len(h2_paths)}, {h2_lora}, {h2_valve}")
    if any("down_proj" in p for p in h2_paths):
        raise RuntimeError("H2 unexpectedly includes down_proj")
    for mid_li in range(15, 25):
        if any(f"layers.{mid_li}." in p for p in h2_paths):
            raise RuntimeError(f"H2 unexpectedly includes mid-cliff layer {mid_li}")
    for li in range(10):
        if any(f"layers.{li}." in p for p in h1_paths + h2_paths):
            raise RuntimeError(f"Hoisted prefix layer {li} leaked into arm targets")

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

    ids_a = s182b4.encode_gemma4_with_bos(_TokNoBos(), "abc")
    ids_b = s182b4.encode_gemma4_with_bos(_TokHasBos(), "abc")
    if ids_a != [2, 31, 42, 53] or ids_b != [2, 31, 42, 53]:
        raise RuntimeError(f"BOS normalization mismatch: {ids_a}, {ids_b}")

    caught_empty = False
    try:
        s182b4.assert_sequence_has_bos([], bos_id=2)
    except ValueError:
        caught_empty = True
    caught_nobos = False
    try:
        s182b4.assert_sequence_has_bos([31, 42, 53], bos_id=2)
    except ValueError:
        caught_nobos = True
    caught_wrong_tok = False
    try:
        s182b4.encode_gemma4_with_bos(_TokWrongBos(), "abc")
    except ValueError:
        caught_wrong_tok = True
    if not (caught_empty and caught_nobos and caught_wrong_tok):
        raise RuntimeError("Negative control failed: invalid BOS sequence did not raise ValueError")

    wins, raw0 = s182b4.tokenize_wt2_windows_with_bos(
        list(range(100, 500)), n_chunks=4, seq_len=32, seed=175003
    )
    if len(wins) != 4 or any(len(w) != 32 or w[0] != 2 for w in wins) or len(raw0) != 32 or raw0[0] == 2:
        raise RuntimeError("WT2 window BOS enforcement check failed")

    return {"arm_geometry_and_bos": "PASS"}


def _check_r5_negative_controls() -> dict[str, Any]:
    cw0 = list(s182b4.encode_hamming16_from_info11(777))
    if s182b4.check_a16_syndrome_bits_py(cw0) != 0:
        raise RuntimeError("Valid codeword failed syndrome check")
    corrupt = list(cw0)
    corrupt[5] ^= 1
    if s182b4.check_a16_syndrome_bits_py(corrupt) == 0:
        raise RuntimeError("Negative control failed: single-bit flip escaped A_16 syndrome")

    for bad_txt in (
        "10 + 10 + 10 = 30",
        "10 + 20 = 30",
        "10 / (5 - 5) = 0",
        "__import__('os').system('id')",
        "10 + 5 = 15",
    ):
        ok, _ = s182b4.verify_countdown_completion(bad_txt, [10, 5, 2, 7], 30)
        if ok:
            raise RuntimeError(f"Negative control failed: accepted invalid completion {bad_txt!r}")

    n_tot, n_ok = s182b4.gsm8k_verify_annotations("Step <<12+8=25>>25\n#### 25")
    if n_tot != 1 or n_ok != 0:
        raise RuntimeError(f"Negative control failed: corrupted GSM8K annotation yielded {n_ok}/{n_tot}")
    ok_g, _ = s182b4.verify_gsm8k_completion("#### 999", Fraction(42, 1))
    if ok_g:
        raise RuntimeError("Negative control failed: wrong GSM8K number accepted")

    fit_bad = s182b4.mixed_maxrl_fitness_py(
        delta_nll_cd=-1.0, delta_nll_gsm=-1.0, maxrl_surrogate_cd=1.0, maxrl_surrogate_gsm=1.0, kl_cd=0.60, kl_gsm=0.60
    )
    if fit_bad > -1e5:
        raise RuntimeError("Negative control failed: KL > trust cap was not rejected")
    fit_mid_kl = s182b4.mixed_maxrl_fitness_py(
        delta_nll_cd=-0.10, delta_nll_gsm=-0.05, maxrl_surrogate_cd=0.20, maxrl_surrogate_gsm=0.10, kl_cd=0.25, kl_gsm=0.25
    )
    if fit_mid_kl <= -1.0:
        raise RuntimeError(f"Smooth KL regime unexpectedly collapsed at kl=0.25: {fit_mid_kl}")

    d_rec, _ = s182b4.ood_clamp_decision(
        step_idx=2, base_wt2_val=2.0, cur_wt2_val=2.5, best_cd_cal=0.5, cur_cd_cal=0.9, base_gsm_cal=0.5, cur_gsm_cal=0.9
    )
    d_act_wt2, _ = s182b4.ood_clamp_decision(
        step_idx=4, base_wt2_val=2.0, cur_wt2_val=2.11, best_cd_cal=0.5, cur_cd_cal=0.5, base_gsm_cal=0.5, cur_gsm_cal=0.5
    )
    d_act_gsm, _ = s182b4.ood_clamp_decision(
        step_idx=4, base_wt2_val=2.0, cur_wt2_val=2.0, best_cd_cal=0.5, cur_cd_cal=0.5, base_gsm_cal=0.5, cur_gsm_cal=0.504
    )
    if d_rec != "KEEP_UNCLAMPED" or d_act_wt2 != "ROLLBACK_OOD_CLAMP" or d_act_gsm != "ROLLBACK_OOD_CLAMP":
        raise RuntimeError("Negative control failed: OOD clamp decision table error")

    prereg = s182b4.read_json_nofollow(PREREG_PATH)
    base_h0 = {
        "wt2_test_nll": 5.1168,
        "cd_test_gt_nll": 1.3979,
        "cd_test_pass_rate": 0.1094,
        "gsm8k_ood_gold_nll": 1.8465,
        "global_fro_mse": 2.74e-6,
        "secded_errors": 0,
        "oob_groups": 0,
        "peak_vram_mib": 2932.0,
    }
    base_bos = {
        "bos_token_id": 2,
        "bos_enforced_all_inputs": True,
        "wt2_test_chunk0_no_bos_nll": 11.10,
        "wt2_test_chunk0_with_bos_nll": 4.65,
        "wt2_test_chunk0_bos_nll_delta": -6.45,
    }
    base_hb = {
        "n_perts_per_trial": 6,
        "prefix_layers": 10,
        "skip_fraction": 0.2857,
        "hoist_mode": "1x_exact_only",
        "mode3_2x_dropped": True,
        "max_abs_err_1x": 0.0,
        "max_abs_err_1x_perturbed": 0.0,
        "ab_ba_median_speedup_x": 1.24,
    }

    def _mk_runs(cd_vals: list[float], pass_val: float, wt2_val: float, gsm_val: float, sidecar: int = 0) -> list[dict[str, Any]]:
        return [
            {
                "cd_test_gt_nll": cv,
                "cd_test_pass_rate": pass_val,
                "wt2_test_nll": wt2_val,
                "gsm8k_ood_gold_nll": gsm_val,
                "cal_selected_gsm8k_ood_gold_nll": gsm_val,
                "sidecar_bytes": sidecar,
            }
            for cv in cd_vals
        ]

    base_arms = {
        "H1_L10_27_Anchor": _mk_runs([1.241, 1.278, 1.241], 0.1198, 5.039, 1.735),
        "H2_KVHub_Sanctuary_CalmValves": _mk_runs([1.20, 1.18, 1.21], 0.1640, 5.1050, 1.7700),
    }
    base_boot = {
        "h1_vs_h0_cd_nll": {"ci95_lo": 0.12},
        "h2_vs_h0_cd_nll": {"ci95_lo": 0.15},
        "h2_vs_h1_cd_nll": {"ci95_lo": 0.03},
    }
    base_gov = {
        "backprop_bytes": 0,
        "sidecar_bytes": 0,
        "total_secded_errors": 0,
        "total_oob_groups": 0,
        "overall_peak_allocated_mib": 4950.0,
        "overall_peak_reserved_mib": 5300.0,
        "overall_peak_vram_mib": 5300.0,
        "gpu_wall_clock_s": 420.0,
        "weights_stored_in_expedition": 0,
        "no_claude_on_rl_or_inference": True,
        "staging_reload_max_diff": 0.0,
        "staging_secded_errors": 0,
        "upload_authorized": False,
        "teardown_allocated_bytes": 0,
        "h0_s182b3_max_diff": 0.0,
    }
    ev_pass = s182b4.evaluate_stage1_kill_gates(
        prereg=prereg,
        h0_metrics=base_h0,
        bos_sanity=base_bos,
        hoist_bench=base_hb,
        arm_seed_metrics=base_arms,
        arm_bootstrap=base_boot,
        governance=base_gov,
    )
    if ev_pass["overall_stage1_verdict"] != "PROMOTE_TO_STAGE2" or ev_pass["winning_arm"] != "H2_KVHub_Sanctuary_CalmValves":
        raise RuntimeError(f"Expected synthetic PASS, got {ev_pass}")

    # Inject single-gate failures across KG-KS1..KS3
    for h0_mut in (dict(base_h0, secded_errors=1), dict(base_h0, wt2_test_nll=6.50)):
        if s182b4.evaluate_stage1_kill_gates(
            prereg=prereg, h0_metrics=h0_mut, bos_sanity=base_bos, hoist_bench=base_hb, arm_seed_metrics=base_arms, arm_bootstrap=base_boot, governance=base_gov
        )["KG-KS1"]["verdict"] != "KILL_FALSIFIED":
            raise RuntimeError(f"Negative control failed: KG-KS1 passed with {h0_mut}")

    if s182b4.evaluate_stage1_kill_gates(
        prereg=prereg,
        h0_metrics=base_h0,
        bos_sanity=base_bos,
        hoist_bench=base_hb,
        arm_seed_metrics=base_arms,
        arm_bootstrap=base_boot,
        governance=dict(base_gov, h0_s182b3_max_diff=5e-4),
    )["KG-KS1"]["verdict"] != "KILL_FALSIFIED":
        raise RuntimeError("Negative control failed: KG-KS1 accepted diverged H0 vs S182b3 anchor")

    bos_bad = dict(base_bos, wt2_test_chunk0_with_bos_nll=10.50)
    if s182b4.evaluate_stage1_kill_gates(
        prereg=prereg, h0_metrics=base_h0, bos_sanity=bos_bad, hoist_bench=base_hb, arm_seed_metrics=base_arms, arm_bootstrap=base_boot, governance=base_gov
    )["KG-KS1"]["verdict"] != "KILL_FALSIFIED":
        raise RuntimeError("Negative control failed: KG-KS1 allowed unrestored BOS chunk0")

    for hb_mut in (
        dict(base_hb, prefix_layers=16),
        dict(base_hb, max_abs_err_1x=2e-5),
        dict(base_hb, max_abs_err_1x_perturbed=2e-5),
        dict(base_hb, mode3_2x_dropped=False),
        dict(base_hb, ab_ba_median_speedup_x=1.05),
    ):
        if s182b4.evaluate_stage1_kill_gates(
            prereg=prereg, h0_metrics=base_h0, bos_sanity=base_bos, hoist_bench=hb_mut, arm_seed_metrics=base_arms, arm_bootstrap=base_boot, governance=base_gov
        )["KG-KS2"]["verdict"] != "KILL_FALSIFIED":
            raise RuntimeError(f"Negative control failed: KG-KS2 passed with {hb_mut}")

    for bad_h2 in (
        _mk_runs([1.20, 1.18, 1.30], 0.1640, 5.1050, 1.7700),  # loses to H1 on seed 3
        _mk_runs([1.27, 1.29, 1.29], 0.1640, 5.1050, 1.7700),  # mean CD >= 1.28
        _mk_runs([1.20, 1.18, 1.21], 0.1400, 5.1050, 1.7700),  # Pass@1 < 15%
        _mk_runs([1.20, 1.18, 1.21], 0.1640, 5.1050, 1.8000),  # GSM drift > -0.06
        _mk_runs([1.20, 1.18, 1.21], 0.1640, 5.1200, 1.7700),  # WT2 mean drift > 0.00
    ):
        arms_mut = dict(base_arms, H2_KVHub_Sanctuary_CalmValves=bad_h2)
        if s182b4.evaluate_stage1_kill_gates(
            prereg=prereg, h0_metrics=base_h0, bos_sanity=base_bos, hoist_bench=base_hb, arm_seed_metrics=arms_mut, arm_bootstrap=base_boot, governance=base_gov
        )["KG-KS3"]["verdict"] != "KILL_FALSIFIED":
            raise RuntimeError("Negative control failed: KG-KS3 passed despite target failure")

    for gov_mut in (
        dict(base_gov, overall_peak_allocated_mib=6050.0),
        dict(base_gov, overall_peak_reserved_mib=6200.0),
        dict(base_gov, gpu_wall_clock_s=605.0),
        dict(base_gov, upload_authorized=True),
        dict(base_gov, teardown_allocated_bytes=1024),
    ):
        if s182b4.evaluate_stage1_kill_gates(
            prereg=prereg, h0_metrics=base_h0, bos_sanity=base_bos, hoist_bench=base_hb, arm_seed_metrics=base_arms, arm_bootstrap=base_boot, governance=gov_mut
        )["KG-KS3"]["verdict"] != "KILL_FALSIFIED":
            raise RuntimeError(f"Negative control failed: KG-KS3 passed with {gov_mut}")

    with tempfile.TemporaryDirectory() as td:
        td_p = Path(td)
        real_f = td_p / "real.json"
        real_f.write_text('{"x": 1}\n', encoding="utf-8")
        sym_f = td_p / "sym.json"
        os.symlink(real_f, sym_f)
        caught_sym = False
        try:
            s182b4.read_json_nofollow(sym_f)
        except RuntimeError:
            caught_sym = True
        dup_f = td_p / "dup.json"
        dup_f.write_text('{"a": 1, "a": 2}\n', encoding="utf-8")
        caught_dup = False
        try:
            s182b4.read_json_nofollow(dup_f)
        except ValueError:
            caught_dup = True
        nan_f = td_p / "nan.json"
        nan_f.write_text('{"a": NaN}\n', encoding="utf-8")
        caught_nan = False
        try:
            s182b4.read_json_nofollow(nan_f)
        except ValueError:
            caught_nan = True
        if not (caught_sym and caught_dup and caught_nan):
            raise RuntimeError("Negative control failed: symlink/dup-key/NaN read succeeded")

        bad_prereg = json.loads(json.dumps(prereg))
        bad_prereg["es_protocol"]["sigma_valve"] = 0.003
        bad_prereg_f = td_p / "bad_prereg.json"
        bad_prereg_f.write_text(json.dumps(bad_prereg), encoding="utf-8")
        caught_sigma = False
        try:
            s182b4.verify_prereg_and_anchors(bad_prereg_f, verify_large_safetensors=False)
        except ValueError:
            caught_sigma = True
        if not caught_sigma:
            raise RuntimeError("Negative control failed: tampered sigma_valve=0.003 passed verify_prereg_and_anchors")

        mem_low = td_p / "mem_low"
        mem_low.write_text("MemTotal: 32535272 kB\nMemAvailable: 4194304 kB\n", encoding="utf-8")
        lock_tmp = td_p / "heavy.lock"
        caught_mem = False
        try:
            s182b4.enforce_heavy_resource_preflight(
                require_gpu_idle=False, min_mem_gib=12.0, meminfo_path=mem_low, lock_path=lock_tmp
            )
        except RuntimeError:
            caught_mem = True
        if not caught_mem:
            raise RuntimeError("Negative control failed: low host memory did not fail preflight")

        tamper_v = td_p / "tamper_verdict.json"
        tamper_v.write_text(
            json.dumps(
                {
                    "prereg_id": s182b4.PREREG_ID,
                    "prereg_sha256": "0" * 64,
                    "bos_sanity_check": base_bos,
                }
            ),
            encoding="utf-8",
        )
        caught_tamper = False
        try:
            s182b4.check_verdict_file(tamper_v, PREREG_PATH)
        except ValueError:
            caught_tamper = True
        if not caught_tamper:
            raise RuntimeError("Negative control failed: tampered verdict prereg hash was accepted")

    return {"negative_controls": "ALL_9_GROUPS_REFUSED_CLEANLY"}


def main() -> int:
    hygiene = _check_ast_and_hygiene()
    cli_guard = _check_cli_help_guardrail()
    cpu_3x = _check_3x_isolated_cpu_selftest()
    geom_bos = _check_arm_geometry_and_bos_controls()
    neg = _check_r5_negative_controls()
    out = {
        "schema": "aletheia.s182b4.stage1_test.v1",
        "hygiene": hygiene,
        "cli_guardrail": cli_guard,
        "cpu_selftest_3x_I": cpu_3x,
        "arm_geometry_and_bos": geom_bos,
        "r5_negative_controls": neg,
        "status": "PASS",
    }
    sys.stdout.write(json.dumps(out, indent=2, sort_keys=True, allow_nan=False) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
