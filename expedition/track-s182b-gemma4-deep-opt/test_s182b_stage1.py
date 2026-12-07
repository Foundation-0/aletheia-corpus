#!/usr/bin/env python3
"""Track S182b Stage-1 Verifier Suite: AST Purity, 3x -I Bit-Identity, & R5 Negative Controls."""

from __future__ import annotations

import ast
import json
import os
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path
from typing import Any

TRACK_DIR = Path(__file__).resolve().parent
SCRIPT_PATH = TRACK_DIR / "s182b_gemma4_deep_opt.py"
PREREG_PATH = TRACK_DIR / "PREREG_W22_GEMMA4_DEEP_OPT.json"

if str(TRACK_DIR) not in sys.path:
    sys.path.insert(0, str(TRACK_DIR))

import s182b_gemma4_deep_opt as s182b  # noqa: E402


def _check_ast_and_hygiene() -> dict[str, Any]:
    files_to_scan = [SCRIPT_PATH, Path(__file__).resolve(), PREREG_PATH]
    bare_asserts = 0
    unseeded_rng = 0
    crlf_files = 0
    home_leaks = 0
    home_str = str(Path.home())

    for fp in files_to_scan:
        raw_bytes = fp.read_bytes()
        if b"\r\n" in raw_bytes:
            crlf_files += 1
        txt = raw_bytes.decode("utf-8")
        if home_str in txt:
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

    if bare_asserts != 0 or unseeded_rng != 0 or crlf_files != 0 or home_leaks != 0:
        raise RuntimeError(
            f"Hygiene failure: bare_asserts={bare_asserts}, unseeded_rng={unseeded_rng}, "
            f"crlf_files={crlf_files}, home_leaks={home_leaks}"
        )
    return {"bare_asserts": 0, "unseeded_rng": 0, "crlf_files": 0, "home_leaks": 0}


def _check_3x_isolated_cpu_selftest() -> dict[str, Any]:
    modes = (["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"])
    outputs: list[str] = []
    for flags in modes:
        proc = subprocess.run(
            [sys.executable, *flags, str(SCRIPT_PATH), "--cpu-selftest"],
            capture_output=True,
            text=True,
            timeout=60,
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


def _check_r5_negative_controls() -> dict[str, Any]:
    # 1. A_16 single-bit corruption must trigger syndrome != 0
    cw0 = list(s182b.encode_hamming16_from_info11(777))
    if s182b.check_a16_syndrome_bits_py(cw0) != 0:
        raise RuntimeError("Valid codeword failed syndrome check")
    corrupt = list(cw0)
    corrupt[5] ^= 1
    if s182b.check_a16_syndrome_bits_py(corrupt) == 0:
        raise RuntimeError("Negative control failed: single-bit flip escaped A_16 syndrome")

    # 2. Countdown verifier must reject dup number, extra number, div-by-zero, code injection
    for bad_txt in (
        "10 + 10 + 10 = 30",
        "10 + 20 = 30",
        "10 / (5 - 5) = 0",
        "__import__('os').system('id')",
        "10 + 5 = 15",  # valid math but wrong target 30
    ):
        ok, _ = s182b.verify_countdown_completion(bad_txt, [10, 5, 2, 7], 30)
        if ok:
            raise RuntimeError(f"Negative control failed: accepted invalid completion {bad_txt!r}")

    # 3. GSM8K annotation verifier catches corrupted arithmetic
    n_tot, n_ok = s182b.gsm8k_verify_annotations("Step <<12+8=25>>25\n#### 25")
    if n_tot != 1 or n_ok != 0:
        raise RuntimeError(f"Negative control failed: corrupted GSM8K annotation yielded {n_ok}/{n_tot}")
    ok_g, _ = s182b.verify_gsm8k_completion("#### 999", Fraction(42, 1))
    if ok_g:
        raise RuntimeError("Negative control failed: wrong GSM8K number accepted")

    # 4. KL cap refusal & OOD clamp action vs record-only
    fit_bad = s182b.mixed_maxrl_fitness_py(
        delta_nll_cd=-1.0, delta_nll_gsm=-1.0, maxrl_surrogate_cd=1.0, maxrl_surrogate_gsm=1.0, kl_cd=0.20, kl_gsm=0.20
    )
    if fit_bad > -1e5:
        raise RuntimeError("Negative control failed: KL > trust cap was not rejected")
    d_rec, _ = s182b.ood_clamp_decision(
        step_idx=0, base_wt2_val=2.0, cur_wt2_val=2.5, best_cd_cal=0.5, cur_cd_cal=0.9, best_gsm_cal=0.5, cur_gsm_cal=0.9
    )
    d_act_wt2, _ = s182b.ood_clamp_decision(
        step_idx=6, base_wt2_val=2.0, cur_wt2_val=2.11, best_cd_cal=0.5, cur_cd_cal=0.5, best_gsm_cal=0.5, cur_gsm_cal=0.5
    )
    d_act_gsm, _ = s182b.ood_clamp_decision(
        step_idx=4, base_wt2_val=2.0, cur_wt2_val=2.0, best_cd_cal=0.5, cur_cd_cal=0.5, best_gsm_cal=0.5, cur_gsm_cal=0.503
    )
    if d_rec != "KEEP_UNCLAMPED" or d_act_wt2 != "ROLLBACK_OOD_CLAMP" or d_act_gsm != "ROLLBACK_OOD_CLAMP":
        raise RuntimeError("Negative control failed: OOD clamp decision table error")

    # 5. Kill-Gate evaluator R5 negative controls (must falsify when violated)
    prereg = s182b.read_json_nofollow(PREREG_PATH)
    base_qc = {
        "G0_Base_A16": {"wt2_test_nll": 2.40, "cd_test_gt_nll": 0.60, "gsm8k_ood_gold_nll": 0.70, "global_fro_mse": 1e-5, "secded_errors": 0, "oob_groups": 0, "peak_vram_mib": 2500.0},
        "G0_RTN45_q11": {"wt2_test_nll": 2.45, "cd_test_gt_nll": 0.65, "global_fro_mse": 2e-5},
        "G0_RTN45_q09": {"wt2_test_nll": 2.55, "cd_test_gt_nll": 0.70, "global_fro_mse": 4e-5},
    }
    base_hb = {"max_abs_err_1x": 0.0, "max_abs_err_2x_mode3": 1e-6, "ab_ba_median_speedup_x": 1.80}
    def _mk_runs(cd_vals: list[float], wt2_val: float = 2.42, gsm_val: float = 0.701, sidecar: int = 0) -> list[dict[str, Any]]:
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
        "overall_peak_vram_mib": 5100.0,
        "gpu_wall_clock_s": 240.0,
        "weights_stored_in_expedition": 0,
        "no_claude_on_rl_or_inference": True,
        "staging_reload_max_diff": 0.0,
        "staging_secded_errors": 0,
    }
    ev_pass = s182b.evaluate_stage1_kill_gates(
        prereg=prereg, quant_comp=base_qc, hoist_bench=base_hb, arm_seed_metrics=base_arms, arm_bootstrap=base_boot, governance=base_gov
    )
    if ev_pass["overall_stage1_verdict"] != "PROMOTE_TO_STAGE2" or ev_pass["winning_deep_arm"] != "G3_Sanctuary_Auto_QO_Down_PLE":
        raise RuntimeError(f"Expected synthetic PASS, got {ev_pass}")

    # Inject single-gate failures:
    qc_bad = json.loads(json.dumps(base_qc))
    qc_bad["G0_RTN45_q11"]["wt2_test_nll"] = 2.39
    ev_k1 = s182b.evaluate_stage1_kill_gates(
        prereg=prereg, quant_comp=qc_bad, hoist_bench=base_hb, arm_seed_metrics=base_arms, arm_bootstrap=base_boot, governance=base_gov
    )
    if ev_k1["KG-GD1"]["verdict"] != "KILL_FALSIFIED":
        raise RuntimeError("Negative control failed: KG-GD1 allowed RTN-q11 beating A_16")

    hb_bad = dict(base_hb, max_abs_err_2x_mode3=2e-5)
    ev_k2 = s182b.evaluate_stage1_kill_gates(
        prereg=prereg, quant_comp=base_qc, hoist_bench=hb_bad, arm_seed_metrics=base_arms, arm_bootstrap=base_boot, governance=base_gov
    )
    if ev_k2["KG-GD2"]["verdict"] != "KILL_FALSIFIED":
        raise RuntimeError("Negative control failed: KG-GD2 allowed >1e-5 parity")

    arms_bad_g1 = dict(base_arms, G2_Valley_L16_33_QO=_mk_runs([0.52, 0.52, 0.60]), G3_Sanctuary_Auto_QO_Down_PLE=_mk_runs([0.48, 0.48, 0.595]))
    ev_k3a = s182b.evaluate_stage1_kill_gates(
        prereg=prereg, quant_comp=base_qc, hoist_bench=base_hb, arm_seed_metrics=arms_bad_g1, arm_bootstrap=base_boot, governance=base_gov
    )
    if ev_k3a["KG-GD3"]["verdict"] != "KILL_FALSIFIED":
        raise RuntimeError("Negative control failed: KG-GD3 passed despite losing to G1 on seed 3")

    arms_bad_gsm = dict(base_arms, G2_Valley_L16_33_QO=_mk_runs([0.52, 0.52, 0.52], gsm_val=0.710), G3_Sanctuary_Auto_QO_Down_PLE=_mk_runs([0.48, 0.48, 0.48], gsm_val=0.706))
    ev_k3b = s182b.evaluate_stage1_kill_gates(
        prereg=prereg, quant_comp=base_qc, hoist_bench=base_hb, arm_seed_metrics=arms_bad_gsm, arm_bootstrap=base_boot, governance=base_gov
    )
    if ev_k3b["KG-GD3"]["verdict"] != "KILL_FALSIFIED":
        raise RuntimeError("Negative control failed: KG-GD3 passed despite >0.005 GSM8K drift")

    # 6. Symlink refusal under O_NOFOLLOW
    with tempfile.TemporaryDirectory() as td:
        td_p = Path(td)
        real_f = td_p / "real.json"
        real_f.write_text('{"x": 1}\n', encoding="utf-8")
        sym_f = td_p / "sym.json"
        os.symlink(real_f, sym_f)
        caught = False
        try:
            s182b.read_json_nofollow(sym_f)
        except RuntimeError:
            caught = True
        if not caught:
            raise RuntimeError("Negative control failed: symlink read succeeded")

    return {"negative_controls": "ALL_6_GROUPS_REFUSED_CLEANLY"}


def main() -> int:
    hygiene = _check_ast_and_hygiene()
    cpu_3x = _check_3x_isolated_cpu_selftest()
    neg = _check_r5_negative_controls()
    out = {
        "schema": "aletheia.s182b.stage1_test.v1",
        "hygiene": hygiene,
        "cpu_selftest_3x_I": cpu_3x,
        "r5_negative_controls": neg,
        "status": "PASS",
    }
    sys.stdout.write(json.dumps(out, indent=2, sort_keys=True, allow_nan=False) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
