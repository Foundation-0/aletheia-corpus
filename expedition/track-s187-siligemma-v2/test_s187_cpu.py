from __future__ import annotations

import ast
import importlib.util
import json
import os
import re
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path
from typing import Any

TRACK_DIR = Path(__file__).resolve().parent

HAD_16_3_STR = [
    "++++++++++++++++",
    "+-+-+-+-+-+-+-+-",
    "++--++--++--++--",
    "+--++--++--++--+",
    "++++----++++----",
    "+-+--+-++-+--+-+",
    "++----++++----++",
    "+--+-++-+--+-++-",
    "++++++++--------",
    "+++-+------+-+++",
    "++-+---+--+-+++-",
    "++---++---+++--+",
    "+-++-+---+--+-++",
    "+-+---++-+-+++--",
    "+--++-+--++--+-+",
    "+---++-+-+++--+-",
]


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


def _load_verifier_module() -> Any:
    vp = TRACK_DIR / "verify_s187_siligemma_v2.py"
    _require(vp.is_file(), "verify_s187_siligemma_v2.py missing")
    spec = importlib.util.spec_from_file_location("verify_s187_siligemma_v2", str(vp))
    _require(spec is not None and spec.loader is not None, "Cannot load verify_s187_siligemma_v2 spec")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def _check_pure_q_hadamards_and_pareto(mod: Any) -> dict[str, Any]:
    h4 = [[1, 1, 1, 1], [1, -1, 1, -1], [1, 1, -1, -1], [1, -1, -1, 1]]
    h4_q = [[Fraction(x) for x in r] for r in h4]
    for i in range(4):
        for j in range(4):
            dot4 = sum(h4_q[i][k] * h4_q[j][k] for k in range(4))
            _require(dot4 == (Fraction(4) if i == j else Fraction(0)), f"H4 orthogonality failed at ({i},{j})")

    bh4 = [[Fraction(0) for _ in range(16)] for _ in range(16)]
    for b in range(4):
        for r in range(4):
            for c in range(4):
                bh4[b * 4 + r][b * 4 + c] = Fraction(h4[r][c] * 2)
    syl = [[Fraction(1)]]
    for _ in range(4):
        n = len(syl)
        nxt = [[Fraction(0) for _ in range(2 * n)] for _ in range(2 * n)]
        for r in range(n):
            for c in range(n):
                v = syl[r][c]
                nxt[r][c] = v
                nxt[r][c + n] = v
                nxt[r + n][c] = v
                nxt[r + n][c + n] = -v
        syl = nxt
    slo = [[Fraction(1 if ch == "+" else -1) for ch in row] for row in HAD_16_3_STR]
    mats = {"block_h4_2x": bh4, "sylvester_h16": syl, "sloane_had16_3": slo}
    for nm, mat in mats.items():
        _require(len(mat) == 16 and all(len(r) == 16 for r in mat), f"{nm} shape mismatch")
        for i in range(16):
            for j in range(16):
                dot = sum(mat[i][k] * mat[j][k] for k in range(16))
                exp = Fraction(16) if i == j else Fraction(0)
                _require(dot == exp, f"{nm} orthogonality failed at ({i},{j}): {dot} != {exp}")

    pq_mod = mod._check_pure_q_hadamard_and_pareto()
    _require(pq_mod["orth_checks_passed"] == 3, "verifier pure-Q check failed")

    # Exercise real verifier _solve_pure_q_pareto_15550 over {3.125, 4.125, 4.500, 16.000} bpw
    synth_recs = [
        {
            "name": "mlp.down_proj.weight",
            "n_weights": 4096,
            "mse_by_scheme": {
                "3.125bpw_g128": 0.0080,
                "4.125bpw_g128": 0.0022,
                "4.500bpw_g32": 0.0020,
                "16.000bpw_bf16": 0.0001,
            },
        },
        {
            "name": "self_attn.k_proj.weight",
            "n_weights": 128,
            "mse_by_scheme": {
                "3.125bpw_g128": 0.0900,
                "4.125bpw_g128": 0.0250,
                "4.500bpw_g32": 0.0200,
                "16.000bpw_bf16": 0.0005,
            },
        },
    ]
    cap_bytes = (4224 * 9) // 16  # 4.500 bpw baseline budget = 2376 B
    res = mod._solve_pure_q_pareto_15550(synth_recs, cap_bytes=cap_bytes)
    _require(res["within_cap"] and res["allocated_bytes"] <= cap_bytes, f"Pareto exceeded cap: {res}")
    _require(res["mse_delta_pct"] < 0.0, f"Expected strict Pareto MSE improvement, got {res['mse_delta_pct']}")
    return {"had_checks": 4, "pareto_alloc_bytes": res["allocated_bytes"], "pareto_mse_delta_pct": res["mse_delta_pct"]}


def _check_tokenizer_bos_guard(mod: Any) -> dict[str, Any]:
    """Test shipped BOS=2 guard & _tokenize_splits directly (zero local duplicate helper)."""
    class _FakeTok:
        eos_token_id = 1

        def __call__(self, text: str, add_special_tokens: bool = False) -> dict[str, list[int]]:
            words = text.split() or ["tok"]
            base = [100 + (sum(ord(c) for c in w) % 9000) + i for i, w in enumerate(words)]
            return {"input_ids": ([2] + base) if add_special_tokens else base}

    ok_seq = mod.enforce_bos_prefix([107, 108], bos_id=2)
    mod.verify_seq_bos(ok_seq)

    neg_no_bos = False
    try:
        mod.verify_seq_bos([107, 108])
    except ValueError:
        neg_no_bos = True
    _require(neg_no_bos, "Shipped verify_seq_bos failed to raise ValueError on missing BOS=2")

    neg_bad_bos = False
    try:
        mod.enforce_bos_prefix([107, 108], bos_id=1)
    except ValueError:
        neg_bad_bos = True
    _require(neg_bad_bos, "Shipped enforce_bos_prefix failed to raise ValueError on bos_id != 2")

    prereg = json.loads((TRACK_DIR / "PREREG_W22_SILIGEMMA_V2.json").read_text(encoding="utf-8"))
    da = prereg["dataset_anchors"]
    synth_ds = {
        "wt2_val_texts": [f"WikiText validation paragraph {i} " * 40 for i in range(60)],
        "wt2_tst_texts": [f"WikiText heldout test article {i} " * 40 for i in range(100)],
        "cd_train": [{"prompt": f"CD train {i}", "completion": f" ans {i}"} for i in range(int(da["cd_train_n"]))],
        "cd_test": [{"prompt": f"CD test {i}", "completion": f" sol {i}"} for i in range(int(da["cd_test_n"]))],
        "gsm_train": [{"prompt": f"GSM train {i}", "completion": f" 42{i}"} for i in range(int(da["gsm_train_n"]))],
        "gsm_test": [{"prompt": f"GSM test {i}", "completion": f" 99{i}"} for i in range(int(da["gsm_test_n"]))],
    }
    tok_splits = mod._tokenize_splits(_FakeTok(), synth_ds, prereg)
    _require(all(ex["ids"][0] == 2 for sp in tok_splits.values() for ex in sp), "Tokenized split missing BOS=2")

    # R3/M7 negative control: overlapping calibration & eval sequence must raise ValueError
    bad_splits = {k: [dict(x) for x in v] for k, v in tok_splits.items()}
    bad_splits["cd_test"][0]["ids"] = list(bad_splits["cd_train"][0]["ids"])
    overlap_raised = False
    try:
        mod.verify_split_disjointness(bad_splits, prereg)
    except ValueError:
        overlap_raised = True
    _require(overlap_raised, "verify_split_disjointness failed to reject overlapping cal/eval splits")

    return {"bos_guard": "PASS", "sample_len": len(ok_seq), "split_disjoint_neg": "PASS"}


def _check_sass_and_prereg_gate_neg_controls(mod: Any) -> dict[str, Any]:
    """R4/R10 negative controls: unguarded empty SASS lists & raw-gate PREREG tamper detection."""
    empty_sass_raised = False
    try:
        mod._parse_sass_metrics_text("REG:32\n" * 35, "", "EMPTY_STACK_CTRL")
    except ValueError as exc:
        empty_sass_raised = "SASS_GATE_EMPTY_STACK_CTRL" in str(exc)
    _require(empty_sass_raised, "SASS parser failed to fail closed cleanly on missing STACK/LOCAL lines")

    prereg = json.loads((TRACK_DIR / "PREREG_W22_SILIGEMMA_V2.json").read_text(encoding="utf-8"))
    st_mock = {"n": 16, "mean_baseline": 3.5, "mean_candidate": 3.4, "mean_delta": -0.1, "ci95": [-0.2, 0.0], "boot_p": 0.01, "perm_p": 0.01}
    arm_t = {"toks": 160.0, "ms": 6.25, "nvml_avg_power_w": 80.0, "energy_j_per_tok": 0.5, "energy_tok_per_j": 2.0, "energy_wh_run": 0.03, "peak_temp_c": 61.0, "nvml_hz": 100.0, "mean_k": 1.0, "nvml_samples": 150}
    mock_arms = {
        "b1_k1_g32_t128": dict(arm_t),
        "b1_k1_bf16_t128": dict(arm_t, toks=125.0, ms=8.0),
        "b1_k2_g32_t128": dict(arm_t, toks=122.0, ms=8.2, mean_k=2.0),
        "b1_adaptive_live": dict(arm_t, toks=146.0, ms=6.85, mean_k=1.35),
        "b16_k1_g32_t128": dict(arm_t, toks=1000.0, ms=16.0),
        "b16_k1_bf16_t128": dict(arm_t, toks=820.0, ms=19.5),
        "b16_k2_g32_t128": dict(arm_t, toks=770.0, ms=20.8, mean_k=2.0),
    }
    mock_bad = {
        "track": prereg["track"], "experiment_id": prereg["experiment_id"], "model": "SiliGemma V2",
        "verdict": "PASS", "provenance_tag": prereg["provenance_tag"], "energy_disclaimer": prereg["energy_disclaimer"],
        "upload_authorized": False, "prereg_sha256": mod.EXPECTED_PREREG_SHA256, "arch_sha256": mod.EXPECTED_ARCH_SHA256,
        "v1_slgb_sha256": prereg["immutable_anchors"]["v1_slgb_sha256"], "v1_slgb_bytes": prereg["immutable_anchors"]["v1_slgb_bytes"],
        "h1_config_sha256": prereg["immutable_anchors"]["h1_config_sha256"],
        "h1_model_safetensors_sha256": prereg["immutable_anchors"]["h1_model_safetensors_sha256"],
        "base_config_sha256": prereg["immutable_anchors"]["base_config_sha256"],
        "dataset_anchors": prereg["dataset_anchors"], "v1_baseline": prereg["v1_baseline"],
        "sass_ptx_audit": {"kernels": 47, "so_kernels": 47, "max_regs": 48, "so_max_regs": 48, "max_stack_bytes": 0, "max_local_bytes": 0, "sass_ldl_stl": 0},
        "selftest_gpu": {"secded_sec_check": "3/3", "ecc_sec_check": "1/1", "secded_ded_check": "3/3", "iris_poison_check": "1/1", "max_ulp": 0},
        "pillar1_runtime": {
            "b1_k1_g32_t128_toks": 160.0, "b1_k1_g32_t128_ms": 6.25, "b1_k1_g32_adv_toks": 159.0,
            "b1_k2_g32_t128_toks": 122.0, "b1_k2_g32_t128_ms": 8.20, "b1_k3_g32_t128_toks": 100.0,
            "b1_adaptive_toks": 146.0, "b1_adaptive_ms": 6.85, "b1_adaptive_mean_k": 1.35,
            "b16_k1_g32_t128_toks": 1000.0, "b16_k1_g32_t128_ms": 16.0,
            "b16_k2_g32_t128_toks": 770.0, "b16_k2_g32_t128_ms": 20.8,
            "dynamic_vram_delta_bytes_1k": 0, "p5_128k_off_bytes": mod.ARENA_P5_128K_BF16_BYTES, "p5_128k_off_verified": True,
            "exact_128k_alloc_bytes": 2259499660, "exact_128k_alloc_mib": 2154.83,
            "arena_128k_layout_with_ecc72_bytes": mod.ARENA_128K_LAYOUT_WITH_ECC72_BYTES, "arena_128k_layout_with_ecc72_mib": 2158.80,
            "arena_vs_live_malloc_delta_bytes": 4161140, "arena_vs_live_malloc_delta_mib": 3.97,
            "device_mem_info_128k_mib": 2280.0, "arena_128k_vram_mib": 2154.83,
            "secded_sec_cnt": 0, "secded_ded_cnt": 0, "iris_poisoned": 0, "iris_live_verified": True, "iris_check_arms_passed": 27, "iris_check_arms_total": 27,
            "iris_mismatch_count": 0, "iris_multistep_loop_steps_verified": 1352,
            "ple_dma_stall_pct": 0.1, "woodbury_overhead_pct": 0.5, "rho_cuda": 0.12, "u4_loaded": True,
        },
        "r4_harness_hardening": {
            "cpu_and_sass_verified": True,
            "iris_exact_arms_required": 27,
            "iris_loop_steps_verified": 1352,
            "iris_mismatch_count": 0,
            "iris_mismatch_writer_wired": True,
            "live_gpu_rerun_pending": False,
            "multistep_iris_loop_wired": True,
            "pending_reason": "mock live run",
            "r3_baseline_metrics_preserved": True,
            "repack_fail_closed_code": "REPACK_16X16_DEFERRED",
            "repack_fail_closed_note": "immutable Block-H4 archive",
            "sec_cnt_excluded_from_iris_crc": True,
            "shadowed_stub_removed": True,
        },
        "nvml_energy": {"arms": mock_arms},
        "logit_parity": {"b1_k1": {"max_abs_err": 1e-4, "top1_str": "6/6"}, "b16_k1": {"max_abs_err": 1e-4, "top1_str": "48/48"}, "b1_k2_loopcd": {"max_abs_err": 1e-4, "top1_str": "6/6", "max_abs_delta_vs_k1": 0.05}, "b1_k3_dgs": {"max_abs_err": 1e-4, "top1_str": "6/6"}},
        "pillar2_recurrent": {
            "goodfire_guard_dims": list(mod.GOODFIRE_GUARD_DIMS),
            "goodfire_outlier_dims_top8": [{"dim": d, "absmax": 100.0 - i} for i, d in enumerate(mod.GOODFIRE_GUARD_DIMS)],
            "u4_loopcd_cal": {"loopcd_w_opt": -0.20},
            "adaptive_thresholds": {"tau_sr": 0.25, "tau_cos": 0.90},
            "heldout_metrics": {
                "nll_weighting": "uniform_token_weighted",
                "k1": {"wt2_test_nll": 3.5, "cd_test_nll": 1.0, "gsm_test_nll": 2.0},
                "k2_raw": {"wt2_test_nll": 3.45, "cd_test_nll": 0.98, "gsm_test_nll": 1.98},
                "k2_u4": {"wt2_test_nll": 3.42, "cd_test_nll": 0.97, "gsm_test_nll": 1.96},
                "k2_u4_loopcd": {"wt2_test_nll": 3.40, "cd_test_nll": 0.95, "gsm_test_nll": 1.95},
                "adaptive_k12": {"wt2_test_nll": 3.42, "cd_test_nll": 0.96, "gsm_test_nll": 2.00, "mean_k": 1.35},
                "k3_dgs_qr": {"wt2_test_nll": 3.39, "cd_test_nll": 0.94, "gsm_test_nll": 1.94},
            },
            "paired_stats": {"wt2_test_k1_vs_k2_loopcd": st_mock, "cd_test_k1_vs_k2_loopcd": st_mock, "gsm_test_k1_vs_k2_loopcd": st_mock},
            "k3_double_gs_qr": {"gamma_k3": mod.GAMMA_K3, "sgs_leak_max": 1e-4, "dgs_leak_max": 1e-7, "rho_raw_batch_median_max": 0.85, "rho_raw_token_max": 1.50, "rho_damped_batch_median_max": 0.25, "rho_damped_token_max": 0.75},
        },
        "pillar3_hadamard_ablation": {
            "pure_q_orth_checks": "3/3", "tensors_evaluated": 277, "sloane_beats_block_h4_all3": False, "repack_triggered": False, "pack_time_s": 0.0, "repack_scope_note": "immutable",
            "pareto_15550": {"effective_bpw": 4.5, "within_cap": True, "allocated_bytes": 1280000000, "cap_bytes": 1282203648, "mse_delta_pct": 0.0, "tensor_counts": {"total": 277}},
            "weight_277_stats": {"block_h4": {"sqnr_db": 22.0, "linf": 0.1}, "sylvester_h16": {"sqnr_db": 22.5, "linf": 0.08}, "sloane_had16_3": {"sqnr_db": 22.4, "linf": 0.09}},
            "live_heldout_eval": {"block_h4": {"wt2_test_ppl": 300.0, "cd_test_nll": 1.0, "gsm_test_nll": 2.0}, "sylvester_h16": {"wt2_test_ppl": 290.0, "cd_test_nll": 0.95, "gsm_test_nll": 1.95}, "sloane_had16_3": {"wt2_test_ppl": 292.0, "cd_test_nll": 0.96, "gsm_test_nll": 1.96}},
        },
    }
    kg = mod._compute_kill_gates(mock_bad, prereg, live_v1_slgb_sha=prereg["immutable_anchors"]["v1_slgb_sha256"])
    _require(kg["riccati_rho_damped_lt_0618"] is False, "R2 token_max >= 0.618 did not trip riccati_rho_damped_lt_0618")

    # Tampered verdict claiming kill_gates=True despite raw token_max=0.75 must fail _check_artifacts_flow
    mock_bad["kill_gates"] = {**kg, "riccati_rho_damped_lt_0618": True}
    with tempfile.TemporaryDirectory(prefix="s187_neg_chk_") as td:
        td_p = Path(td)
        vp = td_p / "bad_v.json"
        rp = td_p / "bad_r.md"
        vp.write_text(json.dumps(mock_bad), encoding="utf-8")
        rp.write_text(mod._build_report_md(mock_bad), encoding="utf-8")
        tamper_caught = False
        try:
            mod._check_artifacts_flow(prereg, vp, report_path=rp, require_clean_build=False)
        except ValueError as exc:
            tamper_caught = "V_KG_MISMATCH" in str(exc)
        _require(tamper_caught, "_check_artifacts_flow failed to reject tampered raw rho_damped_token_max")

    # Missing PREREG key must raise fail-closed without optional skip
    bad_prereg = dict(prereg)
    bad_prereg.pop("gates")
    missing_prereg_raised = False
    try:
        mod._compute_kill_gates(mock_bad, bad_prereg, live_v1_slgb_sha=prereg["immutable_anchors"]["v1_slgb_sha256"])
    except KeyError:
        missing_prereg_raised = True
    _require(missing_prereg_raised, "PREREG missing gates key was silently skipped")

    # LOW-2 negative control: iris_check_arms_total = 13 (< 27) must fail secded_iris_zero_poison and V_IRIS_LIVE
    mock_iris_low = json.loads(json.dumps(mock_bad))
    mock_iris_low["pillar2_recurrent"]["k3_double_gs_qr"]["rho_damped_token_max"] = 0.45
    mock_iris_low["pillar1_runtime"]["iris_check_arms_passed"] = 13
    mock_iris_low["pillar1_runtime"]["iris_check_arms_total"] = 13
    kg_iris = mod._compute_kill_gates(mock_iris_low, prereg, live_v1_slgb_sha=prereg["immutable_anchors"]["v1_slgb_sha256"])
    _require(kg_iris["secded_iris_zero_poison"] is False, "LOW-2 iris_check_arms_total=13 did not fail secded_iris_zero_poison")
    mock_iris_low["kill_gates"] = {**kg_iris, "secded_iris_zero_poison": True}
    with tempfile.TemporaryDirectory(prefix="s187_iris_ctrl_") as td:
        td_p = Path(td)
        vp = td_p / "iris_bad.json"
        rp = td_p / "iris_bad.md"
        vp.write_text(json.dumps(mock_iris_low), encoding="utf-8")
        rp.write_text(mod._build_report_md(mock_iris_low), encoding="utf-8")
        iris_caught = False
        try:
            mod._check_artifacts_flow(prereg, vp, report_path=rp, require_clean_build=False)
        except ValueError as exc:
            iris_caught = "V_IRIS_LIVE" in str(exc)
        _require(iris_caught, "_check_artifacts_flow failed to reject iris_check_arms_total=13 != 27")

    # MED-2 negative control: shadowed duplicate top-level def must raise AST_DUP_DEF
    dup_raised = False
    with tempfile.TemporaryDirectory(prefix="s187_dup_ctrl_") as td:
        dup_p = Path(td) / "dup_def.py"
        dup_p.write_text("def foo():\n    return 1\n\ndef foo():\n    return 2\n", encoding="utf-8")
        try:
            mod._audit_python_ast_scopes([dup_p])
        except ValueError as exc:
            dup_raised = "AST_DUP_DEF" in str(exc)
    _require(dup_raised, "_audit_python_ast_scopes failed to reject shadowed duplicate top-level def")

    return {"sass_empty_ctrl": "PASS", "rho_token_gate_ctrl": "PASS", "prereg_uncond_ctrl": "PASS", "iris_27_ctrl": "PASS", "ast_dup_def_ctrl": "PASS"}


def _extract_makefile_clean_block(mk_text: str) -> list[str]:
    lines = mk_text.splitlines()
    block: list[str] = []
    in_clean = False
    for ln in lines:
        if not in_clean:
            if re.match(r"^clean\s*:", ln):
                in_clean = True
                block.append(ln)
            continue
        if ln.startswith("\t") or ln.strip() == "":
            block.append(ln)
        else:
            break
    return block


def _check_static_hygiene_and_verifier(mod: Any) -> dict[str, Any]:
    py_files = sorted(TRACK_DIR.glob("*.py"))
    src_files = sorted(list(TRACK_DIR.glob("*.py")) + list(TRACK_DIR.glob("*.hpp")) + list(TRACK_DIR.glob("*.cu")) + [TRACK_DIR / "Makefile"])
    home_leak_re = re.compile(chr(47) + "ho" + "me" + chr(47) + r"[a-zA-Z0-9._-]+/")
    bare_asserts = 0
    home_leaks: list[str] = []
    for p in src_files:
        if not p.exists():
            continue
        txt = p.read_text(encoding="utf-8")
        if home_leak_re.search(txt):
            home_leaks.append(p.name)
        _require("\r\n" not in txt, f"CRLF found in {p.name}")
    for p in py_files:
        tree = ast.parse(p.read_text(encoding="utf-8"), filename=str(p))
        for node in ast.walk(tree):
            if isinstance(node, ast.Assert):
                bare_asserts += 1
    _require(bare_asserts == 0, f"Found {bare_asserts} bare assert statements")
    _require(not home_leaks, f"Found hardcoded unix home paths in {home_leaks}")

    mk = (TRACK_DIR / "Makefile").read_text(encoding="utf-8")
    clean_block = _extract_makefile_clean_block(mk)
    _require(bool(clean_block), "Missing clean: target in Makefile")
    clean_body = "\n".join(clean_block)
    _require("*" not in clean_body, f"Glob found inside Makefile clean block: {clean_body}")
    _require("-rf" not in clean_body, f"Recursive rm -rf found inside Makefile clean block: {clean_body}")

    hyg = mod._check_repo_hygiene(require_clean_build=False)
    ast_res = mod._audit_python_ast_scopes(py_files)
    dry_res = mod._dry_run_mock_verdict_and_report()
    return {
        "py_files": len(py_files),
        "bare_asserts": bare_asserts,
        "home_leaks": len(home_leaks),
        "hygiene_scanned": len(hyg["scanned"]),
        "ast_scopes_checked": ast_res["scopes_checked"],
        "dry_run_report_bytes": dry_res["report_bytes"],
    }


def _run_cpp_selftest() -> str:
    env = {**os.environ, "CUDA_VISIBLE_DEVICES": ""}
    if "/opt/cuda/bin" not in env.get("PATH", "").split(":") and Path("/opt/cuda/bin/nvcc").exists():
        env["PATH"] = "/opt/cuda/bin:" + env.get("PATH", "")
    res = subprocess.run(["make", "test-cpu"], cwd=str(TRACK_DIR), env=env, capture_output=True, text=True, check=False)
    _require(res.returncode == 0, f"make test-cpu failed ({res.returncode}): {res.stderr}\n{res.stdout}")
    _require("CPU_SELFTEST_PASS" in res.stdout, f"Missing CPU_SELFTEST_PASS: {res.stdout}")
    return res.stdout.strip().splitlines()[-1]


def main() -> int:
    mod = _load_verifier_module()
    p_res = _check_pure_q_hadamards_and_pareto(mod)
    b_res = _check_tokenizer_bos_guard(mod)
    neg_res = _check_sass_and_prereg_gate_neg_controls(mod)
    h_res = _check_static_hygiene_and_verifier(mod)
    c_res = _run_cpp_selftest()
    print(json.dumps({"status": "S187_CPU_TESTS_PASS", "pure_q": p_res, "bos": b_res, "neg": neg_res, "hygiene": h_res, "cpp": c_res}, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
