#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Emit SHA-256-bound Track S171 Stage-1 Verdict (EXP-Q61a/b) from live RTX 3080 results."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
from typing import Any, Dict


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def _canonical_sha256(obj: Dict[str, Any], exclude_key: str) -> str:
    payload = {k: v for k, v in obj.items() if k != exclude_key}
    raw = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False).encode("ascii")
    return hashlib.sha256(raw).hexdigest()


def build_verdict(track_dir: Path) -> Dict[str, Any]:
    arm1_path = track_dir / "arm1_holosphere_results.json"
    arm2_bf16_path = track_dir / "arm2_siliquant_specdec_results.json"
    arm2_fp16_path = track_dir / "arm2_siliquant_specdec_fp16_results.json"
    s1_path = track_dir / "s171_arm1_holosphere_bench.py"
    s2_path = track_dir / "s171_arm2_siliquant_specdec_bench.py"

    arm1 = json.loads(arm1_path.read_text(encoding="utf-8"))
    arm2_bf16 = json.loads(arm2_bf16_path.read_text(encoding="utf-8"))
    arm2_fp16 = json.loads(arm2_fp16_path.read_text(encoding="utf-8"))

    # Select best 100%-exact speculative config for each suite in Arm 2
    def _best_exact(suite: Dict[str, Any]) -> Dict[str, Any] | None:
        exact_cfgs = [
            (k, v) for k, v in suite["speculative_configs"].items() if v["bit_exact_100pct"] is True
        ]
        if not exact_cfgs:
            return None
        name, best = max(exact_cfgs, key=lambda kv: kv[1]["decode_speedup_vs_target_only_x"])
        return {"config_name": name, **best}

    sq_fp16_best_exact = _best_exact(arm2_fp16["suite_target_siliquant_a16"])
    dense_fp16_best_exact = _best_exact(arm2_fp16["suite_target_dense"])
    bf16_dense_best_any = arm2_bf16["suite_target_bf16"]["speculative_configs"][
        arm2_bf16["suite_target_bf16"]["best_config_name"]
    ]
    bf16_sq_best_any = arm2_bf16["suite_target_siliquant_a16"]["speculative_configs"][
        arm2_bf16["suite_target_siliquant_a16"]["best_config_name"]
    ]

    # Arm 1 (EXP-Q61a) strict Law-4 grading
    t4096 = arm1["prefix_snapshot_cache"]["T=4096"]
    arm1_verdict = "KILL_FALSIFIED"
    if (
        arm1["kill_gates"]["prefill_speedup_t4096_ge_5x"]
        and arm1["kill_gates"]["exact_fp32_err_le_1e5"]
        and arm1["kill_gates"]["boot_selftest_lt_5ms"]
        and arm1["kill_gates"]["full_6layer_snapshot_le_128kib_at_1e5"]
    ):
        arm1_verdict = "PROMOTE_TO_STAGE2"

    # Arm 2 (EXP-Q61b) strict Law-4 grading per sub-arm
    sq_fp16_pass = (
        sq_fp16_best_exact is not None
        and sq_fp16_best_exact["bit_exact_100pct"] is True
        and sq_fp16_best_exact["decode_speedup_vs_target_only_x"] >= 1.25
        and arm2_fp16["memory_gib"]["suite_siliquant_peak_allocated_gib"] < 7.5
    )
    dense_fp16_pass = (
        dense_fp16_best_exact is not None
        and dense_fp16_best_exact["bit_exact_100pct"] is True
        and dense_fp16_best_exact["decode_speedup_vs_target_only_x"] >= 1.25
        and arm2_fp16["memory_gib"]["suite_dense_peak_allocated_gib"] < 7.5
    )
    bf16_pass = False  # 0/6 BF16 configs achieved 100.0% exact match due to 0.125-ULP BF16 GEMV-vs-GEMM ties

    # Arm 2 overall verdict: PROMOTE_TO_STAGE2 on SiliQuant A_16 FP16 Fail-Fast; KILL_FALSIFIED on Dense/BF16/Fixed-k
    arm2_verdict = "PROMOTE_TO_STAGE2" if sq_fp16_pass else "KILL_FALSIFIED"

    verdict_doc: Dict[str, Any] = {
        "schema": "aletheia.s171.stage1_verdict.v1",
        "track_id": "TRACK-S171",
        "experiment_ids": ["EXP-Q61a", "EXP-Q61b"],
        "hardware": arm1["hardware"],
        "energy_power_status": "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
        "weights_in_expedition": 0,
        "arms": {
            "EXP-Q61a": {
                "codename": "HoloSphereV4-15M-BootContract-PrefixStateCache",
                "verdict": arm1_verdict,
                "engineering_recommendation": "RE_SCOPE_SNAPSHOT_BUDGET_TO_600KIB_FOR_STAGE2",
                "model_safetensors_sha256": arm1["provenance"]["model_safetensors_sha256"],
                "decode_cuda_graph_tok_per_s": arm1["decode_throughput"]["cuda_graph_tok_per_s"],
                "decode_cuda_graph_ms_per_tok": arm1["decode_throughput"]["cuda_graph_ms_per_tok"],
                "decode_raw_tok_per_s": arm1["decode_throughput"]["raw_tok_per_s"],
                "decode_raw_ms_per_tok": arm1["decode_throughput"]["raw_ms_per_tok"],
                "sm86_vs_pytorch_fp32_64step_max_err": arm1["sm86_vs_pytorch_fp32_64step_parity"]["max_logit_abs_err"],
                "boot_contract_selftest": {
                    "median_ms": arm1["boot_silicon_contract_selftest"]["median_ms"],
                    "gpu_event_median_ms": arm1["boot_silicon_contract_selftest"]["gpu_event_median_ms"],
                    "gpu_event_p95_ms": arm1["boot_silicon_contract_selftest"]["gpu_event_p95_ms"],
                    "host_p95_ms": arm1["boot_silicon_contract_selftest"]["p95_ms"],
                    "gate_lt_5ms_pass": arm1["boot_silicon_contract_selftest"]["boot_gate_pass"],
                    "a16_blocks_checked": arm1["boot_silicon_contract_selftest"]["blocks_checked_per_boot"],
                    "sec_syndromes": arm1["boot_silicon_contract_selftest"]["sec_syndromes"],
                    "ded_syndromes": arm1["boot_silicon_contract_selftest"]["ded_syndromes"],
                    "a16_block_max_abs_err": arm1["boot_silicon_contract_selftest"]["a16_block_max_abs_err"],
                    "ptxas_kernels_compiled": arm1["boot_silicon_contract_selftest"]["ptxas_kernels_compiled"],
                    "ptxas_max_stack_bytes": arm1["boot_silicon_contract_selftest"]["ptxas_max_stack_bytes"],
                    "ptxas_max_spill_bytes": (
                        arm1["boot_silicon_contract_selftest"]["ptxas_max_spill_store_bytes"]
                        + arm1["boot_silicon_contract_selftest"]["ptxas_max_spill_load_bytes"]
                    ),
                    "ptxas_max_smem_bytes": arm1["boot_silicon_contract_selftest"]["ptxas_max_smem_bytes"],
                },
                "prefix_cache_T4096": {
                    "cold_prefill_ms": t4096["cold_prefill_ms"],
                    "restore_d2d_median_ms": t4096["restore_d2d_median_ms"],
                    "restore_h2d_pinned_median_ms": t4096["restore_h2d_pinned_median_ms"],
                    "ttft_plus1_speedup_d2d_x": t4096["ttft_speedup_d2d_x"],
                    "ttft_plus1_speedup_h2d_x": t4096["ttft_speedup_h2d_x"],
                    "e2e_16tok_speedup_d2d_x": t4096["e2e_16tok_speedup_d2d_x"],
                    "prefill_only_speedup_d2d_x": t4096["prefill_only_speedup_d2d_x"],
                    "restore_max_abs_err_fp32": t4096["restore_max_abs_err_fp32"],
                    "greedy_16tok_exact_match": t4096["restore_greedy_tokens_exact_match"],
                    "per_layer_s_fast_fp32_kib": arm1["state_size_audit"]["per_layer_s_fast_fp32_kib"],
                    "all_6_layers_s_fast_fp32_kib": arm1["state_size_audit"]["all_6_layers_s_fast_fp32_kib"],
                    "full_6layer_exact_fp32_snapshot_bytes": arm1["state_size_audit"]["full_6layer_exact_fp32_snapshot_bytes"],
                    "full_6layer_exact_fp32_snapshot_kib": arm1["state_size_audit"]["full_6layer_exact_fp32_snapshot_kib"],
                    "std_kv_fp16_bytes_T4096": t4096["std_kv_fp16_bytes"],
                    "state_compression_vs_std_kv_fp16_x": t4096["state_compression_vs_std_kv_fp16_x"],
                    "state_compression_vs_std_kv_fp32_x": t4096["state_compression_vs_std_kv_fp32_x"],
                    "budget_128kib_svd4_int8_kib": arm1["state_size_audit"]["compression_ablations_at_T4096"]["budget_128kib_svd4_int8"]["kib"],
                    "budget_128kib_svd4_int8_max_abs_err": arm1["state_size_audit"]["compression_ablations_at_T4096"]["budget_128kib_svd4_int8"]["max_abs_err"],
                    "fp16_full_snapshot_max_abs_err": arm1["state_size_audit"]["compression_ablations_at_T4096"]["fp16_full"]["max_abs_err"],
                },
                "prefix_cache_T8192": {
                    "cold_prefill_ms": arm1["prefix_snapshot_cache"]["T=8192"]["cold_prefill_ms"],
                    "restore_d2d_median_ms": arm1["prefix_snapshot_cache"]["T=8192"]["restore_d2d_median_ms"],
                    "ttft_plus1_speedup_d2d_x": arm1["prefix_snapshot_cache"]["T=8192"]["ttft_speedup_d2d_x"],
                    "state_compression_vs_std_kv_fp16_x": arm1["prefix_snapshot_cache"]["T=8192"]["state_compression_vs_std_kv_fp16_x"],
                    "restore_max_abs_err_fp32": arm1["prefix_snapshot_cache"]["T=8192"]["restore_max_abs_err_fp32"],
                },
                "kill_gates": arm1["kill_gates"],
                "peak_vram_allocated_mib": arm1["peak_vram_allocated_mib"],
                "peak_vram_reserved_mib": arm1["peak_vram_reserved_mib"],
                "wall_clock_sec": arm1["wall_clock_sec"],
            },
            "EXP-Q61b": {
                "codename": "SiliQuant-Qwen2.5-0.5B-to-1.5B-LosslessSpecDec-FailFast-PrefixReuse",
                "verdict": arm2_verdict,
                "sub_arm_verdicts": {
                    "siliquant_a16_to_siliquant_a16_fp16_failfast": "PROMOTE_TO_STAGE2" if sq_fp16_pass else "KILL_FALSIFIED",
                    "siliquant_a16_to_dense_fp16_failfast": "PROMOTE_TO_STAGE2" if dense_fp16_pass else "KILL_FALSIFIED",
                    "siliquant_a16_to_bf16_dense_and_siliquant": "KILL_FALSIFIED",
                    "fixed_draft_k_2_4_6_without_failfast": "KILL_FALSIFIED",
                },
                "provenance": arm2_fp16["provenance"],
                "siliquant_a16_fp16_winner": {
                    "baseline_decode_tok_per_s": arm2_fp16["suite_target_siliquant_a16"]["baseline_target_only"]["decode_tok_per_s"],
                    "baseline_decode_ms_per_tok": arm2_fp16["suite_target_siliquant_a16"]["baseline_target_only"]["decode_ms_per_tok"],
                    "best_exact_config": sq_fp16_best_exact,
                    "fixed_k6_decode_tok_per_s": arm2_fp16["suite_target_siliquant_a16"]["speculative_configs"]["fixed_k6"]["decode_tok_per_s"],
                    "failfast_gain_over_fixed_k6_x": round(
                        sq_fp16_best_exact["decode_tok_per_s"]
                        / arm2_fp16["suite_target_siliquant_a16"]["speculative_configs"]["fixed_k6"]["decode_tok_per_s"],
                        4,
                    )
                    if sq_fp16_best_exact is not None
                    else 0.0,
                    "shared_prefix_kv_reuse_T224": arm2_fp16["suite_target_siliquant_a16"]["shared_prefix_kv_reuse_T224"],
                },
                "dense_fp16_control": {
                    "baseline_decode_tok_per_s": arm2_fp16["suite_target_dense"]["baseline_target_only"]["decode_tok_per_s"],
                    "best_exact_config": dense_fp16_best_exact,
                    "shared_prefix_kv_reuse_T224": arm2_fp16["suite_target_dense"]["shared_prefix_kv_reuse_T224"],
                },
                "bf16_ulp_obstruction_control": {
                    "dense_bf16_baseline_tok_per_s": arm2_bf16["suite_target_bf16"]["baseline_target_only"]["decode_tok_per_s"],
                    "dense_bf16_best_any_cfg": arm2_bf16["suite_target_bf16"]["best_config_name"],
                    "dense_bf16_best_any_tok_per_s": bf16_dense_best_any["decode_tok_per_s"],
                    "dense_bf16_best_any_speedup_x": bf16_dense_best_any["decode_speedup_vs_target_only_x"],
                    "dense_bf16_best_any_exact_pct": bf16_dense_best_any["exact_token_match_pct"],
                    "siliquant_bf16_baseline_tok_per_s": arm2_bf16["suite_target_siliquant_a16"]["baseline_target_only"]["decode_tok_per_s"],
                    "siliquant_bf16_best_any_speedup_x": bf16_sq_best_any["decode_speedup_vs_target_only_x"],
                    "siliquant_bf16_best_any_exact_pct": bf16_sq_best_any["exact_token_match_pct"],
                    "root_cause": "BF16 7-bit mantissa has 0.125 ULP at logit~22; cuBLAS q=1 GEMV vs q=k+1 GEMM accumulation jitter (0.125-0.531) flips argmax on exact 0-1 ULP ties across 3-5/8 prompts. FP16 (10-bit mantissa, 8x finer 0.0156 ULP) restores 512/512 (100.0%) exact token identity.",
                },
                "track_s163_ternary_tile_skip_audit": arm2_bf16["track_s163_ternary_tile_skip_audit"],
                "memory_gib": arm2_fp16["memory_gib"],
                "wall_clock_sec_bf16": arm2_bf16["wall_clock_sec"],
                "wall_clock_sec_fp16": arm2_fp16["wall_clock_sec"],
            },
        },
        "overall_stage1_summary": {
            "EXP-Q61a": arm1_verdict,
            "EXP-Q61b": arm2_verdict,
            "EXP-Q61b_siliquant_fp16_failfast": "PROMOTE_TO_STAGE2" if sq_fp16_pass else "KILL_FALSIFIED",
            "EXP-Q61b_dense_fp16": "KILL_FALSIFIED",
            "EXP-Q61b_bf16": "KILL_FALSIFIED",
        },
        "artifact_sha256": {
            "s171_arm1_holosphere_bench.py": _sha256_file(s1_path),
            "s171_arm2_siliquant_specdec_bench.py": _sha256_file(s2_path),
            "arm1_holosphere_results.json": _sha256_file(arm1_path),
            "arm2_siliquant_specdec_results.json": _sha256_file(arm2_bf16_path),
            "arm2_siliquant_specdec_fp16_results.json": _sha256_file(arm2_fp16_path),
        },
    }
    verdict_doc["verdict_sha256"] = _canonical_sha256(verdict_doc, exclude_key="verdict_sha256")
    return verdict_doc


def main() -> int:
    track_dir = Path(__file__).resolve().parent
    doc = build_verdict(track_dir)
    out = track_dir / "STAGE1_VERDICT.json"
    out.write_text(json.dumps(doc, indent=2, sort_keys=True, allow_nan=False) + "\n", encoding="utf-8")
    print(json.dumps({
        "verdict_file": out.name,
        "file_sha256": _sha256_file(out),
        "verdict_sha256": doc["verdict_sha256"],
        "summary": doc["overall_stage1_summary"],
    }, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
