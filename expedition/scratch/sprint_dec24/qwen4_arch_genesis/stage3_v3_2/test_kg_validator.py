"""Synthetic fixtures only. Never used as performance evidence."""
import argparse
import copy
import json
import math
import pathlib
import sys
from typing import Any

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from kg_validator_v3_2 import (
    PROTOCOL, PRIMARY, TARGET, Stage3Protocol, evaluate_kill_gates_v3,
    expected_single_layer_decode_limits, validate_run,
)


def _make_v3_passing_fixture(proto: Stage3Protocol, target_flops: int) -> dict[str, Any]:
    exp_causal, exp_queries, exp_head_q, _ = expected_single_layer_decode_limits(
        proto.prefill_len, proto.decode_steps,
        n_attn_layers=proto.n_attn_layers_primary, attn_heads=proto.attn_heads,
        min_keep_clusters=proto.min_keep_clusters,
    )
    # 4096-token archive with three retained clusters per query.
    sizes_h = [32] * 125 + [64, 16, 16]
    drops_h = [0] * 3 + [proto.decode_steps] * 125
    pc_h = sum(drops_h)
    pe_h = sum(sz * dr for sz, dr in zip(sizes_h, drops_h))
    tot_c = 128 * exp_head_q
    pr_c = proto.attn_heads * pc_h
    pruned_ev = proto.attn_heads * pe_h
    prune_ratio = float(pruned_ev) / float(exp_causal)
    cl_ratio = float(pr_c) / float(tot_c)
    t256 = {
        "recall_exact": 0.70, "recall_fuzzy": 0.65, "copy_uniform": 0.94, "copy_struct": 0.96,
        "state_parity": 0.80, "state_nonabelian": 0.50, "arith_binary": 1.00, "arith_decimal": 0.20,
    }
    t1024 = {
        "recall_exact": 0.50, "recall_fuzzy": 0.45, "copy_uniform": 0.62, "copy_struct": 0.70,
        "state_parity": 0.65, "state_nonabelian": 0.40, "arith_binary": 0.995, "arith_decimal": 0.15,
    }
    m256 = sum(t256.values()) / len(t256)
    m1024 = sum(t1024.values()) / len(t1024)

    def _ev(l256: float, l1024: float) -> dict[str, Any]:
        return {
            "lm_nats_256": l256, "lm_bpb_256": l256 / math.log(2.0),
            "lm_nats_1024": l1024, "lm_bpb_1024": l1024 / math.log(2.0),
            "tasks_256": dict(t256), "tasks_1024": dict(t1024),
            "macro_acc_256": m256, "macro_acc_1024": m1024,
        }

    arms: dict[str, Any] = {}
    for a in proto.arms:
        is_p = (a == proto.primary_arm)
        l256 = 1.25 if is_p else 1.40
        l1024 = 1.22 if is_p else 1.45
        bps_ex = 500.0 if a != "qwen4_mini" else 150.0
        bps_gr = 1200.0 if is_p else 600.0
        vram_dec = 120.0 if a != "qwen4_mini" else 720.0
        vram_pk = 150.0 if is_p else vram_dec
        vram_res = max(650.0, vram_pk + 50.0)
        dev_used = max(900.0, vram_res + 100.0)
        params, alg_f, exec_f, mm = {
            "llama": (962944, 1679228928, 1721335808, 1426587648),
            "qwen4_mini": (962944, 1023602688, 1186332672, 963379200),
            "fc_v3_nope_warm": (963044, 1551826944, 1904017408, 1422262272),
            "fc_static_deep_v3_2": (962916, 1551630336, 1903820800, 1421672448),
        }[a]
        n_ex = round(target_flops / exec_f)
        n_ex_t = n_ex + 32000
        late = 11200 if a.startswith("fc_") else 0
        blocks, rem = divmod(n_ex_t - 24000, 16)
        sf, sb = 4*128*256*257, 10*128*256*257
        has_p = (n_ex % proto.batch_size) != 0
        n_steps = ((n_ex // proto.batch_size) + (1 if has_p else 0)) + ((n_ex_t - n_ex) // proto.batch_size)
        arms[a] = {
            "steps": n_steps,
            "param_count": params,
            "curriculum": "copy8_1500_then3",
            "copy_examples_eq_time": 12000 + 3*blocks + min(rem, 3),
            "lr_schedule": "cosine_0.0025_warm64_floor0.1",
            "entropy_examples": late,
            "entropy_first_s": 98.01 if late else None,
            "entropy_peak": .0049999 if late else 0.,
            "entropy_head_exempt": 2 if late else None,
            "hd_head_dim": 32 if late else None,
            "attention_train_backend": "efficient_bf16_alibi" if late else None,
            "seen_examples": n_ex_t,
            "train_only_s": 139.8,
            "loss_mode": "sqrt_token_ce",
            "wd_1d_zero": True,
            "warmup_steps_untimed": 2,
            "llama_sdpa_backend": ("flash" if a == "llama" else None),
            "cuda_step0_profiled_mm_flops_per_seq": mm,
            "cuda_step0_profiled_sdpa_fwd_flops_per_seq": (167_772_160 if a == "llama" else sf if late else None),
            "cuda_step0_profiled_sdpa_bwd_flops_per_seq": (419_430_400 if a == "llama" else sb if late else None),
            "cuda_step0_profiled_flops_per_seq": (1_721_335_808 if a == "llama" else mm + sf + sb if late else None),
            "eq_work_examples_actual": n_ex,
            "algorithmic_flops_eq_work": n_ex * alg_f,
            "executed_flops_eq_work": n_ex * exec_f,
            "eq_time_examples_actual": n_ex_t,
            "algorithmic_flops_eq_time": n_ex_t * alg_f,
            "executed_flops_eq_time": n_ex_t * exec_f + late * 6 * 96 * 256 * 257,
            "eq_time_train_s": 139.8,
            "peak_train_vram_mib": 500.0,
            "peak_eval_vram_mib": 400.0,
            "peak_decode_vram_mib": vram_pk,
            "peak_reserved_vram_mib": vram_res,
            "device_used_peak_mib": dev_used,
            "physical_vram_monitor_backend": "nvml_v2",
            "physical_vram_monitor_samples": 7200,
            "post_teardown_allocated_bytes": 0,
            "post_teardown_reserved_mib": 0.0,
            "train_integrity_ok": True,
            "same_data_eval": _ev(l256, l1024),
            "equal_work_eval": _ev(l256, l1024),
            "equal_time_eval": _ev(l256, l1024),
            "decode_4k_exact_eager": {
                "mode": "exact_eager",
                "prefill_len": proto.prefill_len, "decode_steps": proto.decode_steps,
                "validated_steps": proto.decode_steps, "n_repeats": proto.n_repeats,
                "median_window_bytes_per_s": bps_ex, "window_bytes_per_s_all": [bps_ex] * proto.n_repeats,
                "peak_vram_mib": vram_dec, "peak_reserved_vram_mib": vram_dec + 50.0,
                "device_used_vram_mib": vram_dec + 100.0,
                "certified_delta": 0.0, "pruned_token_evals": 0, "token_prune_ratio": 0.0,
                "total_cluster_evals": 0, "pruned_cluster_evals": 0, "cluster_prune_ratio": 0.0,
                "pruning_enabled_gate": False, "local_cert_queries_checked": 0,
                "timed_pruned_tokens_per_rep": [0] * proto.n_repeats,
                "all_finite": True, "timed_all_finite": True, "timed_repeat_max_diff": 0.0,
                "timed_vs_diag_max_diff": 0.0, "timed_argmax_match": 1.0,
            },
            "decode_4k_exact_graph": (
                None if a not in proto.graph_capable_arms else {
                    "mode": "exact_cuda_graph",
                    "cuda_graph_captured": True,
                    "decode_attn_backend_used": ("triton_fused_bf16_alibi_decode" if a not in ("llama", "qwen4_mini") else "math_fp32_step"),
                    "prefill_len": proto.prefill_len,
                    "decode_steps": proto.decode_steps, "validated_steps": proto.decode_steps,
                    "n_repeats": proto.n_repeats, "median_window_bytes_per_s": bps_gr,
                    "window_bytes_per_s_all": [bps_gr] * proto.n_repeats,
                    "peak_vram_mib": vram_dec, "peak_reserved_vram_mib": vram_dec + 50.0,
                    "device_used_vram_mib": vram_dec + 100.0,
                    "graph_all_finite": True, "timed_all_finite": True, "timed_ids_exact": True,
                    "graph_vs_eager_argmax_match": 1.0, "graph_vs_eager_max_logit_err": 0.05,
                    "graph_repeat_max_diff": 0.0,
                }
            ),
            "decode_4k_sparse_clustered": (
                None if not is_p else {
                    "mode": "sparse_gather_bf16",
                    "sparse_backend_used": "triton_fused_sparse_gather",
                    "sparse_logit_accum_dtype": "float32",
                    "cluster_mode": "hybrid_alibi_joint_pos_nope_kmeans",
                    "head_cluster_policy": ["joint_pos_kmeans", "joint_pos_kmeans", "spherical_kmeans", "spherical_kmeans"],
                    "wd_csd_info": {
                        "backend": "kubo_ando_fp64_builtin",
                        "metric_mode": "wd_csd",
                        "invariance_err_fp64": 1.2e-14,
                        "max_cond_L": 12.5,
                    },
                    "prefill_len": proto.prefill_len, "decode_steps": proto.decode_steps,
                    "validated_steps": proto.decode_steps, "n_repeats": proto.n_repeats,
                    "certified_delta": 1e-3, "median_window_bytes_per_s": 120.0,
                    "window_bytes_per_s_all": [120.0] * proto.n_repeats,
                    "peak_vram_mib": 150.0, "peak_reserved_vram_mib": 200.0, "device_used_vram_mib": 300.0,
                    "all_finite": True, "sparse_all_finite": True, "timed_all_finite": True, "timed_cert_all_ok": True,
                    "timed_selection_exact": True, "timed_pruned_exact": True, "timed_cluster_counts_exact": True,
                    "timed_valid_masks_per_rep": [exp_queries] * proto.n_repeats,
                    "diag_valid_masks": exp_queries,
                    "timed_pruned_tokens_per_rep": [pruned_ev] * proto.n_repeats,
                    "timed_repeat_max_diff": 0.0, "timed_vs_diag_max_diff": 0.0, "timed_argmax_match": 1.0,
                    "local_attention_cert_ok": True, "local_cert_queries_checked": exp_queries,
                    "local_cert_violations": 0, "local_cert_max_ratio": 0.09,
                    "total_causal_token_evals": exp_causal, "pruned_token_evals": pruned_ev,
                    "token_prune_ratio": prune_ratio,
                    "total_cluster_evals": tot_c, "pruned_cluster_evals": pr_c,
                    "cluster_prune_ratio": cl_ratio,
                    "max_cluster_size": 64,
                    "per_head_pruning": [
                        {
                            "head": hi,
                            "total_cluster_evals": tot_c // proto.attn_heads,
                            "pruned_cluster_evals": pc_h,
                            "pruned_token_evals": pe_h,
                            "max_cluster_size": 64,
                            "cluster_sizes": list(sizes_h),
                            "cluster_pruned_steps": list(drops_h),
                        }
                        for hi in range(proto.attn_heads)
                    ],
                    "prune_auto_gate_threshold": 0.96, "pruning_enabled_gate": True,
                    "end_to_end_logit_max_err": 0.05, "end_to_end_argmax_match": 1.0,
                }
            ),
            "integrity": {
                "arm": a,
                "causal_leak_dtype": "float64",
                "hd_backend_used": "triton_fused_hd",
                "hd_chunk_size": 32,
                "hd_accum_dtype": "float32",
                "norm_style": ("pre_norm" if a not in ("llama", "qwen4_mini") else None),
                "all_params_finite": True, "all_probe_grads_finite": True, "dead_tensors": [],
                "leak_ok": True, "trained_causal_leak": 0.0, "trained_bf16_520_causal_leak": 0.0, "archive_sound_ok": True,
                "trained_log_temps": [2.2] * proto.exp_n_temps[a],
                "pass": True,
            },
        }
    return {"arms": arms, "post_exit_vram_mib": 2.0}


def fixture_run():
    f = _make_v3_passing_fixture(PROTOCOL, TARGET)
    kg = {"status": "PASS", "gates": {f"KG-V3.2-{i}": True for i in range(1, 5)}}
    return {
        "mode": "gpu_stage3_v3_2_fc_static_deep", "run_id": "synthetic-unit-test-only",
        "param_counts": {a: v["param_count"] for a, v in f["arms"].items()},
        "slot_seconds": 140., "target_algorithmic_flops": TARGET, "eq_work_flop_tol": .0005,
        "expected_seeds": ["370", "371"], "finalized": True, "guarded_run_rc": 0,
        "post_exit_vram_mib": 2., "overall_status": "PASS", "prior_overall_status": "PENDING_POST_EXIT_VRAM_PASS",
        "hd_backend": "triton", "sparse_backend": "triton", "decode_attn_backend": "triton",
        "use_wd_csd": True, "allocator_ceiling_mib": 5632., "allocator_headroom_mib": 512.,
        "seeds": {s: {"arms": copy.deepcopy(f["arms"]), "kill_gates": kg, "prior_kill_gates": kg}
                  for s in ("370", "371")},
    }


def run():
    doc = fixture_run()
    if not validate_run(doc):
        raise RuntimeError(evaluate_kill_gates_v3(doc["seeds"]["370"]))
    cases = [
        (4, "fp64-leak", "llama", "integrity", "trained_causal_leak", 1e-30),
        (4, "bf16-leak", PRIMARY, "integrity", "trained_bf16_520_causal_leak", 0.001),
        (1, "imbalance", PRIMARY, None, "param_count", 980000),
        (3, "tie-flip", "llama", "decode_4k_exact_graph", "graph_vs_eager_argmax_match", 126/128),
        (3, "pruning-violation", PRIMARY, "decode_4k_sparse_clustered", "local_cert_violations", 1),
        (1, "early-entropy", PRIMARY, None, "entropy_first_s", 7.9),
        (1, "quota", "qwen4_mini", None, "copy_examples_eq_time", 11999),
        (1, "sdpa", PRIMARY, None, "cuda_step0_profiled_sdpa_bwd_flops_per_seq", 0),
        (2, "induction", PRIMARY, "equal_time_eval", "tasks_256", {}),
        (4, "teardown", "llama", None, "post_teardown_allocated_bytes", 1),
    ]
    for gate, label, arm, sub, key, val in cases:
        bad = copy.deepcopy(doc)
        seed = bad["seeds"]["370"]
        entry = seed["arms"][arm]
        (entry[sub] if sub else entry)[key] = val
        res = evaluate_kill_gates_v3(seed)
        if res["gates"][f"KG-V3.2-{gate}"] or res["status"] == "PASS" or validate_run(bad):
            raise RuntimeError(f"Missed {label}")
    for key, val in (("param_counts", {**doc["param_counts"], PRIMARY: 980000}),
                     ("expected_seeds", ["370"]), ("post_exit_vram_mib", 50.), ("finalized", False)):
        if validate_run({**doc, key: val}):
            raise RuntimeError(f"Accepted invalid {key}")
    print("Synthetic replay PASS. Rejected " + ", ".join(c[1] for c in cases) + " and 4 metadata faults.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--fixture", action="store_true")
    if parser.parse_args().fixture:
        print(json.dumps(fixture_run(), sort_keys=True))
    else:
        run()
