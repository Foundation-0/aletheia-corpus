#!/usr/bin/env python3
"""Stage-3 Harness Complete 3x R4 CPU Verification Suite (ZERO GPU, 0 bare asserts, RO-FS safe).

Independently verifies EVERY Stage-3 harness module & invariant:
  - Gate 1: 6-arm parameter parity (<=0.05% around 962,944), dual alg/exec MACs, Hopper
    Dory 2.0 guard (`FLA_TILELANG=0` + `Triton>=3.7.1` positive & negative rejections),
    and Astra Householder-Delta plug-in kernel adapter dispatch!
  - Gate 2: FP64 exact causality (`0.0` leak across ALL 6 arms incl. `qwen4_mini`!),
    parallel vs streaming vs prefill vs static CUDA-Graph decoder parity (`<1e-12`),
    0/0/0 scalar/nonzero/lift_fresh decode syncs, & 0 dead tensors across all arms!
  - Gate 3: `ClusteredCertifiedArchiveV3` ALiBi + NoPE certified pruning soundness,
    R2-4 standalone verifier fault-injection rejection, delayed cosine sharpening schedule!
  - Gate 4: `<5s` Pre-Audit Gate G1..G5 (BOTH positive PASS on Stage-3 AND negative
    FAIL catching Stage-2 fixed `dt=192`, Stage-2 `init_log_temp=+2.5` `norm_H~0.10`,
    G3 stale PREREG hash, and G4 post-PASS `mtime` edit!).
  - Gate 5: Reusable `vram_monitor` (NaN poisoning, idempotent stop, NVML probe,
    delayed-worker shutdown-timeout poisoning), `kg_validator` (PASS fixture + adversarial
    R2-8a/8b/10/R3-1 mutations), and `finalizer` (preserved `prior_kill_gates`,
    contradictory seed verdict rejection, & concurrent thread serialization)!
"""

from __future__ import annotations

import ast
import copy
import hashlib
import math
import os
import pathlib
import random
import sys
import tempfile
import threading
import time
from typing import Any

import torch
import torch.nn.functional as F
from torch.utils._python_dispatch import TorchDispatchMode

os.environ.setdefault("TRITON_DEFAULT_FP_FUSION", "1")

if __package__:
    from .architecture_v3_1 import (
        ClusteredCertifiedArchiveV3,
        FCStaticDeepV3,
        FCStaticDeepV3Config,
        FCStaticDeepV3Stream,
        STAGE3_ARMS,
        STAGE3_CORE_ARMS,
        StaticFCStaticDeepV3Decoder,
        _dispatch_sibling_hd_kernel,
        _try_load_sibling_kernel,
        build_arm_v3,
        charged_train_flops_per_seq_v3,
        charged_train_macs_per_seq_v3,
        check_hopper_triton_guard,
        chunk_gated_delta_rule_ref,
        chunk_householder_delta,
        count_params,
        delayed_cosine_ent_coef,
        get_last_hd_backend_used,
        register_householder_delta_kernel,
        register_sparse_gather_kernel,
        verify_bf16_causal_leak,
        verify_fp64_causal_leak,
    )
    from .finalizer import FinalizerSpec, finalize_post_exit_vram_dict, finalize_serialized_txn
    from .kg_validator import (
        EXPECTED_KILL_GATES_V3,
        Stage3Protocol,
        compute_exact_eq_work_examples,
        evaluate_kill_gates_v3,
        expected_single_layer_decode_limits,
    )
    from .pre_audit_cpu_gate import (
        check_g1_lag_variance,
        check_g2_step0_entropy,
        check_g3_prereg_sha_bijection,
        check_g4_mtime_seal,
        check_g4_mtime_seal_from_disk,
        check_g4_signed_report,
        check_g5_fp64_causal_leak,
        check_g6_precision_contract,
        probe_step0_attention_health,
        run_pre_audit_gate,
    )
    from .fused_bf16_alibi_decode import compile_sm86_ptx_gate, verify_triton_interpret_parity
    from .roofline import run_roofline_checks
    from .tasks_v3 import TASKS_V3_NAMES, gen_copy_v2_fixed_legacy, gen_copy_v3, make_mixed_batch
    from .train_and_falsify_stage3_v3_1 import (
        build_fair_adamw_param_groups,
        per_example_balanced_ce_loss,
        run_cpu_selftest as run_runner_cpu_selftest,
    )
    from .vram_monitor import PhysicalVRAMMonitor, enforce_phase_vram, require, safe_vram_max
else:
    _hdir = str(pathlib.Path(__file__).resolve().parent)
    if _hdir not in sys.path:
        sys.path.insert(0, _hdir)
    from architecture_v3_1 import (
        ClusteredCertifiedArchiveV3,
        FCStaticDeepV3,
        FCStaticDeepV3Config,
        FCStaticDeepV3Stream,
        STAGE3_ARMS,
        STAGE3_CORE_ARMS,
        StaticFCStaticDeepV3Decoder,
        _dispatch_sibling_hd_kernel,
        _try_load_sibling_kernel,
        build_arm_v3,
        charged_train_flops_per_seq_v3,
        charged_train_macs_per_seq_v3,
        check_hopper_triton_guard,
        chunk_gated_delta_rule_ref,
        chunk_householder_delta,
        count_params,
        delayed_cosine_ent_coef,
        get_last_hd_backend_used,
        register_householder_delta_kernel,
        register_sparse_gather_kernel,
        verify_bf16_causal_leak,
        verify_fp64_causal_leak,
    )
    from finalizer import FinalizerSpec, finalize_post_exit_vram_dict, finalize_serialized_txn
    from kg_validator import (
        EXPECTED_KILL_GATES_V3,
        Stage3Protocol,
        compute_exact_eq_work_examples,
        evaluate_kill_gates_v3,
        expected_single_layer_decode_limits,
    )
    from pre_audit_cpu_gate import (
        check_g1_lag_variance,
        check_g2_step0_entropy,
        check_g3_prereg_sha_bijection,
        check_g4_mtime_seal,
        check_g4_mtime_seal_from_disk,
        check_g4_signed_report,
        check_g5_fp64_causal_leak,
        check_g6_precision_contract,
        probe_step0_attention_health,
        run_pre_audit_gate,
    )
    from fused_bf16_alibi_decode import compile_sm86_ptx_gate, verify_triton_interpret_parity
    from roofline import run_roofline_checks
    from tasks_v3 import TASKS_V3_NAMES, gen_copy_v2_fixed_legacy, gen_copy_v3, make_mixed_batch
    from train_and_falsify_stage3_v3_1 import (
        build_fair_adamw_param_groups,
        per_example_balanced_ce_loss,
        run_cpu_selftest as run_runner_cpu_selftest,
    )
    from vram_monitor import PhysicalVRAMMonitor, enforce_phase_vram, require, safe_vram_max

HARNESS_DIR = pathlib.Path(__file__).resolve().parent


class _SyncOpTracer(TorchDispatchMode):
    def __init__(self) -> None:
        super().__init__()
        self.scalar_ops = 0
        self.nonzero_ops = 0
        self.host_tensor_ops = 0

    def __torch_dispatch__(self, func, types, args=(), kwargs=None):
        name = str(func)
        if "_local_scalar_dense" in name:
            self.scalar_ops += 1
        if "nonzero" in name:
            self.nonzero_ops += 1
        if "lift_fresh" in name:
            self.host_tensor_ops += 1
        return func(*args, **(kwargs or {}))


def _make_v3_passing_fixture(proto: Stage3Protocol, target_flops: int) -> dict[str, Any]:
    exp_causal, exp_queries, exp_head_q, _ = expected_single_layer_decode_limits(
        proto.prefill_len, proto.decode_steps,
        n_attn_layers=proto.n_attn_layers_primary, attn_heads=proto.attn_heads,
        min_keep_clusters=proto.min_keep_clusters,
    )
    # Exact physically-realizable per-head fixed-archive partition (128 clusters, sum=4096, max=64):
    # [64]*16 + [32]*80 + [16]*32 = 1024 + 2560 + 512 = 4096 tokens/head; drop 66x32 + 32x16 = 2624 tokens/step/head!
    sizes_h = [64] * 16 + [32] * 80 + [16] * 32
    drops_h = [0] * 16 + [0] * 14 + [proto.decode_steps] * 66 + [proto.decode_steps] * 32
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
        alg_f = charged_train_flops_per_seq_v3(a, proto.seq_len, executed=False)
        exec_f = charged_train_flops_per_seq_v3(a, proto.seq_len, executed=True)
        n_ex = compute_exact_eq_work_examples(
            a, proto.seq_len, target_flops, charged_train_macs_per_seq_v3, flops_fn=charged_train_flops_per_seq_v3
        )
        n_ex_t = n_ex + 160
        has_p = (n_ex % proto.batch_size) != 0
        n_steps = ((n_ex // proto.batch_size) + (1 if has_p else 0)) + ((n_ex_t - n_ex) // proto.batch_size)
        from architecture_v3_1 import expected_profiled_mm_flops_per_seq_v3 as _exp_mm_fn
        arms[a] = {
            "steps": n_steps,
            "seen_examples": n_ex_t,
            "train_only_s": 139.8,
            "loss_mode": "per_example_balanced_ce",
            "wd_1d_zero": True,
            "warmup_steps_untimed": 2,
            "llama_sdpa_backend": ("flash" if a == "llama" else None),
            "cuda_step0_profiled_mm_flops_per_seq": _exp_mm_fn(a, proto.seq_len),
            "cuda_step0_profiled_sdpa_fwd_flops_per_seq": (167_772_160 if a == "llama" else None),
            "cuda_step0_profiled_sdpa_bwd_flops_per_seq": (419_430_400 if a == "llama" else None),
            "cuda_step0_profiled_flops_per_seq": (1_721_335_808 if a == "llama" else None),
            "eq_work_examples_actual": n_ex,
            "algorithmic_flops_eq_work": n_ex * alg_f,
            "executed_flops_eq_work": n_ex * exec_f,
            "eq_time_examples_actual": n_ex_t,
            "algorithmic_flops_eq_time": n_ex_t * alg_f,
            "executed_flops_eq_time": n_ex_t * exec_f,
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
                    "decode_attn_backend_used": ("triton_fused_bf16_alibi_decode" if a not in ("llama", "qwen4_mini") else None),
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
                    "prune_auto_gate_threshold": 0.50, "pruning_enabled_gate": True,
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


def run_all_tests() -> None:
    require(os.environ.get("CUDA_VISIBLE_DEVICES") == "", 'Set CUDA_VISIBLE_DEVICES="" for CPU tests')
    torch.set_num_threads(1)
    torch.set_num_interop_threads(1)
    torch.use_deterministic_algorithms(True)

    # 0. AST 0-bare-assert verification across ALL harness .py files!
    py_files = sorted(HARNESS_DIR.glob("*.py"))
    require(len(py_files) >= 6, f"Expected >=6 harness .py files, got {[p.name for p in py_files]}")
    for pf in py_files:
        tree = ast.parse(pf.read_text(encoding="utf-8"))
        n_assert = sum(isinstance(n, ast.Assert) for n in ast.walk(tree))
        require(n_assert == 0, f"{pf.name} contains {n_assert} bare asserts!")

    # --- Gate 1: 6-Arm Parameter Parity, Dual MACs, Hopper Guard, & Astra Kernel Plug-In Adapter ---
    p_counts = {a: count_params(build_arm_v3(a)) for a in STAGE3_ARMS}
    ref_p = p_counts["llama"]
    max_rel = max(abs(c - ref_p) / float(ref_p) for c in p_counts.values())
    require(max_rel <= 0.0005, f"Param parity exceeded: {max_rel:.5%}, {p_counts}")
    macs_alg = {a: charged_train_macs_per_seq_v3(a, 256, executed=False) for a in STAGE3_ARMS}
    macs_exec = {a: charged_train_macs_per_seq_v3(a, 256, executed=True) for a in STAGE3_ARMS}
    require(macs_exec["fc_static_deep_v3"] > macs_alg["fc_static_deep_v3"], "Expected exec > alg MACs")
    # P1.4 + R4 P0.1: Verify executed FLOPs match exact CPU forward+backward operator profiling (0-FLOP residual on qwen4_mini!)
    from torch.utils._python_dispatch import TorchDispatchMode as _TDM
    import baselines_v3 as _b3

    class _ExactMacCounter(_TDM):
        def __init__(self) -> None:
            self.macs = 0

        def __torch_dispatch__(self, func, types, args=(), kwargs=None):
            kwargs = kwargs or {}
            name = str(func)
            if name == "aten.mm.default":
                self.macs += int(args[0].shape[0] * args[0].shape[1] * args[1].shape[1])
            elif name == "aten.addmm.default":
                self.macs += int(args[1].shape[0] * args[1].shape[1] * args[2].shape[1])
            elif name == "aten.bmm.default":
                self.macs += int(args[0].shape[0] * args[0].shape[1] * args[0].shape[2] * args[1].shape[2])
            elif name == "aten.linalg_solve_triangular.default":
                a_sh, b_sh = args[0].shape, args[1].shape
                batch = 1
                for dim_v in a_sh[:-2]:
                    batch *= int(dim_v)
                n_s, nrhs = int(a_sh[-1]), int(b_sh[-1])
                tri = n_s * (n_s - 1) // 2 if bool(kwargs.get("unitriangular", False)) else n_s * (n_s + 1) // 2
                self.macs += batch * tri * nrhs
            elif name == "aten.convolution.default":
                out_c = func(*args, **kwargs)
                self.macs += int(out_c.shape[0] * out_c.shape[1] * out_c.shape[2] * args[1].shape[1] * args[1].shape[2])
                return out_c
            elif name == "aten.convolution_backward.default":
                self.macs += int(2 * args[0].shape[0] * args[0].shape[1] * args[0].shape[2] * args[2].shape[1] * args[2].shape[2])
            return func(*args, **kwargs)

    # Single Qwen GDN layer fwd (5,734,400) + bwd (12,288,000) exact MAC profiling
    q_p = torch.randn(1, 256, 4, 16, requires_grad=True)
    k_p = torch.randn(1, 256, 4, 16, requires_grad=True)
    v_p = torch.randn(1, 256, 8, 16, requires_grad=True)
    g_p = -torch.ones(1, 256, 8, requires_grad=True)
    b_p = torch.full((1, 256, 8), 0.5, requires_grad=True)
    with _ExactMacCounter() as _gf:
        _go, _ = _b3.chunk_gated_delta_rule(q_p, k_p, v_p, g_p, b_p, chunk_size=32)
    with _ExactMacCounter() as _gb:
        _go.sum().backward()
    require(_gf.macs == 5_734_400 and _gb.macs == 12_288_000, f"GDN fwd/bwd MAC mismatch: {_gf.macs}/{_gb.macs}")

    # Full qwen4_mini fwd+bwd profiled FLOPs == charged_train_flops_per_seq_v3(..., executed=True) (0-FLOP diff!)
    torch.manual_seed(370)
    x_prof = torch.randint(0, 256, (1, 256), dtype=torch.long)
    m_qp = build_arm_v3("qwen4_mini").float().train()
    with _ExactMacCounter() as _qmf:
        _qlg, _qax = m_qp(x_prof, targets=x_prof)
    with _ExactMacCounter() as _qmb:
        (_qlg.sum() + _qax).backward()
    prof_qwen_flops = 2 * (_qmf.macs + _qmb.macs)
    led_qwen_flops = charged_train_flops_per_seq_v3("qwen4_mini", 256, executed=True)
    require(prof_qwen_flops == led_qwen_flops == 1_186_332_672, f"Qwen executed FLOP mismatch: prof={prof_qwen_flops} != led={led_qwen_flops}")

    # R5 P0.1: Full llama math-SDPA CPU profiled FLOPs == charged_train_flops_per_seq_v3("llama", 256, True, "math") (0-FLOP diff!)
    m_lp = build_arm_v3("llama").float().train()
    m_lp.set_sdpa_backend("math")
    with _ExactMacCounter() as _lmf:
        _llg, _ = m_lp(x_prof)
    with _ExactMacCounter() as _lmb:
        _llg.sum().backward()
    prof_llama_math = 2 * (_lmf.macs + _lmb.macs)
    led_llama_math = charged_train_flops_per_seq_v3("llama", 256, executed=True, llama_sdpa_backend="math")
    require(
        prof_llama_math == led_llama_math == 1_929_904_128
        and all(blk.last_sdpa_backend_used == "math" for blk in m_lp.layers),
        f"Llama math-SDPA FLOP mismatch: prof={prof_llama_math} != led={led_llama_math}",
    )
    m_lp.set_sdpa_backend("flash")
    from torch.utils.flop_counter import FlopCounterMode as _FCM
    with _FCM(display=False) as _fl_f:
        _llg_fl, _ = m_lp(x_prof)
    with _FCM(display=False) as _fl_b:
        _llg_fl.sum().backward()
    fl_f_ops = {str(k): v for k, v in _fl_f.get_flop_counts().get("Global", {}).items()}
    fl_b_ops = {str(k): v for k, v in _fl_b.get_flop_counts().get("Global", {}).items()}
    fl_sdpa_f = sum(v for k, v in fl_f_ops.items() if "scaled_dot_product" in k)
    fl_sdpa_b = sum(v for k, v in fl_b_ops.items() if "scaled_dot_product" in k)
    fl_mm_tot = fl_f_ops.get("aten.mm", 0) + fl_b_ops.get("aten.mm", 0)
    require(
        all(blk.last_sdpa_backend_used == "flash" for blk in m_lp.layers)
        and fl_mm_tot == 1_426_587_648
        and fl_sdpa_f > 0 and 2 * fl_sdpa_b == 5 * fl_sdpa_f,
        f"Llama Flash-only SDPA profiling/2.5x-bwd check failed: mm={fl_mm_tot}, sdpa_f={fl_sdpa_f}, sdpa_b={fl_sdpa_b}",
    )
    led_llama_flash = charged_train_flops_per_seq_v3("llama", 256, executed=True, llama_sdpa_backend="flash")
    require(led_llama_flash == 1_721_335_808, f"Unexpected Llama flash FLOPs: {led_llama_flash}")

    # Confirm ALL 4 confirmatory arms hit <=0.05% executed-FLOP EqW parity (Llama Flash target = 10.631T!)
    t_eqw_flops = 6176 * led_llama_flash
    for a_eq in STAGE3_CORE_ARMS:
        ex_eq = compute_exact_eq_work_examples(a_eq, 256, t_eqw_flops, charged_train_macs_per_seq_v3, flops_fn=charged_train_flops_per_seq_v3)
        ef_eq = ex_eq * charged_train_flops_per_seq_v3(a_eq, 256, executed=True)
        rel_eq = abs(ef_eq - t_eqw_flops) / float(t_eqw_flops)
        require(rel_eq <= 0.0005, f"Arm {a_eq} EqW executed FLOP drift {rel_eq:.5%} > 0.05% (ex={ex_eq})")

    # Verify executed FC train FLOPs include exact 3,590,324,224 fused HD GEMM FLOPs/batch16 (roofline.py)!
    f_exec_v3 = charged_train_flops_per_seq_v3("fc_static_deep_v3", 256, executed=True)
    f_alg_v3 = charged_train_flops_per_seq_v3("fc_static_deep_v3", 256, executed=False)
    # Batch16 HD GEMM FLOPs = 3,590,324,224 vs alg HD state FLOPs = 6 * 16 * 256 * 4 * 3072 = 301,989,888
    # Plus attn dense pairs delta: 6 * 16 * (256*257 - 256*259//2) * 256 = 802,160,640
    exp_exec_delta_b16 = (3_590_324_224 - 6 * 16 * 256 * 4 * 3072) + 6 * 16 * (256 * 257 - 256 * 259 // 2) * 256
    require(16 * (f_exec_v3 - f_alg_v3) == exp_exec_delta_b16, f"Executed FLOPs HD GEMM ledger mismatch: {16*(f_exec_v3-f_alg_v3)} != {exp_exec_delta_b16}")

    # Dory 2.0 Hopper Guard positive & negative checks
    ok_sm86, _ = check_hopper_triton_guard(compute_capability=(8, 6), env={}, triton_version="3.1.0")
    ok_h_bad_env, _ = check_hopper_triton_guard(compute_capability=(9, 0), env={}, triton_version="3.7.1")
    ok_h_bad_ver, _ = check_hopper_triton_guard(compute_capability=(9, 0), env={"FLA_TILELANG": "0"}, triton_version="3.6.0")
    ok_h_good, _ = check_hopper_triton_guard(compute_capability=(9, 0), env={"FLA_TILELANG": "0"}, triton_version="3.7.1")
    require(ok_sm86 and (not ok_h_bad_env) and (not ok_h_bad_ver) and ok_h_good, "Hopper Dory 2.0 guard check failed")

    # Astra Householder-Delta Plug-In Adapter test (verifies clean dispatch & exact parity!)
    called_plugin = [0]

    def _mock_astra_hd(q, k, v, g, beta, chunk_size=32, initial_state=None, output_final_state=False):
        called_plugin[0] += 1
        return chunk_gated_delta_rule_ref(q, k, v, g, beta, chunk_size=chunk_size, initial_state=initial_state, output_final_state=output_final_state)

    torch.manual_seed(370)
    m_ref_p = build_arm_v3("fc_static_deep_v3", hd_backend="ref").float().eval()
    m_plg_p = build_arm_v3("fc_static_deep_v3", hd_backend="auto").float().eval()
    m_plg_p.load_state_dict(m_ref_p.state_dict())
    x_plg = torch.randint(0, 256, (1, 40), dtype=torch.long)
    register_householder_delta_kernel(_mock_astra_hd)
    try:
        with torch.no_grad():
            l_ref_p, _ = m_ref_p(x_plg)
            l_plg_p, _ = m_plg_p(x_plg)
    finally:
        register_householder_delta_kernel(None)
    require(called_plugin[0] == 4 and float((l_ref_p - l_plg_p).abs().max().item()) == 0.0, f"HD plug-in mismatch: calls={called_plugin[0]}")

    # Direct CPU FP64 parity against Astra's ACTUAL sibling fused_householder_delta.py!
    astra_hd_path = HARNESS_DIR / "fused_householder_delta.py"
    require(astra_hd_path.is_file(), f"Missing Astra kernel: {astra_hd_path}")
    import importlib.util as _ilu
    _sp = _ilu.spec_from_file_location("_stage3_astra_hd_verify", astra_hd_path)
    require(_sp is not None and _sp.loader is not None, "Cannot load Astra HD module")
    _mod_hd = _ilu.module_from_spec(_sp)
    _sp.loader.exec_module(_mod_hd)
    gen_hd = torch.Generator(device="cpu").manual_seed(375)
    q_hd = torch.randn(2, 40, 4, 16, dtype=torch.float64, generator=gen_hd)
    k_hd = torch.randn(2, 40, 4, 16, dtype=torch.float64, generator=gen_hd)
    v_hd = torch.randn(2, 40, 4, 16, dtype=torch.float64, generator=gen_hd)
    g_hd = -F.softplus(torch.randn(2, 40, 4, dtype=torch.float64, generator=gen_hd) - 2.0)
    b_hd = 2.0 * torch.sigmoid(torch.randn(2, 40, 4, dtype=torch.float64, generator=gen_hd))
    y_ref_hd, s_ref_hd = chunk_gated_delta_rule_ref(q_hd, k_hd, v_hd, g_hd, b_hd, chunk_size=32, output_final_state=True)
    y_ast_hd, s_ast_hd = _mod_hd.fused_householder_delta(q_hd, k_hd, v_hd, g_hd, b_hd, chunk_size=32, output_final_state=True)
    # R5 P1.1: Verify fused_householder_delta exposes its actual post-execution backend ("fallback" on CPU FP64!)
    require(hasattr(_mod_hd, "get_last_hd_backend") and _mod_hd.get_last_hd_backend() == "fallback", f"Expected fallback HD backend on CPU FP64, got {getattr(_mod_hd, 'get_last_hd_backend', lambda: None)()}")
    astra_hd_err = max(float((y_ref_hd - y_ast_hd).abs().max().item()), float((s_ref_hd - s_ast_hd).abs().max().item()))
    require(astra_hd_err <= 1e-12, f"Astra fused_householder_delta FP64 parity exceeded 1e-12: {astra_hd_err}")
    # GQA 2->4 head parity between harness ref & Astra fused_householder_delta (R1 Audit P1)
    q_gqa = torch.randn(1, 35, 2, 16, dtype=torch.float64, generator=gen_hd)
    k_gqa = torch.randn(1, 35, 2, 16, dtype=torch.float64, generator=gen_hd)
    v_gqa = torch.randn(1, 35, 4, 16, dtype=torch.float64, generator=gen_hd)
    g_gqa = -F.softplus(torch.randn(1, 35, 4, dtype=torch.float64, generator=gen_hd) - 2.0)
    b_gqa = 2.0 * torch.sigmoid(torch.randn(1, 35, 4, dtype=torch.float64, generator=gen_hd))
    y_ref_gqa, _ = chunk_gated_delta_rule_ref(q_gqa, k_gqa, v_gqa, g_gqa, b_gqa, chunk_size=32)
    y_ast_gqa, _ = _mod_hd.fused_householder_delta(q_gqa, k_gqa, v_gqa, g_gqa, b_gqa, chunk_size=32)
    gqa_err = float((y_ref_gqa - y_ast_gqa).abs().max().item())
    require(gqa_err <= 1e-12, f"GQA 2->4 HD parity failed: {gqa_err}")

    # Regression test: sibling-loader backend attestation path (catches sys.modules key drift like '_stage3_ext_' -> 'unknown'!)
    arch_src_txt = (HARNESS_DIR / "architecture_v3_1.py").read_text(encoding="utf-8")
    require("_stage3_ext_" not in arch_src_txt, "Stale _stage3_ext_ sys.modules lookup key found in architecture_v3_1.py")
    sib_hd_fn = _try_load_sibling_kernel("fused_householder_delta.py", ("fused_householder_delta",))
    sib_hd_be = _try_load_sibling_kernel("fused_householder_delta.py", ("get_last_hd_backend",))
    require(sib_hd_fn is not None and sib_hd_be is not None and sib_hd_fn.__module__ == sib_hd_be.__module__, "HD sibling loader module mismatch")
    sib_al_fn = _try_load_sibling_kernel("fused_bf16_alibi_decode.py", ("fused_bf16_alibi_decode",))
    sib_al_be = _try_load_sibling_kernel("fused_bf16_alibi_decode.py", ("get_last_alibi_decode_backend",))
    require(sib_al_fn is not None and sib_al_be is not None and sib_al_fn.__module__ == sib_al_be.__module__, "ALiBi sibling loader module mismatch")
    sib_sg_fn = _try_load_sibling_kernel("fused_sparse_gather_attn.py", ("fused_sparse_gather_attn",))
    require(sib_sg_fn is not None, "Sparse-gather sibling loader failed")
    # 1) CPU chunk_householder_delta(..., backend="triton") must fail closed on BOTH FP64 and FP32 non-CUDA tensors
    cpu_triton_rej_fp64 = False
    try:
        chunk_householder_delta(q_hd, k_hd, v_hd, g_hd, b_hd, chunk_size=32, backend="triton")
    except RuntimeError:
        cpu_triton_rej_fp64 = True
    cpu_triton_rej_fp32 = False
    try:
        chunk_householder_delta(q_hd.float(), k_hd.float(), v_hd.float(), g_hd.float(), b_hd.float(), chunk_size=32, backend="triton")
    except RuntimeError:
        cpu_triton_rej_fp32 = True
    require(cpu_triton_rej_fp64 and cpu_triton_rej_fp32, "chunk_householder_delta(backend='triton') failed to reject CPU tensors")
    # 2) _dispatch_sibling_hd_kernel(..., backend="auto") reads REAL 'fallback' (NEVER 'unknown'!) from sibling module
    y_sib_hd, s_sib_hd = _dispatch_sibling_hd_kernel(q_hd, k_hd, v_hd, g_hd, b_hd, chunk_size=32, output_final_state=True, backend="auto")
    require(
        sib_hd_be() == "fallback" and get_last_hd_backend_used() == "python_fallback"
        and max(float((y_ref_hd - y_sib_hd).abs().max().item()), float((s_ref_hd - s_sib_hd).abs().max().item())) <= 1e-12,
        f"Sibling HD auto attestation mismatch: raw={sib_hd_be()}, mapped={get_last_hd_backend_used()}",
    )
    # 3) _dispatch_sibling_hd_kernel(..., backend="triton") rejects 'fallback' with exact message naming 'fallback' (NOT 'unknown'!)
    sib_fb_msg = ""
    try:
        _dispatch_sibling_hd_kernel(q_hd, k_hd, v_hd, g_hd, b_hd, chunk_size=32, backend="triton")
    except RuntimeError as exc_fb:
        sib_fb_msg = str(exc_fb)
    require("executed 'fallback'" in sib_fb_msg and "executed 'unknown'" not in sib_fb_msg, f"Unexpected HD fail-closed error: {sib_fb_msg}")
    # 4) When sibling reports 'triton' on the loaded sibling module, _dispatch_sibling_hd_kernel(backend='triton') passes and attests 'triton_fused_hd'
    sib_hd_mod = sys.modules[sib_hd_fn.__module__]
    orig_sib_fn = sib_hd_mod.fused_householder_delta
    orig_sib_bk = sib_hd_mod._LAST_BACKEND
    try:
        def _sim_triton_hd(q, k, v, g, beta, chunk_size=32, initial_state=None, output_final_state=False):
            sib_hd_mod._LAST_BACKEND = "triton"
            return sib_hd_mod.householder_delta_chunk_vectorized(
                q, k, v, g, beta, chunk_size=chunk_size, initial_state=initial_state, output_final_state=output_final_state,
            )
        sib_hd_mod.fused_householder_delta = _sim_triton_hd
        y_sim_tr, _ = _dispatch_sibling_hd_kernel(q_hd, k_hd, v_hd, g_hd, b_hd, chunk_size=32, backend="triton")
        require(
            get_last_hd_backend_used() == "triton_fused_hd" and float((y_ref_hd - y_sim_tr).abs().max().item()) <= 1e-12,
            f"Simulated Triton HD sibling attestation failed: {get_last_hd_backend_used()}",
        )
        # Also confirm 'triton_interpret' is strictly rejected when backend='triton'
        def _sim_interp_hd(q, k, v, g, beta, chunk_size=32, initial_state=None, output_final_state=False):
            sib_hd_mod._LAST_BACKEND = "triton_interpret"
            return sib_hd_mod.householder_delta_chunk_vectorized(
                q, k, v, g, beta, chunk_size=chunk_size, initial_state=initial_state, output_final_state=output_final_state,
            )
        sib_hd_mod.fused_householder_delta = _sim_interp_hd
        interp_rej = False
        try:
            _dispatch_sibling_hd_kernel(q_hd, k_hd, v_hd, g_hd, b_hd, chunk_size=32, backend="triton")
        except RuntimeError as exc_int:
            interp_rej = "executed 'triton_interpret'" in str(exc_int)
        require(interp_rej, "backend='triton' failed to reject triton_interpret")
    finally:
        sib_hd_mod.fused_householder_delta = orig_sib_fn
        sib_hd_mod._LAST_BACKEND = orig_sib_bk

    print(f"[Gate 1 PASS] AST_asserts=0 ({len(py_files)} files) | 6-arm param max_delta={max_rel*100:.4f}%<=0.05% (v3={p_counts['fc_static_deep_v3']}) | HopperGuard=OK | AstraHD_FP64={astra_hd_err:.2e} GQA={gqa_err:.2e} SiblingAttest=OK")

    # --- Gate 2: FP64 + BF16(L=520, 256/257 & 512/513/514) Causality + NaN fail-closed + Parity + 0/0/0 Syncs + 0 Dead Tensors ---
    ok_g5, g5 = check_g5_fp64_causal_leak(arms=STAGE3_ARMS, seq_len=32, bf16_seq_len=520, seed=370, tol=1e-12)
    require(
        ok_g5 and all(v == 0.0 for v in g5["leaks"].values()) and all(v == 0.0 for v in g5["bf16_leaks"].values()),
        f"G5 FP64/BF16(520) causal leak failed: {g5}",
    )
    # NaN fail-closed check on verify_fp64_causal_leak & verify_bf16_causal_leak (R1 Audit P0)
    m_nan = build_arm_v3("fc_static_deep_v3").float()
    with torch.no_grad():
        m_nan.lm_head.weight.fill_(float("nan"))
    require(
        math.isinf(verify_fp64_causal_leak("fc_static_deep_v3", m_nan, seq_len=16))
        and math.isinf(verify_bf16_causal_leak("fc_static_deep_v3", m_nan, seq_len=32, cuts=(16,))),
        "Causality oracle failed to poison NaN logits to inf",
    )

    seq_bytes = list(b"Stage-3 Hybrid ALiBi+NoPE Conv2-K exact parity check!\n\t\x00\xff")[:27]
    x_par = torch.tensor([seq_bytes], dtype=torch.long)
    max_stream_err, max_prefill_err, max_static_err = 0.0, 0.0, 0.0
    for arm in ("fc_v3_nope_warm", "fc_v3_alibi_only", "fc_v3_conv2k_only", "fc_static_deep_v3"):
        torch.manual_seed(371)
        m = build_arm_v3(arm).double().eval()
        with torch.no_grad():
            par_l, _ = m(x_par)
            st = FCStaticDeepV3Stream(m, certified_delta=0.0)
            inc = torch.stack([st.step(c) for c in seq_bytes], dim=0)
            max_stream_err = max(max_stream_err, float((par_l[0] - inc).abs().max().item()))

            st_pf = FCStaticDeepV3Stream(m, certified_delta=0.0)
            pf_last = st_pf.prefill(seq_bytes[:19])
            max_prefill_err = max(max_prefill_err, float((pf_last - par_l[0, 18]).abs().max().item()))
            for pos in range(19, len(seq_bytes)):
                l_pos = st_pf.step_tensor(torch.tensor([seq_bytes[pos]], dtype=torch.long))
                max_prefill_err = max(max_prefill_err, float((l_pos - par_l[0, pos]).abs().max().item()))

            sd = StaticFCStaticDeepV3Decoder(m, max_len=32)
            sd_last = sd.prefill(seq_bytes[:19])
            max_static_err = max(max_static_err, float((sd_last - par_l[0, 18]).abs().max().item()))
            for pos in range(19, len(seq_bytes)):
                l_pos = sd.step_tensor(torch.tensor([seq_bytes[pos]], dtype=torch.long), torch.tensor([pos + 1], dtype=torch.long))
                max_static_err = max(max_static_err, float((l_pos - par_l[0, pos]).abs().max().item()))
    require(max_stream_err < 1e-12 and max_prefill_err < 1e-12 and max_static_err < 1e-12, (max_stream_err, max_prefill_err, max_static_err))

    # Zero host syncs (0/0/0) across eager, sparse, and static decode on fc_static_deep_v3!
    torch.manual_seed(372)
    m_bf = build_arm_v3("fc_static_deep_v3").to(torch.bfloat16).eval()
    tok1 = torch.tensor([42], dtype=torch.long)
    slot67 = torch.tensor([67], dtype=torch.long)
    pref66 = list(range(66))
    with torch.no_grad():
        for lbl, runner in [
            ("v3_eager", lambda: FCStaticDeepV3Stream(m_bf, certified_delta=0.0)),
            ("v3_sparse", lambda: FCStaticDeepV3Stream(m_bf, certified_delta=1e-3)),
        ]:
            st_s = runner()
            st_s.prefill(pref66)
            with _SyncOpTracer() as tr:
                _ = st_s.step_tensor(tok1, sync_telemetry=False).argmax()
            require(tr.scalar_ops == 0 and tr.nonzero_ops == 0 and tr.host_tensor_ops == 0, f"Sync leak in {lbl}: {tr.scalar_ops}/{tr.nonzero_ops}/{tr.host_tensor_ops}")
        sd_s = StaticFCStaticDeepV3Decoder(m_bf, max_len=80)
        require(
            sd_s._alibi_slopes_f32.dtype == torch.float32
            and sd_s._alibi_slopes_f32.is_contiguous()
            and sd_s._alibi_slopes_f32.tolist() == [0.0625, 0.015625, 0.0, 0.0],
            f"Pre-cached FP32 ALiBi slopes mismatch: {sd_s._alibi_slopes_f32}",
        )
        sd_s.prefill(pref66)
        with _SyncOpTracer() as tr:
            _ = sd_s.step_tensor(tok1, slot67).argmax()
        require(tr.scalar_ops == 0 and tr.nonzero_ops == 0 and tr.host_tensor_ops == 0, f"Sync leak in v3_static: {tr.scalar_ops}/{tr.nonzero_ops}/{tr.host_tensor_ops}")

    # Zero dead tensors across all 4 FC v3 arms (including k_conv2 & log_temp!)
    x_g = torch.randint(0, 256, (2, 48), dtype=torch.long)
    y_g = torch.randint(0, 256, (2, 48), dtype=torch.long)
    for arm in ("fc_v3_nope_warm", "fc_v3_alibi_only", "fc_v3_conv2k_only", "fc_static_deep_v3"):
        torch.manual_seed(373)
        mg = build_arm_v3(arm).double()
        mg.set_ent_reg_progress(0.60)
        lg, ax = mg(x_g, targets=y_g)
        (F.cross_entropy(lg.reshape(-1, 256), y_g.reshape(-1)) + ax).backward()
        dead = [n for n, p in mg.named_parameters() if p.grad is None or (not bool(torch.isfinite(p.grad).all().item())) or float(p.grad.abs().max().item()) == 0.0]
        require(len(dead) == 0, f"Dead tensors in {arm}: {dead}")
    print(f"[Gate 2 PASS] FP64+BF16(520) leak=0.0 ALL 6 arms (NaN->inf=OK) | stream={max_stream_err:.2e} prefill={max_prefill_err:.2e} static={max_static_err:.2e} | 0/0/0 syncs | 0 dead tensors")

    # --- Gate 3: Certified ALiBi + NoPE Archive Pruning Soundness, R2-4 Fault Injection, & Delayed Cosine Schedule ---
    require(
        delayed_cosine_ent_coef(0.0) == 0.0
        and delayed_cosine_ent_coef(0.20) == 0.0
        and abs(delayed_cosine_ent_coef(0.60) - 0.0025) < 1e-12
        and abs(delayed_cosine_ent_coef(1.0) - 0.005) < 1e-12,
        "Delayed cosine entropy schedule mismatch",
    )
    torch.manual_seed(374)
    H_t, dk, dv, n_tok = 4, 32, 32, 1024
    k_null = F.normalize(torch.randn(H_t, dk, dtype=torch.float64), dim=-1)
    v_null = torch.randn(H_t, dv, dtype=torch.float64)
    keys_all = torch.zeros(H_t, n_tok, dk, dtype=torch.float64)
    vals_all = torch.randn(H_t, n_tok, dv, dtype=torch.float64) * 0.5
    for h in range(H_t):
        centers = F.normalize(torch.randn(32, dk, dtype=torch.float64), dim=-1) * math.sqrt(dk)
        for i in range(n_tok):
            k_i = centers[i % 32] + 0.12 * torch.randn(dk, dtype=torch.float64)
            keys_all[h, i] = k_i / k_i.pow(2).mean().sqrt()
    slopes_hyb = (0.0625, 0.015625, 0.0, 0.0)
    arch_v3 = ClusteredCertifiedArchiveV3(k_null, v_null, alibi_slopes=slopes_hyb, n_clusters=64, n_iters=6)
    arch_v3.build_prefill_clusters(keys_all, vals_all, chronological=False)
    scale_25 = math.exp(2.5) / math.sqrt(dk)
    q_hyb = torch.stack([keys_all[h, 950] * scale_25 for h in range(H_t)], dim=0)
    y_hyb = arch_v3.query(q_hyb, delta=1e-3, min_keep_clusters=2, query_pos=1024)
    ok_hyb, rat_hyb = arch_v3.verify_query_certificate(q_hyb, y_hyb, delta=1e-3, query_pos=1024)
    hyb_prune = arch_v3.last_pruned_tokens / max(1, arch_v3.last_total_causal_tokens)
    require(ok_hyb and rat_hyb <= 1.0 and hyb_prune >= 0.70, f"Hybrid ALiBi+NoPE cert pruning failed: ok={ok_hyb}, rat={rat_hyb}, prune={hyb_prune}")
    # R2-4 standalone fault injection: corrupt m_lb & verify rejection!
    saved_mlb = arch_v3.last_m_lb.clone()
    arch_v3.last_m_lb = torch.full_like(saved_mlb, 1024.0)
    ok_bad_mlb, _ = arch_v3.verify_query_certificate(q_hyb, y_hyb, delta=1e-3, query_pos=1024)
    arch_v3.last_m_lb = saved_mlb
    require(not ok_bad_mlb, "R2-4 FAIL-OPEN: corrupted m_lb=1024 accepted on Hybrid ALiBi+NoPE archive!")

    # Pluggable WD-CSD Kubo-Ando congruence verification (anisotropic Q/K -> 0 violations + tighter or equal pruning!)
    torch.manual_seed(376)
    d_wd = 16
    scale_q = torch.tensor([4.0] * 4 + [0.25] * 12, dtype=torch.float64)
    scale_k = torch.tensor([0.25] * 4 + [4.0] * 12, dtype=torch.float64)
    k_aniso = torch.randn(2, 256, d_wd, dtype=torch.float64) * scale_k
    v_aniso = torch.randn(2, 256, d_wd, dtype=torch.float64) * 0.5
    q_cal_aniso = (torch.randn(2, 64, d_wd, dtype=torch.float64) * scale_q) * 2.0
    arch_wd = ClusteredCertifiedArchiveV3(torch.zeros(2, d_wd, dtype=torch.float64), torch.zeros(2, d_wd, dtype=torch.float64), alibi_slopes=(0.0625, 0.0), n_clusters=32)
    arch_wd.build_prefill_clusters(k_aniso, v_aniso, chronological=False)
    q_probe_wd = q_cal_aniso[:, 0, :] * 3.0
    _ = arch_wd.query(q_probe_wd, delta=1e-3, min_keep_clusters=2, query_pos=256)
    pruned_raw_wd = arch_wd.last_pruned_tokens
    wd_cal_info = arch_wd.calibrate_wd_csd(q_cal_aniso, metric_mode="wd_csd")
    y_wd_sp = arch_wd.query(q_probe_wd, delta=1e-3, min_keep_clusters=2, query_pos=256)
    ok_wd_cert, rat_wd = arch_wd.verify_query_certificate(q_probe_wd, y_wd_sp, delta=1e-3, query_pos=256)
    pruned_after_wd = arch_wd.last_pruned_tokens
    require(
        ok_wd_cert and rat_wd <= 1.0 and wd_cal_info["invariance_err_fp64"] <= 1e-11
        and pruned_after_wd >= pruned_raw_wd,
        f"WD-CSD congruence failed: ok={ok_wd_cert}, rat={rat_wd}, info={wd_cal_info}, raw={pruned_raw_wd}, wd={pruned_after_wd}",
    )
    # R1 Audit P0 regression: accepted inverse residual ~9e-12 with exact dot 1.0 MUST yield u_wd >= 1.0 (0 viol!)
    arch_res = ClusteredCertifiedArchiveV3(torch.zeros(1, 4, dtype=torch.float64), torch.zeros(1, 4, dtype=torch.float64), alibi_slopes=(0.0,), n_clusters=2)
    k_res = torch.tensor([[[1.0, 0.0, 0.0, 0.0], [-1.0, 0.0, 0.0, 0.0]]], dtype=torch.float64)
    v_res = torch.ones(1, 2, 4, dtype=torch.float64)
    arch_res.build_prefill_clusters(k_res, v_res, chronological=True, block_size=2)
    eye4 = torch.eye(4, dtype=torch.float64).unsqueeze(0)
    lq_res = eye4.clone()
    lk_res = eye4.clone()
    lk_res[0, 0, 0] = 1.0 - 9.0e-12  # ||L_q @ L_k_inv - I||_F = 9e-12 < tol=1e-11!
    inv_res_seen = arch_res.set_wd_csd_congruence(lq_res, lk_res, tol=1e-11)
    q_res = torch.tensor([[1.0, 0.0, 0.0, 0.0]], dtype=torch.float64)
    ub_res = float(arch_res.block_upper_bounds(q_res, query_pos=2)[0, 0].item())
    require(inv_res_seen > 8.0e-12 and ub_res >= 1.0, f"WD-CSD 9e-12 inverse-residual unsound: ub={ub_res:.16f} < 1.0")

    # R2 Audit P0.1 regression: q=2^20, k=8, opposite unit values at dist 1 & 3 (slope=1/16) in FP32-logit gather -> 0 cert viol!
    q_big = torch.zeros(1, 32, dtype=torch.bfloat16); q_big[0, 0] = float(2**20)
    k_big = torch.zeros(1, 4, 32, dtype=torch.bfloat16)
    k_big[0, 1, 0] = 8.0; k_big[0, 3, 0] = 8.0  # at query_pos=4 -> dist 3 (pos 1) & dist 1 (pos 3)
    v_big = torch.zeros(1, 4, 32, dtype=torch.bfloat16)
    v_big[0, 1, 0] = 1.0; v_big[0, 3, 0] = -1.0
    arch_big = ClusteredCertifiedArchiveV3(torch.zeros(1, 32, dtype=torch.bfloat16), torch.zeros(1, 32, dtype=torch.bfloat16), alibi_slopes=(0.0625,), n_clusters=2)
    arch_big.build_prefill_clusters(k_big, v_big, chronological=True, block_size=2)

    def _sim_fp32_gather(q_scaled, *, k_clus, v_clus, clus_mask, kept_cluster_mask, k_base, v_base, base_bias, clus_bias, logit_accum_dtype):
        acc_dt = torch.float64 if logit_accum_dtype == "float64" else torch.float32
        Hq, Cq, Mq, Dq = k_clus.shape
        kt = clus_mask & kept_cluster_mask.unsqueeze(-1)
        sb = (q_scaled.to(acc_dt).unsqueeze(1) @ k_base.to(acc_dt).transpose(-1, -2)).squeeze(1) + base_bias.to(acc_dt)
        sc = ((q_scaled.to(acc_dt).unsqueeze(1) @ k_clus.to(acc_dt).reshape(Hq, Cq * Mq, Dq).transpose(-1, -2)).squeeze(1) + clus_bias.to(acc_dt).reshape(Hq, Cq * Mq)).masked_fill(~kt.reshape(Hq, Cq * Mq), float("-inf"))
        pr = F.softmax(torch.cat((sb, sc), dim=-1), dim=-1)
        nb = k_base.shape[1]
        return ((pr[:, :nb].unsqueeze(1) @ v_base.to(acc_dt)).squeeze(1) + (pr[:, nb:].unsqueeze(1) @ v_clus.to(acc_dt).reshape(Hq, Cq * Mq, Dq)).squeeze(1)).to(q_scaled.dtype)

    register_sparse_gather_kernel(_sim_fp32_gather)
    try:
        y_big = arch_big.query(q_big, delta=1e-3, min_keep_clusters=1, query_pos=4, sparse_backend="triton")
    finally:
        register_sparse_gather_kernel(None)
    ok_big, rat_big = arch_big.verify_query_certificate(q_big, y_big, delta=1e-3, query_pos=4)
    # R3 Audit P0.2: Default certified_error_bound(1e-3) WITHOUT optional args MUST also bound q=2^20,k=8!
    bnd_default_big = arch_big.certified_error_bound(1e-3)
    require(ok_big and rat_big <= 1.0 and math.isfinite(bnd_default_big) and bnd_default_big >= 0.0625,
            f"P0.1/P0.2 q=2^20,k=8 cert failed: ok={ok_big}, rat={rat_big}, def_bnd={bnd_default_big}")

    # R3 Audit P0.1: Future-key enclosure leakage (perturbing ONLY key 23 produces EXACT 0.0 change at query 22,
    # tested across BOTH chronological + k-means AND with WD-CSD + FP32-gather enabled!)
    torch.manual_seed(381)
    k_l22 = torch.randn(2, 32, 16, dtype=torch.bfloat16)
    v_l22 = torch.randn(2, 32, 16, dtype=torch.bfloat16)
    k_l22_alt = k_l22.clone(); k_l22_alt[:, 23, :] = 12.0
    v_l22_alt = v_l22.clone(); v_l22_alt[:, 23, :] = -9.0
    q_l22 = torch.randn(2, 16, dtype=torch.bfloat16) * 4.0
    q_cal22 = torch.randn(2, 16, 16, dtype=torch.bfloat16)
    for is_chron, sp_bk in ((True, "ref"), (True, "triton"), (False, "triton")):
        a_l1 = ClusteredCertifiedArchiveV3(torch.zeros(2, 16, dtype=torch.bfloat16), torch.zeros(2, 16, dtype=torch.bfloat16), alibi_slopes=(0.0625, 0.0), n_clusters=4)
        a_l2 = ClusteredCertifiedArchiveV3(torch.zeros(2, 16, dtype=torch.bfloat16), torch.zeros(2, 16, dtype=torch.bfloat16), alibi_slopes=(0.0625, 0.0), n_clusters=4)
        a_l1.build_prefill_clusters(k_l22, v_l22, chronological=is_chron, block_size=8)
        a_l2.build_prefill_clusters(k_l22_alt, v_l22_alt, chronological=is_chron, block_size=8)
        _ = a_l1.calibrate_wd_csd(q_cal22, metric_mode="wd_csd")
        _ = a_l2.calibrate_wd_csd(q_cal22, metric_mode="wd_csd")
        register_sparse_gather_kernel(_sim_fp32_gather if sp_bk == "triton" else None)
        try:
            y_l1 = a_l1.query(q_l22, delta=1e-3, min_keep_clusters=1, query_pos=22, sparse_backend=sp_bk)
            y_l2 = a_l2.query(q_l22, delta=1e-3, min_keep_clusters=1, query_pos=22, sparse_backend=sp_bk)
        finally:
            register_sparse_gather_kernel(None)
        ok_l1, _ = a_l1.verify_query_certificate(q_l22, y_l1, delta=1e-3, query_pos=22)
        ok_l2, _ = a_l2.verify_query_certificate(q_l22, y_l2, delta=1e-3, query_pos=22)
        require(torch.equal(y_l1, y_l2) and ok_l1 and ok_l2, f"P0.1 key-23 leaked to query-22 (chron={is_chron}, bk={sp_bk}): diff={(y_l1-y_l2).abs().max().item()}, ok={ok_l1}/{ok_l2}")

    # R3 Audit P0.3: Mixed-precision FP32 prefill keys -> BF16 archive storage -> 0 violations!
    torch.manual_seed(382)
    k_fp32_pf = torch.randn(2, 64, 32, dtype=torch.float32) * 3.0
    v_fp32_pf = torch.randn(2, 64, 32, dtype=torch.float32)
    arch_mp = ClusteredCertifiedArchiveV3(torch.zeros(2, 32, dtype=torch.bfloat16), torch.zeros(2, 32, dtype=torch.bfloat16), alibi_slopes=(0.0625, 0.0), n_clusters=8)
    arch_mp.build_prefill_clusters(k_fp32_pf, v_fp32_pf, chronological=False)
    q_mp = k_fp32_pf[:, 0, :].to(torch.bfloat16) * 2.5
    register_sparse_gather_kernel(_sim_fp32_gather)
    try:
        y_mp = arch_mp.query(q_mp, delta=1e-3, min_keep_clusters=2, query_pos=64, sparse_backend="triton")
    finally:
        register_sparse_gather_kernel(None)
    ok_mp, rat_mp = arch_mp.verify_query_certificate(q_mp, y_mp, delta=1e-3, query_pos=64)
    require(ok_mp and rat_mp <= 1.0, f"P0.3 FP32-prefill->BF16-archive cert failed: ok={ok_mp}, rat={rat_mp}")

    # R4 Audit P0.2: FP32 archive + BF16 query + constant value 1.00390625, delta=0.001 (NO kernel override!) -> default bound PASS!
    const_v = 1.00390625
    arch_mp2 = ClusteredCertifiedArchiveV3(torch.zeros(1, 32, dtype=torch.float32), torch.full((1, 32), const_v, dtype=torch.float32), alibi_slopes=(0.0,), n_clusters=2)
    arch_mp2.build_prefill_clusters(torch.zeros(1, 4, 32, dtype=torch.float32), torch.full((1, 4, 32), const_v, dtype=torch.float32), chronological=True, block_size=2)
    q_mp2 = torch.zeros(1, 32, dtype=torch.bfloat16)
    y_mp2 = arch_mp2.query(q_mp2, delta=1e-3, min_keep_clusters=1, query_pos=4, sparse_backend="ref")
    err_mp2 = float((y_mp2.double() - const_v).pow(2).sum(dim=-1).sqrt().max().item())
    bnd_mp2 = arch_mp2.certified_error_bound(1e-3)
    ok_mp2, rat_mp2 = arch_mp2.verify_query_certificate(q_mp2, y_mp2, delta=1e-3, query_pos=4)
    require(ok_mp2 and rat_mp2 <= 1.0 and math.isfinite(bnd_mp2) and err_mp2 <= bnd_mp2, f"R4 P0.2 FP32-archive/BF16-query underbound: err={err_mp2} > bnd={bnd_mp2}")

    # R4 Audit P1.1: FP64 sparse query at q=2^20, k=8 MUST request & attest float64 accumulation (0 cert violations!)
    req_seen_f64: list[str] = []

    def _spy_f64_gather(q_scaled, *, k_clus, v_clus, clus_mask, kept_cluster_mask, k_base, v_base, base_bias, clus_bias, logit_accum_dtype):
        req_seen_f64.append(str(logit_accum_dtype))
        return _sim_fp32_gather(q_scaled, k_clus=k_clus, v_clus=v_clus, clus_mask=clus_mask, kept_cluster_mask=kept_cluster_mask, k_base=k_base, v_base=v_base, base_bias=base_bias, clus_bias=clus_bias, logit_accum_dtype=logit_accum_dtype)

    arch_f64q = ClusteredCertifiedArchiveV3(torch.zeros(1, 32, dtype=torch.float64), torch.zeros(1, 32, dtype=torch.float64), alibi_slopes=(0.0625,), n_clusters=2)
    arch_f64q.build_prefill_clusters(k_big.double(), v_big.double(), chronological=True, block_size=2)
    register_sparse_gather_kernel(_spy_f64_gather)
    try:
        y_f64q = arch_f64q.query(q_big.double(), delta=1e-3, min_keep_clusters=1, query_pos=4, sparse_backend="triton")
    finally:
        register_sparse_gather_kernel(None)
    ok_f64q, rat_f64q = arch_f64q.verify_query_certificate(q_big.double(), y_f64q, delta=1e-3, query_pos=4)
    require(ok_f64q and rat_f64q <= 1.0 and req_seen_f64 == ["float64"] and arch_f64q.last_sparse_logit_accum_dtype == "float64", f"R4 P1.1 FP64 sparse accum failed: req={req_seen_f64}, ok={ok_f64q}, rat={rat_f64q}")

    # R5 Audit P0.2: Exact R5 counterexample (D=32, delta=0.001, slope=1/16, 6 singleton clusters, query_pos=5,
    # q=(2^20*17, 1*15), null/final keys=(2^20*17, +-2^-9*15), opposing unit values) -> exact real err = tanh(15/512) = 0.029288496
    # MUST be bounded with 0 violations across FP64, FP32, AND BF16 (both ref & FP32-gather)!
    exact_r5_err = math.tanh(15.0 / 512.0)
    for dt_r5, bk_r5 in (
        (torch.float64, "ref"),
        (torch.float32, "ref"),
        (torch.bfloat16, "ref"),
        (torch.bfloat16, "triton"),
    ):
        q_r5 = torch.cat((torch.full((1, 17), float(2**20), dtype=dt_r5), torch.ones((1, 15), dtype=dt_r5)), dim=-1)
        kn_r5 = torch.cat((torch.full((1, 17), float(2**20), dtype=dt_r5), torch.full((1, 15), -float(2**-9), dtype=dt_r5)), dim=-1)
        vn_r5 = torch.zeros((1, 32), dtype=dt_r5); vn_r5[0, 0] = 1.0
        kc_r5 = torch.zeros((1, 6, 32), dtype=dt_r5)
        kc_r5[0, 5, :17] = float(2**20); kc_r5[0, 5, 17:] = float(2**-9)
        vc_r5 = torch.zeros((1, 6, 32), dtype=dt_r5); vc_r5[0, 5, 0] = -1.0
        arch_r5 = ClusteredCertifiedArchiveV3(kn_r5, vn_r5, alibi_slopes=(0.0625,), n_clusters=6)
        arch_r5.build_prefill_clusters(kc_r5, vc_r5, chronological=True, block_size=1)
        register_sparse_gather_kernel(_sim_fp32_gather if bk_r5 == "triton" else None)
        try:
            y_r5 = arch_r5.query(q_r5, delta=1e-3, min_keep_clusters=1, query_pos=5, sparse_backend=bk_r5)
        finally:
            register_sparse_gather_kernel(None)
        bnd_r5 = arch_r5.certified_error_bound(1e-3)
        ok_r5, rat_r5 = arch_r5.verify_query_certificate(q_r5, y_r5, delta=1e-3, query_pos=5)
        # True exact real output at coord 0 is -tanh(15/512) (since k_null has v=+1, score 17*2^40 - 15/512 and k[5] has v=-1, score 17*2^40 + 15/512)
        err_r5_vs_real = abs(float(y_r5[0, 0].double().item()) - (-exact_r5_err))
        require(
            ok_r5 and rat_r5 <= 1.0 and math.isfinite(bnd_r5) and err_r5_vs_real <= bnd_r5 and exact_r5_err <= bnd_r5,
            f"R5 P0.2 counterexample underbounded (dt={dt_r5}, bk={bk_r5}): err_real={err_r5_vs_real:.6f}, bnd={bnd_r5:.6f}, ok={ok_r5}",
        )

    # R5 Audit P1.2: NaN values MUST fail preliminary certification (last_cert_ok == False, 0 pruned) & independent verifier!
    kn_nv = torch.zeros(1, 32, dtype=torch.bfloat16)
    vn_nv = torch.zeros(1, 32, dtype=torch.bfloat16)
    kc_nv = torch.zeros(1, 8, 32, dtype=torch.bfloat16)
    vc_nv = torch.zeros(1, 8, 32, dtype=torch.bfloat16); vc_nv[0, 0, 0] = float("nan")
    arch_nv = ClusteredCertifiedArchiveV3(kn_nv, vn_nv, alibi_slopes=(0.0625,), n_clusters=4)
    arch_nv.build_prefill_clusters(kc_nv, vc_nv, chronological=True, block_size=2)
    q_nv = torch.ones(1, 32, dtype=torch.bfloat16)
    y_nv = arch_nv.query(q_nv, delta=1e-3, min_keep_clusters=1, query_pos=8, sparse_backend="ref")
    ok_nv, _ = arch_nv.verify_query_certificate(q_nv, y_nv, delta=1e-3, query_pos=8)
    require((not arch_nv.last_cert_ok) and (not bool(arch_nv.last_cert_ok_t.item())) and arch_nv.last_pruned_tokens == 0 and (not ok_nv), "R5 P1.2 NaN V passed preliminary certification!")

    # R6 Audit P0.2: Underflow-safe norm at values=1e-200, Q=K=0, delta=0.001 ALiBi (rejects wrong 0 output, accepts real!)
    kn_u = torch.zeros(1, 32, dtype=torch.float64)
    vn_u = torch.zeros(1, 32, dtype=torch.float64)
    kc_u = torch.zeros(1, 4, 32, dtype=torch.float64)
    vc_u = torch.full((1, 4, 32), 1e-200, dtype=torch.float64)
    arch_u = ClusteredCertifiedArchiveV3(kn_u, vn_u, alibi_slopes=(0.0625,), n_clusters=2)
    arch_u.build_prefill_clusters(kc_u, vc_u, chronological=True, block_size=2)
    q_u = torch.zeros(1, 32, dtype=torch.float64)
    y_u = arch_u.query(q_u, delta=1e-3, min_keep_clusters=1, query_pos=4, sparse_backend="ref")
    ok_u_real, rat_u_real = arch_u.verify_query_certificate(q_u, y_u, delta=1e-3, query_pos=4)
    ok_u_zero, rat_u_zero = arch_u.verify_query_certificate(q_u, torch.zeros_like(y_u), delta=1e-3, query_pos=4)
    require(ok_u_real and rat_u_real <= 1.0 and (not ok_u_zero) and rat_u_zero > 100.0, f"R6 P0.2 1e-200 underflow norm failed: real=({ok_u_real},{rat_u_real}), zero=({ok_u_zero},{rat_u_zero})")

    # R6 Audit P1.1: Non-finite K (NaN key) MUST fail preliminary certification across BOTH delta=1e-3 AND delta=0.0!
    for d_nk in (1e-3, 0.0):
        kn_nk = torch.zeros(1, 32, dtype=torch.bfloat16)
        vn_nk = torch.ones(1, 32, dtype=torch.bfloat16)
        kc_nk = torch.zeros(1, 8, 32, dtype=torch.bfloat16); kc_nk[0, 0, 0] = float("nan")
        vc_nk = torch.ones(1, 8, 32, dtype=torch.bfloat16)
        arch_nk = ClusteredCertifiedArchiveV3(kn_nk, vn_nk, alibi_slopes=(0.0625,), n_clusters=4)
        arch_nk.build_prefill_clusters(kc_nk, vc_nk, chronological=True, block_size=2)
        y_nk = arch_nk.query(torch.ones(1, 32, dtype=torch.bfloat16), delta=d_nk, min_keep_clusters=1, query_pos=8, sparse_backend="ref")
        ok_nk, _ = arch_nk.verify_query_certificate(torch.ones(1, 32, dtype=torch.bfloat16), y_nk, delta=d_nk, query_pos=8)
        require((not arch_nk.last_cert_ok) and (not bool(arch_nk.last_cert_ok_t.item())) and arch_nk.last_pruned_tokens == 0 and (not ok_nk), f"R6 P1.1 NaN K passed prelim cert (delta={d_nk})!")

    # R7 Audit P0.2 + P1.3: (a) Direct safe_dot_bounds underflow-safe check on q=(2^20,2^-520,0), k=(0,2^460,2^1000);
    # (b) Exact 1-to-1 CPU/Triton magnitude domain parity (|q|=2^21 poisoned to NaN & rejected; |k|=2^1000 rejected!).
    from architecture_v3_1 import safe_dot_bounds as _sdb, _indep_dot_bounds_fp64 as _idb
    q_r7u = torch.zeros(1, 32, dtype=torch.float64); q_r7u[0, 0] = float(2**20); q_r7u[0, 1] = float(2.0**-520)
    k_r7u = torch.zeros(1, 32, dtype=torch.float64); k_r7u[0, 1] = float(2.0**460); k_r7u[0, 2] = float(2.0**1000)
    exact_r7u_dot = float(2.0**-60)  # 8.673617379884035e-19
    _, hi_s_r7u = _sdb(q_r7u, k_r7u, dim=-1)
    _, hi_i_r7u = _idb(q_r7u, k_r7u, dim=-1)
    require(float(hi_s_r7u.item()) >= exact_r7u_dot and float(hi_i_r7u.item()) >= exact_r7u_dot, f"R7 P0.2 safe_dot_bounds underflowed: {hi_s_r7u.item()}/{hi_i_r7u.item()} < {exact_r7u_dot}")
    # Archive with k=2^1000 MUST fail preliminary & independent certification (out of <=2^20 domain!)
    arch_r7k = ClusteredCertifiedArchiveV3(torch.zeros(1, 32, dtype=torch.float64), torch.ones(1, 32, dtype=torch.float64), alibi_slopes=(0.0,), n_clusters=2)
    arch_r7k.build_prefill_clusters(k_r7u.unsqueeze(1).repeat(1, 4, 1), torch.ones(1, 4, 32, dtype=torch.float64), chronological=True, block_size=2)
    y_r7k = arch_r7k.query(q_r7u, delta=1e-3, min_keep_clusters=1, query_pos=4, sparse_backend="ref")
    ok_r7k, _ = arch_r7k.verify_query_certificate(q_r7u, y_r7k, delta=1e-3, query_pos=4)
    require((not arch_r7k.last_cert_ok) and (not ok_r7k), "R7 P0.2 out-of-domain k=2^1000 was not rejected!")
    # |q| = 2^21 MUST poison output to NaN & fail cert across BF16/FP32/FP64 (matching Triton kernel 1-to-1!)
    for dt_q21 in (torch.bfloat16, torch.float32, torch.float64):
        arch_q21 = ClusteredCertifiedArchiveV3(torch.zeros(1, 32, dtype=dt_q21), torch.ones(1, 32, dtype=dt_q21), alibi_slopes=(0.0625,), n_clusters=2)
        arch_q21.build_prefill_clusters(torch.ones(1, 4, 32, dtype=dt_q21), torch.ones(1, 4, 32, dtype=dt_q21), chronological=True, block_size=2)
        q21 = torch.zeros(1, 32, dtype=dt_q21); q21[0, 0] = float(2**21)
        y21 = arch_q21.query(q21, delta=1e-3, min_keep_clusters=1, query_pos=4, sparse_backend="ref")
        ok21, _ = arch_q21.verify_query_certificate(q21, y21, delta=1e-3, query_pos=4)
        require(bool(y21.isnan().all().item()) and (not arch_q21.last_cert_ok) and (not ok21), f"R7 P1.3 |q|=2^21 not poisoned/rejected for {dt_q21}")

    # R8 Audit P1.2: 96 BF16 values of 2^125 (overflows FP32 accumulation -> +inf) MUST fail prelim cert + return NaN bound!
    kn_v125 = torch.zeros(1, 32, dtype=torch.bfloat16)
    vn_v125 = torch.zeros(1, 32, dtype=torch.bfloat16)
    kc_v125 = torch.zeros(1, 96, 32, dtype=torch.bfloat16)
    vc_v125 = torch.full((1, 96, 32), float(2.0**125), dtype=torch.bfloat16)
    arch_v125 = ClusteredCertifiedArchiveV3(kn_v125, vn_v125, alibi_slopes=(0.0625,), n_clusters=3)
    arch_v125.build_prefill_clusters(kc_v125, vc_v125, chronological=True, block_size=32)
    q_v125 = torch.zeros(1, 32, dtype=torch.bfloat16)
    y_v125 = arch_v125.query(q_v125, delta=1e-3, min_keep_clusters=1, query_pos=96, sparse_backend="ref")
    ok_v125, _ = arch_v125.verify_query_certificate(q_v125, y_v125, delta=1e-3, query_pos=96)
    require((not arch_v125.last_cert_ok) and arch_v125.last_pruned_tokens == 0 and math.isnan(arch_v125.certified_error_bound(1e-3)) and (not ok_v125), "R8 P1.2 96x2^125 V overflow passed prelim cert!")

    # R4 Audit P1.2: WD-CSD calibration tail queries match full-context post-conv+HD L=3 prefill queries (0.0 deviation!)
    torch.manual_seed(385)
    m_wdq = build_arm_v3("fc_static_deep_v3").double().eval()
    pref_96 = [int((i * 37 + 11) % 256) for i in range(96)]
    st_wdq = FCStaticDeepV3Stream(m_wdq, certified_delta=1e-3)
    with torch.no_grad():
        _ = st_wdq.prefill(pref_96)
        x_w96 = m_wdq.embed(torch.tensor([pref_96], dtype=torch.long))
        for bi in range(m_wdq.cfg.attn_layer):
            x_w96, _, _, _, _ = m_wdq.blocks[bi](x_w96)
        ab = m_wdq.blocks[m_wdq.cfg.attn_layer]
        u_c = ab.conv_norm(x_w96)
        xp_c = F.pad(u_c.transpose(1, 2), (ab.conv_kernel - 1, 0))
        h_w96 = x_w96 + F.conv1d(xp_c, ab.conv.weight.to(x_w96.dtype), groups=m_wdq.cfg.d_model).transpose(1, 2)
        h_w96 = h_w96 + ab.hd(ab.hd_norm(h_w96)).to(h_w96.dtype)
        a_in_w = ab.attn_norm(h_w96)
        am = ab.attn
        ts_w = am.temp_scale(a_in_w.dtype).view(1, am.n_heads, 1, 1)
        q_exact_tail = (am.q_norm(am.q_proj(a_in_w).view(1, 96, am.n_heads, am.head_dim)).transpose(1, 2) * ts_w)[0, :, -64:, :]
    require(st_wdq.last_prefill_q_tail is not None and float((st_wdq.last_prefill_q_tail - q_exact_tail).abs().max().item()) == 0.0, "R4 P1.2 WD-CSD calibration query mismatch")

    # R4 Audit P1.3: Per-step backend attestation MUST reject intermittent mid-repeat fallback!
    from train_and_falsify_stage3_v3_1 import benchmark_decode_eager_or_sparse_v3 as _bench_sp_fn
    flaky_calls = [0]

    def _flaky_sparse_gather(q_scaled, *, k_clus, v_clus, clus_mask, kept_cluster_mask, k_base, v_base, base_bias, clus_bias, logit_accum_dtype):
        flaky_calls[0] += 1
        out_f = _sim_fp32_gather(q_scaled, k_clus=k_clus, v_clus=v_clus, clus_mask=clus_mask, kept_cluster_mask=kept_cluster_mask, k_base=k_base, v_base=v_base, base_bias=base_bias, clus_bias=clus_bias, logit_accum_dtype=logit_accum_dtype)
        # Drop override right after step 1 -> step 2 silently falls back to python_ref_fp64 -> restore after!
        if flaky_calls[0] == 1:
            register_sparse_gather_kernel(None)
        return out_f

    m_flk = build_arm_v3("fc_static_deep_v3").to(torch.bfloat16).eval()
    flaky_rejected = False
    register_sparse_gather_kernel(_flaky_sparse_gather)
    try:
        _ = _bench_sp_fn("fc_static_deep_v3", m_flk, bytes(range(256)), torch.device("cpu"), prefill_len=32, decode_steps=4, n_repeats=1, certified_delta=1e-3, sparse_backend="auto")
    except RuntimeError:
        flaky_rejected = True
    finally:
        register_sparse_gather_kernel(None)
    require(flaky_rejected, "R4 P1.3 intermittent mid-repeat sparse fallback was not rejected!")

    # R3 Audit P0.4: 4096 tokens / 128 clusters / 4 heads / WD-CSD / all-zero values -> PASS (0 false rejects!)
    torch.manual_seed(383)
    k_4k0 = torch.randn(4, 4096, 32, dtype=torch.bfloat16)
    v_4k0 = torch.zeros(4, 4096, 32, dtype=torch.bfloat16)
    arch_4k0 = ClusteredCertifiedArchiveV3(torch.zeros(4, 32, dtype=torch.bfloat16), torch.zeros(4, 32, dtype=torch.bfloat16), alibi_slopes=(0.0625, 0.015625, 0.0, 0.0), n_clusters=128, n_iters=2)
    arch_4k0.build_prefill_clusters(k_4k0, v_4k0, chronological=False)
    _ = arch_4k0.calibrate_wd_csd(torch.randn(4, 32, 32, dtype=torch.bfloat16), metric_mode="wd_csd")
    q_4k0 = k_4k0[:, 100, :] * 2.0
    register_sparse_gather_kernel(_sim_fp32_gather)
    try:
        y_4k0 = arch_4k0.query(q_4k0, delta=1e-3, min_keep_clusters=2, query_pos=4096, sparse_backend="triton")
    finally:
        register_sparse_gather_kernel(None)
    ok_4k0, rat_4k0 = arch_4k0.verify_query_certificate(q_4k0, y_4k0, delta=1e-3, query_pos=4096)
    require(ok_4k0 and rat_4k0 == 0.0, f"P0.4 4K/128/WD-CSD/zero-val false cert rejection: ok={ok_4k0}, rat={rat_4k0}")

    # R3 Audit P1.7: Chunked Q-tile attention (T=600 > 512) bit-exact FP64 parity vs untiled reference!
    torch.manual_seed(384)
    m_tile = build_arm_v3("fc_static_deep_v3").double().eval()
    x_600 = torch.randint(0, 256, (1, 600), dtype=torch.long)
    with torch.no_grad():
        att_m = m_tile.blocks[3].attn
        h_600 = torch.randn(1, 600, 128, dtype=torch.float64)
        out_tiled, _, _, _ = att_m(h_600, compute_entropy=False, return_attn_probs=False)
        out_full, _, _, _ = att_m(h_600, compute_entropy=True, return_attn_probs=False)
        tile_err = float((out_tiled - out_full).abs().max().item())
    require(tile_err <= 1e-13, f"P1.7 chunked Q-tile attention mismatch at T=600: {tile_err}")

    # R2 Audit P1.1 regression: unconditional pos <= query_pos archive causality masking (query_pos=0, future value at pos=2 -> 0.0!)
    k_fut = torch.zeros(1, 4, 32, dtype=torch.bfloat16)
    v_fut = torch.zeros(1, 4, 32, dtype=torch.bfloat16)
    v_fut[0, 2, 0] = 1.0  # future-only non-zero value at pos=2!
    arch_fut = ClusteredCertifiedArchiveV3(torch.zeros(1, 32, dtype=torch.bfloat16), torch.zeros(1, 32, dtype=torch.bfloat16), alibi_slopes=(0.0625,), n_clusters=2)
    arch_fut.build_prefill_clusters(k_fut, v_fut, chronological=True, block_size=2)
    q_fut = torch.zeros(1, 32, dtype=torch.bfloat16)
    y_fut = arch_fut.query(q_fut, delta=1e-3, min_keep_clusters=1, query_pos=0, sparse_backend="ref")
    ok_fut, rat_fut = arch_fut.verify_query_certificate(q_fut, y_fut, delta=1e-3, query_pos=0)
    require(float(y_fut.abs().max().item()) == 0.0 and ok_fut and rat_fut == 0.0, f"P1.1 archive leaked future pos=2 at query_pos=0: y={y_fut[0,0].item()}, ok={ok_fut}")
    print(
        f"[Gate 3 PASS] DelayedCosine=OK | Hybrid ALiBi+NoPE cert prune={hyb_prune:.3f} (rat={rat_hyb:.2e}, 0 viol) | R2-4 fault-inj rejected "
        f"| WD-CSD({wd_cal_info['backend']}, inv={wd_cal_info['invariance_err_fp64']:.1e}, res9e-12=OK, q2e20_def=OK, k23_iso=0.0, mp_bf16=OK, 4k0_cert=OK, tile600={tile_err:.1e}, prn {pruned_raw_wd}->{pruned_after_wd}, 0 viol)"
    )

    # --- Gate 4: <5s Pre-Audit Gate G1..G5 (Positive PASS on Stage-3 + Negative Rejection of Stage-2 Traps!) ---
    ok_g1, g1 = check_g1_lag_variance()
    require(ok_g1, f"G1 Stage-3 variable-lag failed: {g1}")
    ok_g1_bad, g1_bad = check_g1_lag_variance(gen_fn=lambda r, l: gen_copy_v2_fixed_legacy(r, l, False), lengths=(256,))
    require((not ok_g1_bad) and g1_bad["custom@256"]["std_dt"] == 0.0 and g1_bad["custom@256"]["unique_dt"] == 1, f"G1 missed fixed-lag Stage-2 trap: {g1_bad}")

    ok_g2, g2 = check_g2_step0_entropy(arms=STAGE3_ARMS, seq_len=256, seed=370, min_norm_h=0.65)
    # P1.6: Non-vacuous G2 coverage on ALL 6 arms (incl. llama & qwen4_mini!)
    require(
        ok_g2 and all(len(v["heads"]) >= 4 and math.isfinite(v["min_norm_H"]) and v["min_norm_H"] >= 0.65 for v in g2.values()),
        f"G2 Stage-3 warm-init or baseline entropy failed/vacuous: {g2}",
    )
    # Negative G2 check: Stage-2 init_log_temp=+2.5 MUST fail G2!
    torch.manual_seed(370)
    m_frozen = FCStaticDeepV3(FCStaticDeepV3Config(init_log_temp=2.5, alibi_slopes=(0.0, 0.0, 0.0, 0.0), use_k_conv2=False)).float()
    ok_g2_bad, g2_bad = probe_step0_attention_health(m_frozen, seq_len=256, seed=370, min_norm_h=0.65)
    require((not ok_g2_bad) and g2_bad["min_norm_H"] < 0.20, f"G2 missed Stage-2 init_log_temp=+2.5 freeze: {g2_bad}")

    # G3 & G4 positive + negative checks (using pure in-memory G4 & isolated temp dir only when checking G3, wait: RO-FS safe!)
    # P0.3 G4 signed audit binding + require_g4 + deadline enforcement (RO-FS safe!)
    ok_g4_good, _ = check_g4_mtime_seal({"a.py": 1000.0, "b.py": 1005.0}, pass_report_mtime=1010.0)
    ok_g4_bad, g4_bad = check_g4_mtime_seal({"a.py": 1000.0, "train.py": 1058.0}, pass_report_mtime=1010.0)
    require(ok_g4_good and (not ok_g4_bad) and len(g4_bad["offenders"]) == 1, "G4 mtime seal check failed")
    h_fake = "a" * 64
    ok_sig_pass, _ = check_g4_signed_report(f"VERDICT: PASS\nmanifest={h_fake}\n", h_fake, {"f": 10.0}, 20.0)
    ok_sig_fail_v, _ = check_g4_signed_report(f"VERDICT: FAIL\nmanifest={h_fake}\n", h_fake, {"f": 10.0}, 20.0)
    ok_sig_no_h, _ = check_g4_signed_report("VERDICT: PASS\n", h_fake, {"f": 10.0}, 20.0)
    ok_sig_no_v, _ = check_g4_signed_report(f"manifest={h_fake}\n", h_fake, {"f": 10.0}, 20.0)
    require(ok_sig_pass and (not ok_sig_fail_v) and (not ok_sig_no_h) and (not ok_sig_no_v), "G4 signed binding check failed")
    # P1.8: Optional STAGE3_G4_HMAC_KEY HMAC-SHA256 verification positive & negative tests!
    import hashlib as _hl, hmac as _hm
    _test_hmac_key = "stage3-v31-hmac-test-key"
    _good_sig = _hm.new(_test_hmac_key.encode("utf-8"), f"VERDICT: PASS\n{h_fake}\n".encode("utf-8"), _hl.sha256).hexdigest()
    ok_hm_good, _ = check_g4_signed_report(f"VERDICT: PASS\nmanifest={h_fake}\nhmac={_good_sig}\n", h_fake, {"f": 10.0}, 20.0, hmac_key=_test_hmac_key)
    ok_hm_miss, _ = check_g4_signed_report(f"VERDICT: PASS\nmanifest={h_fake}\n", h_fake, {"f": 10.0}, 20.0, hmac_key=_test_hmac_key)
    ok_hm_bad, _ = check_g4_signed_report(f"VERDICT: PASS\nmanifest={h_fake}\nhmac={'0'*64}\n", h_fake, {"f": 10.0}, 20.0, hmac_key=_test_hmac_key)
    require(ok_hm_good and (not ok_hm_miss) and (not ok_hm_bad), "P1.8 G4 HMAC-SHA256 verification check failed")
    res_req_g4 = run_pre_audit_gate(require_g4=True, max_seconds=5.0)
    require((not res_req_g4["overall_pass"]) and (not res_req_g4["g4_mtime_seal"]["pass"]), "G4 mandatory flag did not fail closed")
    res_over = run_pre_audit_gate(require_g4=False, max_seconds=1e-6)
    require((not res_over["overall_pass"]) and (not res_over["deadline_ok"]), "5s deadline did not fail closed")

    # Check G3 directly against live SHA256SUMS + FC_NET_V3_1_PREREG.md AND reject SHA256SUMS itself as G4 PASS report!
    sums_live = HARNESS_DIR / "SHA256SUMS"
    prereg_live = HARNESS_DIR / "FC_NET_V3_1_PREREG.md"
    g3_live_tag = "live_sealed"
    if sums_live.is_file() and prereg_live.is_file():
        ok_g3_live, g3_live = check_g3_prereg_sha_bijection(sums_live, prereg_live)
        require(ok_g3_live, f"G3 live PREREG==SHA256SUMS failed: {g3_live}")
        ok_g4_self, _ = check_g4_mtime_seal_from_disk(sums_live, sums_live)
        require(not ok_g4_self, "P0.3 FAIL-OPEN: harness/SHA256SUMS accepted as its own G4 PASS report!")
    else:
        g3_live_tag = "pre_seal"

    ok_g6, g6 = check_g6_precision_contract()
    require(ok_g6 and g6["c64_rejected"], f"G6 precision contract (#8497) failed: {g6}")

    min_g2_h = min(v["min_norm_H"] for v in g2.values() if math.isfinite(v["min_norm_H"]))
    print(
        f"[Gate 4 PASS] G1(v3 std/L={g1['copy_uniform@256']['std_over_L']:.3f}, legacy_dt192=REJECTED) "
        f"G2(v3 min_norm_H={min_g2_h:.3f}>=0.65, frozen_+2.5_H={g2_bad['min_norm_H']:.3f}=REJECTED) "
        f"G3({g3_live_tag}) G4(mtime_seal=OK) G6(C<=32+FP32_logits=OK)"
    )

    # --- Gate 5: Reusable vram_monitor (R2-10), kg_validator (R2-8a/8b/R3-1), & finalizer (R2-11) ---
    require(math.isnan(safe_vram_max(100.0, float("nan"), 200.0)), "safe_vram_max failed NaN poison")
    enforce_phase_vram("test", "fc_static_deep_v3", 300.0, 450.0, 950.0)
    # R2-10 delayed-worker shutdown-race poisoning test
    entered_ev = threading.Event()
    release_ev = threading.Event()
    calls = [0]

    def _slow_sample() -> float:
        calls[0] += 1
        if calls[0] == 1:
            return 100.0
        if calls[0] == 2:
            entered_ev.set()
            release_ev.wait(timeout=2.0)
            return 7000.0
        return 100.0

    mon = PhysicalVRAMMonitor(torch.device("cpu"), interval_s=0.002, sample_fn=_slow_sample, stop_timeout_s=0.03).start()
    try:
        require(entered_ev.wait(timeout=1.0), "VRAM monitor delayed worker did not start")
        hp = mon.stop()
        require(mon.shutdown_timed_out and math.isnan(hp) and math.isnan(mon.peak_mib()), "R2-10 shutdown timeout failed to poison peak")
    finally:
        release_ev.set()
        if mon._thread is not None:
            mon._thread.join(timeout=1.0)

    # kg_validator PASS + adversarial mutations
    proto = Stage3Protocol(
        arms=STAGE3_CORE_ARMS,
        primary_arm="fc_static_deep_v3",
        graph_capable_arms=("llama", "fc_v3_nope_warm", "fc_static_deep_v3"),
        exp_n_temps={"llama": 0, "qwen4_mini": 0, "fc_v3_nope_warm": 4, "fc_static_deep_v3": 4},
    )
    target_flops = 6176 * charged_train_flops_per_seq_v3("llama", 256, executed=True, llama_sdpa_backend="flash")
    base_fx = _make_v3_passing_fixture(proto, target_flops)
    res_ok = evaluate_kill_gates_v3(
        base_fx, target_flops, proto, charged_train_macs_per_seq_v3,
        require_cuda_graph=True, flops_fn=charged_train_flops_per_seq_v3,
    )
    require(res_ok["status"] == "PASS" and all(res_ok["gates"].values()), f"Stage-3 base PASS fixture failed: {res_ok}")

    muts = [
        ("r28a_seen_gt_max", lambda f: f["arms"]["llama"].update({"seen_examples": f["arms"]["llama"]["eq_time_examples_actual"] + 16, "steps": f["arms"]["llama"]["steps"] + 1})),
        ("r28a_dur_mismatch", lambda f: f["arms"]["llama"].__setitem__("train_only_s", 200.0)),
        ("r28b_100pct_cluster", lambda f: f["arms"]["fc_static_deep_v3"]["decode_4k_sparse_clustered"].update({"pruned_cluster_evals": f["arms"]["fc_static_deep_v3"]["decode_4k_sparse_clustered"]["total_cluster_evals"], "cluster_prune_ratio": 1.0})),
        ("r28b_exact_eager_prune", lambda f: f["arms"]["fc_static_deep_v3"]["decode_4k_exact_eager"].update({"certified_delta": 1e-3, "pruned_token_evals": 10})),
        ("r28_fp32_leak_dtype_reject", lambda f: f["arms"]["qwen4_mini"]["integrity"].__setitem__("causal_leak_dtype", "float32")),
        ("r28_qwen_fp64_nonzero_leak", lambda f: f["arms"]["qwen4_mini"]["integrity"].__setitem__("trained_causal_leak", 1e-5)),
        ("r28_copy256_below_090", lambda f: f["arms"]["fc_static_deep_v3"]["equal_time_eval"]["tasks_256"].__setitem__("copy_uniform", 0.85)),
        ("r28_speed_below_1p8x", lambda f: f["arms"]["fc_static_deep_v3"]["decode_4k_exact_graph"].update({"median_window_bytes_per_s": 900.0, "window_bytes_per_s_all": [900.0] * 5}) or f["arms"]["fc_static_deep_v3"]["decode_4k_sparse_clustered"].update({"median_window_bytes_per_s": 900.0, "window_bytes_per_s_all": [900.0] * 5})),
        ("r210_alloc_cap_5700", lambda f: f["arms"]["llama"].__setitem__("peak_reserved_vram_mib", 5700.0)),
        ("r31_timed_selection_false", lambda f: f["arms"]["fc_static_deep_v3"]["decode_4k_sparse_clustered"].__setitem__("timed_selection_exact", False)),
        ("s3_bf16_sparse_logit_reject", lambda f: f["arms"]["fc_static_deep_v3"]["decode_4k_sparse_clustered"].__setitem__("sparse_logit_accum_dtype", "bfloat16")),
        ("s3_hd_c64_chunk_reject", lambda f: f["arms"]["fc_static_deep_v3"]["integrity"].__setitem__("hd_chunk_size", 64)),
        # R1 Audit P1 mutations: 1us EqT, reference sparse mode, FP64 precision labels, 1-sample VRAM monitor, ref HD backend
        ("r1_1us_eqt_reject", lambda f: f["arms"]["llama"].update({"eq_time_train_s": 1e-6, "train_only_s": 1e-6})),
        ("r1_ref_sparse_mode_reject", lambda f: f["arms"]["fc_static_deep_v3"]["decode_4k_sparse_clustered"].__setitem__("mode", "sparse_clustered")),
        ("r1_fp64_sparse_label_reject", lambda f: f["arms"]["fc_static_deep_v3"]["decode_4k_sparse_clustered"].__setitem__("sparse_logit_accum_dtype", "float64")),
        ("r1_fp64_hd_label_reject", lambda f: f["arms"]["fc_static_deep_v3"]["integrity"].__setitem__("hd_accum_dtype", "float64")),
        ("r1_1sample_vram_mon_reject", lambda f: f["arms"]["llama"].__setitem__("physical_vram_monitor_samples", 1)),
        ("r1_ref_hd_backend_reject", lambda f: f["arms"]["fc_static_deep_v3"]["integrity"].__setitem__("hd_backend_used", "python_ref")),
        # R2 Audit P0.2 + P1.2 + P1.3 mutations: BF16 leak=1.0 / missing, WD-CSD inv_err=1.0 / missing, cuda fallback VRAM monitor
        ("r2_bf16_leak_1p0_reject", lambda f: f["arms"]["fc_static_deep_v3"]["integrity"].__setitem__("trained_bf16_520_causal_leak", 1.0)),
        ("r2_bf16_leak_missing_reject", lambda f: f["arms"]["fc_static_deep_v3"]["integrity"].pop("trained_bf16_520_causal_leak", None)),
        ("r2_wd_csd_inv_1p0_reject", lambda f: f["arms"]["fc_static_deep_v3"]["decode_4k_sparse_clustered"]["wd_csd_info"].__setitem__("invariance_err_fp64", 1.0)),
        ("r2_wd_csd_missing_gpu_reject", lambda f: f["arms"]["fc_static_deep_v3"]["decode_4k_sparse_clustered"].__setitem__("wd_csd_info", None)),
        ("r2_cuda_fallback_vram_mon_reject", lambda f: f["arms"]["llama"].__setitem__("physical_vram_monitor_backend", "cuda_mem_get_info")),
        # R3 Audit P1.2 + P1.3 + P1.4 + P1.6 mutations: 1-cluster->1.32M tok, nvml_v1, 600 MiB teardown reserved, +17% exec FLOP drift
        ("r3_impossible_1clus_1p3M_tok_reject", lambda f: f["arms"]["fc_static_deep_v3"]["decode_4k_sparse_clustered"].update({"pruned_cluster_evals": 1, "cluster_prune_ratio": 1.0 / float(f["arms"]["fc_static_deep_v3"]["decode_4k_sparse_clustered"]["total_cluster_evals"])})),
        ("r3_nvml_v1_backend_reject", lambda f: f["arms"]["llama"].__setitem__("physical_vram_monitor_backend", "nvml_v1")),
        ("r3_600mib_teardown_reserved_reject", lambda f: f["arms"]["llama"].__setitem__("post_teardown_reserved_mib", 600.0)),
        ("r3_eqw_exec_flop_drift_reject", lambda f: f["arms"]["fc_static_deep_v3"].__setitem__("executed_flops_eq_work", int(round(f["arms"]["fc_static_deep_v3"]["executed_flops_eq_work"] * 1.17)))),
        # R4 Audit P0.3 mutation: max_cluster_size=32 with 4096/128, 42598 dropped clusters & 1320709 dropped tokens (violates retained capacity!)
        ("r4_retained_cap_maxclus32_reject", lambda f: f["arms"]["fc_static_deep_v3"]["decode_4k_sparse_clustered"].__setitem__("max_cluster_size", 32)),
        # R5 Audit P0.1 + P0.3 mutations: max_cluster_size=4094 (>3969), tot_c=65535 (indivisible by 128), hd_chunk_size=1 (!=32), llama_sdpa_backend="math"
        ("r5_max_cluster_size_4094_reject", lambda f: f["arms"]["fc_static_deep_v3"]["decode_4k_sparse_clustered"].__setitem__("max_cluster_size", 4094)),
        ("r5_tot_c_65535_indivisible_reject", lambda f: f["arms"]["fc_static_deep_v3"]["decode_4k_sparse_clustered"].update({"total_cluster_evals": 65535, "cluster_prune_ratio": float(f["arms"]["fc_static_deep_v3"]["decode_4k_sparse_clustered"]["pruned_cluster_evals"]) / 65535.0})),
        ("r5_hd_chunk_size_1_reject", lambda f: f["arms"]["fc_static_deep_v3"]["integrity"].__setitem__("hd_chunk_size", 1)),
        ("r5_llama_sdpa_math_gpu_reject", lambda f: f["arms"]["llama"].__setitem__("llama_sdpa_backend", "math")),
        # R6 Audit P0.1 + P1.2 mutations: 49,152 evals / 48,384 dropped / max_clus=64 (ret=768<1024), AND EqT==2048 contradictory same_data_eval!
        ("r6_retained_floor_768_lt_1024_reject", lambda f: f["arms"]["fc_static_deep_v3"]["decode_4k_sparse_clustered"].update({"total_cluster_evals": 49152, "pruned_cluster_evals": 48384, "cluster_prune_ratio": 48384.0 / 49152.0, "max_cluster_size": 64})),
        ("r6_same_data_eqt_2048_contradict_reject", lambda f: f["arms"]["llama"].update({"eq_time_examples_actual": 2048, "algorithmic_flops_eq_time": 2048 * charged_train_flops_per_seq_v3("llama", 256, False), "executed_flops_eq_time": 2048 * charged_train_flops_per_seq_v3("llama", 256, True), "seen_examples": f["arms"]["llama"]["eq_work_examples_actual"], "steps": (f["arms"]["llama"]["eq_work_examples_actual"] // 16), "train_only_s": 140.5, "same_data_eval": {**f["arms"]["llama"]["equal_time_eval"], "lm_nats_256": 9.99}})),
        # R7 Audit P0.1 + P1.1 + P1.2 mutations: 32,768/32,000/4,096/1,320,709 (6 ret clus/step -> >=2 single-clus heads!),
        # asymmetric untimed warmup (llama=2, fc=0), and CUDA profiler FLOPs mismatch (+5% drift)!
        ("r7_per_head_ret_32768_32000_4096_reject", lambda f: f["arms"]["fc_static_deep_v3"]["decode_4k_sparse_clustered"].update({"total_cluster_evals": 32768, "pruned_cluster_evals": 32000, "cluster_prune_ratio": 32000.0 / 32768.0, "max_cluster_size": 4096, "per_head_pruning": [{"head": 0, "total_cluster_evals": 128, "pruned_cluster_evals": 0, "pruned_token_evals": 0, "max_cluster_size": 4096}, {"head": 1, "total_cluster_evals": 128, "pruned_cluster_evals": 0, "pruned_token_evals": 0, "max_cluster_size": 4096}, {"head": 2, "total_cluster_evals": 16256, "pruned_cluster_evals": 16000, "pruned_token_evals": 660355, "max_cluster_size": 64}, {"head": 3, "total_cluster_evals": 16256, "pruned_cluster_evals": 16000, "pruned_token_evals": 660354, "max_cluster_size": 64}]})),
        ("r7_asymmetric_warmup_reject", lambda f: f["arms"]["fc_static_deep_v3"].__setitem__("warmup_steps_untimed", 0)),
        ("r7_cuda_profiler_flop_drift_reject", lambda f: f["arms"]["llama"].__setitem__("cuda_step0_profiled_flops_per_seq", int(round(1_721_335_808 * 1.05)))),
        # R8 Audit P0.1 + P0.2 + P1.3 mutations: M=3969 non-divisible remainder, contradictory (mm,fwd,bwd)=(1721334009,1024,2560),
        # 140 VRAM samples in 140s (<50Hz), and non-Llama arm profiler aten.mm mismatch!
        ("r8_m3969_mod3968_impossible_reject", lambda f: f["arms"]["fc_static_deep_v3"]["decode_4k_sparse_clustered"].update({"max_cluster_size": 3969, "per_head_pruning": [{**e, "max_cluster_size": 3969, "cluster_sizes": [3969] + [1] * 127} for e in f["arms"]["fc_static_deep_v3"]["decode_4k_sparse_clustered"]["per_head_pruning"]]})),
        ("r8_llama_prof_component_tamper_reject", lambda f: f["arms"]["llama"].update({"cuda_step0_profiled_mm_flops_per_seq": 1_721_334_009, "cuda_step0_profiled_sdpa_fwd_flops_per_seq": 1024, "cuda_step0_profiled_sdpa_bwd_flops_per_seq": 2560, "cuda_step0_profiled_flops_per_seq": 1_721_335_808})),
        ("r8_140_samples_in_140s_reject", lambda f: f["arms"]["llama"].__setitem__("physical_vram_monitor_samples", 140)),
        ("r8_fc_prof_mm_mismatch_reject", lambda f: f["arms"]["fc_static_deep_v3"].__setitem__("cuda_step0_profiled_mm_flops_per_seq", 999)),
        # Stage-3 v3.1 mutations: loss_mode, wd_1d_zero, Pre-Norm attestation, fused BF16 ALiBi decode backend,
        # hybrid clustering mode, and honest T4 roofline exact-graph speed enforcement!
        ("v31_wrong_loss_mode_reject", lambda f: f["arms"]["llama"].__setitem__("loss_mode", "token_mean_ce")),
        ("v31_wd1d_not_zero_reject", lambda f: f["arms"]["fc_static_deep_v3"].__setitem__("wd_1d_zero", False)),
        ("v31_post_norm_reject", lambda f: f["arms"]["fc_static_deep_v3"]["integrity"].__setitem__("norm_style", "post_norm")),
        ("v31_wrong_decode_attn_backend_reject", lambda f: f["arms"]["fc_static_deep_v3"]["decode_4k_exact_graph"].__setitem__("decode_attn_backend_used", "ref_alibi_decode")),
        ("v31_wrong_cluster_mode_reject", lambda f: f["arms"]["fc_static_deep_v3"]["decode_4k_sparse_clustered"].__setitem__("cluster_mode", "spherical_kmeans")),
        ("v31_exact_graph_slow_even_if_sparse_fast_reject", lambda f: f["arms"]["fc_static_deep_v3"]["decode_4k_exact_graph"].update({"median_window_bytes_per_s": 900.0, "window_bytes_per_s_all": [900.0] * 5}) or f["arms"]["fc_static_deep_v3"]["decode_4k_sparse_clustered"].update({"median_window_bytes_per_s": 1600.0, "window_bytes_per_s_all": [1600.0] * 5})),
    ]
    for lbl, fn in muts:
        fx = copy.deepcopy(base_fx)
        fn(fx)
        r = evaluate_kill_gates_v3(
            fx, target_flops, proto, charged_train_macs_per_seq_v3,
            require_cuda_graph=True, flops_fn=charged_train_flops_per_seq_v3,
        )
        require(r["status"] == "FAIL", f"Stage-3 kg_validator FAIL-OPEN on '{lbl}': {r}")

    # finalizer R2-11 positive, contradictory per-seed verdict, R2 P0.2/P1.2 rejections, & concurrent race!
    fin_spec = FinalizerSpec(
        arms=STAGE3_CORE_ARMS,
        expected_seeds=("370", "371"),
        expected_kill_gates=EXPECTED_KILL_GATES_V3,
        expected_target_flops=target_flops,
        expected_slot_seconds=140.0,
    )

    def _eval_seed(arms_d: dict[str, Any], post_v: float | None) -> dict[str, Any]:
        payload = {"arms": arms_d}
        if post_v is not None:
            payload["post_exit_vram_mib"] = post_v
        return evaluate_kill_gates_v3(
            payload, target_flops, proto, charged_train_macs_per_seq_v3,
            require_cuda_graph=True, flops_fn=charged_train_flops_per_seq_v3,
        )

    pre_kg = _eval_seed(base_fx["arms"], None)
    require(pre_kg["status"] == "PASS", "Expected PASS pre_kg")
    doc_2s = {
        "run_id": "stage3-test-370",
        "param_counts": {a: p_counts[a] for a in STAGE3_CORE_ARMS},
        "target_algorithmic_flops": target_flops,
        "slot_seconds": 140.0,
        "expected_seeds": ["370", "371"],
        "post_exit_vram_mib": None,
        "overall_status": "PENDING_POST_EXIT_VRAM_PASS",
        "finalized": False,
        "seeds": {
            "370": {"arms": copy.deepcopy(base_fx["arms"]), "kill_gates": copy.deepcopy(pre_kg)},
            "371": {"arms": copy.deepcopy(base_fx["arms"]), "kill_gates": copy.deepcopy(pre_kg)},
        },
    }
    d_pass, rc_pass = finalize_post_exit_vram_dict(doc_2s, 2.0, fin_spec, _eval_seed, expected_run_id="stage3-test-370", run_rc=0)
    require(rc_pass == 0 and d_pass["overall_status"] == "PASS" and d_pass["seeds"]["370"]["prior_kill_gates"] == pre_kg, "Finalizer PASS failed")

    # Contradictory seed verdict + R2 P0.2 (bf16_leak=1.0) & P1.2 (wd_csd inv=1.0) MUST fail finalizer!
    doc_bad_s = copy.deepcopy(doc_2s)
    doc_bad_s["seeds"]["370"]["kill_gates"] = None
    d_bad_s, rc_bad_s = finalize_post_exit_vram_dict(doc_bad_s, 2.0, fin_spec, _eval_seed, expected_run_id="stage3-test-370", run_rc=0)
    require(rc_bad_s == 1 and d_bad_s["overall_status"] == "FAIL_CONTRADICTORY_SEED_VERDICT", (rc_bad_s, d_bad_s["overall_status"]))
    for bad_lbl, mut_doc in [
        ("bf16_1.0", lambda d: d["seeds"]["370"]["arms"]["fc_static_deep_v3"]["integrity"].__setitem__("trained_bf16_520_causal_leak", 1.0)),
        ("wd_inv_1.0", lambda d: d["seeds"]["370"]["arms"]["fc_static_deep_v3"]["decode_4k_sparse_clustered"]["wd_csd_info"].__setitem__("invariance_err_fp64", 1.0)),
        ("r4_maxclus32", lambda d: d["seeds"]["370"]["arms"]["fc_static_deep_v3"]["decode_4k_sparse_clustered"].__setitem__("max_cluster_size", 32)),
        ("r5_maxclus4094", lambda d: d["seeds"]["370"]["arms"]["fc_static_deep_v3"]["decode_4k_sparse_clustered"].__setitem__("max_cluster_size", 4094)),
        ("r5_totc65535", lambda d: d["seeds"]["370"]["arms"]["fc_static_deep_v3"]["decode_4k_sparse_clustered"].update({"total_cluster_evals": 65535, "cluster_prune_ratio": float(d["seeds"]["370"]["arms"]["fc_static_deep_v3"]["decode_4k_sparse_clustered"]["pruned_cluster_evals"]) / 65535.0})),
        ("r5_hd_c1", lambda d: d["seeds"]["370"]["arms"]["fc_static_deep_v3"]["integrity"].__setitem__("hd_chunk_size", 1)),
        ("r6_ret768", lambda d: d["seeds"]["370"]["arms"]["fc_static_deep_v3"]["decode_4k_sparse_clustered"].update({"total_cluster_evals": 49152, "pruned_cluster_evals": 48384, "cluster_prune_ratio": 48384.0 / 49152.0, "max_cluster_size": 64})),
        ("r6_samedata_contradict", lambda d: d["seeds"]["370"]["arms"]["llama"].update({"eq_time_examples_actual": 2048, "algorithmic_flops_eq_time": 2048 * charged_train_flops_per_seq_v3("llama", 256, False), "executed_flops_eq_time": 2048 * charged_train_flops_per_seq_v3("llama", 256, True), "seen_examples": d["seeds"]["370"]["arms"]["llama"]["eq_work_examples_actual"], "steps": (d["seeds"]["370"]["arms"]["llama"]["eq_work_examples_actual"] // 16), "train_only_s": 140.5, "same_data_eval": {**d["seeds"]["370"]["arms"]["llama"]["equal_time_eval"], "lm_nats_256": 9.99}})),
        ("r7_32768_32000_4096", lambda d: d["seeds"]["370"]["arms"]["fc_static_deep_v3"]["decode_4k_sparse_clustered"].update({"total_cluster_evals": 32768, "pruned_cluster_evals": 32000, "cluster_prune_ratio": 32000.0 / 32768.0, "max_cluster_size": 4096})),
        ("r8_m3969", lambda d: d["seeds"]["370"]["arms"]["fc_static_deep_v3"]["decode_4k_sparse_clustered"].update({"max_cluster_size": 3969, "per_head_pruning": [{**e, "max_cluster_size": 3969, "cluster_sizes": [3969] + [1] * 127} for e in d["seeds"]["370"]["arms"]["fc_static_deep_v3"]["decode_4k_sparse_clustered"]["per_head_pruning"]]})),
        ("r8_prof_tamper", lambda d: d["seeds"]["370"]["arms"]["llama"].update({"cuda_step0_profiled_mm_flops_per_seq": 1_721_334_009, "cuda_step0_profiled_sdpa_fwd_flops_per_seq": 1024, "cuda_step0_profiled_sdpa_bwd_flops_per_seq": 2560, "cuda_step0_profiled_flops_per_seq": 1_721_335_808})),
        ("r8_140samp", lambda d: d["seeds"]["370"]["arms"]["llama"].__setitem__("physical_vram_monitor_samples", 140)),
        ("v31_loss_mode", lambda d: d["seeds"]["370"]["arms"]["llama"].__setitem__("loss_mode", "token_mean_ce")),
        ("v31_post_norm", lambda d: d["seeds"]["370"]["arms"]["fc_static_deep_v3"]["integrity"].__setitem__("norm_style", "post_norm")),
        ("v31_dec_be", lambda d: d["seeds"]["370"]["arms"]["fc_static_deep_v3"]["decode_4k_exact_graph"].__setitem__("decode_attn_backend_used", "ref_alibi_decode")),
        ("v31_clus_mode", lambda d: d["seeds"]["370"]["arms"]["fc_static_deep_v3"]["decode_4k_sparse_clustered"].__setitem__("cluster_mode", "spherical_kmeans")),
    ]:
        doc_m = copy.deepcopy(doc_2s)
        mut_doc(doc_m)
        dm_out, dm_rc = finalize_post_exit_vram_dict(doc_m, 2.0, fin_spec, _eval_seed, expected_run_id="stage3-test-370", run_rc=0)
        require(dm_rc != 0 and dm_out["overall_status"] != "PASS", f"Finalizer FAIL-OPEN on {bad_lbl}: {dm_rc}, {dm_out['overall_status']}")

    # Concurrent double-finalization serialization
    store = {"doc": copy.deepcopy(doc_2s)}
    ev1 = threading.Event()
    rcs = [-1, -1]

    def _t1() -> None:
        def _r1():
            ev1.set(); time.sleep(0.03); return copy.deepcopy(store["doc"])
        rcs[0] = finalize_serialized_txn(_r1, lambda o: store.__setitem__("doc", copy.deepcopy(o)), 2.0, fin_spec, _eval_seed, expected_run_id="stage3-test-370", run_rc=124)

    def _t2() -> None:
        ev1.wait(timeout=2.0)
        rcs[1] = finalize_serialized_txn(lambda: copy.deepcopy(store["doc"]), lambda o: store.__setitem__("doc", copy.deepcopy(o)), 2.0, fin_spec, _eval_seed, expected_run_id="stage3-test-370", run_rc=0)

    th1, th2 = threading.Thread(target=_t1), threading.Thread(target=_t2)
    th1.start(); th2.start(); th1.join(timeout=5.0); th2.join(timeout=5.0)
    require(rcs == [1, 1] and store["doc"]["overall_status"] == "FAIL_INCOMPLETE_OR_CRASHED", f"Concurrent finalizer race failed: {rcs}")

    print(f"[Gate 5 PASS] R2-10 shutdown-poison=OK | KG-V3.1 {len(muts)}/{len(muts)} muts rejected | R2-11 prior_kg+contradict+race=OK")

    # --- Gate 6: Stage-3 v3.1 Dedicated Upgrade Proofs (PTX Gate + Per-Ex CE + wd=0 1D + Hybrid 4K Prune + Roofline) ---
    ptx_rep = compile_sm86_ptx_gate(D=32, num_splits=16, block_s=32, S_max=4227)
    ref_rep = verify_triton_interpret_parity()
    require(
        ptx_rep["split"]["spill_bytes"] == 0 and ptx_rep["reduce"]["spill_bytes"] == 0
        and ptx_rep["split"]["n_regs"] <= 64 and ptx_rep["reduce"]["n_regs"] <= 64
        and ptx_rep["split"]["ld_global_b8"] == 0 and ptx_rep["reduce"]["ld_global_b8"] == 0
        and (not ptx_rep["split"]["has_assertfail"]) and (not ptx_rep["reduce"]["has_assertfail"])
        and ref_rep["oob_nan_ok"] and ref_rep["non_contig_ok"],
        f"v3.1 fused BF16 ALiBi PTX/ref gate failed: {ptx_rep}, {ref_rep}",
    )

    # Verify per-example balanced CE loss gives exact 1:1 sequence weight regardless of 256 vs 1 supervised tokens!
    lg_bal = torch.zeros(2, 256, 256, dtype=torch.float32, requires_grad=True)
    y_bal = torch.full((2, 256), -100, dtype=torch.long)
    y_bal[0, :] = 10  # 256 supervised LM tokens
    y_bal[1, 255] = 20  # 1 supervised state_parity token
    l_bal = per_example_balanced_ce_loss(lg_bal, y_bal)
    l_bal.backward()
    g_seq0 = float(lg_bal.grad[0].abs().sum().item())
    g_seq1 = float(lg_bal.grad[1].abs().sum().item())
    require(abs(g_seq0 - g_seq1) <= 1e-5 * max(1.0, g_seq0), f"Per-example CE not balanced: seq0={g_seq0} vs seq1={g_seq1}")

    # Verify stratified mixed batch of 16 has exact 8 LM + 1 of each of the 8 synthetic tasks
    syn_bytes = bytes(random.Random(370).randrange(256) for _ in range(4096))
    xb_st, _ = make_mixed_batch(syn_bytes, random.Random(370), batch_size=16, length=256, device=torch.device("cpu"), stratified_tasks=True)
    task_ids_seen = sorted(int(xb_st[i, 0].item()) for i in range(8, 16))
    require(task_ids_seen == [240, 241, 242, 243, 244, 245, 246, 247], f"Stratified batch missing tasks: {task_ids_seen}")

    # Verify build_fair_adamw_param_groups sets wd=0.0 on ALL 1D params (incl. log_temp & RMSNorm) across ALL 4 arms!
    for arm_w in STAGE3_CORE_ARMS:
        mw = build_arm_v3(arm_w, hd_backend="ref")
        pgs = build_fair_adamw_param_groups(mw, weight_decay=0.1)
        require(len(pgs) == 2 and pgs[0]["weight_decay"] == 0.1 and pgs[1]["weight_decay"] == 0.0, f"Bad param groups on {arm_w}")
        require(all(p.ndim >= 2 for p in pgs[0]["params"]) and all(p.ndim < 2 for p in pgs[1]["params"]), f"Param ndim split violated on {arm_w}")

    # Verify hybrid per-head 4K clustering lifts ALiBi H0/H1 pruning to >=90%/70% at trained Stage-3 S371 log_temps (0 viol!)
    torch.manual_seed(371)
    H_p, N_p, dk_p = 4, 4096, 32
    slopes_p = (0.0625, 0.015625, 0.0, 0.0)
    scales_p = torch.tensor([0.5089, 0.6572, 0.9135, 0.9965]).exp() / math.sqrt(float(dk_p))
    bd_p = F.normalize(torch.randn(H_p, 8, dk_p), dim=-1)
    k_4kh = F.normalize(torch.matmul(torch.randn(H_p, N_p, 8), bd_p) + 0.35 * torch.randn(H_p, N_p, dk_p), dim=-1) * math.sqrt(float(dk_p))
    v_4kh = torch.randn(H_p, N_p, dk_p) * 0.2
    q_4kh = F.normalize(torch.matmul(torch.randn(H_p, 1, 8), bd_p) + 0.35 * torch.randn(H_p, 1, dk_p), dim=-1).squeeze(1) * math.sqrt(float(dk_p)) * scales_p.unsqueeze(-1)
    arch_4kh = ClusteredCertifiedArchiveV3(torch.zeros(H_p, dk_p), torch.zeros(H_p, dk_p), alibi_slopes=slopes_p, n_clusters=128, n_iters=4)
    arch_4kh.build_prefill_clusters(k_4kh, v_4kh, chronological=False, hybrid_alibi_chronological=True)
    y_4kh = arch_4kh.query(q_4kh, delta=1e-3, min_keep_clusters=2, query_pos=N_p, sync_telemetry=True, sparse_backend="ref")
    ok_4kh, rat_4kh = arch_4kh.verify_query_certificate(q_4kh, y_4kh, delta=1e-3, query_pos=N_p)
    km_4kh = arch_4kh.last_kept_cluster_mask
    h0_prn = 100.0 * float((~km_4kh[0]).sum().item()) / 128.0
    h1_prn = 100.0 * float((~km_4kh[1]).sum().item()) / 128.0
    require(
        ok_4kh and rat_4kh <= 1.0
        and arch_4kh.cluster_mode == "hybrid_alibi_joint_pos_nope_kmeans"
        and arch_4kh.head_cluster_policy == ["joint_pos_kmeans", "joint_pos_kmeans", "spherical_kmeans", "spherical_kmeans"]
        and h0_prn >= 90.0 and h1_prn >= 70.0,
        f"Hybrid 4K ALiBi pruning check failed: ok={ok_4kh}, h0={h0_prn:.1f}%, h1={h1_prn:.1f}%",
    )
    rf_rep = run_roofline_checks()
    require(rf_rep["first_win_width128"] == 35575, f"Roofline T4 crossover mismatch: {rf_rep}")
    print(
        f"[Gate 6 PASS] PTX(split={ptx_rep['split']['n_regs']}r/0sp, red={ptx_rep['reduce']['n_regs']}r/0sp, b8=0) "
        f"| PerExCE(1:1_eq=OK, strat=8/8) | wd1d=0(4/4) | Hybrid4K(H0={h0_prn:.1f}%, H1={h1_prn:.1f}%, 0 viol) | Roofline(N*_w128=35575)"
    )

    # Gate 7: Unified GPU-ready runner CPU selftest (RO-FS safe: out_json=None!)
    runner_rep = run_runner_cpu_selftest(out_json=None)
    require(runner_rep["pre_audit_pass"] and len(runner_rep["dry_arms"]) == 4, f"Runner selftest failed: {runner_rep}")
    print(f"STAGE-3 V3.1 3x R4 CPU VERIFICATION PASS (ALL G1..G6 + {len(muts)}/{len(muts)} KG MUTS + PTX + PRE-NORM + PER-EX CE + HYBRID CLUSTER + T4 ROOFLINE!)")


if __name__ == "__main__":
    run_all_tests()
