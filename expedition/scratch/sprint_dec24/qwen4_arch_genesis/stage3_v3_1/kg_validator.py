#!/usr/bin/env python3
"""Reusable Stage-3 fail-closed kill-gate validator (KG-V3-1..4).

Carries forward ALL Stage-2 post-R6 hardened invariants (R2-6, R2-8a, R2-8b, R2-9,
R2-10, R3-1, B4/5/6/9/10/11/12/13) cleanly decoupled from model/training loops:
  - KG_V3_1_core_and_ood_quality: All arms valid evals, exact R2-8a stopping count
    (seen_examples == max(eq_work, eq_time)) & duration (train_only_s == eq_time_train_s
    when eq_time final, > when eq_work final), exact batch-stride steps, identical-ckpt
    eval equality, exact slot <= 140.0s, decoupled eq_work FLOPs (<=0.05%), AND
    primary arm beats BOTH llama & qwen4_mini by >= 0.05 nats/B on LM256 & LM1024
    at BOTH equal_work & equal_time.
  - KG_V3_2_variable_lag_induction_and_carry: On randomized variable-lag tasks_v3,
    copy_uniform@256 >= 0.90, copy_uniform@1024 >= 0.50, AND arith_binary@1024 >= 0.99.
  - KG_V3_3_decode_speed_pruning_and_vram: Separate allocator (<=5632 MiB) & physical
    (<=6144 MiB) caps + cross-phase monotonicity + live GPU monitor (nvml/cuda_mem_get_info,
    samples > 0), immutable decode dimensions, exact raw-window median recomputation,
    exact_eager zero-pruning enforcement, primary arm 4K CUDA-Graph >= 1.8x max baseline
    (llama graph, qwen4 eager) & decode VRAM <= base VRAM, PLUS certified clustered
    pruning (>=50% tokens, 0 cert violations, exact cluster ceiling <= (C_max-2)/C_max,
    timed_selection_exact, timed_pruned_exact, timed_cluster_counts_exact).
  - KG_V3_4_integrity_and_soundness: Deterministic FP64 causal-leak check (0.0 exact on
    ALL arms including qwen4_mini!), 0 dead tensors, finite params/grads, exact finite
    trained_log_temps, archive_sound_ok, post_teardown_allocated_bytes == 0,
    post_teardown_reserved_mib <= peak_reserved_vram_mib, post_exit_vram_mib < 50 MiB.
  - Zero bare asserts (R4-safe under python -O).
"""

from __future__ import annotations

import math
import pathlib
import sys
from dataclasses import dataclass
from typing import Any, Callable

if __package__:
    from .tasks_v3 import TASKS_V3_NAMES
    from .vram_monitor import (
        POST_EXIT_VRAM_CAP_MIB,
        VRAM_ALLOC_CEILING_MIB,
        VRAM_CAP_MIB,
        finite_in_range,
        require,
    )
else:
    _hdir = str(pathlib.Path(__file__).resolve().parent)
    if _hdir not in sys.path:
        sys.path.insert(0, _hdir)
    from tasks_v3 import TASKS_V3_NAMES
    from vram_monitor import (
        POST_EXIT_VRAM_CAP_MIB,
        VRAM_ALLOC_CEILING_MIB,
        VRAM_CAP_MIB,
        finite_in_range,
        require,
    )

EXPECTED_KILL_GATES_V3 = (
    "KG_V3_1_core_and_ood_quality",
    "KG_V3_2_variable_lag_induction_and_carry",
    "KG_V3_3_decode_speed_pruning_and_vram",
    "KG_V3_4_integrity_and_soundness",
)

EQ_WORK_FLOP_TOL = 0.0005
E2E_SPARSE_LOGIT_MAX_ERR = 0.50
GRAPH_EAGER_LOGIT_MAX_ERR = 0.50


@dataclass(frozen=True)
class Stage3Protocol:
    arms: tuple[str, ...]
    primary_arm: str
    graph_capable_arms: tuple[str, ...]
    exp_n_temps: dict[str, int]
    prefill_len: int = 4096
    decode_steps: int = 128
    n_repeats: int = 5
    slot_seconds: float = 140.0
    seq_len: int = 256
    batch_size: int = 16
    same_data_examples: int = 2048
    attn_heads: int = 4
    n_attn_layers_primary: int = 1
    n_clusters_max: int = 128
    min_keep_clusters: int = 2
    prune_gate_threshold: float = 0.50
    speed_multiplier_min: float = 1.80
    copy_256_min: float = 0.90
    copy_1024_min: float = 0.50
    arith_1024_min: float = 0.99
    quality_margin_nats: float = 0.05
    fp64_causal_leak_tol: float = 1e-12
    loss_mode: str = "per_example_balanced_ce"
    norm_style_fc: str = "pre_norm"
    cluster_mode_primary: str = "hybrid_alibi_joint_pos_nope_kmeans"
    decode_attn_backend_fc_gpu: str = "triton_fused_bf16_alibi_decode"


def _is_strict_bool(v: Any) -> bool:
    return isinstance(v, bool)


def _is_strict_int(v: Any) -> bool:
    return isinstance(v, int) and not isinstance(v, bool)


def _finite_pos(v: Any) -> bool:
    if isinstance(v, bool) or not isinstance(v, (int, float)):
        return False
    fv = float(v)
    return math.isfinite(fv) and fv > 0.0


def _is_exact_step_fraction(val: Any, steps: int) -> bool:
    if not finite_in_range(val, 0.0, 1.0) or steps <= 0:
        return False
    k = int(round(float(val) * float(steps)))
    return 0 <= k <= steps and abs(float(val) - (float(k) / float(steps))) <= 1e-9


def valid_eval_dict(ev: Any) -> bool:
    if not isinstance(ev, dict):
        return False
    for lk in ("lm_nats_256", "lm_nats_1024", "lm_bpb_256", "lm_bpb_1024"):
        if not _finite_pos(ev.get(lk)):
            return False
    if abs(float(ev["lm_bpb_256"]) - float(ev["lm_nats_256"]) / math.log(2.0)) > 1e-6:
        return False
    if abs(float(ev["lm_bpb_1024"]) - float(ev["lm_nats_1024"]) / math.log(2.0)) > 1e-6:
        return False
    for tk, mk in (("tasks_256", "macro_acc_256"), ("tasks_1024", "macro_acc_1024")):
        td = ev.get(tk)
        if not isinstance(td, dict) or set(td.keys()) != set(TASKS_V3_NAMES):
            return False
        vals = []
        for name in TASKS_V3_NAMES:
            v = td.get(name)
            if not finite_in_range(v, 0.0, 1.0):
                return False
            vals.append(float(v))
        if not finite_in_range(ev.get(mk), 0.0, 1.0):
            return False
        if abs(float(ev[mk]) - (sum(vals) / float(len(vals)))) > 1e-6:
            return False
    return True


def eval_dicts_equal(e1: dict[str, Any], e2: dict[str, Any], tol: float = 1e-9) -> bool:
    for k in ("lm_nats_256", "lm_nats_1024", "lm_bpb_256", "lm_bpb_1024", "macro_acc_256", "macro_acc_1024"):
        if abs(float(e1[k]) - float(e2[k])) > tol:
            return False
    for tk in ("tasks_256", "tasks_1024"):
        for name in TASKS_V3_NAMES:
            if abs(float(e1[tk][name]) - float(e2[tk][name])) > tol:
                return False
    return True


def valid_window_median(rec: dict[str, Any], exp_repeats: int) -> tuple[bool, float]:
    w = rec.get("window_bytes_per_s_all")
    m = rec.get("median_window_bytes_per_s")
    if not (isinstance(w, list) and len(w) == exp_repeats and all(_finite_pos(x) for x in w) and _finite_pos(m)):
        return False, float("nan")
    ws = sorted(float(x) for x in w)
    med = ws[len(ws) // 2]
    if abs(float(m) - med) > 1e-6 * max(1.0, med):
        return False, float("nan")
    return True, med


def expected_single_layer_decode_limits(
    prefill_len: int,
    decode_steps: int,
    n_attn_layers: int = 1,
    attn_heads: int = 4,
    min_keep_clusters: int = 2,
) -> tuple[int, int, int, int]:
    """Exact (total_causal_token_evals, total_cert_queries, total_head_queries, max_prunable_tokens)."""
    total_causal = 0
    live_tail = 0
    n_h = n_attn_layers * attn_heads
    for k in range(decode_steps):
        t_pos = prefill_len + k
        total_causal += n_h * (t_pos + 1)
        live_tail += n_h * (k + 1)
    total_queries = n_attn_layers * decode_steps
    total_head_queries = n_h * decode_steps
    eligible = total_causal - live_tail
    min_ret = min(prefill_len, min_keep_clusters) * total_head_queries if prefill_len > 0 else 0
    max_prunable = max(0, eligible - min_ret)
    return total_causal, total_queries, total_head_queries, max_prunable


def compute_exact_eq_work_examples(
    arm: str,
    seq_len: int,
    target_flops: int,
    macs_fn: Callable[[str, int, bool], int],
    flops_fn: Callable[[str, int, bool], int] | None = None,
) -> int:
    """P1.6: Compute EqW examples matching EXECUTED FLOPs (eliminates +17.09% executed-work gap!)."""
    exec_flops_seq = flops_fn(arm, seq_len, True) if flops_fn is not None else (6 * macs_fn(arm, seq_len, True))
    return max(1, int(round(target_flops / float(exec_flops_seq))))


def evaluate_kill_gates_v3(
    summary: dict[str, Any],
    target_algorithmic_flops: int,
    protocol: Stage3Protocol,
    macs_fn: Callable[[str, int, bool], int],
    require_cuda_graph: bool = True,
    flops_fn: Callable[[str, int, bool], int] | None = None,
) -> dict[str, Any]:
    """Fail-closed Stage-3 kill-gate evaluator (KG-V3-1..4)."""
    arms = summary.get("arms", {}) if isinstance(summary, dict) else {}
    if not isinstance(arms, dict) or not all(a in arms and isinstance(arms[a], dict) for a in protocol.arms):
        return {"status": "FAIL", "gates": {gk: False for gk in EXPECTED_KILL_GATES_V3}}

    exp_prefill = protocol.prefill_len
    exp_steps = protocol.decode_steps
    exp_repeats = protocol.n_repeats
    exp_slot_s = protocol.slot_seconds
    exp_seq_len = protocol.seq_len
    exp_batch_size = protocol.batch_size
    exp_causal, exp_cert_queries, exp_head_queries, exp_max_prunable = expected_single_layer_decode_limits(
        exp_prefill,
        exp_steps,
        n_attn_layers=protocol.n_attn_layers_primary,
        attn_heads=protocol.attn_heads,
        min_keep_clusters=protocol.min_keep_clusters,
    )
    c_max_proto = min(protocol.n_clusters_max, max(1, exp_prefill // 8))

    def _beats_both(prim_e: Any, ll_e: Any, qw_e: Any) -> bool:
        if not (valid_eval_dict(prim_e) and valid_eval_dict(ll_e) and valid_eval_dict(qw_e)):
            return False
        m = protocol.quality_margin_nats
        return bool(
            (float(ll_e["lm_nats_256"]) - float(prim_e["lm_nats_256"]) >= m)
            and (float(qw_e["lm_nats_256"]) - float(prim_e["lm_nats_256"]) >= m)
            and (float(ll_e["lm_nats_1024"]) - float(prim_e["lm_nats_1024"]) >= m)
            and (float(qw_e["lm_nats_1024"]) - float(prim_e["lm_nats_1024"]) >= m)
        )

    # --- KG-V3-1: Complete evals + R2-8a exact stopping/FLOPs across ALL arms + symmetric warmup + profiler parity + quality win ---
    all_work_time_ok = _is_strict_int(target_algorithmic_flops) and target_algorithmic_flops > 0 and exp_batch_size > 0
    warmups_seen: set[int] = set()
    if all_work_time_ok:
        for a in protocol.arms:
            ad = arms[a]
            # Stage-3 v3.1 Fix 2 + Fix 4: Enforce identical per-example balanced CE loss & wd=0 on 1D params across ALL 4 arms!
            if ad.get("loss_mode") != protocol.loss_mode:
                all_work_time_ok = False
            if not (_is_strict_bool(ad.get("wd_1d_zero")) and ad["wd_1d_zero"] is True):
                all_work_time_ok = False
            # R7 P1.1: Symmetric untimed warm-up across ALL arms (prevents JIT-in-timed-slot EqT bias!)
            wu = ad.get("warmup_steps_untimed")
            if require_cuda_graph:
                if not (_is_strict_int(wu) and wu >= 2):
                    all_work_time_ok = False
                else:
                    warmups_seen.add(wu)
            elif wu is not None:
                if not (_is_strict_int(wu) and wu >= 0):
                    all_work_time_ok = False
                else:
                    warmups_seen.add(wu)
            eqw_ev = ad.get("equal_work_eval")
            eqt_ev = ad.get("equal_time_eval")
            sd_ev = ad.get("same_data_eval")
            evals_ok = valid_eval_dict(eqw_ev) and valid_eval_dict(eqt_ev)
            sd_present = sd_ev is not None
            sd_ok = valid_eval_dict(sd_ev) if sd_present else (not require_cuda_graph)
            if not (evals_ok and sd_ok):
                all_work_time_ok = False
            eq_t_s = ad.get("eq_time_train_s")
            tr_s = ad.get("train_only_s")
            steps_rec = ad.get("steps")
            seen_rec = ad.get("seen_examples")
            if not (
                finite_in_range(eq_t_s, 0.5 * exp_slot_s, exp_slot_s)
                and _finite_pos(tr_s) and float(tr_s) + 1e-9 >= float(eq_t_s)
                and _is_strict_int(steps_rec) and steps_rec > 0
                and _is_strict_int(seen_rec) and seen_rec > 0
            ):
                all_work_time_ok = False
            alg_f_seq = flops_fn(a, exp_seq_len, False) if flops_fn is not None else (6 * macs_fn(a, exp_seq_len, False))
            if a == "llama":
                ll_sdpa = ad.get("llama_sdpa_backend")
                ll_sdpa_ok = (ll_sdpa == "flash") if require_cuda_graph else (ll_sdpa in ("flash", "math"))
                if not ll_sdpa_ok:
                    all_work_time_ok = False
                eff_ll_sdpa = ll_sdpa if ll_sdpa in ("flash", "math") else "flash"
                try:
                    exec_f_seq = flops_fn(a, exp_seq_len, True, eff_ll_sdpa) if flops_fn is not None else (6 * macs_fn(a, exp_seq_len, True))
                except TypeError:
                    exec_f_seq = flops_fn(a, exp_seq_len, True) if flops_fn is not None else (6 * macs_fn(a, exp_seq_len, True))
                exp_ex = max(1, int(round(target_algorithmic_flops / float(exec_f_seq))))
                # R7 P1.2 + R8 P0.2: Validate EACH FlopCounterMode component (mm, sdpa_fwd, sdpa_bwd) directly
                # against its exact dimension-derived value (kills (1721334009, 1024, 2560) tampering!)
                if require_cuda_graph:
                    exp_ll_mm = 6 * exp_seq_len * (5 * (4 * 128 * 128 + 3 * 128 * 296) + 128 * 256)
                    exp_ll_sf = 2 * 5 * 2 * 128 * exp_seq_len * exp_seq_len
                    exp_ll_sb = 5 * 5 * 2 * 128 * exp_seq_len * exp_seq_len
                    p_mm = ad.get("cuda_step0_profiled_mm_flops_per_seq")
                    p_sf = ad.get("cuda_step0_profiled_sdpa_fwd_flops_per_seq")
                    p_sb = ad.get("cuda_step0_profiled_sdpa_bwd_flops_per_seq")
                    p_tot = ad.get("cuda_step0_profiled_flops_per_seq")
                    if not (
                        _is_strict_int(p_mm) and p_mm == exp_ll_mm
                        and _is_strict_int(p_sf) and p_sf == exp_ll_sf
                        and _is_strict_int(p_sb) and p_sb == exp_ll_sb
                        and _is_strict_int(p_tot) and p_tot > 0
                    ):
                        all_work_time_ok = False
                    else:
                        exp_causal_prof = p_mm + ((p_sf + p_sb) * (exp_seq_len * (exp_seq_len + 1))) // (2 * exp_seq_len * exp_seq_len)
                        if (
                            p_tot != exp_causal_prof
                            or abs(float(exp_ex * p_tot) - float(target_algorithmic_flops)) / float(target_algorithmic_flops) > EQ_WORK_FLOP_TOL
                        ):
                            all_work_time_ok = False
            else:
                exec_f_seq = flops_fn(a, exp_seq_len, True) if flops_fn is not None else (6 * macs_fn(a, exp_seq_len, True))
                exp_ex = compute_exact_eq_work_examples(a, exp_seq_len, target_algorithmic_flops, macs_fn, flops_fn=flops_fn)
                # R8 P1.1: Validate step-0 FlopCounterMode aten.mm component across ALL non-Llama confirmatory arms too!
                if require_cuda_graph:
                    p_mm_a = ad.get("cuda_step0_profiled_mm_flops_per_seq")
                    if a == "qwen4_mini":
                        exp_mm_a = 6 * exp_seq_len * (3 * 128 * 528 + 128 * 592 + 9 * 2 * 512 * 16 + 8 * 512 * 4 + 4 * 128 * (8 + 1 + 3 * 3 * 32) + 128 * 256)
                    else:
                        mlp_last_a = 450 if a in ("fc_v3_conv2k_only", "fc_static_deep_v3") else 451
                        exp_mm_a = 6 * exp_seq_len * (4 * (128 * (3 * 64 + 8) + 64 * 128) + 4 * 128 * 128 + (3 * 3 * 128 * 451 + 3 * 128 * mlp_last_a) + 128 * 256)
                    if not (_is_strict_int(p_mm_a) and p_mm_a == exp_mm_a):
                        all_work_time_ok = False
            rec_ex = ad.get("eq_work_examples_actual")
            rec_f = ad.get("algorithmic_flops_eq_work")
            rec_ef = ad.get("executed_flops_eq_work")
            if not (
                _is_strict_int(rec_ex) and rec_ex == exp_ex
                and _is_strict_int(rec_f) and rec_f == exp_ex * alg_f_seq
                and _is_strict_int(rec_ef) and rec_ef == exp_ex * exec_f_seq
                and abs(float(rec_ef) - float(target_algorithmic_flops)) / float(target_algorithmic_flops) <= EQ_WORK_FLOP_TOL
            ):
                all_work_time_ok = False
            eqt_ex = ad.get("eq_time_examples_actual")
            eqt_af = ad.get("algorithmic_flops_eq_time")
            eqt_ef = ad.get("executed_flops_eq_time")
            if not (
                _is_strict_int(eqt_ex) and eqt_ex > 0
                and _is_strict_int(eqt_af) and eqt_af == eqt_ex * alg_f_seq
                and _is_strict_int(eqt_ef) and eqt_ef == eqt_ex * exec_f_seq
            ):
                all_work_time_ok = False
            elif _is_strict_int(rec_ex) and _is_strict_int(seen_rec) and _is_strict_int(steps_rec):
                if eqt_ex < rec_ex:
                    eqt_reach = (eqt_ex >= exp_batch_size) and ((eqt_ex % exp_batch_size) == 0)
                else:
                    eqt_reach = ((eqt_ex - rec_ex) % exp_batch_size) == 0
                has_part = (rec_ex % exp_batch_size) != 0
                exp_min = (seen_rec // exp_batch_size) + (1 if (seen_rec % exp_batch_size) != 0 else 0)
                if has_part and seen_rec >= rec_ex:
                    exp_exact_steps = ((rec_ex // exp_batch_size) + 1) + ((seen_rec - rec_ex) // exp_batch_size)
                else:
                    exp_exact_steps = exp_min
                seen_ok = (
                    seen_rec == max(rec_ex, eqt_ex)
                    and ((seen_rec - rec_ex) % exp_batch_size == 0)
                    and steps_rec == exp_exact_steps
                )
                if _finite_pos(tr_s) and _finite_pos(eq_t_s):
                    dur_ok = (abs(float(tr_s) - float(eq_t_s)) <= 1e-9) if eqt_ex >= rec_ex else (float(tr_s) > float(eq_t_s))
                else:
                    dur_ok = False
                if not (eqt_reach and seen_ok and dur_ok):
                    all_work_time_ok = False
                if eqt_ex == rec_ex and evals_ok and (not eval_dicts_equal(eqw_ev, eqt_ev)):
                    all_work_time_ok = False
                # R6 P1.2: Identical-checkpoint consistency for same_data_eval when EqT or EqW == same_data_examples!
                if seen_rec >= protocol.same_data_examples and require_cuda_graph and (not sd_present):
                    all_work_time_ok = False
                if eqt_ex == protocol.same_data_examples and (not (sd_present and sd_ok and evals_ok and eval_dicts_equal(sd_ev, eqt_ev))):
                    all_work_time_ok = False
                if rec_ex == protocol.same_data_examples and (not (sd_present and sd_ok and evals_ok and eval_dicts_equal(sd_ev, eqw_ev))):
                    all_work_time_ok = False
        if require_cuda_graph and len(warmups_seen) != 1:
            all_work_time_ok = False
        elif len(warmups_seen) > 1:
            all_work_time_ok = False

    p_arm = protocol.primary_arm
    gates: dict[str, bool] = {}
    gates["KG_V3_1_core_and_ood_quality"] = bool(
        all_work_time_ok
        and _beats_both(arms[p_arm].get("equal_work_eval"), arms["llama"].get("equal_work_eval"), arms["qwen4_mini"].get("equal_work_eval"))
        and _beats_both(arms[p_arm].get("equal_time_eval"), arms["llama"].get("equal_time_eval"), arms["qwen4_mini"].get("equal_time_eval"))
    )

    # --- KG-V3-2: Variable-lag induction & 4x carry ---
    p_eqt = arms[p_arm].get("equal_time_eval")
    kg2 = False
    if valid_eval_dict(p_eqt):
        kg2 = bool(
            finite_in_range(p_eqt["tasks_256"].get("copy_uniform"), protocol.copy_256_min, 1.0)
            and finite_in_range(p_eqt["tasks_1024"].get("copy_uniform"), protocol.copy_1024_min, 1.0)
            and finite_in_range(p_eqt["tasks_1024"].get("arith_binary"), protocol.arith_1024_min, 1.0)
        )
    gates["KG_V3_2_variable_lag_induction_and_carry"] = kg2

    # --- KG-V3-3: Separate VRAM caps, all decode records, R2-8b/R3-1 sparse, & 1.8x exact 4K speed ---
    def _valid_graph_rec(rec: Any, arm_name: str) -> tuple[bool, float]:
        if not isinstance(rec, dict):
            return False, float("nan")
        if require_cuda_graph:
            cap_ok = _is_strict_bool(rec.get("cuda_graph_captured")) and rec["cuda_graph_captured"] is True and rec.get("mode") == "exact_cuda_graph"
        else:
            cap_ok = rec.get("mode") in ("exact_cuda_graph", "exact_static_cpu")
        if arm_name not in ("llama", "qwen4_mini"):
            dec_be = rec.get("decode_attn_backend_used")
            if require_cuda_graph:
                be_ok = dec_be == protocol.decode_attn_backend_fc_gpu
            else:
                be_ok = dec_be in ("ref_alibi_decode", protocol.decode_attn_backend_fc_gpu)
        else:
            be_ok = True
        med_ok, med_raw = valid_window_median(rec, exp_repeats)
        g_err = rec.get("graph_vs_eager_max_logit_err")
        g_arg = rec.get("graph_vs_eager_argmax_match")
        zero_err_ok = (not finite_in_range(g_err, 0.0, 0.0)) or finite_in_range(g_arg, 1.0, 1.0)
        ok = bool(
            cap_ok
            and be_ok
            and _is_strict_int(rec.get("prefill_len")) and rec["prefill_len"] == exp_prefill
            and _is_strict_int(rec.get("decode_steps")) and rec["decode_steps"] == exp_steps
            and _is_strict_int(rec.get("validated_steps")) and rec["validated_steps"] == exp_steps
            and _is_strict_int(rec.get("n_repeats")) and rec["n_repeats"] == exp_repeats
            and med_ok
            and _is_strict_bool(rec.get("graph_all_finite")) and rec["graph_all_finite"] is True
            and _is_strict_bool(rec.get("timed_all_finite")) and rec["timed_all_finite"] is True
            and _is_strict_bool(rec.get("timed_ids_exact")) and rec["timed_ids_exact"] is True
            and finite_in_range(g_arg, 0.99, 1.0)
            and _is_exact_step_fraction(g_arg, exp_steps)
            and finite_in_range(g_err, 0.0, GRAPH_EAGER_LOGIT_MAX_ERR)
            and zero_err_ok
            and finite_in_range(rec.get("graph_repeat_max_diff"), 0.0, 0.0)
        )
        return ok, med_raw

    all_vram_ok = True
    all_eager_ok = True
    all_graphs_ok = True
    recomp_med_eager: dict[str, float] = {}
    recomp_med_graph: dict[str, float] = {}
    for a in protocol.arms:
        ad = arms[a]
        arm_vram_valid = True
        for vk in ("peak_train_vram_mib", "peak_eval_vram_mib", "peak_decode_vram_mib", "peak_reserved_vram_mib"):
            if not finite_in_range(ad.get(vk), 0.0, VRAM_ALLOC_CEILING_MIB):
                all_vram_ok = False
                arm_vram_valid = False
        if not finite_in_range(ad.get("device_used_peak_mib"), 0.0, VRAM_CAP_MIB):
            all_vram_ok = False
            arm_vram_valid = False
        mon_be = ad.get("physical_vram_monitor_backend")
        mon_n = ad.get("physical_vram_monitor_samples")
        # P1.3 + R8 P1.3: GPU runs MUST strictly use continuous 50 Hz out-of-band nvml_v2
        # (>= 85% of 50 Hz * train_only_s, rejecting 140 samples in 140s!)
        valid_backends = ("nvml_v2",) if require_cuda_graph else ("nvml_v2", "cpu_noop", "injected")
        mon_dur_s = float(ad["train_only_s"]) if _finite_pos(ad.get("train_only_s")) else float(exp_slot_s)
        min_mon_samples = max(10, int(math.floor(0.85 * 50.0 * max(mon_dur_s, 0.5 * exp_slot_s)))) if require_cuda_graph else 1
        if not (mon_be in valid_backends and _is_strict_int(mon_n) and mon_n >= min_mon_samples):
            all_vram_ok = False

        dec_allocs, dec_res, dec_devs = [], [], []
        dex = ad.get("decode_4k_exact_eager")
        if not isinstance(dex, dict):
            all_vram_ok = False
            all_eager_ok = False
            arm_vram_valid = False
        else:
            for dkv in ("peak_vram_mib", "peak_reserved_vram_mib"):
                if not finite_in_range(dex.get(dkv), 0.0, VRAM_ALLOC_CEILING_MIB):
                    all_vram_ok = False
                    arm_vram_valid = False
            if not finite_in_range(dex.get("device_used_vram_mib"), 0.0, VRAM_CAP_MIB):
                all_vram_ok = False
                arm_vram_valid = False
            else:
                if finite_in_range(dex.get("peak_vram_mib"), 0.0, VRAM_ALLOC_CEILING_MIB):
                    dec_allocs.append(float(dex["peak_vram_mib"]))
                if finite_in_range(dex.get("peak_reserved_vram_mib"), 0.0, VRAM_ALLOC_CEILING_MIB):
                    dec_res.append(float(dex["peak_reserved_vram_mib"]))
                dec_devs.append(float(dex["device_used_vram_mib"]))
            e_ok, e_med = valid_window_median(dex, exp_repeats)
            recomp_med_eager[a] = e_med
            if not (
                dex.get("mode") == "exact_eager"
                and _is_strict_int(dex.get("prefill_len")) and dex["prefill_len"] == exp_prefill
                and _is_strict_int(dex.get("decode_steps")) and dex["decode_steps"] == exp_steps
                and _is_strict_int(dex.get("validated_steps")) and dex["validated_steps"] == exp_steps
                and _is_strict_int(dex.get("n_repeats")) and dex["n_repeats"] == exp_repeats
                and e_ok
                and _is_strict_bool(dex.get("all_finite")) and dex["all_finite"] is True
                and _is_strict_bool(dex.get("timed_all_finite")) and dex["timed_all_finite"] is True
                and finite_in_range(dex.get("timed_repeat_max_diff"), 0.0, 0.0)
                and finite_in_range(dex.get("timed_vs_diag_max_diff"), 0.0, 0.0)
                and finite_in_range(dex.get("timed_argmax_match"), 1.0, 1.0)
                and finite_in_range(dex.get("certified_delta"), 0.0, 0.0)
                and _is_strict_int(dex.get("pruned_token_evals")) and dex["pruned_token_evals"] == 0
                and finite_in_range(dex.get("token_prune_ratio"), 0.0, 0.0)
                and _is_strict_int(dex.get("pruned_cluster_evals")) and dex["pruned_cluster_evals"] == 0
                and finite_in_range(dex.get("cluster_prune_ratio"), 0.0, 0.0)
                and _is_strict_bool(dex.get("pruning_enabled_gate")) and dex["pruning_enabled_gate"] is False
                and _is_strict_int(dex.get("local_cert_queries_checked")) and dex["local_cert_queries_checked"] == 0
                and isinstance(dex.get("timed_pruned_tokens_per_rep"), list)
                and len(dex["timed_pruned_tokens_per_rep"]) == exp_repeats
                and all(_is_strict_int(p) and p == 0 for p in dex["timed_pruned_tokens_per_rep"])
            ):
                all_eager_ok = False

        dgr = ad.get("decode_4k_exact_graph")
        if a not in protocol.graph_capable_arms:
            if dgr is not None:
                all_graphs_ok = False
        else:
            g_ok, g_med = _valid_graph_rec(dgr, a)
            recomp_med_graph[a] = g_med
            if not g_ok:
                all_graphs_ok = False
            if isinstance(dgr, dict):
                for dkv in ("peak_vram_mib", "peak_reserved_vram_mib"):
                    if not finite_in_range(dgr.get(dkv), 0.0, VRAM_ALLOC_CEILING_MIB):
                        all_vram_ok = False
                        arm_vram_valid = False
                if not finite_in_range(dgr.get("device_used_vram_mib"), 0.0, VRAM_CAP_MIB):
                    all_vram_ok = False
                    arm_vram_valid = False
                else:
                    if finite_in_range(dgr.get("peak_vram_mib"), 0.0, VRAM_ALLOC_CEILING_MIB):
                        dec_allocs.append(float(dgr["peak_vram_mib"]))
                    if finite_in_range(dgr.get("peak_reserved_vram_mib"), 0.0, VRAM_ALLOC_CEILING_MIB):
                        dec_res.append(float(dgr["peak_reserved_vram_mib"]))
                    dec_devs.append(float(dgr["device_used_vram_mib"]))
            else:
                all_vram_ok = False
                arm_vram_valid = False

        dsp = ad.get("decode_4k_sparse_clustered")
        if a != p_arm:
            if dsp is not None:
                all_vram_ok = False
        elif isinstance(dsp, dict):
            for dkv in ("peak_vram_mib", "peak_reserved_vram_mib"):
                if not finite_in_range(dsp.get(dkv), 0.0, VRAM_ALLOC_CEILING_MIB):
                    all_vram_ok = False
                    arm_vram_valid = False
            if not finite_in_range(dsp.get("device_used_vram_mib"), 0.0, VRAM_CAP_MIB):
                all_vram_ok = False
                arm_vram_valid = False
            else:
                if finite_in_range(dsp.get("peak_vram_mib"), 0.0, VRAM_ALLOC_CEILING_MIB):
                    dec_allocs.append(float(dsp["peak_vram_mib"]))
                if finite_in_range(dsp.get("peak_reserved_vram_mib"), 0.0, VRAM_ALLOC_CEILING_MIB):
                    dec_res.append(float(dsp["peak_reserved_vram_mib"]))
                dec_devs.append(float(dsp["device_used_vram_mib"]))
        else:
            all_vram_ok = False
            arm_vram_valid = False

        for sub_dec in (dex, dgr, dsp):
            if isinstance(sub_dec, dict):
                pa, pr, pd = sub_dec.get("peak_vram_mib"), sub_dec.get("peak_reserved_vram_mib"), sub_dec.get("device_used_vram_mib")
                if finite_in_range(pa, 0.0, VRAM_ALLOC_CEILING_MIB) and finite_in_range(pr, 0.0, VRAM_ALLOC_CEILING_MIB) and finite_in_range(pd, 0.0, VRAM_CAP_MIB):
                    if float(pa) > float(pr) + 1e-6 or float(pr) > float(pd) + 1e-6:
                        all_vram_ok = False
        if arm_vram_valid and dec_allocs and dec_res and dec_devs:
            if float(ad["peak_decode_vram_mib"]) + 1e-6 < max(dec_allocs):
                all_vram_ok = False
            min_res = max(float(ad["peak_train_vram_mib"]), float(ad["peak_eval_vram_mib"]), float(ad["peak_decode_vram_mib"]), max(dec_res))
            if float(ad["peak_reserved_vram_mib"]) + 1e-6 < min_res:
                all_vram_ok = False
            min_dev = max(float(ad["peak_reserved_vram_mib"]), max(dec_devs))
            if float(ad["device_used_peak_mib"]) + 1e-6 < min_dev:
                all_vram_ok = False

    b_sp = arms[p_arm].get("decode_4k_sparse_clustered")
    b_gr = arms[p_arm].get("decode_4k_exact_graph")
    b_ll = arms["llama"].get("decode_4k_exact_graph")
    b_qw = arms["qwen4_mini"].get("decode_4k_exact_eager")
    sparse_counts_ok = False
    sp_med_ok, sp_med_raw = (False, float("nan"))
    if isinstance(b_sp, dict):
        sp_med_ok, sp_med_raw = valid_window_median(b_sp, exp_repeats)
        tot_ev = b_sp.get("total_causal_token_evals")
        pr_ev = b_sp.get("pruned_token_evals")
        rep_ratio = b_sp.get("token_prune_ratio")
        tot_c = b_sp.get("total_cluster_evals")
        pr_c = b_sp.get("pruned_cluster_evals")
        cl_ratio = b_sp.get("cluster_prune_ratio")
        max_c_sz = b_sp.get("max_cluster_size")
        gate_thr = b_sp.get("prune_auto_gate_threshold")
        tp_reps = b_sp.get("timed_pruned_tokens_per_rep")
        vm_reps = b_sp.get("timed_valid_masks_per_rep")
        d_vm = b_sp.get("diag_valid_masks")
        # P1.2 + R4 P0.3 + R5 P0.3 + R6 P0.1: Enforce fixed-archive divisibility (tot_c % decode_steps == 0),
        # per-head pigeonhole lower bound min_c_from_cap = ceil(N / max_cluster_size),
        # upper bound max_cluster_size <= N - (min_c_any_head - 1) (<= 3969 for 4096/128!),
        # mandatory retained-cluster floor (ret_c >= 1,024 whenever max_cluster_size < N!),
        # AND both dropped and retained token capacity bounds!
        clustered_ev = exp_prefill * exp_head_queries
        h_tot = max(1, protocol.n_attn_layers_primary * protocol.attn_heads)
        tot_c_div_ok = _is_strict_int(tot_c) and exp_steps > 0 and (tot_c % exp_steps == 0)
        n_clus_step = (tot_c // exp_steps) if tot_c_div_ok else 0
        c_sz_pos = tot_c_div_ok and _is_strict_int(max_c_sz) and (1 <= max_c_sz <= exp_prefill)
        min_c_from_cap = ((exp_prefill + max_c_sz - 1) // max_c_sz) if c_sz_pos else 1
        min_c_any_head = max(1, min_c_from_cap, n_clus_step - (h_tot - 1) * c_max_proto) if c_sz_pos else 1
        max_possible_c_sz = max(1, exp_prefill - (min_c_any_head - 1))
        c_sz_ok = (
            c_sz_pos
            and (max_c_sz <= max_possible_c_sz)
            and (h_tot * min_c_from_cap <= n_clus_step <= h_tot * c_max_proto)
        )
        pr_tok_clus_ok = False
        if c_sz_ok and _is_strict_int(pr_ev) and _is_strict_int(pr_c) and _is_strict_int(tot_c):
            ret_c = tot_c - pr_c
            ret_ev = clustered_ev - pr_ev
            # Whenever max_c_sz < exp_prefill, EVERY head has >= ceil(N/max_c_sz) >= 2 clusters -> 0 single-cluster heads!
            if max_c_sz < exp_prefill:
                max_single_heads = 0
            else:
                max_single_heads = min(h_tot, max(0, (h_tot * c_max_proto - n_clus_step) // max(1, c_max_proto - 1)))
            min_ret_per_step = (h_tot - max_single_heads) * min(c_max_proto, protocol.min_keep_clusters) + max_single_heads
            min_ret_c = min_ret_per_step * exp_steps
            # R7 P0.1 aggregate single-cluster retention floor: any head forced to retain only 1 cluster
            # must be a 1-cluster head retaining ALL exp_prefill * exp_steps tokens!
            min_keep_eff = min(c_max_proto, protocol.min_keep_clusters)
            min_single_from_ret = max(0, h_tot * min_keep_eff - (ret_c // exp_steps))
            min_ret_ev_single = min_single_from_ret * exp_prefill * exp_steps
            # R7 P0.1 exact per-head retention & pruning capacity verification!
            ph_list = b_sp.get("per_head_pruning")
            ph_ok = isinstance(ph_list, list) and len(ph_list) == h_tot
            if ph_ok:
                seen_h: set[int] = set()
                sum_tot_c_h, sum_pr_c_h, sum_pr_ev_h, max_c_sz_h = 0, 0, 0, 0
                clustered_ev_h = exp_prefill * exp_steps
                for entry in ph_list:
                    if not isinstance(entry, dict):
                        ph_ok = False; break
                    h_id = entry.get("head")
                    tc_h = entry.get("total_cluster_evals")
                    pc_h = entry.get("pruned_cluster_evals")
                    pe_h = entry.get("pruned_token_evals")
                    mc_h = entry.get("max_cluster_size")
                    cs_h = entry.get("cluster_sizes")
                    cd_h = entry.get("cluster_pruned_steps")
                    if not (
                        _is_strict_int(h_id) and 0 <= h_id < h_tot and h_id not in seen_h
                        and _is_strict_int(tc_h) and tc_h > 0 and (tc_h % exp_steps == 0)
                        and _is_strict_int(pc_h) and 0 <= pc_h <= tc_h
                        and _is_strict_int(pe_h) and 0 <= pe_h <= clustered_ev_h
                        and _is_strict_int(mc_h) and 1 <= mc_h <= exp_prefill
                        and isinstance(cs_h, list) and isinstance(cd_h, list)
                    ):
                        ph_ok = False; break
                    seen_h.add(h_id)
                    c_h = tc_h // exp_steps
                    rc_h = tc_h - pc_h
                    re_h = clustered_ev_h - pe_h
                    min_rc_h = min(c_h, protocol.min_keep_clusters) * exp_steps
                    # R8 P0.1: Exact bijective fixed-archive proof via (cluster_sizes, cluster_pruned_steps)
                    # + exact modular identity (pe_h - pc_h) % (mc_h - 1) == 0 whenever mc_h == N - (c_h - 1)!
                    if not (
                        len(cs_h) == c_h and len(cd_h) == c_h
                        and all(_is_strict_int(sz) and 1 <= sz <= mc_h for sz in cs_h)
                        and all(_is_strict_int(dr) and 0 <= dr <= exp_steps for dr in cd_h)
                        and sum(cs_h) == exp_prefill
                        and max(cs_h) == mc_h
                        and sum(cd_h) == pc_h
                        and sum(sz * dr for sz, dr in zip(cs_h, cd_h)) == pe_h
                    ):
                        ph_ok = False; break
                    if c_h > 1 and mc_h == exp_prefill - (c_h - 1) and mc_h > 1:
                        if ((pe_h - pc_h) % (mc_h - 1)) != 0:
                            ph_ok = False; break
                    if not (
                        1 <= c_h <= c_max_proto
                        and mc_h <= exp_prefill - (c_h - 1)
                        and c_h <= exp_prefill <= c_h * mc_h
                        and rc_h >= min_rc_h
                        and (c_h > 1 or (pc_h == 0 and pe_h == 0 and re_h == clustered_ev_h))
                        and pc_h <= pe_h <= pc_h * mc_h
                        and rc_h <= re_h <= rc_h * mc_h
                        and ((pe_h == 0 and pc_h == 0) or (pe_h > 0 and pc_h > 0))
                    ):
                        ph_ok = False; break
                    sum_tot_c_h += tc_h
                    sum_pr_c_h += pc_h
                    sum_pr_ev_h += pe_h
                    if mc_h > max_c_sz_h:
                        max_c_sz_h = mc_h
                if ph_ok and not (
                    len(seen_h) == h_tot
                    and sum_tot_c_h == tot_c
                    and sum_pr_c_h == pr_c
                    and sum_pr_ev_h == pr_ev
                    and max_c_sz_h == max_c_sz
                ):
                    ph_ok = False
            pr_tok_clus_ok = (
                ph_ok
                and (pr_c <= pr_ev <= pr_c * max_c_sz)
                and (pr_ev <= pr_c * max_possible_c_sz)
                and (ret_c >= min_ret_c)
                and (ret_ev >= min_ret_ev_single)
                and (ret_c <= ret_ev <= ret_c * max_c_sz)
                and (tot_c <= clustered_ev <= tot_c * max_c_sz)
            )
        clus_ok = (
            tot_c_div_ok
            and exp_head_queries <= tot_c <= c_max_proto * exp_head_queries
            and _is_strict_int(pr_c) and 0 <= pr_c <= tot_c - exp_head_queries
            and (pr_c * c_max_proto <= max(0, c_max_proto - protocol.min_keep_clusters) * tot_c)
            and finite_in_range(cl_ratio, 0.0, 1.0)
            and abs(float(cl_ratio) - (float(pr_c) / float(tot_c))) <= 1e-9
            and ((pr_ev == 0 and pr_c == 0) or (_is_strict_int(pr_ev) and pr_ev > 0 and pr_c > 0))
            and pr_tok_clus_ok
        )
        if (
            _is_strict_int(tot_ev) and tot_ev == exp_causal
            and _is_strict_int(pr_ev) and 0 <= pr_ev <= exp_max_prunable
            and finite_in_range(gate_thr, protocol.prune_gate_threshold, protocol.prune_gate_threshold)
            and finite_in_range(rep_ratio, float(gate_thr), 1.0)
            and clus_ok
            and isinstance(tp_reps, list) and len(tp_reps) == exp_repeats
            and all(_is_strict_int(p) and p == pr_ev for p in tp_reps)
            and isinstance(vm_reps, list) and len(vm_reps) == exp_repeats
            and all(_is_strict_int(vm) and vm == exp_cert_queries for vm in vm_reps)
            and _is_strict_int(d_vm) and d_vm == exp_cert_queries
        ):
            recomp_r = float(pr_ev) / float(tot_ev)
            sparse_counts_ok = (recomp_r >= float(gate_thr)) and (abs(float(rep_ratio) - recomp_r) <= 1e-9)

    sp_e2e_err = b_sp.get("end_to_end_logit_max_err") if isinstance(b_sp, dict) else None
    sp_e2e_arg = b_sp.get("end_to_end_argmax_match") if isinstance(b_sp, dict) else None
    sp_zero_ok = (not finite_in_range(sp_e2e_err, 0.0, 0.0)) or finite_in_range(sp_e2e_arg, 1.0, 1.0)
    sp_mode_ok = (
        (b_sp.get("mode") == "sparse_gather_bf16"
         and b_sp.get("sparse_backend_used") == "triton_fused_sparse_gather"
         and b_sp.get("sparse_logit_accum_dtype") == "float32"
         and b_sp.get("cluster_mode") == protocol.cluster_mode_primary
         and b_sp.get("head_cluster_policy") == ["joint_pos_kmeans", "joint_pos_kmeans", "spherical_kmeans", "spherical_kmeans"])
        if require_cuda_graph
        else (b_sp.get("mode") in ("sparse_clustered", "sparse_gather_bf16")
              and b_sp.get("sparse_logit_accum_dtype") in ("float32", "float64")
              and b_sp.get("cluster_mode") == protocol.cluster_mode_primary
              and b_sp.get("head_cluster_policy") == ["joint_pos_kmeans", "joint_pos_kmeans", "spherical_kmeans", "spherical_kmeans"])
    ) if isinstance(b_sp, dict) else False
    # P1.2: Fail-closed WD-CSD evidence validation (rejects invariance_err_fp64 > 1e-11 or missing on GPU!)
    wd_info = b_sp.get("wd_csd_info") if isinstance(b_sp, dict) else None
    if require_cuda_graph:
        wd_ok = (
            isinstance(wd_info, dict)
            and wd_info.get("backend") in ("kubo_ando_fp64_builtin", "wd_csd_calibrator")
            and wd_info.get("metric_mode") == "wd_csd"
            and finite_in_range(wd_info.get("invariance_err_fp64"), 0.0, 1e-11)
            and finite_in_range(wd_info.get("max_cond_L"), 1.0, 16.0 + 1e-6)
        )
    elif wd_info is not None:
        wd_ok = (
            isinstance(wd_info, dict)
            and finite_in_range(wd_info.get("invariance_err_fp64"), 0.0, 1e-11)
            and finite_in_range(wd_info.get("max_cond_L"), 1.0, 64.0 + 1e-6)
        )
    else:
        wd_ok = True
    sparse_ok = bool(
        isinstance(b_sp, dict)
        and sp_mode_ok
        and wd_ok
        and sparse_counts_ok
        and _is_strict_int(b_sp.get("prefill_len")) and b_sp["prefill_len"] == exp_prefill
        and _is_strict_int(b_sp.get("decode_steps")) and b_sp["decode_steps"] == exp_steps
        and _is_strict_int(b_sp.get("validated_steps")) and b_sp["validated_steps"] == exp_steps
        and _is_strict_int(b_sp.get("n_repeats")) and b_sp["n_repeats"] == exp_repeats
        and sp_med_ok
        and _is_strict_bool(b_sp.get("all_finite")) and b_sp["all_finite"] is True
        and _is_strict_bool(b_sp.get("sparse_all_finite")) and b_sp["sparse_all_finite"] is True
        and _is_strict_bool(b_sp.get("timed_all_finite")) and b_sp["timed_all_finite"] is True
        and _is_strict_bool(b_sp.get("timed_cert_all_ok")) and b_sp["timed_cert_all_ok"] is True
        and _is_strict_bool(b_sp.get("timed_selection_exact")) and b_sp["timed_selection_exact"] is True
        and _is_strict_bool(b_sp.get("timed_pruned_exact")) and b_sp["timed_pruned_exact"] is True
        and _is_strict_bool(b_sp.get("timed_cluster_counts_exact")) and b_sp["timed_cluster_counts_exact"] is True
        and finite_in_range(b_sp.get("timed_repeat_max_diff"), 0.0, 0.0)
        and finite_in_range(b_sp.get("timed_vs_diag_max_diff"), 0.0, 0.0)
        and finite_in_range(b_sp.get("timed_argmax_match"), 1.0, 1.0)
        and _is_strict_bool(b_sp.get("local_attention_cert_ok")) and b_sp["local_attention_cert_ok"] is True
        and _is_strict_int(b_sp.get("local_cert_violations")) and b_sp["local_cert_violations"] == 0
        and _is_strict_int(b_sp.get("local_cert_queries_checked")) and b_sp["local_cert_queries_checked"] == exp_cert_queries
        and finite_in_range(b_sp.get("local_cert_max_ratio"), 0.0, 1.0)
        and finite_in_range(b_sp.get("certified_delta"), 1e-3 - 1e-12, 1e-3 + 1e-12)
        and finite_in_range(sp_e2e_err, 0.0, E2E_SPARSE_LOGIT_MAX_ERR)
        and finite_in_range(sp_e2e_arg, 0.99, 1.0)
        and _is_exact_step_fraction(sp_e2e_arg, exp_steps)
        and sp_zero_ok
        and _is_strict_bool(b_sp.get("pruning_enabled_gate")) and b_sp["pruning_enabled_gate"] is True
    )

    speed_ok = False
    vram_rel_ok = False
    if all_vram_ok and all_eager_ok and sparse_ok and all_graphs_ok and isinstance(b_qw, dict) and isinstance(b_gr, dict) and isinstance(b_ll, dict):
        ll_bps = recomp_med_graph["llama"]
        qw_bps = recomp_med_eager["qwen4_mini"]
        # Stage-3 v3.1 honest T4 roofline split: gate 1M/width=128/N=4K wall-clock speed on EXACT 4K CUDA-Graph
        # (roofline.py:92 proves sparse N*=35,575 > 4,096 at width=128; sparse speedups belong at width>=1024/N>=16K+!)
        prim_bps = recomp_med_graph[p_arm]
        speed_ok = prim_bps >= protocol.speed_multiplier_min * max(ll_bps, qw_bps)
        prim_vram = max(float(b_gr["peak_vram_mib"]), float(b_sp["peak_vram_mib"]))
        base_vram = max(float(b_ll["peak_vram_mib"]), float(b_qw["peak_vram_mib"]))
        vram_rel_ok = prim_vram <= base_vram

    gates["KG_V3_3_decode_speed_pruning_and_vram"] = bool(
        all_vram_ok and all_eager_ok and sparse_ok and all_graphs_ok and speed_ok and vram_rel_ok
    )

    # --- KG-V3-4: Deterministic FP64 causal leak (0.0 on ALL arms!) + integrity + teardown + post-exit VRAM ---
    kg4 = True
    for a in protocol.arms:
        ad = arms[a]
        if not (_is_strict_bool(ad.get("train_integrity_ok")) and ad["train_integrity_ok"] is True):
            kg4 = False
        if not (_is_strict_int(ad.get("post_teardown_allocated_bytes")) and ad["post_teardown_allocated_bytes"] == 0):
            kg4 = False
        td_res = ad.get("post_teardown_reserved_mib")
        pk_res = ad.get("peak_reserved_vram_mib")
        # P1.4: Enforce post-teardown reserved VRAM cleanup (< 50 MiB, rejecting 600 MiB retention!)
        if not (
            finite_in_range(td_res, 0.0, POST_EXIT_VRAM_CAP_MIB - 1e-6)
            and finite_in_range(pk_res, 0.0, VRAM_ALLOC_CEILING_MIB)
            and float(td_res) <= float(pk_res) + 1e-6
        ):
            kg4 = False
        integ = ad.get("integrity")
        if not isinstance(integ, dict):
            kg4 = False
            continue
        ltemps = integ.get("trained_log_temps")
        exp_nt = protocol.exp_n_temps.get(a, -1)
        temps_ok = (
            isinstance(ltemps, list)
            and len(ltemps) == exp_nt
            and all(finite_in_range(t, -10.0, 10.0) for t in ltemps)
        )
        hd_ok = True
        if a not in ("llama", "qwen4_mini"):
            allowed_hd_dt = ("float32",) if require_cuda_graph else ("float32", "float64")
            hd_be_ok = (integ.get("hd_backend_used") == "triton_fused_hd") if require_cuda_graph else True
            # R5 P0.3 + v3.1 Fix 1: Audited Triton HD strictly requires C==32 AND Pre-Norm on FC arms!
            hd_ok = bool(
                _is_strict_int(integ.get("hd_chunk_size")) and integ["hd_chunk_size"] == 32
                and integ.get("hd_accum_dtype") in allowed_hd_dt
                and integ.get("norm_style") == protocol.norm_style_fc
                and hd_be_ok
            )
        if not (
            integ.get("arm") == a
            and integ.get("causal_leak_dtype") == "float64"
            and hd_ok
            and temps_ok
            and _is_strict_bool(integ.get("all_params_finite")) and integ["all_params_finite"] is True
            and _is_strict_bool(integ.get("all_probe_grads_finite")) and integ["all_probe_grads_finite"] is True
            and isinstance(integ.get("dead_tensors"), list) and len(integ["dead_tensors"]) == 0
            and _is_strict_bool(integ.get("leak_ok")) and integ["leak_ok"] is True
            and finite_in_range(integ.get("trained_causal_leak"), 0.0, protocol.fp64_causal_leak_tol)
            and finite_in_range(integ.get("trained_bf16_520_causal_leak"), 0.0, 0.0)
            and _is_strict_bool(integ.get("archive_sound_ok")) and integ["archive_sound_ok"] is True
            and _is_strict_bool(integ.get("pass")) and integ["pass"] is True
        ):
            kg4 = False

    if "post_exit_vram_mib" in summary and summary["post_exit_vram_mib"] is not None:
        if not finite_in_range(summary["post_exit_vram_mib"], 0.0, POST_EXIT_VRAM_CAP_MIB - 1e-6):
            kg4 = False
    gates["KG_V3_4_integrity_and_soundness"] = kg4

    require(len(gates) == 4, "Expected all 4 Stage-3 kill gates")
    return {"status": "PASS" if all(gates.values()) else "FAIL", "gates": gates}
