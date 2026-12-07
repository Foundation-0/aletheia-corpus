#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""EXP-SGQ4-V1 Stage-1 Adaptive Rejection-SFT, 8-Shard Delta-Merge & Paired Eval Pipeline.

Clean-room Apache-2.0 / MIT Pure-Init Lean 4.36.0 Stage-1 orchestration:
  - Strict zero-leak corpus builder (train.jsonl + Stage-0 verified <=6/8 rollouts;
    0 val.jsonl in train, 0 test_pure_init.jsonl in train/calibration, 0 Meta/AGPL/null).
  - Exact completion-only Qwen4 chat tokenization (labels=-100 on prompt tokens,
    skip truncated proofs) with orthogonal TJI strategy-jet alignment.
  - Spawn-isolated Phase A training subprocess (so OS reclaims 100% of 38.15 GiB CPU-PLE
    RAM + CUDA context before Phase C vLLM launch) with separated sustained NVML telemetry.
  - 8-shard safetensors delta-merge into ephemeral /tmp (symlinking 25 untouched shards
    including all 38.15 GiB PLE shards, zero PLE mutation, 100% LoRA coverage verified).
  - Phase C vLLM held-out n=200/200 test_pure_init evaluation (Pass@1, Pass@8, Zero-Shot,
    A3_repair3, Union) with RO .olean prefix cache + isolated-ns single-umbrella
    leanchecker --fresh + per-chunk /checkpoints resume + separated eval NVML telemetry.
  - Exact two-sided binomial McNemar p-values + deterministic paired bootstrap 95% CIs.
"""

from __future__ import annotations

import gc
import json
import math
import multiprocessing as mp
import os
from pathlib import Path
import random
import shutil
import sys
import tempfile
import time
from typing import Any, Callable

STUDY_DIR = Path(__file__).resolve().parent
if str(STUDY_DIR) not in sys.path:
    sys.path.insert(0, str(STUDY_DIR))

from sgq4_common import (
    SGQ4Error,
    canonical_json_bytes,
    dumps_pretty_json_lf,
    is_strict_finite_number,
    is_strict_int,
    load_strict_json_file,
    loads_strict_json,
    read_regular_bytes,
    require_ok,
    sha256_bytes,
    write_atomic_text_lf,
)
from sgq4_lean_verifier import SharedOleanPrefixCache

ALLOWED_STAGE1_LICENSES = frozenset({"Apache-2.0", "MIT"})
FORBIDDEN_STAGE1_TOKENS = (
    "HOLD_PRIVATE_TOS",
    "staged_phase2",
    "verified-reasoning-lean4-v1",
    "Goedel-Prover-V3-train",
    "Nemotron-Math-Proofs",
    "DeepSeek-Prover",
)
STAGE1_EVAL_CHECKPOINT_FILENAME = "stage1_eval_checkpoint.json"
STAGE1_LORA_DIRNAME = "stage1_sft_lora"
STAGE1_LORA_WEIGHTS_FILENAME = "adapter_lora.safetensors"
STAGE1_LORA_META_FILENAME = "adapter_config.json"
STAGE1_TRAIN_RESULT_FILENAME = "stage1_train_result.json"
STAGE1_NVML_TRAIN_FILENAME = "stage1_nvml_train.json"
STAGE1_NVML_EVAL_FILENAME = "stage1_nvml_eval.json"
STAGE1_NVML_COMBINED_FILENAME = "stage1_nvml_telemetry.json"
STAGE1_VERIFIED_PROOFS_FILENAME = "stage1_verified_test_proofs.json"
STAGE1_LIFT_RECEIPT_FILENAME = "stage1_lift_receipt.json"
STAGE1B_EVAL_CHECKPOINT_FILENAME = "stage1b_eval_checkpoint.json"
STAGE1B_LORA_DIRNAME = "stage1b_sop25_lora"
STAGE1B_TRAIN_RESULT_FILENAME = "stage1b_train_result.json"
STAGE1B_NVML_TRAIN_FILENAME = "stage1b_nvml_train.json"
STAGE1B_NVML_EVAL_FILENAME = "stage1b_nvml_eval.json"
STAGE1B_NVML_COMBINED_FILENAME = "stage1b_nvml_telemetry.json"
STAGE1B_VERIFIED_PROOFS_FILENAME = "stage1b_verified_test_proofs.json"
STAGE1B_LIFT_RECEIPT_FILENAME = "stage1b_lift_receipt.json"
STAGE1_EVAL_DEADLINE_MARGIN_S = 180.0


def compute_pass8_diversity_metrics(pass8_records: list[dict[str, Any]]) -> dict[str, Any]:
    """Compute SOP-25 Pass@8 solve histogram, proof uniqueness, single-mode collapse %, and error counts."""
    hist = {str(k): 0 for k in range(9)}
    accepted_total = 0
    unique_proofs_total = 0
    solved_theorems = 0
    multi_solved_ge2 = 0
    single_mode_collapse = 0
    tampered_errors = 0
    banned_sorry_errors = 0
    rejected_disallowed_axiom_errors = 0
    accepted_axiom_violations = 0

    for rec in pass8_records:
        sc = int(rec.get("solved_count", 0))
        sc_key = str(min(8, max(0, sc)))
        hist[sc_key] = hist.get(sc_key, 0) + 1
        v_proofs = [str(p).strip() for p in rec.get("verified_proofs", []) if str(p).strip()]
        accepted_total += len(v_proofs)
        uniq_set = set(v_proofs)
        if sc > 0:
            solved_theorems += 1
            unique_proofs_total += len(uniq_set)
        if sc >= 2:
            multi_solved_ge2 += 1
            if len(uniq_set) == 1:
                single_mode_collapse += 1
        for av in rec.get("attempt_verdicts", []):
            ec = str(av.get("error_code", "") or "")
            ver = bool(av.get("verified", False))
            ax_ok = av.get("axiom_ok", True)
            if ec == "ERR_STATEMENT_TAMPERED":
                tampered_errors += 1
            elif ec == "ERR_BANNED_SORRY":
                banned_sorry_errors += 1
            elif ec == "ERR_DISALLOWED_AXIOM":
                if ver:
                    accepted_axiom_violations += 1
                else:
                    rejected_disallowed_axiom_errors += 1
            elif ver and ax_ok is False:
                accepted_axiom_violations += 1

    uniq_over_acc_pct = round(100.0 * float(unique_proofs_total) / float(accepted_total), 2) if accepted_total > 0 else 0.0
    mean_uniq_per_solved = round(float(unique_proofs_total) / float(solved_theorems), 4) if solved_theorems > 0 else 0.0
    single_mode_pct = round(100.0 * float(single_mode_collapse) / float(multi_solved_ge2), 2) if multi_solved_ge2 > 0 else 0.0
    return {
        "schema": "sgq4_pass8_diversity_metrics.v1",
        "evaluated_theorems": len(pass8_records),
        "solve_histogram_0_to_8": hist,
        "bucket_0_of_8": hist["0"],
        "bucket_1_to_6_of_8": sum(hist[str(k)] for k in range(1, 7)),
        "bucket_1_to_3_of_8": sum(hist[str(k)] for k in range(1, 4)),
        "bucket_7_to_8_of_8": hist["7"] + hist["8"],
        "bucket_8_of_8": hist["8"],
        "solved_theorems": solved_theorems,
        "accepted_proofs_total": accepted_total,
        "distinct_accepted_proofs": unique_proofs_total,
        "uniq_over_accepted_pct": uniq_over_acc_pct,
        "mean_unique_proofs_per_solved": mean_uniq_per_solved,
        "multi_solved_ge2_count": multi_solved_ge2,
        "single_mode_collapse_count": single_mode_collapse,
        "single_mode_collapse_pct": single_mode_pct,
        "tampered_errors": tampered_errors,
        "banned_sorry_errors": banned_sorry_errors,
        "rejected_disallowed_axiom_errors": rejected_disallowed_axiom_errors,
        "accepted_axiom_violations": accepted_axiom_violations,
    }


def evaluate_stage1b_kill_gates(
    *,
    sft_result: dict[str, Any],
    diversity_metrics: dict[str, Any],
    paired_stats: dict[str, Any],
    a0_base_pass8_pp: float | None = None,
    a2_plain_sft_pass8_pp: float = 55.0,
) -> dict[str, Any]:
    """Evaluate pre-registered EXP-SGQ4-V1B SOP-25 inversion gates KG-1B-1, KG-1B-2, KG-1B-3.

    Note: KG-1B-1/2/3 govern the SOP-25 mode-collapse inversion hypothesis and do NOT weaken or
    supersede parent prereg_sgq4_v1.json KG-SGQ4-3 (>= +10.0 pp over A0 & >= +5.0 pp over A1)
    for Stage-2 GRPO ($65) unlock, which is reported separately in stage1b_lift_receipt.json.
    """
    g_pen = float(sft_result.get("dual_gram_penalty_last", 0.0))
    kl_val = float(sft_result.get("kl_to_base_last", 0.0))
    val_step0 = sft_result.get("val_loss_step0")
    best_val = sft_result.get("best_val_loss")
    val_dropped = (
        is_strict_finite_number(val_step0)
        and is_strict_finite_number(best_val)
        and float(best_val) < float(val_step0)
    )
    steps_planned_v = sft_result.get("steps_planned")
    steps_comp_v = sft_result.get("steps_completed")
    stopped_wall_v = bool(sft_result.get("stopped_on_wall_budget", False))
    stopped_oom_v = bool(sft_result.get("stopped_on_oom", False))
    if steps_planned_v is not None:
        protocol_complete = (
            is_strict_int(steps_planned_v)
            and is_strict_int(steps_comp_v)
            and int(steps_planned_v) >= 1
            and int(steps_comp_v) == int(steps_planned_v)
            and not stopped_wall_v
            and not stopped_oom_v
        )
    else:
        protocol_complete = (not stopped_wall_v) and (not stopped_oom_v)
    kg1_gdual = 0.005 <= g_pen <= 0.5
    # Fail closed: require strictly positive & bounded KL when KL anchor is evaluated
    kg1_kl = math.isfinite(kl_val) and 0.0 < kl_val <= 10.0
    kg1_tamp = int(diversity_metrics.get("tampered_errors", 999)) <= 5
    kg1_ax = int(diversity_metrics.get("accepted_axiom_violations", 999)) == 0
    kg1_pass = kg1_gdual and kg1_kl and val_dropped and kg1_tamp and kg1_ax and protocol_complete

    sm_pct = float(diversity_metrics.get("single_mode_collapse_pct", 100.0))
    dist_p = int(diversity_metrics.get("distinct_accepted_proofs", 0))
    kg2_pass = (sm_pct < 50.51) and (dist_p > 198)
    kg2_target_met = (sm_pct <= 35.0) and (dist_p >= 240)

    p8_pp = float(paired_stats.get("a3_pass8_pp", 0.0))
    p1_pp = float(paired_stats.get("a3_pass1_pp", 0.0))
    rep3_pp = float(paired_stats.get("a3_repair3_pp", 0.0))
    eff_a0_pp = float(a0_base_pass8_pp) if is_strict_finite_number(a0_base_pass8_pp) else 58.0
    eff_a2_pp = float(a2_plain_sft_pass8_pp)
    kg3_beats_sft = p8_pp > eff_a2_pp
    kg3_beats_base = p8_pp > eff_a0_pp
    kg3_p1_hold = p1_pp >= 36.0
    kg3_rep3_hold = rep3_pp >= 48.0
    kg3_pass = kg3_beats_sft and kg3_beats_base and kg3_p1_hold and kg3_rep3_hold
    kg3_target_met = kg3_pass and (p8_pp >= 60.0)

    return {
        "schema": "sgq4_stage1b_kill_gates.v1",
        "supersedes_parent_kg_sgq4_3_for_stage2_grpo": False,
        "parent_stage2_gate_note": "Parent prereg_sgq4_v1.json KG-SGQ4-3 (>=+10pp vs A0 & >=+5pp vs A1) remains strictly enforced on stage1b_lift_receipt.json for any Stage-2 GRPO unlock.",
        "KG-1B-1_passed": kg1_pass,
        "KG-1B-1_details": {
            "dual_gram_penalty_last": g_pen,
            "dual_gram_in_0p005_to_0p5": kg1_gdual,
            "kl_to_base_last": kl_val,
            "kl_strictly_positive_and_bounded": kg1_kl,
            "val_ce_dropped": val_dropped,
            "tampered_le_5": kg1_tamp,
            "accepted_axiom_violations_eq_0": kg1_ax,
            "protocol_complete": protocol_complete,
            "steps_planned": steps_planned_v,
            "steps_completed": steps_comp_v,
            "stopped_on_wall_budget": stopped_wall_v,
            "stopped_on_oom": stopped_oom_v,
        },
        "KG-1B-2_passed": kg2_pass,
        "KG-1B-2_target_met": kg2_target_met,
        "KG-1B-2_details": {
            "single_mode_collapse_pct": sm_pct,
            "beats_plain_sft_50p51": sm_pct < 50.51,
            "meets_target_le_35": sm_pct <= 35.0,
            "distinct_accepted_proofs": dist_p,
            "beats_plain_sft_198": dist_p > 198,
            "meets_target_ge_240": dist_p >= 240,
        },
        "KG-1B-3_passed": kg3_pass,
        "KG-1B-3_target_met": kg3_target_met,
        "KG-1B-3_details": {
            "a3b_pass8_pp": p8_pp,
            "a0_base_pass8_pp_paired": eff_a0_pp,
            "a2_plain_sft_pass8_pp": eff_a2_pp,
            "beats_a2_plain_sft": kg3_beats_sft,
            "beats_a0_base_paired": kg3_beats_base,
            "meets_target_ge_60": p8_pp >= 60.0,
            "a3b_pass1_pp": p1_pp,
            "holds_pass1_ge_36": kg3_p1_hold,
            "a3b_repair3_pp": rep3_pp,
            "holds_repair3_ge_48": kg3_rep3_hold,
        },
        "all_kill_gates_passed": kg1_pass and kg2_pass and kg3_pass,
    }


# ---------------------------------------------------------------------------
# Exact Two-Sided Binomial McNemar Test & Paired Stage-1 Statistics
# ---------------------------------------------------------------------------


def compute_exact_mcnemar_test(
    baseline_solved: list[bool],
    treatment_solved: list[bool],
) -> dict[str, Any]:
    """Exact two-sided binomial McNemar test using integer `math.comb` (zero scipy dep)."""
    require_ok(
        type(baseline_solved) is list and type(treatment_solved) is list,
        "ERR_MCNEMAR_TYPE",
        "McNemar inputs must be lists of bools",
    )
    n = len(baseline_solved)
    require_ok(
        n > 0 and len(treatment_solved) == n,
        "ERR_MCNEMAR_LEN",
        f"McNemar length mismatch: {n} vs {len(treatment_solved)}",
    )
    require_ok(
        all(type(x) is bool for x in baseline_solved) and all(type(x) is bool for x in treatment_solved),
        "ERR_MCNEMAR_BOOL",
        "McNemar vectors must contain strict bools",
    )
    n11 = 0
    n10 = 0  # baseline solved, treatment failed (regression)
    n01 = 0  # baseline failed, treatment solved (gain)
    n00 = 0
    for b, t in zip(baseline_solved, treatment_solved):
        if b and t:
            n11 += 1
        elif b and not t:
            n10 += 1
        elif not b and t:
            n01 += 1
        else:
            n00 += 1
    disc = n01 + n10
    if disc == 0:
        p_val = 1.0
    else:
        k_min = min(n01, n10)
        tail = sum(math.comb(disc, k) for k in range(k_min + 1))
        # Exact two-sided binomial p-value clamped to 1.0
        p_val = min(1.0, float(2 * tail) / float(1 << disc))
    return {
        "n": n,
        "n11_both_solved": n11,
        "n01_treatment_only_wins": n01,
        "n10_baseline_only_regressions": n10,
        "n00_neither_solved": n00,
        "discordant_pairs": disc,
        "net_gain": n01 - n10,
        "delta_pp": round(100.0 * float(n01 - n10) / float(n), 4),
        "mcnemar_exact_two_sided_p": round(p_val, 8),
    }


def _paired_bootstrap_diff_ci(
    baseline_solved: list[bool],
    treatment_solved: list[bool],
    *,
    seed: int = 20261206,
    n_bootstrap: int = 2000,
) -> list[float]:
    n = len(baseline_solved)
    diffs = [int(treatment_solved[i]) - int(baseline_solved[i]) for i in range(n)]
    rng = random.Random(int(seed))
    scale = 100.0 / float(n)
    boots: list[float] = []
    for _ in range(n_bootstrap):
        acc = 0
        for _j in range(n):
            acc += diffs[rng.randrange(n)]
        boots.append(acc * scale)
    boots.sort()
    lo_idx = int(0.025 * (n_bootstrap - 1))
    hi_idx = int(0.975 * (n_bootstrap - 1))
    return [round(boots[lo_idx], 4), round(boots[hi_idx], 4)]


def evaluate_stage1_paired_stats(
    *,
    paired_test_records: list[dict[str, Any]],
    a0_pass1_solved: list[bool] | None,
    a0_pass8_solved: list[bool],
    a1_repair3_solved: list[bool],
    a3_pass1_solved: list[bool],
    a3_pass8_solved: list[bool],
    a3_zero_shot_solved: list[bool],
    a3_repair3_solved: list[bool],
    seed: int = 20261206,
    n_bootstrap: int = 2000,
) -> dict[str, Any]:
    """Compute complete paired Law-4 statistics (exact McNemar, bootstrap CI, per-family, union)."""
    n = len(paired_test_records)
    for name, vec in (
        ("a0_pass8_solved", a0_pass8_solved),
        ("a1_repair3_solved", a1_repair3_solved),
        ("a3_pass1_solved", a3_pass1_solved),
        ("a3_pass8_solved", a3_pass8_solved),
        ("a3_zero_shot_solved", a3_zero_shot_solved),
        ("a3_repair3_solved", a3_repair3_solved),
    ):
        require_ok(
            type(vec) is list and len(vec) == n and all(type(x) is bool for x in vec),
            "ERR_STAGE1_STATS_VEC",
            f"Invalid paired vector {name!r} (expected len {n})",
        )

    def _pct(vec: list[bool]) -> float:
        return round(100.0 * float(sum(1 for x in vec if x)) / float(n), 4)

    a3_union = [p8 or r3 for p8, r3 in zip(a3_pass8_solved, a3_repair3_solved)]
    s0_union = [p8 or r3 for p8, r3 in zip(a0_pass8_solved, a1_repair3_solved)]
    mc_p8_vs_a0 = compute_exact_mcnemar_test(a0_pass8_solved, a3_pass8_solved)
    mc_p8_vs_a0["bootstrap_ci95_pp"] = _paired_bootstrap_diff_ci(
        a0_pass8_solved, a3_pass8_solved, seed=seed, n_bootstrap=n_bootstrap
    )
    mc_p8_vs_a1 = compute_exact_mcnemar_test(a1_repair3_solved, a3_pass8_solved)
    mc_p8_vs_a1["bootstrap_ci95_pp"] = _paired_bootstrap_diff_ci(
        a1_repair3_solved, a3_pass8_solved, seed=seed + 1, n_bootstrap=n_bootstrap
    )
    mc_rep_vs_a1 = compute_exact_mcnemar_test(a1_repair3_solved, a3_repair3_solved)
    mc_rep_vs_a1["bootstrap_ci95_pp"] = _paired_bootstrap_diff_ci(
        a1_repair3_solved, a3_repair3_solved, seed=seed + 2, n_bootstrap=n_bootstrap
    )
    mc_union = compute_exact_mcnemar_test(s0_union, a3_union)
    mc_union["bootstrap_ci95_pp"] = _paired_bootstrap_diff_ci(
        s0_union, a3_union, seed=seed + 3, n_bootstrap=n_bootstrap
    )

    mc_p1_vs_a0: dict[str, Any] | None = None
    if a0_pass1_solved is not None and len(a0_pass1_solved) == n and all(type(x) is bool for x in a0_pass1_solved):
        mc_p1_vs_a0 = compute_exact_mcnemar_test(a0_pass1_solved, a3_pass1_solved)
        mc_p1_vs_a0["bootstrap_ci95_pp"] = _paired_bootstrap_diff_ci(
            a0_pass1_solved, a3_pass1_solved, seed=seed + 4, n_bootstrap=n_bootstrap
        )

    per_family: dict[str, dict[str, Any]] = {}
    for idx, rec in enumerate(paired_test_records):
        fam = str(rec.get("module_family", "unknown"))
        st = per_family.setdefault(
            fam,
            {
                "n": 0,
                "a0_pass8": 0,
                "a1_repair3": 0,
                "a3_pass1": 0,
                "a3_pass8": 0,
                "a3_zero_shot": 0,
                "a3_repair3": 0,
                "a3_union": 0,
            },
        )
        st["n"] += 1
        if a0_pass8_solved[idx]:
            st["a0_pass8"] += 1
        if a1_repair3_solved[idx]:
            st["a1_repair3"] += 1
        if a3_pass1_solved[idx]:
            st["a3_pass1"] += 1
        if a3_pass8_solved[idx]:
            st["a3_pass8"] += 1
        if a3_zero_shot_solved[idx]:
            st["a3_zero_shot"] += 1
        if a3_repair3_solved[idx]:
            st["a3_repair3"] += 1
        if a3_union[idx]:
            st["a3_union"] += 1

    for fam, st in per_family.items():
        fn = float(st["n"])
        st["a0_pass8_pp"] = round(100.0 * st["a0_pass8"] / fn, 2)
        st["a3_pass8_pp"] = round(100.0 * st["a3_pass8"] / fn, 2)
        st["lift_pass8_vs_a0_pp"] = round(st["a3_pass8_pp"] - st["a0_pass8_pp"], 2)
        st["a1_repair3_pp"] = round(100.0 * st["a1_repair3"] / fn, 2)
        st["a3_repair3_pp"] = round(100.0 * st["a3_repair3"] / fn, 2)
        st["lift_repair3_vs_a1_pp"] = round(st["a3_repair3_pp"] - st["a1_repair3_pp"], 2)

    return {
        "schema": "sgq4_stage1_paired_stats.v1",
        "evaluated_count": n,
        "a3_pass1_solved": sum(1 for x in a3_pass1_solved if x),
        "a3_pass1_pp": _pct(a3_pass1_solved),
        "a3_pass8_solved": sum(1 for x in a3_pass8_solved if x),
        "a3_pass8_pp": _pct(a3_pass8_solved),
        "a3_zero_shot_solved": sum(1 for x in a3_zero_shot_solved if x),
        "a3_zero_shot_pp": _pct(a3_zero_shot_solved),
        "a3_repair3_solved": sum(1 for x in a3_repair3_solved if x),
        "a3_repair3_pp": _pct(a3_repair3_solved),
        "a3_union_solved": sum(1 for x in a3_union if x),
        "a3_union_pp": _pct(a3_union),
        "a3_repair_only_wins_over_pass8": sum(1 for p8, r3 in zip(a3_pass8_solved, a3_repair3_solved) if r3 and not p8),
        "stage0_union_solved": sum(1 for x in s0_union if x),
        "stage0_union_pp": _pct(s0_union),
        "mcnemar_a3_pass8_vs_a0_pass8": mc_p8_vs_a0,
        "mcnemar_a3_pass8_vs_a1_repair3": mc_p8_vs_a1,
        "mcnemar_a3_repair3_vs_a1_repair3": mc_rep_vs_a1,
        "mcnemar_a3_union_vs_stage0_union": mc_union,
        "mcnemar_a3_pass1_vs_a0_pass1": mc_p1_vs_a0,
        "per_family": dict(sorted(per_family.items())),
    }


# ---------------------------------------------------------------------------
# Clean-Room Stage-1 Completion-Only Chat Corpus Builder (0/0 Test Leak)
# ---------------------------------------------------------------------------


def select_tji_jet_for_proof(proof_body: str, fallback_idx: int, *, num_jets: int = 4) -> int:
    """Align a Pure-Init proof deterministically to the best-matching orthogonal TJI jet."""
    if num_jets == 1:
        return 0
    if num_jets == 4:
        # Active 4 jets in build_tji_orthogonal_seed_prompts:
        # 0: J0_term_exact, 1: J2_algebraic_simp, 2: J4_calc_chain, 3: J6_helper_have
        if "calc" in proof_body:
            return 2
        if "have " in proof_body:
            return 3
        if "simp" in proof_body or "rw [" in proof_body or "rw[" in proof_body:
            return 1
        if any(tok in proof_body for tok in ("rfl", "exact ", "decide", "omega")):
            return 0
        return fallback_idx % 4
    return fallback_idx % num_jets


def _resolve_eos_and_pad_ids(tok: Any) -> tuple[int | None, int]:
    eos_raw = getattr(tok, "eos_token_id", None)
    eos_id: int | None = None
    if isinstance(eos_raw, (list, tuple)) and eos_raw:
        eos_id = int(eos_raw[0])
    elif isinstance(eos_raw, int):
        eos_id = int(eos_raw)
    if eos_id is None and hasattr(tok, "convert_tokens_to_ids"):
        try:
            cand = tok.convert_tokens_to_ids("<|im_end|>")
            if isinstance(cand, int) and cand >= 0:
                eos_id = cand
        except Exception:
            eos_id = None
    pad_raw = getattr(tok, "pad_token_id", None)
    if isinstance(pad_raw, int) and pad_raw >= 0:
        pad_id = int(pad_raw)
    elif eos_id is not None:
        pad_id = eos_id
    else:
        pad_id = 0
    return eos_id, pad_id


def _encode_completion_ids(tok: Any, text: str) -> list[int]:
    try:
        out = tok.encode(text, add_special_tokens=False)
    except TypeError:
        out = tok.encode(text)
    if hasattr(out, "tolist"):
        out = out.tolist()
    return [int(x) for x in out]


def _check_record_hygiene(rec: dict[str, Any], *, split_name: str) -> None:
    lic = str(rec.get("license", ""))
    require_ok(
        lic in ALLOWED_STAGE1_LICENSES,
        "ERR_STAGE1_LICENSE_TAINT",
        f"Forbidden license {lic!r} on {split_name} record {rec.get('record_id')!r}",
    )
    meta_blob = " ".join(
        str(rec.get(k, ""))
        for k in ("source_repo", "rel_path", "module_id", "module", "qualified_name")
    )
    for bad in FORBIDDEN_STAGE1_TOKENS:
        require_ok(
            bad not in meta_blob,
            "ERR_STAGE1_TOS_TAINT",
            f"Forbidden quarantine token {bad!r} in {split_name} record {rec.get('record_id')!r}",
        )


def build_stage1_sft_corpus(
    *,
    train_records: list[dict[str, Any]],
    val_records: list[dict[str, Any]],
    test_records: list[dict[str, Any]],
    rollout_doc: dict[str, Any],
    tok: Any,
    format_prompt_ids_fn: Callable[..., list[int]],
    build_tji_fn: Callable[..., dict[str, Any]],
    num_jets: int = 4,
    max_prompt_tokens: int = 2048,
    max_completion_tokens: int = 640,
    adaptive_weight: int = 10,
    hard_zero_weight: int = 4,
    val_calib_count: int = 32,
    target_calib_count: int = 32,
    seed: int = 20261206,
) -> dict[str, Any]:
    """Build zero-leak, completion-only Qwen4 chat trajectories for Stage-1 LoRA Rejection-SFT."""
    require_ok(len(train_records) > 0, "ERR_STAGE1_EMPTY_TRAIN", "train_records must be non-empty")
    require_ok(len(val_records) > 0, "ERR_STAGE1_EMPTY_VAL", "val_records must be non-empty")
    require_ok(len(test_records) > 0, "ERR_STAGE1_EMPTY_TEST", "test_records must be non-empty")
    require_ok(
        is_strict_int(adaptive_weight) and 1 <= adaptive_weight <= 20,
        "ERR_STAGE1_ADAPTIVE_W",
        "adaptive_weight must be in [1, 20]",
    )
    require_ok(
        is_strict_int(hard_zero_weight) and 0 <= hard_zero_weight <= 20,
        "ERR_STAGE1_HARD_W",
        "hard_zero_weight must be in [0, 20]",
    )

    # 1. Strict license + cross-split zero-leak verification BEFORE touching any example
    test_ids: set[str] = set()
    test_norm: set[str] = set()
    test_alpha: set[str] = set()
    test_hdr: set[str] = set()
    for r in test_records:
        _check_record_hygiene(r, split_name="test_pure_init")
        test_ids.add(str(r["record_id"]))
        ns = str(r.get("normalized_statement_sha256", ""))
        al = str(r.get("alpha_canonical_statement_sha256", ""))
        require_ok(bool(ns) and bool(al), "ERR_STAGE1_MISSING_STMT_HASH", f"test record missing statement hashes: {r.get('record_id')!r}")
        test_norm.add(ns)
        test_alpha.add(al)
        if r.get("exact_header_sha256"):
            test_hdr.add(str(r["exact_header_sha256"]))

    val_ids: set[str] = set()
    val_norm: set[str] = set()
    val_alpha: set[str] = set()
    for r in val_records:
        _check_record_hygiene(r, split_name="val")
        rid = str(r["record_id"])
        ns = str(r.get("normalized_statement_sha256", ""))
        al = str(r.get("alpha_canonical_statement_sha256", ""))
        require_ok(bool(ns) and bool(al), "ERR_STAGE1_MISSING_STMT_HASH", f"val record missing statement hashes: {rid!r}")
        require_ok(rid not in test_ids, "ERR_STAGE1_VAL_TEST_LEAK", f"val record_id={rid!r} leaked into test")
        require_ok(ns not in test_norm, "ERR_STAGE1_VAL_TEST_LEAK", f"val normalized_statement_sha256 leaked into test: {rid!r}")
        require_ok(al not in test_alpha, "ERR_STAGE1_VAL_TEST_LEAK", f"val alpha_canonical_statement_sha256 leaked into test: {rid!r}")
        val_ids.add(rid)
        val_norm.add(ns)
        val_alpha.add(al)

    train_by_id: dict[str, dict[str, Any]] = {}
    license_counts: dict[str, int] = {}
    for r in train_records:
        _check_record_hygiene(r, split_name="train")
        rid = str(r["record_id"])
        ns = str(r.get("normalized_statement_sha256", ""))
        al = str(r.get("alpha_canonical_statement_sha256", ""))
        require_ok(bool(ns) and bool(al), "ERR_STAGE1_MISSING_STMT_HASH", f"train record missing statement hashes: {rid!r}")
        require_ok(rid not in test_ids, "ERR_STAGE1_TRAIN_TEST_LEAK", f"train record_id={rid!r} leaked into test")
        require_ok(rid not in val_ids, "ERR_STAGE1_TRAIN_VAL_LEAK", f"train record_id={rid!r} leaked into val")
        require_ok(ns not in test_norm, "ERR_STAGE1_TRAIN_TEST_LEAK", f"train statement leaked into test: {rid!r}")
        require_ok(al not in test_alpha, "ERR_STAGE1_TRAIN_TEST_LEAK", f"train alpha-canonical statement leaked into test: {rid!r}")
        require_ok(ns not in val_norm, "ERR_STAGE1_TRAIN_VAL_LEAK", f"train statement leaked into val: {rid!r}")
        require_ok(al not in val_alpha, "ERR_STAGE1_TRAIN_VAL_LEAK", f"train alpha-canonical statement leaked into val: {rid!r}")
        if r.get("exact_header_sha256"):
            require_ok(
                str(r["exact_header_sha256"]) not in test_hdr,
                "ERR_STAGE1_TRAIN_TEST_LEAK",
                f"train exact header leaked into test: {rid!r}",
            )
        train_by_id[rid] = r
        lic = str(r["license"])
        license_counts[lic] = license_counts.get(lic, 0) + 1

    eos_id, pad_id = _resolve_eos_and_pad_ids(tok)

    def _make_traj(
        rec: dict[str, Any],
        proof_text: str,
        *,
        jet_idx: int,
        solved_count: int | None,
        attempts: int,
        bucket: str,
    ) -> dict[str, Any] | None:
        cleaned = str(proof_text).strip()
        if not cleaned:
            return None
        tji = build_tji_fn(str(rec["statement_signature"]), str(rec.get("context_prefix", "")), num_jets=num_jets)
        prompt_text = str(tji["prompts"][jet_idx % num_jets]["prompt"])
        p_ids = format_prompt_ids_fn(tok, prompt_text, max_input_tokens=max_prompt_tokens)
        c_ids = _encode_completion_ids(tok, cleaned)
        if len(c_ids) == 0 or len(c_ids) > max_completion_tokens:
            return None
        if eos_id is not None and (not c_ids or c_ids[-1] != eos_id):
            c_ids = c_ids + [eos_id]
        full_ids = list(p_ids) + list(c_ids)
        if len(full_ids) < 4:
            return None
        return {
            "record_id": str(rec["record_id"]),
            "theorem_name": str(rec["theorem_name"]),
            "bucket": bucket,
            "jet_index": int(jet_idx % num_jets),
            "solved_count": solved_count,
            "attempts": int(attempts),
            "prompt_len": len(p_ids),
            "completion_len": len(c_ids),
            "token_ids": full_ids,
        }

    # 2. Classify Stage-0 labeled train rollouts (strictly verified against train.jsonl)
    adaptive_unique_trajs: list[dict[str, Any]] = []
    hard_zero_ids: set[str] = set()
    trivial_7_8_ids: set[str] = set()
    rollout_rows = list(rollout_doc.get("train_rollouts", []))
    skipped_overlong_adaptive = 0

    for row in rollout_rows:
        rid = str(row["record_id"])
        require_ok(
            rid in train_by_id and str(row["statement_signature"]) == str(train_by_id[rid]["statement_signature"]),
            "ERR_STAGE1_ROLLOUT_NOT_IN_TRAIN",
            f"Stage-0 train_rollout record_id={rid!r} not found verbatim in train.jsonl",
        )
        rec = train_by_id[rid]
        sc = int(row["solved_count"])
        att = int(row.get("attempts", 8))
        if sc >= 7:
            trivial_7_8_ids.add(rid)
            continue
        if sc == 0:
            hard_zero_ids.add(rid)
            continue
        # 1 <= sc <= 6: keep ALL unique verified on-policy proofs with their exact winning TJI jet!
        ver_attempts = [
            int(v["attempt"])
            for v in row.get("attempt_verdicts", [])
            if v.get("verified") is True
        ]
        ver_proofs = list(row.get("verified_proofs", []))
        seen_proofs: set[str] = set()
        for p_idx, p_txt in enumerate(ver_proofs):
            norm_p = str(p_txt).strip()
            if not norm_p or norm_p in seen_proofs:
                continue
            seen_proofs.add(norm_p)
            if p_idx < len(ver_attempts):
                jet_i = (ver_attempts[p_idx] - 1) % num_jets
            else:
                jet_i = select_tji_jet_for_proof(norm_p, p_idx, num_jets=num_jets)
            tr = _make_traj(
                rec,
                norm_p,
                jet_idx=jet_i,
                solved_count=sc,
                attempts=att,
                bucket="adaptive_1_to_6_on_policy",
            )
            if tr is None:
                skipped_overlong_adaptive += 1
            else:
                adaptive_unique_trajs.append(tr)

    require_ok(
        len(adaptive_unique_trajs) > 0,
        "ERR_STAGE1_NO_ADAPTIVE_TRAJS",
        "Zero adaptive 1..6/8 trajectories survived tokenization",
    )

    # 3. Build hard 0/8 ground-truth bucket & clean remaining train.jsonl bucket (excluding 7..8/8 trivial!)
    hard_gt_trajs: list[dict[str, Any]] = []
    clean_gt_trajs: list[dict[str, Any]] = []
    skipped_overlong_gt = 0

    for idx, rec in enumerate(train_records):
        rid = str(rec["record_id"])
        if rid in trivial_7_8_ids:
            continue
        proof_gt = str(rec.get("proof_body", "")).strip()
        jet_i = select_tji_jet_for_proof(proof_gt, idx, num_jets=num_jets)
        if rid in hard_zero_ids:
            tr = _make_traj(
                rec,
                proof_gt,
                jet_idx=jet_i,
                solved_count=0,
                attempts=8,
                bucket="hard_0_of_8_ground_truth",
            )
            if tr is None:
                skipped_overlong_gt += 1
            else:
                hard_gt_trajs.append(tr)
        else:
            tr = _make_traj(
                rec,
                proof_gt,
                jet_idx=jet_i,
                solved_count=None,
                attempts=8,
                bucket="clean_train_ground_truth",
            )
            if tr is None:
                skipped_overlong_gt += 1
            else:
                clean_gt_trajs.append(tr)

    # 4. Assemble weighted deterministic shuffled training pool
    weighted_train: list[dict[str, Any]] = []
    for _ in range(adaptive_weight):
        weighted_train.extend(adaptive_unique_trajs)
    for _ in range(hard_zero_weight):
        weighted_train.extend(hard_gt_trajs)
    weighted_train.extend(clean_gt_trajs)
    # Explicitly attach trivial 7..8/8 sentinel records ONLY as excluded metadata count (never trained!)
    rng = random.Random(int(seed))
    rng.shuffle(weighted_train)

    # 5. Build held-out val.jsonl trajectories (G_dual benign calibration + periodic val loss ONLY)
    val_step = max(1, len(val_records) // max(1, val_calib_count))
    val_order = list(range(0, len(val_records), val_step))
    seen_val_idx = set(val_order)
    val_order.extend(i for i in range(len(val_records)) if i not in seen_val_idx)
    val_trajs: list[dict[str, Any]] = []
    for order_i, idx in enumerate(val_order):
        if len(val_trajs) >= val_calib_count:
            break
        rec = val_records[idx]
        proof_v = str(rec.get("proof_body", "")).strip()
        jet_i = select_tji_jet_for_proof(proof_v, order_i, num_jets=num_jets)
        tr = _make_traj(
            rec,
            proof_v,
            jet_idx=jet_i,
            solved_count=None,
            attempts=8,
            bucket="val_held_out_only",
        )
        if tr is not None:
            val_trajs.append(tr)
    require_ok(len(val_trajs) > 0, "ERR_GDUAL_BENIGN_MISSING", "No valid val.jsonl calibration trajectories tokenized")

    # 6. Target calibration sequences strictly from Stage-0 adaptive <=6/8 on-policy proofs
    target_calib_seqs = [list(t["token_ids"]) for t in adaptive_unique_trajs[:target_calib_count]]
    benign_calib_seqs = [list(t["token_ids"]) for t in val_trajs[:val_calib_count]]

    # Token length statistics
    seq_lens = [len(t["token_ids"]) for t in weighted_train]
    comp_lens = [int(t["completion_len"]) for t in weighted_train]
    manifest_core = {
        "schema": "sgq4_stage1_sft_corpus_manifest.v1",
        "seed": int(seed),
        "zero_test_overlap_verified": True,
        "zero_val_in_train_verified": True,
        "allowed_licenses": sorted(ALLOWED_STAGE1_LICENSES),
        "train_license_counts": dict(sorted(license_counts.items())),
        "adaptive_1_to_6_unique_proofs": len(adaptive_unique_trajs),
        "adaptive_weight": int(adaptive_weight),
        "adaptive_weighted_rows": len(adaptive_unique_trajs) * int(adaptive_weight),
        "hard_0_of_8_gt_rows": len(hard_gt_trajs),
        "hard_zero_weight": int(hard_zero_weight),
        "hard_0_of_8_weighted_rows": len(hard_gt_trajs) * int(hard_zero_weight),
        "excluded_trivial_7_8_theorems": len(trivial_7_8_ids),
        "clean_train_gt_rows": len(clean_gt_trajs),
        "skipped_overlong_adaptive": skipped_overlong_adaptive,
        "skipped_overlong_gt": skipped_overlong_gt,
        "total_weighted_train_trajectories": len(weighted_train),
        "val_held_out_trajectories": len(val_trajs),
        "g_dual_benign_calib_count": len(benign_calib_seqs),
        "g_dual_target_calib_count": len(target_calib_seqs),
        "mean_seq_tokens": round(sum(seq_lens) / float(len(seq_lens)), 2),
        "max_seq_tokens": max(seq_lens),
        "mean_completion_tokens": round(sum(comp_lens) / float(len(comp_lens)), 2),
        "max_completion_tokens_observed": max(comp_lens),
        "eos_token_id": eos_id,
        "pad_token_id": pad_id,
    }
    manifest = dict(manifest_core)
    manifest["payload_sha256"] = sha256_bytes(canonical_json_bytes(manifest_core))

    return {
        "train_trajectories": weighted_train,
        "val_trajectories": val_trajs,
        "benign_token_ids": benign_calib_seqs,
        "target_calib_token_ids": target_calib_seqs,
        "eos_token_id": eos_id,
        "pad_token_id": pad_id,
        "manifest": manifest,
    }


# ---------------------------------------------------------------------------
# HF Cache Snapshot Resolution & 8-Shard Safetensors Delta-Merge
# ---------------------------------------------------------------------------


def prepare_local_hf_snapshot_dir(
    hf_cache_dir: Path,
    model_id: str,
    view_dir: Path,
) -> Path | None:
    """Assemble a clean local symlink view combining warm-cached HF shards + hub config/tokenizer files.

    Resolves relative `../../blobs/...` symlinks to real paths so symlinks inside `view_dir`
    never dangle. Returns `view_dir` if index + config + tokenizer files are all present, else None.
    """
    repo_slug = "models--" + model_id.replace("/", "--")
    candidates = [
        hf_cache_dir / repo_slug / "snapshots",
        hf_cache_dir / "hub" / repo_slug / "snapshots",
    ]
    shard_snap: Path | None = None
    meta_snaps: list[Path] = []
    for base in candidates:
        if not base.is_dir():
            continue
        for sub in sorted(base.iterdir()):
            if not sub.is_dir():
                continue
            if (sub / "model.safetensors.index.json").exists():
                shard_snap = sub
            meta_snaps.append(sub)
    if shard_snap is None:
        return None

    if view_dir.exists():
        shutil.rmtree(view_dir, ignore_errors=True)
    view_dir.mkdir(parents=True, exist_ok=True)

    # First link all files from companion hub snapshots (config/tokenizer/encoding py files)
    for m_dir in meta_snaps:
        if m_dir == shard_snap:
            continue
        for entry in sorted(m_dir.iterdir()):
            dst = view_dir / entry.name
            if dst.exists() or dst.is_symlink():
                continue
            resolved = entry.resolve()
            if resolved.exists():
                os.symlink(str(resolved), str(dst))

    # Then link all files from the safetensors shard snapshot (authoritative weights + index)
    for entry in sorted(shard_snap.iterdir()):
        dst = view_dir / entry.name
        if dst.exists() or dst.is_symlink():
            dst.unlink()
        resolved = entry.resolve()
        if resolved.exists():
            os.symlink(str(resolved), str(dst))

    required_files = (
        "config.json",
        "model.safetensors.index.json",
        "tokenizer_config.json",
        "tokenization_qwen4.py",
        "encoding_qwen4.py",
        "tiktoken.model",
    )
    if all((view_dir / req).exists() for req in required_files):
        return view_dir
    return None


def merge_lora_adapter_into_safetensors_dir(
    *,
    base_snapshot_dir: Path,
    lora_state: dict[str, Any],
    lora_meta: dict[str, dict[str, Any]],
    output_dir: Path,
) -> dict[str, Any]:
    """Delta-merge ONLY LoRA-touched safetensors shards into `output_dir`, symlinking all untouched shards.

    Zero PLE shards are ever rewritten or mutated; every LoRA target weight is merged in FP32
    (`W_new = (W_base.float() + (lora_b.float() @ lora_a.float()) * scale).to(W_base.dtype)`).
    """
    import torch  # type: ignore[import-not-found]
    from safetensors.torch import load_file as st_load_file, save_file as st_save_file  # type: ignore[import-not-found]

    t0 = time.monotonic()
    idx_path = base_snapshot_dir / "model.safetensors.index.json"
    require_ok(idx_path.exists(), "ERR_MERGE_INDEX_MISSING", f"Missing {idx_path}")
    idx_doc = loads_strict_json(idx_path.resolve().read_text(encoding="utf-8"))
    weight_map = idx_doc.get("weight_map")
    require_ok(type(weight_map) is dict and len(weight_map) > 0, "ERR_MERGE_BAD_INDEX", "Invalid weight_map")
    require_ok(type(lora_meta) is dict and len(lora_meta) > 0, "ERR_MERGE_EMPTY_LORA", "lora_meta must be non-empty")

    # Map each LoRA module -> its exact weight key in model.safetensors.index.json
    mod_to_wkey: dict[str, str] = {}
    shard_to_mods: dict[str, list[tuple[str, str]]] = {}
    for mod_name, meta in sorted(lora_meta.items()):
        require_ok(
            ".ple." not in mod_name and "ple_embedding" not in mod_name,
            "ERR_MERGE_PLE_FORBIDDEN",
            f"Refusing to merge LoRA into forbidden PLE module {mod_name!r}",
        )
        wkey = f"{mod_name}.weight"
        require_ok(
            wkey in weight_map,
            "ERR_MERGE_WEIGHT_KEY_MISSING",
            f"LoRA target weight key {wkey!r} not found in model.safetensors.index.json",
        )
        a_key = f"{mod_name}.lora_a"
        b_key = f"{mod_name}.lora_b"
        require_ok(
            a_key in lora_state and b_key in lora_state,
            "ERR_MERGE_TENSOR_MISSING",
            f"Missing lora_a/lora_b tensors in adapter state for {mod_name!r}",
        )
        sh_name = str(weight_map[wkey])
        mod_to_wkey[mod_name] = wkey
        shard_to_mods.setdefault(sh_name, []).append((mod_name, wkey))

    if output_dir.exists():
        shutil.rmtree(output_dir, ignore_errors=True)
    output_dir.mkdir(parents=True, exist_ok=True)

    all_shards = sorted(set(str(v) for v in weight_map.values()))
    touched_shards = sorted(shard_to_mods.keys())
    untouched_shards = sorted(set(all_shards) - set(touched_shards))

    # Symlink all non-safetensors metadata/config/tokenizer files + untouched safetensors shards
    for entry in sorted(base_snapshot_dir.iterdir()):
        if entry.name.startswith(".") or entry.name in touched_shards:
            continue
        resolved = entry.resolve()
        if resolved.is_file():
            os.symlink(str(resolved), str(output_dir / entry.name))

    # Verify every untouched shard symlink exists
    for sh_name in untouched_shards:
        require_ok(
            (output_dir / sh_name).exists(),
            "ERR_MERGE_UNTOUCHED_MISSING",
            f"Untouched shard {sh_name!r} missing in {base_snapshot_dir}",
        )

    merged_tensors = 0
    max_abs_delta = 0.0
    rms_deltas: list[float] = []
    for sh_name in touched_shards:
        src_shard = (base_snapshot_dir / sh_name).resolve()
        require_ok(src_shard.is_file(), "ERR_MERGE_SHARD_MISSING", f"Missing touched shard {src_shard}")
        tensors = st_load_file(str(src_shard), device="cpu")
        for mod_name, wkey in shard_to_mods[sh_name]:
            require_ok(wkey in tensors, "ERR_MERGE_SHARD_KEY_MISSING", f"{wkey!r} missing inside {sh_name!r}")
            w_base = tensors[wkey]
            lora_a = lora_state[f"{mod_name}.lora_a"].detach().cpu().float()
            lora_b = lora_state[f"{mod_name}.lora_b"].detach().cpu().float()
            scale = float(lora_meta[mod_name]["scale"])
            delta = (lora_b @ lora_a) * scale
            require_ok(
                tuple(delta.shape) == tuple(w_base.shape),
                "ERR_MERGE_SHAPE_MISMATCH",
                f"Shape mismatch for {wkey!r}: delta={tuple(delta.shape)} vs base={tuple(w_base.shape)}",
            )
            require_ok(
                bool(torch.isfinite(delta).all().item()),
                "ERR_MERGE_NONFINITE_DELTA",
                f"Non-finite LoRA delta detected for {wkey!r}",
            )
            abs_max = float(delta.abs().max().item())
            rms = float(torch.sqrt(torch.mean(delta * delta)).item())
            max_abs_delta = max(max_abs_delta, abs_max)
            rms_deltas.append(rms)
            w_merged = (w_base.float() + delta).to(dtype=w_base.dtype).contiguous()
            require_ok(
                bool(torch.isfinite(w_merged).all().item()),
                "ERR_MERGE_NONFINITE_WEIGHT",
                f"Non-finite merged weight for {wkey!r}",
            )
            tensors[wkey] = w_merged
            merged_tensors += 1
        dst_shard = output_dir / sh_name
        st_save_file(tensors, str(dst_shard), metadata={"format": "pt"})
        del tensors
        gc.collect()

    require_ok(
        merged_tensors == len(lora_meta),
        "ERR_MERGE_INCOMPLETE",
        f"Expected {len(lora_meta)} merged LoRA tensors, got {merged_tensors}",
    )
    mean_rms = sum(rms_deltas) / float(len(rms_deltas)) if rms_deltas else 0.0
    return {
        "schema": "sgq4_stage1_merge_report.v1",
        "output_dir": str(output_dir),
        "total_shards": len(all_shards),
        "touched_shards_rewritten": len(touched_shards),
        "untouched_shards_symlinked": len(untouched_shards),
        "touched_shard_names": touched_shards,
        "merged_lora_tensors": merged_tensors,
        "ple_shards_modified": 0,
        "max_abs_delta": round(max_abs_delta, 8),
        "mean_rms_delta": round(mean_rms, 8),
        "merge_wall_s": round(time.monotonic() - t0, 3),
    }


# ---------------------------------------------------------------------------
# Stage-1 Eval Orchestration With Per-Chunk Checkpoints (Pass@8 + A3_repair3)
# ---------------------------------------------------------------------------


def compute_stage1_config_fingerprint(
    *,
    dataset_summary_payload_sha256: str,
    stage0_rollouts_sha256: str,
    amendment_002_sha256: str,
    model_id: str,
    sft_hyperparams: dict[str, Any],
    runner_sha256: str,
    stage1_mod_sha256: str,
    verifier_sha256: str,
) -> str:
    payload = {
        "schema": "sgq4_stage1_fingerprint.v1",
        "dataset_summary_payload_sha256": dataset_summary_payload_sha256,
        "stage0_rollouts_sha256": stage0_rollouts_sha256,
        "amendment_002_sha256": amendment_002_sha256,
        "model_id": model_id,
        "sft_hyperparams": sft_hyperparams,
        "runner_sha256": runner_sha256,
        "stage1_mod_sha256": stage1_mod_sha256,
        "verifier_sha256": verifier_sha256,
    }
    return sha256_bytes(canonical_json_bytes(payload))


def execute_stage1_eval_with_checkpoints(
    *,
    dataset_summary_payload_sha256: str,
    stage1_config_fingerprint_sha256: str,
    adapter_sha256: str,
    paired_test_records: list[dict[str, Any]],
    tji_jets: int,
    use_costate_allocation: bool,
    base_turns_per_problem: int,
    k_attempts: int = 8,
    axiom_mode: str = "pure_init",
    use_leanchecker_fresh: bool = True,
    batch_proposer_fn: Callable[[list[str]], list[str]] | None = None,
    proposer_factory: Callable[[dict[str, Any], dict[str, Any]], Callable[[int, str, str], str]] | None = None,
    verify_workers: int = 1,
    batch_problems_per_chunk: int = 64,
    lean_timeout_s: float = 12.0,
    leanchecker_timeout_s: float = 90.0,
    deadline_monotonic: float | None = None,
    checkpoint_dir: Path | None = None,
    checkpoint_filename: str = STAGE1_EVAL_CHECKPOINT_FILENAME,
    commit_fn: Callable[[], None] | None = None,
    nvml_snapshot_fn: Callable[[], dict[str, Any]] | None = None,
    get_total_tokens_fn: Callable[[], int] | None = None,
    set_total_tokens_fn: Callable[[int], None] | None = None,
    verbose: bool = False,
) -> dict[str, Any]:
    """Run Stage-1 A3 Pass@8 + A3_repair3 on held-out test_pure_init with RO .olean cache & checkpoints."""
    from modal_sgq4_stage01 import (
        load_stage0_progress_checkpoint,
        run_pass_at_k_eval_loop,
        run_stage0_baseline_eval_loop,
        save_stage0_progress_checkpoint,
    )

    t_start = time.monotonic()
    eval_fp = sha256_bytes(
        canonical_json_bytes(
            {
                "schema": "sgq4_stage1_eval_fp.v1",
                "stage1_config_fingerprint_sha256": stage1_config_fingerprint_sha256,
                "adapter_sha256": adapter_sha256,
                "record_ids": [str(r["record_id"]) for r in paired_test_records],
                "tji_jets": int(tji_jets),
                "k_attempts": int(k_attempts),
                "base_turns_per_problem": int(base_turns_per_problem),
                "use_costate_allocation": bool(use_costate_allocation),
            }
        )
    )
    ckpt_path = (checkpoint_dir / checkpoint_filename) if checkpoint_dir is not None else None
    resumed_doc: dict[str, Any] | None = None
    if ckpt_path is not None:
        resumed_doc = load_stage0_progress_checkpoint(
            ckpt_path,
            expected_dataset_sha256=dataset_summary_payload_sha256,
            expected_fingerprint_sha256=eval_fp,
            strict_tamper=True,
        )

    resumed_from_ckpt = resumed_doc is not None
    state_test_rows: list[dict[str, Any]] = (
        list(resumed_doc.get("test_pass8_rows", [])) if resumed_doc is not None else []
    )
    state_repair: dict[str, Any] | None = (
        dict(resumed_doc["stage_repair_state"])
        if (resumed_doc is not None and type(resumed_doc.get("stage_repair_state")) is dict)
        else None
    )
    if resumed_doc is not None and set_total_tokens_fn is not None:
        prior_toks = resumed_doc.get("total_gen_tokens", 0)
        if is_strict_int(prior_toks) and prior_toks > 0:
            set_total_tokens_fn(int(prior_toks))

    checkpoint_commits_count = 0

    def _flush_ckpt(phase: str, *, extra_meta: dict[str, Any] | None = None) -> None:
        nonlocal checkpoint_commits_count
        if ckpt_path is None:
            return
        cur_toks = int(get_total_tokens_fn()) if get_total_tokens_fn is not None else 0
        nvml_snap = nvml_snapshot_fn() if nvml_snapshot_fn is not None else None
        payload: dict[str, Any] = {
            "dataset_summary_payload_sha256": dataset_summary_payload_sha256,
            "config_fingerprint_sha256": eval_fp,
            "adapter_sha256": adapter_sha256,
            "phase": phase,
            "test_pass8_completed_count": len(state_test_rows),
            "test_pass8_total_count": len(paired_test_records),
            "test_pass8_rows": state_test_rows,
            "stage_repair_state": state_repair,
            "total_gen_tokens": cur_toks,
            "nvml_snapshot": nvml_snap,
        }
        if extra_meta:
            payload["meta"] = extra_meta
        save_stage0_progress_checkpoint(ckpt_path, payload, commit_fn=commit_fn)
        checkpoint_commits_count += 1

    with SharedOleanPrefixCache(axiom_mode=axiom_mode) as prefix_cache:
        rem_test = list(paired_test_records[len(state_test_rows) :])
        rem_rep: list[dict[str, Any]] = []
        if state_repair is None:
            rem_rep = list(paired_test_records)
        else:
            rep_done = int(state_repair.get("turns_completed", 0))
            rep_max = int(state_repair.get("max_turns", base_turns_per_problem))
            if rep_done < rep_max:
                rep_solved = list(state_repair.get("solved_turns", []))
                for idx, rec in enumerate(paired_test_records):
                    if idx >= len(rep_solved) or rep_solved[idx] is None:
                        rem_rep.append(rec)
        prefix_cache_stats = prefix_cache.build_from_records(
            rem_test + rem_rep,
            workers=verify_workers,
            lean_timeout_s=max(20.0, float(lean_timeout_s)),
            deadline_monotonic=deadline_monotonic,
        )
        if verbose:
            print(
                f"[SGQ4][stage1_olean_cache] built {prefix_cache_stats['compiled_ok']}/{prefix_cache_stats['eligible_prefixes']} "
                f"(chained={prefix_cache_stats['compiled_chained']}, wall={prefix_cache_stats['build_wall_s']}s)",
                flush=True,
            )

        def _on_test_chunk(rows: list[dict[str, Any]], done_c: int, tot_c: int) -> None:
            nonlocal state_test_rows
            state_test_rows = list(rows)
            _flush_ckpt("stage1_test_pass8", extra_meta={"chunk": done_c, "total_chunks": tot_c})
            if verbose:
                p1 = sum(1 for r in rows if r["pass_at_1"])
                pk = sum(1 for r in rows if r["pass_at_k"])
                print(
                    f"[SGQ4][stage1_test_pass8] chunk {done_c}/{tot_c}: n={len(rows)}/{len(paired_test_records)} "
                    f"p1={p1} p8={pk} elapsed={time.monotonic() - t_start:.1f}s",
                    flush=True,
                )

        test_pass8 = run_pass_at_k_eval_loop(
            paired_test_records,
            proposer_factory,
            k_attempts=k_attempts,
            tji_jets=tji_jets,
            axiom_mode=axiom_mode,
            use_leanchecker_fresh=use_leanchecker_fresh,
            batch_proposer_fn=batch_proposer_fn,
            verify_workers=verify_workers,
            deadline_monotonic=deadline_monotonic,
            batch_problems_per_chunk=batch_problems_per_chunk,
            prefix_cache=prefix_cache,
            lean_timeout_s=lean_timeout_s,
            leanchecker_timeout_s=leanchecker_timeout_s,
            initial_rows=state_test_rows if state_test_rows else None,
            on_chunk_complete=_on_test_chunk,
        )
        state_test_rows = list(test_pass8["records"])

        aligned_records = paired_test_records[: len(test_pass8["records"])]

        def _on_repair_turn(turn_st: dict[str, Any]) -> None:
            nonlocal state_repair
            state_repair = dict(turn_st)
            _flush_ckpt(
                "stage1_repair3",
                extra_meta={
                    "turns_completed": int(turn_st["turns_completed"]),
                    "max_turns": int(turn_st["max_turns"]),
                },
            )
            if verbose:
                solved_now = sum(1 for x in turn_st["solved_turns"] if x is not None)
                print(
                    f"[SGQ4][stage1_repair3] turn {turn_st['turns_completed']}/{turn_st['max_turns']}: "
                    f"solved={solved_now}/{len(aligned_records)} elapsed={time.monotonic() - t_start:.1f}s",
                    flush=True,
                )

        if not aligned_records:
            stage_repair: dict[str, Any] = {
                "schema": "sgq4_stage0_eval_summary.v1",
                "evaluated_count": 0,
                "deadline_truncated": True,
                "tji_jets": tji_jets,
                "use_costate_allocation": bool(use_costate_allocation),
                "costate_allocation": None,
                "solved_zero_shot": 0,
                "solved_repair": 0,
                "zero_shot_bp": 0,
                "repair_bp": 0,
                "traces": [],
            }
        else:
            stage_repair = run_stage0_baseline_eval_loop(
                aligned_records,
                proposer_factory,
                tji_jets=tji_jets,
                use_costate_allocation=use_costate_allocation,
                base_turns_per_problem=base_turns_per_problem,
                axiom_mode=axiom_mode,
                use_leanchecker_fresh=use_leanchecker_fresh,
                batch_proposer_fn=batch_proposer_fn,
                verify_workers=verify_workers,
                deadline_monotonic=deadline_monotonic,
                prefix_cache=prefix_cache,
                lean_timeout_s=lean_timeout_s,
                leanchecker_timeout_s=leanchecker_timeout_s,
                resume_state=state_repair,
                on_turn_complete=_on_repair_turn,
            )

        any_truncated = bool(
            test_pass8.get("deadline_truncated")
            or stage_repair.get("deadline_truncated")
            or len(test_pass8["records"]) < len(paired_test_records)
            or len(stage_repair.get("traces", [])) < len(paired_test_records)
        )
        _flush_ckpt("stage1_eval_complete" if not any_truncated else "stage1_eval_truncated")

    # Collect accepted Pass@8 AND A3_repair3 verified proofs for independent local leanchecker --fresh re-verification
    verified_proofs_bundle: list[dict[str, Any]] = []
    repair_traces = list(stage_repair.get("traces", []))
    for idx, row in enumerate(test_pass8["records"]):
        vproofs = list(row.get("verified_proofs", []))
        rep_proof: str | None = None
        rep_solved = False
        if idx < len(repair_traces) and repair_traces[idx].get("solved") is True:
            rep_solved = True
            for h_item in repair_traces[idx].get("history", []):
                if h_item.get("verified") is True and h_item.get("verified_proof"):
                    rep_proof = str(h_item["verified_proof"])
                    break
        if vproofs or rep_proof is not None:
            verified_proofs_bundle.append(
                {
                    "record_id": str(row["record_id"]),
                    "theorem_name": str(row["theorem_name"]),
                    "qualified_name": str(row["qualified_name"]),
                    "statement_signature": str(row["statement_signature"]),
                    "solved_count": int(row["solved_count"]),
                    "first_verified_proof": str(vproofs[0]) if vproofs else str(rep_proof),
                    "verified_proofs": [str(p) for p in vproofs],
                    "repair_solved": rep_solved,
                    "repair_verified_proof": rep_proof,
                }
            )

    return {
        "test_pass8": test_pass8,
        "stage_repair": stage_repair,
        "deadline_truncated": any_truncated,
        "prefix_cache_stats": prefix_cache_stats,
        "checkpoint_commits_count": checkpoint_commits_count,
        "resumed_from_checkpoint": resumed_from_ckpt,
        "eval_fingerprint_sha256": eval_fp,
        "verified_proofs_bundle": verified_proofs_bundle,
    }


# ---------------------------------------------------------------------------
# Spawn-Isolated Phase A Training Worker (100% RAM/VRAM Reclamation on Exit)
# ---------------------------------------------------------------------------


def _stage1_train_subprocess_worker(cfg_json_path: str, out_json_path: str) -> None:
    """Execute Phase A HF BF16 CPU-PLE LoRA + Dual-Gram G_dual training in an isolated spawn subprocess.

    When this process exits, the OS reclaims 100% of the 38.15 GiB CPU-PLE RAM and GPU CUDA
    context before the parent process performs the 8-shard safetensors merge and launches vLLM.
    """
    os.environ["HF_HOME"] = "/hf_cache"
    os.environ["TOKENIZERS_PARALLELISM"] = "false"
    if "/root/sgq4" not in sys.path:
        sys.path.insert(0, "/root/sgq4")

    import torch  # type: ignore[import-not-found]
    from accelerate import init_empty_weights  # type: ignore[import-not-found]
    from accelerate.utils import check_device_map  # type: ignore[import-not-found]
    from safetensors.torch import save_file as st_save_file  # type: ignore[import-not-found]
    from transformers import AutoConfig, AutoModelForCausalLM, AutoTokenizer  # type: ignore[import-not-found]

    try:
        from transformers import AutoModelForImageTextToText  # type: ignore[import-not-found]
        model_cls = AutoModelForImageTextToText
    except Exception:
        model_cls = AutoModelForCausalLM

    from sgq4_dataset import materialize_record
    from modal_sgq4_stage01 import (
        NvmlEnergyMonitor,
        _format_qwen4_chat_prompt_ids,
        _read_checkpoint_bytes_mount_safe,
        build_qwen4_cpu_ple_device_map,
        build_tji_orthogonal_seed_prompts,
        freeze_ple_parameters,
        run_stage1_rejection_sft_torch,
    )

    cfg = load_strict_json_file(Path(cfg_json_path))
    model_id = str(cfg["model_id"])
    model_load_path = str(cfg["model_load_path"])
    use_local_view = bool(cfg["use_local_view"])
    data_dir = Path(str(cfg["data_dir"]))
    ckpt_dir = Path(str(cfg["ckpt_dir"]))
    sft_hp = dict(cfg["sft_hyperparams"])
    corpus_pol = dict(cfg["corpus_policy"])
    gdual_pol = dict(cfg["dual_gram_policy"])
    kl_pol = dict(cfg.get("kl_anchor_policy", {}))
    study_id = str(cfg.get("study_id", "EXP-SGQ4-V1"))
    s1_variant_sub = str(cfg.get("stage1_variant", "stage1_a3"))
    lora_dirname = str(cfg.get("lora_dirname", STAGE1_LORA_DIRNAME))
    nvml_train_filename = str(cfg.get("nvml_train_filename", STAGE1_NVML_TRAIN_FILENAME))
    train_res_filename = str(cfg.get("train_result_filename", STAGE1_TRAIN_RESULT_FILENAME))
    if s1_variant_sub == "stage1b_sop25":
        # Fail-closed guard: NEVER silently revert to legacy Stage-1 defaults (1/numel, kl_beta=0, stage1_sft_lora)!
        require_ok(
            lora_dirname == STAGE1B_LORA_DIRNAME
            and nvml_train_filename == STAGE1B_NVML_TRAIN_FILENAME
            and train_res_filename == STAGE1B_TRAIN_RESULT_FILENAME,
            "ERR_STAGE1B_LORA_DIR",
            f"stage1b_sop25 must save exclusively to stage1b_* paths, got {lora_dirname!r}/{nvml_train_filename!r}/{train_res_filename!r}",
        )
        # Re-verify PREREG_AMENDMENT_003 SHA-256 directly inside the training subprocess!
        amend3_sub_path = Path("/root/sgq4/PREREG_AMENDMENT_003_STAGE1B_SOP25.json")
        expected_a3_sub = str(cfg.get("expected_amendment_003_sha256", ""))
        require_ok(
            bool(expected_a3_sub)
            and amend3_sub_path.is_file()
            and sha256_bytes(read_regular_bytes(amend3_sub_path, allow_private_0600=True)) == expected_a3_sub,
            "ERR_PREREG_AMEND3_SHA_MISMATCH",
            "Training subprocess failed PREREG_AMENDMENT_003 SHA-256 verification",
        )
        require_ok(
            str(gdual_pol.get("dual_gram_norm_mode", "")) == "dimensionless_rank_trace"
            and is_strict_finite_number(gdual_pol.get("dual_gram_weight"))
            and float(gdual_pol["dual_gram_weight"]) > 0.0,
            "ERR_STAGE1B_GDUAL_CONFIG",
            f"stage1b_sop25 requires dimensionless_rank_trace and dual_gram_weight>0, got {gdual_pol}",
        )
        require_ok(
            str(kl_pol.get("active_kl_mode", "")) == "forward_kl"
            and is_strict_finite_number(kl_pol.get("kl_beta"))
            and float(kl_pol["kl_beta"]) > 0.0,
            "ERR_STAGE1B_KL_CONFIG",
            f"stage1b_sop25 requires active_kl_mode=='forward_kl' and kl_beta>0, got {kl_pol}",
        )
        require_ok(
            int(corpus_pol.get("adaptive_1_to_6_of_8_on_policy_weight", 0)) == 3
            and int(corpus_pol.get("hard_0_of_8_ground_truth_weight", 0)) == 2,
            "ERR_STAGE1B_CORPUS_WEIGHTS",
            f"stage1b_sop25 requires tempered adaptive=3, hard_0=2 weights, got {corpus_pol}",
        )
    num_jets = int(cfg["tji_jets"])
    stage1_fp = str(cfg["stage1_config_fingerprint_sha256"])

    t_sub0 = time.monotonic()
    nvml_train = NvmlEnergyMonitor(device_index=0, sample_interval_s=0.05, min_samples=30)
    nvml_train.start()
    train_tokens_processed = 0
    nvml_train_summary: dict[str, Any] | None = None

    try:
        mod_sources = load_strict_json_file(data_dir / "module_sources.json")
        train_all_recs = [
            materialize_record(loads_strict_json(ln), mod_sources)
            for ln in (data_dir / "train.jsonl").read_text(encoding="utf-8").splitlines()
            if ln.strip()
        ]
        val_all_recs = [
            materialize_record(loads_strict_json(ln), mod_sources)
            for ln in (data_dir / "val.jsonl").read_text(encoding="utf-8").splitlines()
            if ln.strip()
        ]
        test_all_recs = [
            materialize_record(loads_strict_json(ln), mod_sources)
            for ln in (data_dir / "test_pure_init.jsonl").read_text(encoding="utf-8").splitlines()
            if ln.strip()
        ]
        rollout_doc = load_strict_json_file(Path(str(cfg["rollout_doc_path"])))

        tok_kwargs: dict[str, Any] = {"trust_remote_code": True}
        if not use_local_view:
            tok_kwargs["cache_dir"] = "/hf_cache"
        tok = AutoTokenizer.from_pretrained(model_load_path, **tok_kwargs)

        corpus = build_stage1_sft_corpus(
            train_records=train_all_recs,
            val_records=val_all_recs,
            test_records=test_all_recs,
            rollout_doc=rollout_doc,
            tok=tok,
            format_prompt_ids_fn=_format_qwen4_chat_prompt_ids,
            build_tji_fn=build_tji_orthogonal_seed_prompts,
            num_jets=num_jets,
            max_prompt_tokens=int(corpus_pol.get("max_prompt_tokens", 2048)),
            max_completion_tokens=int(corpus_pol.get("max_completion_tokens", 640)),
            adaptive_weight=int(corpus_pol.get("adaptive_1_to_6_of_8_on_policy_weight", 10)),
            hard_zero_weight=int(corpus_pol.get("hard_0_of_8_ground_truth_weight", 4)),
            val_calib_count=int(gdual_pol.get("benign_calib_seqs", 32)),
            target_calib_count=int(gdual_pol.get("target_calib_seqs", 32)),
            seed=int(sft_hp.get("seed", 20261206)),
        )
        print(
            f"[SGQ4][stage1_corpus] total_weighted={corpus['manifest']['total_weighted_train_trajectories']} "
            f"adaptive_1_6_uniq={corpus['manifest']['adaptive_1_to_6_unique_proofs']} "
            f"hard_0_gt={corpus['manifest']['hard_0_of_8_gt_rows']} "
            f"excluded_trivial_7_8={corpus['manifest']['excluded_trivial_7_8_theorems']} "
            f"clean_gt={corpus['manifest']['clean_train_gt_rows']} "
            f"val_calib={corpus['manifest']['val_held_out_trajectories']} "
            f"mean_toks={corpus['manifest']['mean_seq_tokens']} elapsed={time.monotonic() - t_sub0:.1f}s",
            flush=True,
        )

        # Build exact 100%-covering CPU-PLE device_map from 0-byte meta skeleton
        cfg_kwargs: dict[str, Any] = {"trust_remote_code": True}
        if not use_local_view:
            cfg_kwargs["cache_dir"] = "/hf_cache"
        model_cfg = AutoConfig.from_pretrained(model_load_path, **cfg_kwargs)
        with init_empty_weights():
            meta_model = model_cls.from_config(model_cfg, trust_remote_code=True)
        verified_dmap = build_qwen4_cpu_ple_device_map(model=meta_model, gpu_device="cuda:0")
        check_device_map(meta_model, verified_dmap)
        del meta_model

        experts_pref = str(sft_hp.get("experts_implementation_preferred", "grouped_mm"))
        load_kwargs: dict[str, Any] = {
            "trust_remote_code": True,
            "low_cpu_mem_usage": True,
            "dtype": torch.bfloat16,
            "device_map": verified_dmap,
            "use_kernels": False,
        }
        if not use_local_view:
            load_kwargs["cache_dir"] = "/hf_cache"

        experts_impl_active = "eager"
        try:
            model = model_cls.from_pretrained(
                model_load_path,
                experts_implementation=experts_pref,
                **load_kwargs,
            )
            experts_impl_active = experts_pref
        except TypeError:
            try:
                load_kwargs_fb = dict(load_kwargs)
                load_kwargs_fb["torch_dtype"] = load_kwargs_fb.pop("dtype")
                model = model_cls.from_pretrained(model_load_path, **load_kwargs_fb)
                experts_impl_active = "eager"
            except Exception:
                model = model_cls.from_pretrained(model_load_path, **load_kwargs)
                experts_impl_active = "eager"
        except Exception as _exp_exc:
            print(f"[SGQ4][stage1_load] experts_implementation={experts_pref!r} fallback to eager: {_exp_exc}", flush=True)
            model = model_cls.from_pretrained(model_load_path, **load_kwargs)
            experts_impl_active = "eager"

        # Materialize CPU-offloaded PLE & visual modules directly on real CPU RAM (detaching Accelerate's
        # meta-offload AlignDevicesHook so Qwen4MoeTextNGramEmbedding's native CPU lookup executes with
        # zero 38.15 GiB GPU copy and freeze_ple_parameters hashes real CPU BF16 weights).
        from accelerate.hooks import remove_hook_from_module  # type: ignore[import-not-found]

        for m_name, mod in list(model.named_modules()):
            if m_name.endswith(".ple_embedding") or m_name == "ple_embedding":
                remove_hook_from_module(mod, recurse=True)
                for b_name, buf in list(mod.named_buffers(recurse=False)):
                    if buf is not None and buf.device.type != "meta":
                        mod._buffers[b_name] = buf.to("cuda:0")
            elif m_name in ("model.visual", "visual"):
                remove_hook_from_module(mod, recurse=True)

        # Verify CPU-PLE residency + hook safety before training
        ple_devs: set[str] = set()
        for pname, param in model.named_parameters():
            if "ple_embedding" in pname:
                ple_devs.add(str(param.device))
        require_ok(
            len(ple_devs) > 0 and all(d == "cpu" for d in ple_devs),
            "ERR_STAGE1_PLE_NOT_CPU",
            f"Expected all ple_embedding params on cpu, got {sorted(ple_devs)}",
        )
        # Ensure PLE forward works cleanly with cuda:0 input_ids (smoke forward check)
        smoke_ids = torch.tensor([[1, 2, 3, 4]], dtype=torch.long, device="cuda:0")
        smoke_mask = torch.ones_like(smoke_ids)
        try:
            with torch.no_grad():
                _ = model(input_ids=smoke_ids, attention_mask=smoke_mask, use_cache=False)
        except Exception as _smoke_exc:
            if experts_impl_active != "eager":
                print(
                    f"[SGQ4][stage1_smoke] experts_implementation={experts_impl_active!r} smoke failed ({_smoke_exc}); switching config to eager",
                    flush=True,
                )
                if hasattr(model, "config") and hasattr(model.config, "text_config"):
                    setattr(model.config.text_config, "_experts_implementation", "eager")
                if hasattr(model, "config"):
                    setattr(model.config, "_experts_implementation", "eager")
                experts_impl_active = "eager"
                with torch.no_grad():
                    _ = model(input_ids=smoke_ids, attention_mask=smoke_mask, use_cache=False)
            else:
                raise
        print(
            f"[SGQ4][stage1_loaded] experts_impl={experts_impl_active} "
            f"vram_alloc={torch.cuda.memory_allocated(0) / (1024**3):.2f}GiB "
            f"ple_devs={sorted(ple_devs)} elapsed={time.monotonic() - t_sub0:.1f}s",
            flush=True,
        )

        # Configure gradient checkpointing cleanly for BF16 frozen base + FP32 LoRA
        if hasattr(model, "gradient_checkpointing_enable"):
            try:
                model.gradient_checkpointing_enable(gradient_checkpointing_kwargs={"use_reentrant": False})
            except TypeError:
                model.gradient_checkpointing_enable()
        if hasattr(model, "enable_input_require_grads"):
            model.enable_input_require_grads()

        # Respect remaining container wall time while enforcing Amendment-002 max_train_wall_s
        max_train_wall_s = float(sft_hp.get("max_train_wall_s", 3600.0))
        hard_train_deadline = float(cfg.get("train_deadline_monotonic", 0.0))
        if hard_train_deadline > 0.0:
            rem_to_dl = max(120.0, hard_train_deadline - time.monotonic())
            max_train_wall_s = min(max_train_wall_s, rem_to_dl)

        sft_res = run_stage1_rejection_sft_torch(
            model=model,
            trajectories=corpus["train_trajectories"],
            benign_token_ids=corpus["benign_token_ids"],
            target_calib_token_ids=corpus["target_calib_token_ids"],
            val_trajectories=corpus["val_trajectories"],
            lora_rank=int(sft_hp.get("lora_rank", 16)),
            dual_gram_shrinkage=float(gdual_pol.get("ledoit_wolf_shrinkage", 0.15)),
            lambda_benign=float(gdual_pol.get("lambda_benign", 1.0)),
            lambda_target=float(gdual_pol.get("lambda_target", 1.0)),
            dual_gram_weight=float(gdual_pol.get("dual_gram_weight", 0.05)),
            dual_gram_norm_mode=str(gdual_pol.get("dual_gram_norm_mode", "legacy_numel")),
            dual_gram_eps=float(gdual_pol.get("epsilon", 1e-8)),
            kl_beta=float(kl_pol.get("kl_beta", 0.0)),
            kl_mode=str(kl_pol.get("active_kl_mode", "forward_kl")),
            kl_chunk_tokens=int(kl_pol.get("checkpointed_fp32_chunk_tokens", 128)),
            steps=int(sft_hp.get("steps", 160)),
            lr=float(sft_hp.get("lr", 1.5e-4)),
            seed=int(sft_hp.get("seed", 20261206)),
            device="cuda:0",
            include_ground_truth=True,
            trajectories_per_step=int(sft_hp.get("trajectories_per_step", 16)),
            micro_batch_size=int(sft_hp.get("micro_batch_size", 2)),
            warmup_ratio=float(sft_hp.get("warmup_ratio", 0.10)),
            use_cosine_schedule=True,
            max_grad_norm=float(sft_hp.get("max_grad_norm", 1.0)),
            weight_decay=float(sft_hp.get("weight_decay", 0.01)),
            val_eval_every=int(sft_hp.get("val_eval_every", 40)),
            select_best_val_checkpoint=bool(sft_hp.get("select_best_val_checkpoint", True)),
            max_train_wall_s=max_train_wall_s,
            lora_fp32_master=True,
            pad_token_id=int(corpus["pad_token_id"]),
            expected_lora_modules=int(sft_hp.get("target_modules_count_qwen4_35b_a3b", 290)),
            expected_router_gate_modules=int(sft_hp.get("target_router_gate_count_qwen4_35b_a3b", 40)),
            return_lora_meta=True,
            verbose=True,
        )
        train_tokens_processed = int(sft_res.get("train_tokens_processed", 0))
        lora_meta = sft_res.pop("lora_meta")

        # Persist ONLY compact LoRA adapter (safetensors, zero pickle!) + config to /checkpoints/<lora_dirname>
        lora_dir = ckpt_dir / lora_dirname
        lora_dir.mkdir(parents=True, exist_ok=True)
        lora_state: dict[str, Any] = {}
        for mod_name in sorted(lora_meta.keys()):
            lmod = model.get_submodule(mod_name)
            lora_state[f"{mod_name}.lora_a"] = lmod.lora_a.detach().cpu().contiguous()
            lora_state[f"{mod_name}.lora_b"] = lmod.lora_b.detach().cpu().contiguous()

        weights_path = lora_dir / STAGE1_LORA_WEIGHTS_FILENAME
        tmp_weights = lora_dir / f".{STAGE1_LORA_WEIGHTS_FILENAME}.tmp.{os.getpid()}"
        st_save_file(lora_state, str(tmp_weights), metadata={"format": "pt", "study_id": study_id})
        os.replace(tmp_weights, weights_path)
        adapter_sha = sha256_bytes(_read_checkpoint_bytes_mount_safe(weights_path))

        nvml_train_summary = nvml_train.stop_and_summarize(total_tokens=max(1, train_tokens_processed))
        nvml_train_summary["token_metric_unit"] = "processed_train_tokens_incl_load_and_gdual"
        peak_train_vram_gib = round(float(torch.cuda.max_memory_allocated(0)) / float(1024**3), 4)

        adapter_cfg_core = {
            "schema": "sgq4_stage1_lora_adapter_config.v1",
            "study_id": study_id,
            "model_id": model_id,
            "stage1_config_fingerprint_sha256": stage1_fp,
            "adapter_weights_filename": STAGE1_LORA_WEIGHTS_FILENAME,
            "adapter_weights_sha256": adapter_sha,
            "lora_rank": int(sft_hp.get("lora_rank", 16)),
            "lora_alpha": int(sft_hp.get("lora_alpha", 32)),
            "router_gate_scale_factor": float(sft_hp.get("router_gate_scale_factor", 0.5)),
            "ple_weights_sha256": str(sft_res["ple_weights_sha256"]),
            "ple_bit_exact_unchanged": bool(sft_res["ple_bit_exact_unchanged"]),
            "modules": lora_meta,
        }
        adapter_cfg = dict(adapter_cfg_core)
        adapter_cfg["payload_sha256"] = sha256_bytes(canonical_json_bytes(adapter_cfg_core))
        write_atomic_text_lf(lora_dir / STAGE1_LORA_META_FILENAME, dumps_pretty_json_lf(adapter_cfg))

        train_result_core = {
            "schema": "sgq4_stage1_train_bundle.v1",
            "study_id": study_id,
            "stage1_config_fingerprint_sha256": stage1_fp,
            "experts_implementation_active": experts_impl_active,
            "peak_train_vram_gib": peak_train_vram_gib,
            "train_wall_s": round(time.monotonic() - t_sub0, 3),
            "adapter_weights_path": str(weights_path),
            "adapter_weights_sha256": adapter_sha,
            "adapter_config_path": str(lora_dir / STAGE1_LORA_META_FILENAME),
            "corpus_manifest": corpus["manifest"],
            "sft_result": sft_res,
            "nvml_train": nvml_train_summary,
        }
        train_result = dict(train_result_core)
        train_result["payload_sha256"] = sha256_bytes(canonical_json_bytes(train_result_core))
        write_atomic_text_lf(ckpt_dir / nvml_train_filename, dumps_pretty_json_lf(nvml_train_summary))
        write_atomic_text_lf(ckpt_dir / train_res_filename, dumps_pretty_json_lf(train_result))
        write_atomic_text_lf(Path(out_json_path), dumps_pretty_json_lf(train_result))
        # Parent process commits Modal Volume immediately after proc.join() (avoids child-process IPC commit risk)
        print(
            f"[SGQ4][stage1_train_done] steps={sft_res['steps_completed']} "
            f"ce={sft_res['ce_loss_first']}->{sft_res['ce_loss_last']} "
            f"g_pen={sft_res['dual_gram_penalty_last']} kl_fwd={sft_res['kl_forward_to_base_last']} "
            f"kl_rev={sft_res['kl_reverse_to_base_last']} "
            f"val_step0={sft_res.get('val_loss_step0')} best_trained_val={sft_res.get('best_val_loss')} "
            f"peak_vram={peak_train_vram_gib}GiB adapter_sha={adapter_sha[:16]} wall={train_result['train_wall_s']}s",
            flush=True,
        )
    finally:
        if nvml_train_summary is None:
            try:
                nvml_train.stop_and_summarize(total_tokens=max(1, train_tokens_processed))
            except Exception:
                pass


# ---------------------------------------------------------------------------
# Remote H200 Stage-1 Full Orchestrator (Train -> 8-Shard Merge -> vLLM Eval)
# ---------------------------------------------------------------------------


def execute_stage1_remote_h200(
    *,
    plan: dict[str, Any],
    data_dir: Path,
    ckpt_dir: Path,
    ds_sha: str,
    test_all_recs: list[dict[str, Any]],
    t_gpu0: float,
    timeout_s: int,
    commit_ckpt_vol_fn: Callable[[], None],
) -> dict[str, Any]:
    """Execute complete Stage-1 pipeline on Modal 1x H200 with separated Train/Eval NVML."""
    import torch  # type: ignore[import-not-found]
    from safetensors.torch import load_file as st_load_file  # type: ignore[import-not-found]
    from modal_sgq4_stage01 import (
        MIN_STAGE1_LIFT_EVAL_PROBLEMS,
        STAGE0_CHECKPOINT_CHUNK_PROBLEMS,
        STAGE0_LEAN_TIMEOUT_S,
        STAGE0_LEANCHECKER_TIMEOUT_S,
        STAGE0_PASSK_ATTEMPTS,
        STAGE0_REMOTE_VERIFY_WORKERS,
        STAGE0_VLLM_BATCH_SIZE,
        NvmlEnergyMonitor,
        _extract_candidate_proof,
        _format_qwen4_chat_prompt_ids,
        _read_checkpoint_bytes_mount_safe,
        evaluate_kg_sgq4_3_lift,
        validate_stage0_rollout_receipt_doc,
    )

    cfg = plan["h200_config"]
    model_id = str(cfg["model_id"])
    tji_k = int(cfg["f1_hypercar_operators"]["tji_multi_jet_seeding"]["num_jets"])
    use_costate = bool(cfg["f1_hypercar_operators"]["costate_lambda_star_allocation"]["enabled"])
    max_repair_turns = int(cfg["max_repair_turns"])
    root_dir = Path("/root/sgq4")

    # 1. Fail-fast preflight (~1s BEFORE any model/vLLM init!): verify Stage-0 rollouts & Amendment 002
    expected_s0_sha = str(plan.get("stage0_rollouts_sha256", ""))
    require_ok(bool(expected_s0_sha), "ERR_STAGE0_ROLLOUTS_MISSING", "Plan missing stage0_rollouts_sha256")
    rollout_doc = plan.get("stage0_rollout_receipt")
    vol_rcpt = ckpt_dir / "stage0_verified_pass8_rollouts.json"
    if rollout_doc is None:
        require_ok(vol_rcpt.is_file(), "ERR_STAGE0_ROLLOUTS_MISSING", "Missing /checkpoints/stage0_verified_pass8_rollouts.json")
        raw_vol = _read_checkpoint_bytes_mount_safe(vol_rcpt)
        require_ok(sha256_bytes(raw_vol) == expected_s0_sha, "ERR_STAGE0_ROLLOUTS_SHA_MISMATCH", "Stage-0 rollout SHA mismatch")
        rollout_doc = loads_strict_json(raw_vol.decode("utf-8"))
    val_s0 = validate_stage0_rollout_receipt_doc(
        rollout_doc,
        expected_dataset_sha256=ds_sha,
        min_eval_problems=MIN_STAGE1_LIFT_EVAL_PROBLEMS,
    )
    expected_s0_payload_sha = str(plan.get("stage0_rollouts_payload_sha256", ""))
    if expected_s0_payload_sha:
        require_ok(
            val_s0["payload_sha256"] == expected_s0_payload_sha,
            "ERR_STAGE0_ROLLOUTS_PAYLOAD_MISMATCH",
            "Stage-0 rollout payload_sha256 mismatch",
        )

    s1_variant = str(plan.get("stage1_variant", "stage1_a3"))
    is_stage1b = s1_variant == "stage1b_sop25"
    study_id = "EXP-SGQ4-V1B" if is_stage1b else "EXP-SGQ4-V1"
    amend_filename = "PREREG_AMENDMENT_003_STAGE1B_SOP25.json" if is_stage1b else "PREREG_AMENDMENT_002_STAGE1.json"
    lora_dirname = STAGE1B_LORA_DIRNAME if is_stage1b else STAGE1_LORA_DIRNAME
    eval_ckpt_filename = STAGE1B_EVAL_CHECKPOINT_FILENAME if is_stage1b else STAGE1_EVAL_CHECKPOINT_FILENAME
    train_res_filename = STAGE1B_TRAIN_RESULT_FILENAME if is_stage1b else STAGE1_TRAIN_RESULT_FILENAME
    nvml_train_filename = STAGE1B_NVML_TRAIN_FILENAME if is_stage1b else STAGE1_NVML_TRAIN_FILENAME
    nvml_eval_filename = STAGE1B_NVML_EVAL_FILENAME if is_stage1b else STAGE1_NVML_EVAL_FILENAME
    nvml_combined_filename = STAGE1B_NVML_COMBINED_FILENAME if is_stage1b else STAGE1_NVML_COMBINED_FILENAME
    verified_proofs_filename = STAGE1B_VERIFIED_PROOFS_FILENAME if is_stage1b else STAGE1_VERIFIED_PROOFS_FILENAME
    lift_receipt_filename = STAGE1B_LIFT_RECEIPT_FILENAME if is_stage1b else STAGE1_LIFT_RECEIPT_FILENAME

    amend_path = root_dir / amend_filename
    require_ok(amend_path.is_file(), "ERR_PREREG_AMEND_MISSING", f"Missing {amend_filename} in container")
    amend_raw = read_regular_bytes(amend_path, allow_private_0600=True)
    amend_sha = sha256_bytes(amend_raw)
    if is_stage1b:
        expected_a3 = str(plan.get("prereg_amendment_003_sha256", ""))
        require_ok(
            bool(expected_a3) and amend_sha == expected_a3,
            "ERR_PREREG_AMEND3_SHA_MISMATCH",
            "PREREG_AMENDMENT_003 SHA-256 missing in plan or mismatch inside container",
        )
    amend_doc = loads_strict_json(amend_raw.decode("utf-8"))
    sft_hp = dict(amend_doc["sft_hyperparams"])
    corpus_pol = dict(amend_doc["corpus_policy"])
    gdual_pol = dict(amend_doc["dual_gram_policy"])
    kl_pol = dict(amend_doc.get("kl_anchor_policy", {}))
    eval_pol = dict(amend_doc.get("eval_policy", {}))
    if is_stage1b:
        require_ok(
            str(gdual_pol.get("dual_gram_norm_mode", "")) == "dimensionless_rank_trace"
            and is_strict_finite_number(gdual_pol.get("dual_gram_weight"))
            and float(gdual_pol["dual_gram_weight"]) > 0.0,
            "ERR_STAGE1B_GDUAL_CONFIG",
            "PREREG_AMENDMENT_003 missing dimensionless_rank_trace or dual_gram_weight > 0",
        )
        require_ok(
            str(kl_pol.get("active_kl_mode", "")) == "forward_kl"
            and is_strict_finite_number(kl_pol.get("kl_beta"))
            and float(kl_pol["kl_beta"]) > 0.0,
            "ERR_STAGE1B_KL_CONFIG",
            "PREREG_AMENDMENT_003 missing forward_kl or kl_beta > 0",
        )
        require_ok(
            int(corpus_pol.get("adaptive_1_to_6_of_8_on_policy_weight", 0)) == 3
            and int(corpus_pol.get("hard_0_of_8_ground_truth_weight", 0)) == 2,
            "ERR_STAGE1B_CORPUS_WEIGHTS",
            "PREREG_AMENDMENT_003 must set adaptive=3 and hard_0=2 weights",
        )
        require_ok(
            str(eval_pol.get("adapter_volume_subdir", "")) == STAGE1B_LORA_DIRNAME,
            "ERR_STAGE1B_LORA_DIR",
            f"PREREG_AMENDMENT_003 must pin adapter_volume_subdir={STAGE1B_LORA_DIRNAME!r}",
        )

    # Mount-safe /checkpoints write-read preflight
    preflight_path = ckpt_dir / f".{s1_variant}_preflight.tmp"
    write_atomic_text_lf(preflight_path, "ok\n")
    require_ok(_read_checkpoint_bytes_mount_safe(preflight_path) == b"ok\n", "ERR_CKPT_PREFLIGHT", "Mount-safe read preflight failed")
    preflight_path.unlink(missing_ok=True)

    runner_sha = sha256_bytes(read_regular_bytes(root_dir / "modal_sgq4_stage01.py", allow_private_0600=True))
    stage1_mod_sha = sha256_bytes(read_regular_bytes(root_dir / "sgq4_stage1.py", allow_private_0600=True))
    verifier_sha = sha256_bytes(read_regular_bytes(root_dir / "sgq4_lean_verifier.py", allow_private_0600=True))
    stage1_fp = compute_stage1_config_fingerprint(
        dataset_summary_payload_sha256=ds_sha,
        stage0_rollouts_sha256=expected_s0_sha,
        amendment_002_sha256=amend_sha,
        model_id=model_id,
        sft_hyperparams=sft_hp,
        runner_sha256=runner_sha,
        stage1_mod_sha256=stage1_mod_sha,
        verifier_sha256=verifier_sha,
    )

    # Guard against overwriting sealed Stage-1 lift receipt on volume (even on resume!)
    if (not is_stage1b) and (ckpt_dir / STAGE1_LIFT_RECEIPT_FILENAME).is_file():
        raise SGQ4Error(
            "ERR_STAGE1_SEALED_OVERWRITE",
            f"Refusing to overwrite existing sealed Stage-1 lift receipt at {ckpt_dir / STAGE1_LIFT_RECEIPT_FILENAME}; use stage1b_sop25",
        )

    # Check if adapter is already trained & committed for this exact fingerprint in its isolated subdir
    lora_dir = ckpt_dir / lora_dirname
    weights_path = lora_dir / STAGE1_LORA_WEIGHTS_FILENAME
    meta_path = lora_dir / STAGE1_LORA_META_FILENAME
    train_res_path = ckpt_dir / train_res_filename
    resumed_trained_adapter = False
    train_bundle: dict[str, Any] | None = None
    adapter_cfg: dict[str, Any] | None = None

    if weights_path.is_file() and meta_path.is_file() and train_res_path.is_file():
        try:
            cand_meta = loads_strict_json(_read_checkpoint_bytes_mount_safe(meta_path).decode("utf-8"))
            cand_tr = loads_strict_json(_read_checkpoint_bytes_mount_safe(train_res_path).decode("utf-8"))
            w_sha = sha256_bytes(_read_checkpoint_bytes_mount_safe(weights_path))
            if (
                cand_meta.get("stage1_config_fingerprint_sha256") == stage1_fp
                and cand_tr.get("stage1_config_fingerprint_sha256") == stage1_fp
                and cand_meta.get("adapter_weights_sha256") == w_sha
            ):
                adapter_cfg = cand_meta
                train_bundle = cand_tr
                resumed_trained_adapter = True
        except Exception:
            resumed_trained_adapter = False

    print(
        f"[SGQ4][stage1_preflight] fp={stage1_fp[:16]} resumed_adapter={resumed_trained_adapter} "
        f"elapsed={time.monotonic() - t_gpu0:.2f}s",
        flush=True,
    )

    # Assemble clean local symlink view of warm-cached HF snapshot (0 GB copy, 0 re-download!)
    base_view_dir = Path("/tmp/sgq4_base_model_view")
    merged_dir = Path("/tmp/sgq4_stage1b_merged" if is_stage1b else "/tmp/sgq4_stage1_merged")
    tmp_work_dir = Path(tempfile.mkdtemp(prefix=f"sgq4_{s1_variant}_ipc_"))
    try:
        local_view = prepare_local_hf_snapshot_dir(Path("/hf_cache"), model_id, base_view_dir)
        use_local_view = local_view is not None
        model_load_path = str(local_view) if local_view is not None else model_id
        print(f"[SGQ4][stage1_hf_cache] variant={s1_variant} use_local_view={use_local_view} path={model_load_path}", flush=True)

        # 2. Phase A — Spawn-isolated BF16 CPU-PLE LoRA + Dual-Gram G_dual (+ KL Anchor) Training
        if not resumed_trained_adapter:
            if (not is_stage1b) and weights_path.is_file():
                raise SGQ4Error(
                    "ERR_STAGE1_SEALED_OVERWRITE",
                    f"Refusing to overwrite existing sealed Stage-1 adapter at {weights_path}; use stage1b_sop25",
                )
            rollout_tmp = tmp_work_dir / "stage0_rollouts.json"
            write_atomic_text_lf(rollout_tmp, dumps_pretty_json_lf(rollout_doc))
            sub_cfg_path = tmp_work_dir / "train_cfg.json"
            sub_out_path = tmp_work_dir / "train_out.json"
            # Reserve eval margin (1380s for stage1b 4080s cap -> 2700s max train; 1800s for legacy 7200s)
            eval_reserve_s = 1380.0 if is_stage1b else 1800.0
            train_deadline_mono = t_gpu0 + max(600.0, float(timeout_s) - eval_reserve_s)
            sub_cfg = {
                "study_id": study_id,
                "stage1_variant": s1_variant,
                "expected_amendment_003_sha256": amend_sha if is_stage1b else "",
                "lora_dirname": lora_dirname,
                "nvml_train_filename": nvml_train_filename,
                "train_result_filename": train_res_filename,
                "model_id": model_id,
                "model_load_path": model_load_path,
                "use_local_view": use_local_view,
                "data_dir": str(data_dir),
                "ckpt_dir": str(ckpt_dir),
                "rollout_doc_path": str(rollout_tmp),
                "sft_hyperparams": sft_hp,
                "corpus_policy": corpus_pol,
                "dual_gram_policy": gdual_pol,
                "kl_anchor_policy": kl_pol,
                "tji_jets": tji_k,
                "stage1_config_fingerprint_sha256": stage1_fp,
                "train_deadline_monotonic": train_deadline_mono,
            }
            write_atomic_text_lf(sub_cfg_path, dumps_pretty_json_lf(sub_cfg))
            ctx = mp.get_context("spawn")
            proc = ctx.Process(
                target=_stage1_train_subprocess_worker,
                args=(str(sub_cfg_path), str(sub_out_path)),
            )
            proc.start()
            proc.join()
            require_ok(
                proc.exitcode == 0 and sub_out_path.is_file(),
                "ERR_STAGE1_TRAIN_SUBPROC_FAIL",
                f"Stage-1 training subprocess failed with exitcode={proc.exitcode}",
            )
            train_bundle = load_strict_json_file(sub_out_path)
            adapter_cfg = loads_strict_json(_read_checkpoint_bytes_mount_safe(meta_path).decode("utf-8"))
            commit_ckpt_vol_fn()
            # Ensure cache dir has local view even if HF downloaded missing config files during training
            if not use_local_view:
                local_view = prepare_local_hf_snapshot_dir(Path("/hf_cache"), model_id, base_view_dir)
                require_ok(local_view is not None, "ERR_STAGE1_BASE_VIEW_MISSING", "Unable to resolve local HF snapshot dir after train")

        require_ok(train_bundle is not None and adapter_cfg is not None, "ERR_STAGE1_NO_ADAPTER", "Missing trained Stage-1 adapter")
        assert_base = base_view_dir if base_view_dir.is_dir() else prepare_local_hf_snapshot_dir(Path("/hf_cache"), model_id, base_view_dir)
        require_ok(assert_base is not None, "ERR_STAGE1_BASE_VIEW_MISSING", "Unable to resolve local HF snapshot dir for merge")
        adapter_sha = str(adapter_cfg["adapter_weights_sha256"])
        require_ok(
            sha256_bytes(_read_checkpoint_bytes_mount_safe(weights_path)) == adapter_sha,
            "ERR_STAGE1_ADAPTER_SHA_MISMATCH",
            "On-disk Stage-1 adapter SHA-256 mismatch before merge",
        )

        # 3. Phase B — Exact 8-Shard Safetensors Delta-Merge into ephemeral /tmp/sgq4_stage1_merged
        lora_state_cpu = st_load_file(str(weights_path.resolve()), device="cpu")
        merge_report = merge_lora_adapter_into_safetensors_dir(
            base_snapshot_dir=assert_base,
            lora_state=lora_state_cpu,
            lora_meta=dict(adapter_cfg["modules"]),
            output_dir=merged_dir,
        )
        del lora_state_cpu
        gc.collect()
        print(
            f"[SGQ4][stage1_merge] rewritten={merge_report['touched_shards_rewritten']}/{merge_report['total_shards']} "
            f"symlinked={merge_report['untouched_shards_symlinked']} merged_tensors={merge_report['merged_lora_tensors']} "
            f"max_abs_delta={merge_report['max_abs_delta']} wall={merge_report['merge_wall_s']}s",
            flush=True,
        )

        # 4. Phase C — vLLM Held-Out n=200/200 test_pure_init Evaluation (Separated Eval NVML!)
        test_by_id = {str(r["record_id"]): r for r in test_all_recs}
        tb = rollout_doc["test_eval_baseline"]
        paired_test_recs: list[dict[str, Any]] = []
        for rid in tb["record_ids"]:
            require_ok(rid in test_by_id, "ERR_STAGE1_EVAL_RECORD_MISSING", f"Baseline test record_id missing: {rid}")
            paired_test_recs.append(test_by_id[rid])

        eval_deadline_mono = t_gpu0 + max(120.0, float(timeout_s) - STAGE1_EVAL_DEADLINE_MARGIN_S)
        nvml_eval = NvmlEnergyMonitor(device_index=0, sample_interval_s=0.05, min_samples=30)
        nvml_eval.start()
        eval_gen_tokens_cumulative = 0
        eval_gen_tokens_incremental = 0
        nvml_eval_summary: dict[str, Any] | None = None

        def _get_eval_toks() -> int:
            return eval_gen_tokens_cumulative

        def _set_eval_toks(val: int) -> None:
            nonlocal eval_gen_tokens_cumulative
            eval_gen_tokens_cumulative = max(eval_gen_tokens_cumulative, int(val))

        try:
            from vllm import LLM, SamplingParams  # type: ignore[import-not-found]
            try:
                from vllm import TokensPrompt  # type: ignore[import-not-found]
            except Exception:
                TokensPrompt = None

            llm_kwargs: dict[str, Any] = {
                "model": str(merged_dir),
                "trust_remote_code": True,
                "dtype": "bfloat16",
                "tensor_parallel_size": 1,
                "gpu_memory_utilization": 0.88,
                "max_model_len": 8192,
                "enable_prefix_caching": True,
            }
            engram_offload_explicit = False
            try:
                from vllm.engine.arg_utils import EngineArgs  # type: ignore[import-not-found]
                ea_fields = set(getattr(EngineArgs, "__dataclass_fields__", {}).keys())
                if "language_model_only" in ea_fields:
                    llm_kwargs["language_model_only"] = True
                if "disable_flashinfer_autotune" in ea_fields:
                    llm_kwargs["disable_flashinfer_autotune"] = True
                if "engram_config" in ea_fields:
                    for mod_path in ("vllm.config", "vllm.config.engram", "vllm.config.model"):
                        try:
                            _ec_mod = __import__(mod_path, fromlist=["EngramConfig"])
                            _EngramConfig = getattr(_ec_mod, "EngramConfig", None)
                            if _EngramConfig is not None:
                                llm_kwargs["engram_config"] = _EngramConfig(cpu_offload=True)
                                engram_offload_explicit = True
                                break
                        except Exception:
                            continue
                if "kernel_config" in ea_fields:
                    try:
                        from vllm.config import KernelConfig as _KernelConfig  # type: ignore[import-not-found]
                        llm_kwargs["kernel_config"] = _KernelConfig(enable_flashinfer_autotune=False)
                    except Exception:
                        try:
                            from vllm.config.kernel import KernelConfig as _KernelConfig  # type: ignore[import-not-found]
                            llm_kwargs["kernel_config"] = _KernelConfig(enable_flashinfer_autotune=False)
                        except Exception:
                            pass
            except Exception:
                pass
            print(
                f"[SGQ4][stage1_vllm_init] engram_cpu_offload_explicit={engram_offload_explicit} "
                f"kernel_cfg={'kernel_config' in llm_kwargs}",
                flush=True,
            )

            try:
                llm = LLM(**llm_kwargs)
            except TypeError as _llm_te:
                msg_te = str(_llm_te)
                dropped_any = False
                if "kernel_config" in llm_kwargs and "kernel_config" in msg_te:
                    llm_kwargs.pop("kernel_config", None)
                    dropped_any = True
                if "engram_config" in llm_kwargs and "engram_config" in msg_te:
                    llm_kwargs.pop("engram_config", None)
                    engram_offload_explicit = False
                    dropped_any = True
                if dropped_any:
                    llm = LLM(**llm_kwargs)
                else:
                    raise
            eval_tok = llm.get_tokenizer()
            eval_temp = float(eval_pol.get("eval_temperature", 0.7))
            eval_top_p = float(eval_pol.get("eval_top_p", 0.8))
            eval_top_k = int(eval_pol.get("eval_top_k", 20))
            eval_max_toks = int(eval_pol.get("eval_max_tokens", 512))
            seed_cursor = int(eval_pol.get("eval_seed_base", 20261206))

            def _vllm_batch_proposer(prompts: list[str]) -> list[str]:
                nonlocal eval_gen_tokens_cumulative, eval_gen_tokens_incremental, seed_cursor
                out_texts: list[str] = []
                for start in range(0, len(prompts), STAGE0_VLLM_BATCH_SIZE):
                    sub = prompts[start : start + STAGE0_VLLM_BATCH_SIZE]
                    req_inputs: list[Any] = []
                    sps: list[Any] = []
                    for p_txt in sub:
                        p_ids = _format_qwen4_chat_prompt_ids(eval_tok, p_txt, max_input_tokens=7168)
                        req_inputs.append(
                            TokensPrompt(prompt_token_ids=p_ids)
                            if TokensPrompt is not None
                            else {"prompt_token_ids": p_ids}
                        )
                        sps.append(
                            SamplingParams(
                                temperature=eval_temp,
                                top_p=eval_top_p,
                                top_k=eval_top_k,
                                max_tokens=eval_max_toks,
                                seed=seed_cursor,
                            )
                        )
                        seed_cursor += 1
                    outs = llm.generate(req_inputs, sps, use_tqdm=False)
                    for req_out in outs:
                        comp = req_out.outputs[0]
                        n_tok = max(1, len(comp.token_ids))
                        eval_gen_tokens_cumulative += n_tok
                        eval_gen_tokens_incremental += n_tok
                        out_texts.append(_extract_candidate_proof(comp.text))
                return out_texts

            s1_eval = execute_stage1_eval_with_checkpoints(
                dataset_summary_payload_sha256=ds_sha,
                stage1_config_fingerprint_sha256=stage1_fp,
                adapter_sha256=adapter_sha,
                paired_test_records=paired_test_recs,
                tji_jets=tji_k,
                use_costate_allocation=use_costate,
                base_turns_per_problem=max_repair_turns,
                k_attempts=STAGE0_PASSK_ATTEMPTS,
                axiom_mode="pure_init",
                use_leanchecker_fresh=True,
                batch_proposer_fn=_vllm_batch_proposer,
                verify_workers=STAGE0_REMOTE_VERIFY_WORKERS,
                batch_problems_per_chunk=STAGE0_CHECKPOINT_CHUNK_PROBLEMS,
                lean_timeout_s=STAGE0_LEAN_TIMEOUT_S,
                leanchecker_timeout_s=STAGE0_LEANCHECKER_TIMEOUT_S,
                deadline_monotonic=eval_deadline_mono,
                checkpoint_dir=ckpt_dir,
                checkpoint_filename=eval_ckpt_filename,
                commit_fn=commit_ckpt_vol_fn,
                nvml_snapshot_fn=lambda: nvml_eval.snapshot(total_tokens=max(1, eval_gen_tokens_incremental)),
                get_total_tokens_fn=_get_eval_toks,
                set_total_tokens_fn=_set_eval_toks,
                verbose=True,
            )
        finally:
            if nvml_eval_summary is None:
                nvml_eval_summary = nvml_eval.stop_and_summarize(total_tokens=max(1, eval_gen_tokens_incremental))
                nvml_eval_summary["token_metric_unit"] = "generated_eval_tokens_incremental"
                nvml_eval_summary["eval_tokens_incremental"] = int(eval_gen_tokens_incremental)
                nvml_eval_summary["eval_tokens_cumulative"] = int(eval_gen_tokens_cumulative)
            write_atomic_text_lf(ckpt_dir / nvml_eval_filename, dumps_pretty_json_lf(nvml_eval_summary))

        # 5. Seal Lift Receipt, Paired Stats, Diversity & Kill Gates, Verified Test Proofs, & Separated NVML
        a3_pass8 = s1_eval["test_pass8"]
        a3_repair = s1_eval["stage_repair"]
        eval_truncated = bool(s1_eval["deadline_truncated"])
        prereg_doc = load_strict_json_file(root_dir / "prereg_sgq4_v1.json")

        lift_rcpt: dict[str, Any] | None = None
        lift_path = ckpt_dir / lift_receipt_filename
        lift_sha: str | None = None
        paired_stats: dict[str, Any] | None = None
        diversity_metrics = compute_pass8_diversity_metrics(list(a3_pass8.get("records", [])))
        stage1b_kill_gates: dict[str, Any] | None = None

        if (not eval_truncated) and len(a3_pass8["records"]) == len(paired_test_recs):
            a3_p1_vec = [bool(r["pass_at_1"]) for r in a3_pass8["records"]]
            a3_p8_vec = [bool(r["pass_at_k"]) for r in a3_pass8["records"]]
            a3_zs_vec = [
                bool(tr.get("solved_turn") == 1)
                for tr in a3_repair.get("traces", [])
            ]
            a3_rep_vec = [
                bool(tr.get("solved") is True)
                for tr in a3_repair.get("traces", [])
            ]
            sft_r_dict = dict(train_bundle.get("sft_result", {}))
            lift_rcpt = evaluate_kg_sgq4_3_lift(
                a0_pass8_solved=list(tb["a0_pass8_solved"]),
                a1_repair3_solved=list(tb["a1_repair3_solved"]),
                a3_pass8_solved=a3_p8_vec,
                axiom_violations=(
                    int(diversity_metrics["accepted_axiom_violations"])
                    if is_stage1b
                    else int(a3_pass8["axiom_violations"])
                ),
                rejected_disallowed_axiom_attempts=(
                    int(diversity_metrics["rejected_disallowed_axiom_errors"])
                    if is_stage1b
                    else None
                ),
                steps_planned=int(sft_hp.get("steps", 120)) if is_stage1b else None,
                steps_completed=int(sft_r_dict.get("steps_completed", 0)) if is_stage1b else None,
                stopped_on_wall_budget=bool(sft_r_dict.get("stopped_on_wall_budget", False)) if is_stage1b else None,
                stopped_on_oom=bool(sft_r_dict.get("stopped_on_oom", False)) if is_stage1b else None,
                dataset_summary_payload_sha256=ds_sha,
                stage0_rollouts_sha256=expected_s0_sha,
                checkpoint_sha256=adapter_sha,
                leanchecker_fresh_required=True,
                prereg=prereg_doc,
            )
            write_atomic_text_lf(lift_path, dumps_pretty_json_lf(lift_rcpt))
            lift_sha = sha256_bytes(_read_checkpoint_bytes_mount_safe(lift_path))

            a0_p1_vec = plan.get("stage0_a0_pass1_solved")
            if a0_p1_vec is None and "a0_pass1_solved" in tb:
                a0_p1_vec = list(tb["a0_pass1_solved"])
            paired_stats = evaluate_stage1_paired_stats(
                paired_test_records=paired_test_recs,
                a0_pass1_solved=list(a0_p1_vec) if isinstance(a0_p1_vec, list) else None,
                a0_pass8_solved=list(tb["a0_pass8_solved"]),
                a1_repair3_solved=list(tb["a1_repair3_solved"]),
                a3_pass1_solved=a3_p1_vec,
                a3_pass8_solved=a3_p8_vec,
                a3_zero_shot_solved=a3_zs_vec,
                a3_repair3_solved=a3_rep_vec,
            )
            if is_stage1b:
                a0_p8_list = list(tb["a0_pass8_solved"])
                a0_p8_paired_pp = round(100.0 * sum(1 for x in a0_p8_list if x) / float(max(1, len(a0_p8_list))), 2)
                stage1b_kill_gates = evaluate_stage1b_kill_gates(
                    sft_result=dict(train_bundle.get("sft_result", {})),
                    diversity_metrics=diversity_metrics,
                    paired_stats=paired_stats,
                    a0_base_pass8_pp=a0_p8_paired_pp,
                    a2_plain_sft_pass8_pp=55.0,
                )

        proofs_doc_core = {
            "schema": "sgq4_stage1_verified_test_proofs.v1",
            "study_id": study_id,
            "stage1_variant": s1_variant,
            "dataset_summary_payload_sha256": ds_sha,
            "adapter_weights_sha256": adapter_sha,
            "evaluated_count": len(a3_pass8["records"]),
            "deadline_truncated": eval_truncated,
            "records": s1_eval["verified_proofs_bundle"],
        }
        proofs_doc = dict(proofs_doc_core)
        proofs_doc["payload_sha256"] = sha256_bytes(canonical_json_bytes(proofs_doc_core))
        proofs_path = ckpt_dir / verified_proofs_filename
        write_atomic_text_lf(proofs_path, dumps_pretty_json_lf(proofs_doc))
        proofs_sha = sha256_bytes(_read_checkpoint_bytes_mount_safe(proofs_path))

        nvml_combined = {
            "schema": "sgq4_stage1_separated_nvml.v1",
            "study_id": study_id,
            "stage1_variant": s1_variant,
            "train": train_bundle["nvml_train"],
            "eval": nvml_eval_summary,
            "resumed_trained_adapter": resumed_trained_adapter,
        }
        write_atomic_text_lf(ckpt_dir / nvml_combined_filename, dumps_pretty_json_lf(nvml_combined))
        commit_ckpt_vol_fn()

        return {
            "schema": "sgq4_stage1_full_result.v1",
            "study_id": study_id,
            "stage1_variant": s1_variant,
            "stage1_config_fingerprint_sha256": stage1_fp,
            "prereg_amendment_filename": amend_filename,
            "prereg_amendment_sha256": amend_sha,
            "prereg_amendment_002_sha256": amend_sha if not is_stage1b else None,
            "prereg_amendment_003_sha256": amend_sha if is_stage1b else None,
            "stage0_rollouts_verified_payload_sha256": val_s0["payload_sha256"],
            "resumed_trained_adapter": resumed_trained_adapter,
            "deadline_truncated": eval_truncated,
            "checkpoint_saved": str(weights_path),
            "checkpoint_sha256": adapter_sha,
            "adapter_config_path": str(meta_path),
            "train_bundle": train_bundle,
            "merge_report": merge_report,
            "stage1_pass8_eval": a3_pass8,
            "stage1_repair3_eval": a3_repair,
            "stage1_diversity_metrics": diversity_metrics,
            "stage1b_kill_gates": stage1b_kill_gates,
            "stage1_prefix_cache_stats": s1_eval["prefix_cache_stats"],
            "stage1_checkpoint_commits_count": int(s1_eval["checkpoint_commits_count"]),
            "stage1_eval_resumed_from_checkpoint": bool(s1_eval["resumed_from_checkpoint"]),
            "stage1_lift_receipt": lift_rcpt,
            "stage1_lift_receipt_path": str(lift_path) if lift_rcpt is not None else None,
            "stage1_lift_receipt_sha256": lift_sha,
            "stage1_paired_stats": paired_stats,
            "stage1_verified_test_proofs": proofs_doc,
            "stage1_verified_test_proofs_path": str(proofs_path),
            "stage1_verified_test_proofs_sha256": proofs_sha,
            "nvml_separated": nvml_combined,
        }
    finally:
        shutil.rmtree(merged_dir, ignore_errors=True)
        shutil.rmtree(base_view_dir, ignore_errors=True)
        shutil.rmtree(tmp_work_dir, ignore_errors=True)
