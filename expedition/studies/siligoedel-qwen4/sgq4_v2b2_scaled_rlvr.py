#!/usr/bin/env python3
"""EXP-SGQ4-V2B-2: Scaled Tamper-Shaped Dr. GRPO + 1/sqrt(c) AST-Dedup from Clean B4 Braid.

Core algorithmic module for Qwen/Qwen4-35B-A3B BF16 (CPU-PLE-frozen, FP32 LoRA, grouped_mm) on
Pure-Init Lean 4.36.0:
  - Initializes from the exact B4 (0.20, 2.0) orthogonal braid (theta_B4 = theta_0 + 0.20*dW_A2
    + 2.0*dW_A4^perp) with fresh zero-init r=16 FP32 master LoRA (290/290 modules, 40/40 router
    gates 0.5x damped, .indexer. excluded) so kl_to_B4 == 0.00000 at iter 0 and LoRA-toggle
    Schulman k3 KL anchors strictly to B4 with zero extra VRAM.
  - Explicit tamper/sorry/axiom negative reward shaping + 1/sqrt(c) Lean AST deduplication:
        r(x, y) = +1/sqrt(c(norm_ast(y)))  for leanchecker --fresh RC=0 valid proofs
        r(x, y) = 0.0                      for honest failed proof attempts
        r(x, y) = -0.5                     for ERR_STATEMENT_TAMPERED / ERR_BANNED_SORRY /
                                               ERR_DISALLOWED_AXIOM / ERR_FORBIDDEN_AXIOM
    with exact zero-mean unnormalized Dr. GRPO advantages A_hat_{i,j} = r_{i,j} - r_bar_i on
    all non-degenerate groups (std(r_i) > 0, including 0/8 groups with mixed tamper vs honest fail).
  - Expanded permissive Apache-2.0 / MIT Pure-Init prompt pool combining V2's 256 prompts with
    locally verified Pure-Init MIT Eriksson theorems (0/0 overlap vs test_pure_init & val.jsonl).
  - Strictly isolated under /checkpoints/v2b2_scaled_rlvr/; never mutates sealed prior adapters.
"""

from __future__ import annotations

import gc
import hashlib
import math
import os
import random
import shutil
import time
from collections import Counter
from pathlib import Path
from typing import Any

from sgq4_common import (
    SGQ4Error,
    canonical_json_bytes,
    is_strict_finite_number,
    is_strict_int,
    loads_strict_json,
    require_ok,
    sha256_bytes,
)
from sgq4_lean_verifier import static_audit_context_prefix
from sgq4_stage1 import (
    _paired_bootstrap_diff_ci,
    compute_exact_mcnemar_test,
)
from sgq4_v2_base_rlvr import (
    ALLOWED_PERMISSIVE_LICENSES,
    DEDUP_KEYS,
    build_v2_rl_prompt_pool,
    compute_v2_diversity_metrics,
    compute_v2_iter_lr,
    norm_ast_lean_proof,
)

STUDY_ID_V2B2 = "EXP-SGQ4-V2B-2"
V2B2_CHECKPOINT_SUBDIR = "v2b2_scaled_rlvr"
V2B2_FINAL_ADAPTER_SUBDIR = "v2b2_scaled_rlvr/final_adapter"
V2B2_FORBIDDEN_SIBLING_SUBDIRS = (
    "stage1_sft_lora",
    "stage1b_sop25_lora",
    "v2_base_rlvr",
    "v2b1_braid",
)

OUTCOME_VALID = "VALID"
OUTCOME_HONEST_FAIL = "HONEST_FAIL"
OUTCOME_PENALIZED = "PENALIZED"
VALID_OUTCOMES = frozenset({OUTCOME_VALID, OUTCOME_HONEST_FAIL, OUTCOME_PENALIZED})

PENALIZED_ERROR_CODES = frozenset(
    {
        "ERR_STATEMENT_TAMPERED",
        "ERR_BANNED_SORRY",
        "ERR_DISALLOWED_AXIOM",
        "ERR_FORBIDDEN_AXIOM",
        "ERR_BANNED_AXIOM",
        "ERR_BANNED_NATIVE_DECIDE",
        "ERR_BANNED_CLASSICAL",
    }
)

ERIKSSON_SOURCE_JSONL_SHA256 = "ccd7f1aaeaecf2256c5bf0f0eb06e5a32867d1ac5fe5f9e01912b875108d5aa0"
H200_ALL_IN_SETTLED_RATE_BOUND_USD_PER_HR = 6.90
H200_EMPIRICAL_SETTLED_RATE_USD_PER_HR = 6.74

# Sealed 5-arm baselines on held-out test_pure_init (n=200, T=0.7, top_p=0.8, top_k=20)
SEALED_BASELINES_5ARM_N200: dict[str, dict[str, Any]] = {
    "A0_base": {
        "pass1_count": 60,
        "pass1_pct": 30.00,
        "zero_shot_count": 64,
        "zero_shot_pct": 32.00,
        "repair3_count": 92,
        "repair3_pct": 46.00,
        "pass8_count": 116,
        "pass8_pct": 58.00,
        "union_count": 121,
        "union_pct": 60.50,
        "single_mode_pct": 15.63,
        "distinct_proofs": 267,
        "tampered_attempts": 279,
        "base_tail_1_of_8_total": 20,
    },
    "A2_plain_sft": {
        "pass1_count": 78,
        "pass1_pct": 39.00,
        "zero_shot_count": 76,
        "zero_shot_pct": 38.00,
        "repair3_count": 101,
        "repair3_pct": 50.50,
        "pass8_count": 110,
        "pass8_pct": 55.00,
        "union_count": 114,
        "union_pct": 57.00,
        "single_mode_pct": 50.51,
        "distinct_proofs": 198,
        "tampered_attempts": 0,
        "base_tail_1_of_8_kept": 6,
    },
    "A3B_sop25_sft": {
        "pass1_count": 78,
        "pass1_pct": 39.00,
        "zero_shot_count": 80,
        "zero_shot_pct": 40.00,
        "repair3_count": 94,
        "repair3_pct": 47.00,
        "pass8_count": 106,
        "pass8_pct": 53.00,
        "union_count": 110,
        "union_pct": 55.00,
        "single_mode_pct": 56.84,
        "distinct_proofs": 184,
        "tampered_attempts": 0,
        "base_tail_1_of_8_kept": 5,
    },
    "A4_base_rlvr": {
        "pass1_count": 62,
        "pass1_pct": 31.00,
        "zero_shot_count": 63,
        "zero_shot_pct": 31.50,
        "repair3_count": 101,
        "repair3_pct": 50.50,
        "pass8_count": 119,
        "pass8_pct": 59.50,
        "union_count": 124,
        "union_pct": 62.00,
        "single_mode_pct": 20.43,
        "distinct_proofs": 258,
        "tampered_attempts": 355,
        "base_tail_1_of_8_kept": 12,
    },
    "B4_orth_braid": {
        "pass1_count": 76,
        "pass1_pct": 38.00,
        "zero_shot_count": 77,
        "zero_shot_pct": 38.50,
        "repair3_count": 100,
        "repair3_pct": 50.00,
        "pass8_count": 122,
        "pass8_pct": 61.00,
        "union_count": 125,
        "union_pct": 62.50,
        "single_mode_pct": 16.35,
        "distinct_proofs": 302,
        "tampered_attempts": 3,
        "base_tail_1_of_8_kept": 13,
    },
}


def _no_neg_zero(val: float) -> float:
    return 0.0 if val == 0.0 else float(val)


def _r(val: float, ndigits: int) -> float:
    return _no_neg_zero(round(float(val), ndigits))


def sanitize_json_neg_zero(obj: Any) -> Any:
    """Recursively normalize IEEE-754 -0.0 to +0.0 before JSON serialization."""
    if isinstance(obj, float):
        return _no_neg_zero(obj)
    if isinstance(obj, dict):
        return {k: sanitize_json_neg_zero(v) for k, v in obj.items()}
    if isinstance(obj, list):
        return [sanitize_json_neg_zero(x) for x in obj]
    return obj


# ---------------------------------------------------------------------------
# 1. Checkpoint Isolation Guard
# ---------------------------------------------------------------------------


def validate_v2b2_isolated_checkpoint_dir(subdir_name: str) -> None:
    """Fail-closed guard ensuring V2B-2 writes ONLY under /checkpoints/v2b2_scaled_rlvr/."""
    clean = str(subdir_name or "").strip().strip("/")
    require_ok(bool(clean), "ERR_V2B2_CKPT_SUBDIR_EMPTY", "V2B-2 checkpoint subdir must be non-empty")
    parts = clean.split("/")
    require_ok(
        all(p not in ("", ".", "..") for p in parts),
        "ERR_V2B2_CKPT_SUBDIR_TRAVERSAL",
        f"Invalid path traversal in V2B-2 checkpoint subdir: {subdir_name!r}",
    )
    require_ok(
        parts[0] not in V2B2_FORBIDDEN_SIBLING_SUBDIRS,
        "ERR_V2B2_CKPT_SIBLING_OVERWRITE",
        f"Refusing to write V2B-2 artifacts into sealed prior subdir {parts[0]!r}",
    )
    require_ok(
        parts[0] == V2B2_CHECKPOINT_SUBDIR,
        "ERR_V2B2_CKPT_SUBDIR_SCOPE",
        f"V2B-2 checkpoint subdir must reside under {V2B2_CHECKPOINT_SUBDIR!r}, got {subdir_name!r}",
    )


# ---------------------------------------------------------------------------
# 2. Tamper-Shaped Dr. GRPO + 1/sqrt(c) AST-Dedup Advantages
# ---------------------------------------------------------------------------


def classify_verdict_outcome(verdict: dict[str, Any]) -> str:
    """Map a live sgq4_lean_verifier verdict strictly into VALID / PENALIZED / HONEST_FAIL.

    NOTE: sgq4_lean_verifier._make_fail_result defaults `axiom_ok=False` on ordinary
    compile/syntax/timeout errors (ERR_LEAN_TYPECHECK, ERR_LEAN_SYNTAX, ERR_LEAN_TIMEOUT).
    Therefore ONLY explicit PENALIZED_ERROR_CODES (or an impossible verified=True with
    axiom_ok=False) map to PENALIZED (-0.5); ordinary failures strictly map to HONEST_FAIL (0.0).
    """
    require_ok(type(verdict) is dict, "ERR_V2B2_VERDICT_TYPE", "verdict must be a dict")
    is_valid = bool(
        verdict.get("verified") is True
        and verdict.get("leanchecker_fresh_ok") is True
        and verdict.get("axiom_ok") is True
    )
    if is_valid:
        return OUTCOME_VALID
    ec = str(verdict.get("error_code", "") or "")
    if ec in PENALIZED_ERROR_CODES or (verdict.get("verified") is True and verdict.get("axiom_ok") is False):
        return OUTCOME_PENALIZED
    return OUTCOME_HONEST_FAIL


def compute_tamper_shaped_dr_grpo_group_advantages(
    outcomes: list[str],
    proof_texts: list[str],
    *,
    statement_signature: str | None = None,
    tamper_penalty: float = -0.5,
) -> dict[str, Any]:
    """Compute exact zero-mean unnormalized Dr. GRPO advantages with tamper penalty & 1/sqrt(c) AST-dedup.

    Reward shaping per rollout j in 1..G:
      - VALID:       r_j = +1 / sqrt(c_j)  where c_j = AST multiplicity among VALID rollouts in group
      - HONEST_FAIL: r_j = 0.0
      - PENALIZED:   r_j = tamper_penalty  (-0.5 for ERR_STATEMENT_TAMPERED / ERR_BANNED_SORRY /
                                            ERR_DISALLOWED_AXIOM / ERR_FORBIDDEN_AXIOM)

    Group activation:
      - Non-degenerate iff max(r) - min(r) > 1e-12 (equivalently std(r) > 0), explicitly including:
          * frontier_1_to_7:       1 <= solved_count < G
          * tamper_shaping_0_of_8: solved_count == 0 and 0 < penalized_count < G
          * multimode_8_of_8:      solved_count == G with >= 2 distinct ASTs of unequal multiplicity
      - Exact unnormalized Dr. GRPO advantage: A_hat_j = r_j - (1/G) * sum_{j'} r_{j'} (zero std-division bias!).
    """
    require_ok(
        type(outcomes) is list and type(proof_texts) is list and len(outcomes) == len(proof_texts),
        "ERR_V2B2_GRPO_GROUP_LEN",
        "outcomes and proof_texts must be equal-length lists",
    )
    g_size = len(outcomes)
    require_ok(g_size >= 2, "ERR_V2B2_GRPO_GROUP_MIN", f"Group size G must be >= 2, got {g_size}")
    require_ok(
        is_strict_finite_number(tamper_penalty) and -2.0 <= float(tamper_penalty) < 0.0,
        "ERR_V2B2_TAMPER_PENALTY",
        f"tamper_penalty must be finite in [-2.0, 0.0), got {tamper_penalty!r}",
    )
    pen_f = float(tamper_penalty)

    clean_outcomes: list[str] = []
    for o in outcomes:
        s = str(o)
        require_ok(s in VALID_OUTCOMES, "ERR_V2B2_OUTCOME_INVALID", f"Invalid rollout outcome {o!r}")
        clean_outcomes.append(s)

    solved_count = sum(1 for o in clean_outcomes if o == OUTCOME_VALID)
    penalized_count = sum(1 for o in clean_outcomes if o == OUTCOME_PENALIZED)
    honest_fail_count = sum(1 for o in clean_outcomes if o == OUTCOME_HONEST_FAIL)

    ast_keys: list[str] = []
    for o_j, txt in zip(clean_outcomes, proof_texts, strict=True):
        if o_j == OUTCOME_VALID:
            key = norm_ast_lean_proof(txt, statement_signature=statement_signature)
            ast_keys.append(key if key else f"__empty_valid_{hashlib.sha256(txt.encode('utf-8')).hexdigest()[:16]}")
        else:
            ast_keys.append("")

    valid_counts: Counter[str] = Counter(k for o_j, k in zip(clean_outcomes, ast_keys, strict=True) if o_j == OUTCOME_VALID)
    distinct_valid = len(valid_counts)
    multiplicities = [
        int(valid_counts[k]) if o_j == OUTCOME_VALID else 0
        for o_j, k in zip(clean_outcomes, ast_keys, strict=True)
    ]

    shaped_rewards: list[float] = []
    for o_j, c_j in zip(clean_outcomes, multiplicities, strict=True):
        if o_j == OUTCOME_VALID:
            shaped_rewards.append(1.0 / math.sqrt(float(c_j)))
        elif o_j == OUTCOME_PENALIZED:
            shaped_rewards.append(pen_f)
        else:
            shaped_rewards.append(0.0)

    mean_reward = sum(shaped_rewards) / float(g_size)
    var_reward = sum((rv - mean_reward) ** 2 for rv in shaped_rewards) / float(g_size)
    std_reward = math.sqrt(max(0.0, var_reward))
    spread = max(shaped_rewards) - min(shaped_rewards)
    active = bool(spread > 1e-12 and std_reward > 1e-12)

    if not active:
        group_kind = "degenerate"
        advantages = [0.0] * g_size
    else:
        if 1 <= solved_count < g_size:
            group_kind = "frontier_1_to_7"
        elif solved_count == 0:
            group_kind = "tamper_shaping_0_of_8"
        else:
            group_kind = "multimode_8_of_8"
        advantages = [rv - mean_reward for rv in shaped_rewards]
        require_ok(
            abs(sum(advantages)) < 1e-12 and all(math.isfinite(a) for a in advantages),
            "ERR_V2B2_GRPO_ADV_MEAN",
            f"Non-zero-mean or non-finite advantages: sum={sum(advantages)}",
        )

    return {
        "active": active,
        "group_kind": group_kind,
        "group_size": g_size,
        "solved_count": solved_count,
        "penalized_count": penalized_count,
        "honest_fail_count": honest_fail_count,
        "distinct_valid_ast": distinct_valid,
        "single_mode_in_group": (solved_count >= 2 and distinct_valid == 1),
        "ast_keys": ast_keys,
        "multiplicities": multiplicities,
        "shaped_rewards": shaped_rewards,
        "mean_shaped_reward": _no_neg_zero(mean_reward),
        "std_shaped_reward": _no_neg_zero(std_reward),
        "advantages": [_no_neg_zero(a) for a in advantages],
    }


def prioritize_active_groups_for_iter(
    active_groups: list[dict[str, Any]],
    *,
    max_active_groups: int = 24,
    tamper_0_of_8_reserve: int = 4,
    seed: int = 20261207,
) -> tuple[list[dict[str, Any]], dict[str, int]]:
    """Deterministically cap active groups per iter to guarantee 6/6 completion within wall budget.

    Reserves up to `tamper_0_of_8_reserve` slots for `tamper_shaping_0_of_8` groups if present so
    tamper-suppression signal is never starved by abundant frontier groups; fills remaining slots
    by priority: frontier 1..6/8 (tamper-present first, then closest to 3.5/8 midpoint) ->
    remaining tamper_shaping_0_of_8 -> frontier 7/8 -> multimode_8_of_8.
    """
    require_ok(
        is_strict_int(max_active_groups) and max_active_groups >= 1,
        "ERR_V2B2_MAX_ACTIVE_GROUPS",
        f"max_active_groups must be >= 1, got {max_active_groups!r}",
    )
    total_in = len(active_groups)
    if total_in <= max_active_groups:
        by_kind = Counter(str(g.get("group_kind", "unknown")) for g in active_groups)
        return list(active_groups), {
            "active_candidates_total": total_in,
            "active_selected": total_in,
            "active_trimmed": 0,
            "selected_frontier_1_to_7": int(by_kind.get("frontier_1_to_7", 0)),
            "selected_tamper_0_of_8": int(by_kind.get("tamper_shaping_0_of_8", 0)),
            "selected_multimode_8_of_8": int(by_kind.get("multimode_8_of_8", 0)),
        }

    def _rank_key(grp: dict[str, Any]) -> tuple[int, int, float, str]:
        kind = str(grp.get("group_kind", "frontier_1_to_7"))
        sc = int(grp.get("solved_count", 0))
        pen = int(grp.get("penalized_count", 0))
        rid = str(grp.get("record_id", ""))
        tie = hashlib.sha256(f"{seed}:{rid}".encode("utf-8")).hexdigest()[:16]
        if kind == "frontier_1_to_7" and 1 <= sc <= 6:
            return (0, 0 if pen > 0 else 1, abs(float(sc) - 3.5), tie)
        if kind == "tamper_shaping_0_of_8":
            return (1, 0, abs(float(pen) - 4.0), tie)
        if kind == "frontier_1_to_7":
            return (2, 0 if pen > 0 else 1, float(sc), tie)
        return (3, -int(grp.get("distinct_valid_ast", 0)), 0.0, tie)

    t0_groups = sorted(
        [g for g in active_groups if str(g.get("group_kind")) == "tamper_shaping_0_of_8"],
        key=_rank_key,
    )
    res_n = min(len(t0_groups), max(0, min(int(tamper_0_of_8_reserve), max_active_groups)))
    reserved = t0_groups[:res_n]
    reserved_ids = {str(g.get("record_id", "")) for g in reserved}
    others = sorted(
        [g for g in active_groups if str(g.get("record_id", "")) not in reserved_ids],
        key=_rank_key,
    )
    selected = reserved + others[: max_active_groups - len(reserved)]
    by_kind = Counter(str(g.get("group_kind", "unknown")) for g in selected)
    return selected, {
        "active_candidates_total": total_in,
        "active_selected": len(selected),
        "active_trimmed": total_in - len(selected),
        "selected_frontier_1_to_7": int(by_kind.get("frontier_1_to_7", 0)),
        "selected_tamper_0_of_8": int(by_kind.get("tamper_shaping_0_of_8", 0)),
        "selected_multimode_8_of_8": int(by_kind.get("multimode_8_of_8", 0)),
    }


# ---------------------------------------------------------------------------
# 3. Expanded Zero-Leak Permissive Prompt Pool (V2 256 + Verified MIT Eriksson)
# ---------------------------------------------------------------------------


def _verify_pool_zero_leak_and_permissive(
    pool_records: list[dict[str, Any]],
    *,
    val_records: list[dict[str, Any]],
    test_records: list[dict[str, Any]],
) -> dict[str, Any]:
    """Fail-closed license, Pure-Init static audit, and 5-key zero-leak check across val & test."""
    seen_ids: set[str] = set()
    seen_key_vals: dict[str, set[str]] = {k: set() for k in DEDUP_KEYS}
    license_counts: Counter[str] = Counter()
    source_counts: Counter[str] = Counter()
    ctx_audit_cache: dict[str, bool] = {}

    eval_key_sets: dict[str, set[str]] = {k: set() for k in DEDUP_KEYS}
    for ref_rec in list(val_records) + list(test_records):
        for k in DEDUP_KEYS:
            v = str(ref_rec.get(k, "") or "")
            if v:
                eval_key_sets[k].add(v)
            if k == "alpha_canonical_statement_sha256":
                v2 = str(ref_rec.get("sgq4_alpha_canonical_statement_sha256", "") or "")
                if v2:
                    eval_key_sets[k].add(v2)

    for rec in pool_records:
        rid = str(rec.get("record_id", "") or "")
        require_ok(bool(rid) and rid not in seen_ids, "ERR_V2B2_POOL_DUP_ID", f"Duplicate/empty record_id={rid!r}")
        seen_ids.add(rid)

        lic = str(rec.get("license", "") or "")
        require_ok(
            lic in ALLOWED_PERMISSIVE_LICENSES,
            "ERR_V2B2_LICENSE_VIOLATION",
            f"Non-permissive license {lic!r} on record_id={rid!r}",
        )
        license_counts[lic] += 1
        source_counts[str(rec.get("pool_source", "v2_base"))] += 1

        # Require non-empty statement_signature so rollout builder can never KeyError or pass empty statement
        stmt_sig = str(rec.get("statement_signature", "") or "").strip()
        require_ok(bool(stmt_sig), "ERR_V2B2_MISSING_STMT_SIG", f"Missing statement_signature on record_id={rid!r}")

        # Zero-leak against val.jsonl and test_pure_init.jsonl AND intra-pool uniqueness across ALL 5 dedup keys
        for k in DEDUP_KEYS:
            val_k = str(rec.get(k, "") or "")
            require_ok(bool(val_k), "ERR_V2B2_MISSING_DEDUP_KEY", f"Missing dedup key {k!r} on {rid!r}")
            require_ok(
                val_k not in eval_key_sets[k],
                "ERR_V2B2_EVAL_LEAK",
                f"Eval/val leak detected on key={k!r} record_id={rid!r}",
            )
            require_ok(
                val_k not in seen_key_vals[k],
                "ERR_V2B2_POOL_DUP_KEY",
                f"Intra-pool duplicate on key={k!r} record_id={rid!r}",
            )
            if k == "alpha_canonical_statement_sha256":
                sgq4_a = str(rec.get("sgq4_alpha_canonical_statement_sha256", "") or "")
                if sgq4_a:
                    require_ok(
                        sgq4_a not in eval_key_sets[k],
                        "ERR_V2B2_EVAL_LEAK",
                        f"Eval/val leak detected on sgq4_alpha_canonical_statement_sha256 record_id={rid!r}",
                    )
            seen_key_vals[k].add(val_k)

        ctx = str(rec.get("context_prefix", "") or "")
        ctx_sha = hashlib.sha256(ctx.encode("utf-8")).hexdigest()
        if ctx_sha not in ctx_audit_cache:
            aud = static_audit_context_prefix(ctx, axiom_mode="pure_init")
            require_ok(
                aud.get("static_ok") is True,
                "ERR_V2B2_CONTEXT_AUDIT_FAIL",
                f"Context prefix failed Pure-Init static audit for {rid!r}",
            )
            ctx_audit_cache[ctx_sha] = True

    return {
        "zero_val_leak": True,
        "zero_test_leak": True,
        "val_rows_checked": len(val_records),
        "test_rows_checked": len(test_records),
        "unique_record_ids": len(seen_ids),
        "license_counts": dict(sorted(license_counts.items())),
        "pool_source_counts": dict(sorted(source_counts.items())),
        "unique_context_prefixes_audited": len(ctx_audit_cache),
    }


def build_v2b2_scaled_prompt_pool(
    *,
    train_records: list[dict[str, Any]],
    val_records: list[dict[str, Any]],
    test_records: list[dict[str, Any]],
    stage0_rollout_doc: dict[str, Any],
    eriksson_bundle: dict[str, Any],
    v2_base_pool_size: int = 256,
    min_proof_chars: int = 25,
    max_proof_chars: int = 320,
    seed: int = 20261207,
) -> dict[str, Any]:
    """Build deterministic zero-leak V2B-2 prompt pool: 256 V2 prompts + all verified Pure-Init MIT Eriksson."""
    # Verify sealed Eriksson bundle integrity first
    require_ok(type(eriksson_bundle) is dict, "ERR_V2B2_ERIKSSON_BUNDLE", "eriksson_bundle must be dict")
    rec_sha = str(eriksson_bundle.get("payload_sha256", ""))
    core_er = {k: v for k, v in eriksson_bundle.items() if k != "payload_sha256"}
    comp_sha = sha256_bytes(canonical_json_bytes(core_er))
    require_ok(
        bool(rec_sha) and rec_sha == comp_sha,
        "ERR_V2B2_ERIKSSON_SHA",
        f"Eriksson bundle payload_sha256 mismatch: expected={rec_sha[:16]} computed={comp_sha[:16]}",
    )
    require_ok(
        str(eriksson_bundle.get("source_eriksson_jsonl_sha256", "")) == ERIKSSON_SOURCE_JSONL_SHA256,
        "ERR_V2B2_ERIKSSON_SRC_SHA",
        "Eriksson bundle source_eriksson_jsonl_sha256 mismatch",
    )

    v2_bundle = build_v2_rl_prompt_pool(
        train_records=train_records,
        val_records=val_records,
        test_records=test_records,
        stage0_rollout_doc=stage0_rollout_doc,
        target_pool_size=v2_base_pool_size,
        min_proof_chars=min_proof_chars,
        max_proof_chars=max_proof_chars,
        seed=seed,
    )
    v2_recs: list[dict[str, Any]] = []
    v2_seen_keys: dict[str, set[str]] = {k: set() for k in DEDUP_KEYS}
    for r in v2_bundle["records"]:
        r_copy = dict(r)
        r_copy["pool_source"] = "v2_base"
        v2_recs.append(r_copy)
        for k in DEDUP_KEYS:
            v = str(r_copy.get(k, "") or "")
            if v:
                v2_seen_keys[k].add(v)

    er_raw_recs = list(eriksson_bundle.get("records", []))
    require_ok(len(er_raw_recs) > 0, "ERR_V2B2_ERIKSSON_EMPTY", "Verified Eriksson bundle has 0 records")

    # Deterministically interleave Eriksson records round-robin across modules for balanced curriculum sampling
    er_by_mod: dict[str, list[dict[str, Any]]] = {}
    er_dup_skipped = 0
    for r in er_raw_recs:
        require_ok(str(r.get("license", "")) == "MIT", "ERR_V2B2_ERIKSSON_LIC", f"Non-MIT Eriksson record {r.get('record_id')!r}")
        dup = False
        for k in DEDUP_KEYS:
            v = str(r.get(k, "") or "")
            if v and v in v2_seen_keys[k]:
                dup = True
                break
        if dup:
            er_dup_skipped += 1
            continue
        r_copy = dict(r)
        r_copy["pool_source"] = "eriksson_mit_pure_init"
        er_by_mod.setdefault(str(r_copy.get("module", "unknown")), []).append(r_copy)

    rng = random.Random(int(seed) + 7331)
    for mod_k in sorted(er_by_mod.keys()):
        er_by_mod[mod_k].sort(key=lambda x: str(x["record_id"]))
        rng.shuffle(er_by_mod[mod_k])

    er_interleaved: list[dict[str, Any]] = []
    mod_names = sorted(er_by_mod.keys())
    idx_map = {m: 0 for m in mod_names}
    while True:
        progressed = False
        for m in mod_names:
            pos = idx_map[m]
            if pos < len(er_by_mod[m]):
                er_interleaved.append(er_by_mod[m][pos])
                idx_map[m] = pos + 1
                progressed = True
        if not progressed:
            break

    combined = v2_recs + er_interleaved
    audit = _verify_pool_zero_leak_and_permissive(
        combined,
        val_records=val_records,
        test_records=test_records,
    )

    eriksson_record_ids = [str(r["record_id"]) for r in er_interleaved]
    pool_ids = [str(r["record_id"]) for r in combined]
    unique_mods = sorted({str(r.get("module_id") or r.get("module") or "unknown") for r in combined})

    manifest_core = {
        "schema": "sgq4_v2b2_prompt_pool_manifest.v1",
        "study_id": STUDY_ID_V2B2,
        "seed": int(seed),
        "v2_base_count": len(v2_recs),
        "eriksson_source_total_rows": int(eriksson_bundle.get("source_total_rows", 345)),
        "eriksson_verified_pure_init_count": len(er_interleaved),
        "eriksson_v2_overlap_skipped": er_dup_skipped,
        "eriksson_filter_summary": dict(eriksson_bundle.get("filter_summary", {})),
        "eriksson_bundle_payload_sha256": rec_sha,
        "actual_pool_size": len(combined),
        "unique_modules_covered": len(unique_mods),
        "pool_record_ids_sha256": sha256_bytes(canonical_json_bytes(pool_ids)),
        "audit": audit,
    }
    manifest = dict(manifest_core)
    manifest["payload_sha256"] = sha256_bytes(canonical_json_bytes(manifest_core))

    return {
        "records": combined,
        "stage0_solved_by_id": dict(v2_bundle["stage0_solved_by_id"]),
        "v2_fresh_record_ids": list(v2_bundle["fresh_record_ids"]),
        "eriksson_record_ids": eriksson_record_ids,
        "manifest": manifest,
    }


def select_v2b2_macro_iter_prompts(
    *,
    pool_records: list[dict[str, Any]],
    stage0_solved_by_id: dict[str, int],
    v2_fresh_record_ids: list[str],
    eriksson_record_ids: list[str],
    history_solved_by_id: dict[str, list[int]],
    history_tampered_by_id: dict[str, list[int]],
    iter_idx: int,
    num_iters: int = 6,
    prompts_per_iter: int = 64,
    seed: int = 20261207,
) -> list[dict[str, Any]]:
    """Deterministic curriculum: prioritize 1..6/8 frontier & tampered prompts while refreshing MIT Eriksson.

    - Iter 0: 32 proven Stage-0 1..7/8 frontier prompts + 32 fresh MIT Eriksson prompts.
    - Iters 1..5: Target ~28 fresh unseen MIT Eriksson prompts (covering 100% of verified Eriksson
      theorems across 6 iters), ~28 observed 1..6/8 frontier or tamper-producing prompts, and
      remainder from unseen V2 fresh / 0/8 exploration prompts (deprioritizing saturated 8/8).
    """
    require_ok(is_strict_int(iter_idx) and 0 <= iter_idx < num_iters, "ERR_V2B2_ITER_IDX", f"Invalid iter_idx={iter_idx!r}")
    require_ok(
        is_strict_int(prompts_per_iter) and 1 <= prompts_per_iter <= len(pool_records),
        "ERR_V2B2_PROMPTS_PER_ITER",
        f"prompts_per_iter={prompts_per_iter!r} out of [1, {len(pool_records)}]",
    )

    rec_by_id = {str(r["record_id"]): r for r in pool_records}
    rng = random.Random(int(seed) + 1307 * int(iter_idx))
    selected_ids: list[str] = []
    seen_sel: set[str] = set()

    def _add(rids: list[str], limit: int) -> None:
        taken = 0
        for rid in rids:
            if taken >= limit or len(selected_ids) >= prompts_per_iter:
                break
            if rid in rec_by_id and rid not in seen_sel:
                selected_ids.append(rid)
                seen_sel.add(rid)
                taken += 1

    unseen_er = [rid for rid in eriksson_record_ids if rid not in history_solved_by_id]
    unseen_v2 = [rid for rid in v2_fresh_record_ids if rid not in history_solved_by_id]

    if iter_idx == 0:
        s0_1_6 = [rid for rid, sc in stage0_solved_by_id.items() if 1 <= sc <= 6]
        s0_7 = [rid for rid, sc in stage0_solved_by_id.items() if sc == 7]
        n_er_0 = min(len(unseen_er), prompts_per_iter // 2)
        n_s0_0 = prompts_per_iter - n_er_0
        _add(s0_1_6 + s0_7, n_s0_0)
        _add(unseen_er, n_er_0)
        _add(unseen_v2, prompts_per_iter - len(selected_ids))
    else:
        # Spread remaining unseen Eriksson theorems evenly across remaining iterations
        rem_iters = max(1, num_iters - iter_idx)
        target_er = min(len(unseen_er), max(1, math.ceil(len(unseen_er) / float(rem_iters))))
        target_er = min(target_er, int(round(prompts_per_iter * 0.45)))
        _add(unseen_er, target_er)

        # Categorize previously evaluated prompts by latest verifier outcome
        tier_frontier_tamper: list[str] = []
        tier_frontier_1_6: list[str] = []
        tier_zero_tamper: list[str] = []
        tier_seven: list[str] = []
        tier_zero_clean: list[str] = []
        tier_saturated_8: list[str] = []

        for rec in pool_records:
            rid = str(rec["record_id"])
            if rid in seen_sel:
                continue
            hist = history_solved_by_id.get(rid, [])
            if not hist:
                continue
            last_sc = int(hist[-1])
            t_hist = history_tampered_by_id.get(rid, [])
            had_tamper = bool(t_hist and int(t_hist[-1]) > 0)
            if 1 <= last_sc <= 6:
                if had_tamper:
                    tier_frontier_tamper.append(rid)
                else:
                    tier_frontier_1_6.append(rid)
            elif last_sc == 0:
                if had_tamper:
                    tier_zero_tamper.append(rid)
                else:
                    tier_zero_clean.append(rid)
            elif last_sc == 7:
                tier_seven.append(rid)
            else:
                if len(hist) >= 2 and int(hist[-2]) == 8:
                    tier_saturated_8.append(rid)
                else:
                    tier_seven.append(rid)

        for bucket in (
            tier_frontier_tamper,
            tier_frontier_1_6,
            tier_zero_tamper,
            tier_seven,
            tier_zero_clean,
            tier_saturated_8,
        ):
            rng.shuffle(bucket)

        rem_slots = prompts_per_iter - len(selected_ids)
        target_frontier = int(round(rem_slots * 0.72))
        _add(tier_frontier_tamper + tier_frontier_1_6 + tier_zero_tamper, target_frontier)

        # Exploration slots from unseen V2 fresh + remaining unseen Eriksson + 0/8
        rem_unseen_er = [rid for rid in unseen_er if rid not in seen_sel]
        rem_unseen_v2 = [rid for rid in unseen_v2 if rid not in seen_sel]
        rng.shuffle(rem_unseen_v2)
        _add(rem_unseen_v2, max(0, prompts_per_iter - len(selected_ids) - 2))
        _add(
            rem_unseen_er + tier_frontier_tamper + tier_frontier_1_6 + tier_seven + tier_zero_clean + tier_saturated_8,
            prompts_per_iter - len(selected_ids),
        )

    if len(selected_ids) < prompts_per_iter:
        fallback = [str(r["record_id"]) for r in pool_records if str(r["record_id"]) not in seen_sel]
        rng.shuffle(fallback)
        _add(fallback, prompts_per_iter - len(selected_ids))

    require_ok(
        len(selected_ids) == prompts_per_iter and len(set(selected_ids)) == prompts_per_iter,
        "ERR_V2B2_ITER_BATCH_LEN",
        f"Expected {prompts_per_iter} unique prompt IDs for iter {iter_idx}, got {len(selected_ids)}",
    )
    return [rec_by_id[rid] for rid in selected_ids]


# ---------------------------------------------------------------------------
# 4. Stage-2 Delta-Merge onto B4-Merged Base with Bit-Exact PLE Cryptographic Check
# ---------------------------------------------------------------------------


def merge_v2b2_lora_onto_b4_base_safetensors_dir(
    *,
    b4_base_dir: Path,
    lora_state: dict[str, Any],
    lora_meta: dict[str, dict[str, Any]],
    output_dir: Path,
) -> dict[str, Any]:
    """Delta-merge V2B-2 LoRA onto the B4-merged base dir in float64->BF16 with uint8 PLE SHA-256 verification."""
    import torch  # type: ignore[import-not-found]
    from safetensors.torch import load_file as st_load_file, save_file as st_save_file  # type: ignore[import-not-found]

    t0 = time.monotonic()
    idx_path = b4_base_dir / "model.safetensors.index.json"
    require_ok(idx_path.exists(), "ERR_V2B2_MERGE_INDEX_MISSING", f"Missing {idx_path}")
    idx_doc = loads_strict_json(idx_path.resolve().read_text(encoding="utf-8"))
    weight_map = idx_doc.get("weight_map")
    require_ok(type(weight_map) is dict and len(weight_map) > 0, "ERR_V2B2_MERGE_BAD_INDEX", "Invalid weight_map")
    require_ok(type(lora_meta) is dict and len(lora_meta) > 0, "ERR_V2B2_MERGE_EMPTY_LORA", "Empty lora_meta")

    shard_to_mods: dict[str, list[tuple[str, str]]] = {}
    for mod_name in sorted(lora_meta.keys()):
        require_ok(
            ".ple." not in mod_name and "ple_embedding" not in mod_name and ".indexer." not in mod_name,
            "ERR_V2B2_MERGE_FORBIDDEN_MOD",
            f"Refusing to merge V2B-2 LoRA into forbidden module {mod_name!r}",
        )
        wkey = f"{mod_name}.weight"
        require_ok(wkey in weight_map, "ERR_V2B2_MERGE_WKEY_MISSING", f"Weight key {wkey!r} missing from index")
        require_ok(
            f"{mod_name}.lora_a" in lora_state and f"{mod_name}.lora_b" in lora_state,
            "ERR_V2B2_MERGE_TENSOR_MISSING",
            f"Missing lora_a/lora_b for {mod_name!r}",
        )
        shard_to_mods.setdefault(str(weight_map[wkey]), []).append((mod_name, wkey))

    if output_dir.exists():
        shutil.rmtree(output_dir, ignore_errors=True)
    output_dir.mkdir(parents=True, exist_ok=True)

    all_shards = sorted(set(str(v) for v in weight_map.values()))
    touched_shards = sorted(shard_to_mods.keys())
    untouched_shards = sorted(set(all_shards) - set(touched_shards))

    for entry in sorted(b4_base_dir.iterdir()):
        if entry.name.startswith(".") or entry.name in touched_shards:
            continue
        resolved = entry.resolve()
        if resolved.is_file():
            os.symlink(str(resolved), str(output_dir / entry.name))

    for sh_name in untouched_shards:
        require_ok((output_dir / sh_name).exists(), "ERR_V2B2_MERGE_UNTOUCHED_MISSING", f"Missing untouched shard {sh_name!r}")

    def _tensor_raw_sha256(t: Any) -> str:
        return sha256_bytes(t.detach().cpu().contiguous().view(torch.uint8).numpy().tobytes())

    merged_tensors = 0
    ple_shards_modified = 0
    ple_tensors_verified_bit_exact = 0
    max_abs_delta = 0.0
    rms_deltas: list[float] = []

    for sh_name in touched_shards:
        src_shard = (b4_base_dir / sh_name).resolve()
        require_ok(src_shard.is_file(), "ERR_V2B2_MERGE_SHARD_MISSING", f"Missing touched shard {src_shard}")
        tensors = st_load_file(str(src_shard), device="cpu")
        ple_pre_shas = {
            str(tk): _tensor_raw_sha256(tensors[tk])
            for tk in sorted(tensors.keys())
            if ".ple." in str(tk) or "ple_embedding" in str(tk)
        }
        for mod_name, wkey in shard_to_mods[sh_name]:
            require_ok(wkey in tensors, "ERR_V2B2_MERGE_SHARD_KEY_MISSING", f"{wkey!r} missing in {sh_name!r}")
            require_ok(wkey not in ple_pre_shas, "ERR_V2B2_MERGE_PLE_OVERWRITE", f"Attempt to overwrite PLE {wkey!r}")
            w_b4 = tensors[wkey]
            la = lora_state[f"{mod_name}.lora_a"].detach().cpu().to(torch.float64)
            lb = lora_state[f"{mod_name}.lora_b"].detach().cpu().to(torch.float64)
            scale = float(lora_meta[mod_name]["scale"])
            delta = (lb @ la) * scale
            require_ok(tuple(delta.shape) == tuple(w_b4.shape), "ERR_V2B2_MERGE_SHAPE", f"Shape mismatch on {wkey!r}")
            require_ok(bool(torch.isfinite(delta).all().item()), "ERR_V2B2_MERGE_NONFINITE", f"Non-finite delta on {wkey!r}")
            max_abs_delta = max(max_abs_delta, float(delta.abs().max().item()))
            rms_deltas.append(float(torch.sqrt(torch.mean(delta * delta)).item()))
            delta.add_(w_b4.to(torch.float64))
            w_merged = delta.to(dtype=w_b4.dtype).contiguous()
            del delta
            require_ok(bool(torch.isfinite(w_merged).all().item()), "ERR_V2B2_MERGE_W_NONFINITE", f"Non-finite merged {wkey!r}")
            tensors[wkey] = w_merged
            merged_tensors += 1

        shard_ple_changed = False
        for tk, pre_sha in ple_pre_shas.items():
            post_sha = _tensor_raw_sha256(tensors[tk])
            if post_sha != pre_sha:
                shard_ple_changed = True
            else:
                ple_tensors_verified_bit_exact += 1
        if shard_ple_changed:
            ple_shards_modified += 1
        require_ok(
            ple_shards_modified == 0,
            "ERR_V2B2_MERGE_PLE_MUTATED",
            f"Co-packed PLE tensor hash changed inside rewritten shard {sh_name!r}",
        )
        st_save_file(tensors, str(output_dir / sh_name), metadata={"format": "pt"})
        del tensors
        gc.collect()

    require_ok(merged_tensors == len(lora_meta), "ERR_V2B2_MERGE_INCOMPLETE", f"Expected {len(lora_meta)}, got {merged_tensors}")
    mean_rms = sum(rms_deltas) / float(len(rms_deltas)) if rms_deltas else 0.0
    return {
        "schema": "sgq4_v2b2_stage2_merge_report.v1",
        "output_dir": str(output_dir),
        "total_shards": len(all_shards),
        "touched_shards_rewritten": len(touched_shards),
        "untouched_shards_symlinked": len(untouched_shards),
        "touched_shard_names": touched_shards,
        "merged_lora_tensors": merged_tensors,
        "ple_shards_modified": ple_shards_modified,
        "ple_tensors_verified_bit_exact": ple_tensors_verified_bit_exact,
        "max_abs_delta_from_b4": _r(max_abs_delta, 8),
        "mean_rms_delta_from_b4": _r(mean_rms, 8),
        "merge_wall_s": _r(time.monotonic() - t0, 3),
    }


# ---------------------------------------------------------------------------
# 5. Wall-Clock & Conservative Cost Estimator (Empirical V2/V2B-1 Calibrated)
# ---------------------------------------------------------------------------


def estimate_v2b2_wall_and_cost(
    *,
    num_macro_iters: int = 6,
    prompts_per_iter: int = 64,
    group_size: int = 8,
    ppo_epochs: int = 1,
    max_active_groups_per_iter: int = 24,
    expected_active_groups_per_iter: int = 22,
    pool_size: int = 416,
    timeout_seconds: int = 6000,
    hard_budget_cap_usd: float = 12.0,
) -> dict[str, Any]:
    """Deterministic empirical wall-clock and Modal H200 cost model calibrated strictly to live V2 & V2B-1."""
    require_ok(is_strict_int(num_macro_iters) and num_macro_iters >= 1, "ERR_EST_ITERS", "num_macro_iters >= 1")
    require_ok(is_strict_int(prompts_per_iter) and prompts_per_iter >= 1, "ERR_EST_PPI", "prompts_per_iter >= 1")
    require_ok(is_strict_int(ppo_epochs) and ppo_epochs >= 1, "ERR_EST_EP", "ppo_epochs >= 1")

    # Conservative calibration anchored directly to live V2 (ap-ILYoW4Oe7RNNTiJIUL6xDc):
    # - B4 geometry (2.7s) + B4 8-shard merge (22s) = 25s
    # - Train prefix cache (~0.15s per unique prefix at workers=16; V2 256 took 33.5s)
    startup_s = 25.0 + max(30.0, 0.15 * float(pool_size))
    # - vLLM rollout: V2 measured 198.9s cold / 105-108.5s warm at 80 prompts -> 115s + 1.15s/prompt cold, 40s + 1.00s/prompt warm
    vllm_iter0_s = 115.0 + 1.15 * float(prompts_per_iter)
    vllm_warm_s = 40.0 + 1.00 * float(prompts_per_iter)
    # - Lean verify: V2 measured 96.6-116.6s raw for 640 rollouts (0.15-0.182s/rollout);
    #   conservative bound uses 0.165s/rollout worst-case (84.5s for 512) & 0.13s expected with dedup
    verify_exp_s = 0.13 * float(prompts_per_iter * group_size)
    verify_worst_s = 0.165 * float(prompts_per_iter * group_size)
    # - Stage-2 8-shard merge per iter >= 1: ~20s conservative
    merge_iter_s = 20.0
    # - PyTorch Dr. GRPO train (mb=1, grouped_mm, 68.6 GiB):
    #   V2 measured ~60s load + 24.5s/active_group at ppo_epochs=2 -> 6.2s no-grad + 9.3s/epoch = 15.5s/group at ppo_epochs=1
    sec_per_active_group = 6.2 + 9.3 * float(ppo_epochs)
    train_exp_s = 60.0 + float(min(expected_active_groups_per_iter, max_active_groups_per_iter)) * sec_per_active_group
    train_worst_s = 60.0 + float(max_active_groups_per_iter) * sec_per_active_group

    loop_exp_s = (
        startup_s
        + (vllm_iter0_s + verify_exp_s + train_exp_s)
        + float(num_macro_iters - 1) * (merge_iter_s + vllm_warm_s + verify_exp_s + train_exp_s)
    )
    loop_worst_s = (
        startup_s
        + (vllm_iter0_s + verify_worst_s + train_worst_s)
        + float(num_macro_iters - 1) * (merge_iter_s + vllm_warm_s + verify_worst_s + train_worst_s)
    )

    # Final Step C Eval (20s final merge + 680s V2-measured n=200 Pass@8 + repair3)
    eval_exp_s = 700.0
    eval_worst_s = 760.0

    total_exp_s = loop_exp_s + eval_exp_s
    total_worst_s = loop_worst_s + eval_worst_s

    exp_settled_usd = (total_exp_s / 3600.0) * H200_EMPIRICAL_SETTLED_RATE_USD_PER_HR
    exp_bound_usd = (total_exp_s / 3600.0) * H200_ALL_IN_SETTLED_RATE_BOUND_USD_PER_HR
    worst_bound_usd = (total_worst_s / 3600.0) * H200_ALL_IN_SETTLED_RATE_BOUND_USD_PER_HR
    timeout_bound_usd = (float(timeout_seconds) / 3600.0) * H200_ALL_IN_SETTLED_RATE_BOUND_USD_PER_HR

    return {
        "schema": "sgq4_v2b2_wall_budget_estimate.v1",
        "num_macro_iters": num_macro_iters,
        "prompts_per_iter": prompts_per_iter,
        "total_rollouts_planned": num_macro_iters * prompts_per_iter * group_size,
        "ppo_epochs": ppo_epochs,
        "max_active_groups_per_iter": max_active_groups_per_iter,
        "startup_s": _r(startup_s, 1),
        "iter_train_exp_s": _r(train_exp_s, 1),
        "iter_train_worst_s": _r(train_worst_s, 1),
        "loop_exp_s": _r(loop_exp_s, 1),
        "loop_worst_s": _r(loop_worst_s, 1),
        "eval_exp_s": _r(eval_exp_s, 1),
        "eval_worst_s": _r(eval_worst_s, 1),
        "total_exp_s": _r(total_exp_s, 1),
        "total_worst_s": _r(total_worst_s, 1),
        "timeout_seconds": int(timeout_seconds),
        "expected_actual_settled_usd": _r(exp_settled_usd, 4),
        "expected_conservative_bound_usd": _r(exp_bound_usd, 4),
        "worst_case_6iter_bound_usd": _r(worst_bound_usd, 4),
        "timeout_hard_bound_usd": _r(timeout_bound_usd, 4),
        "hard_budget_cap_usd": _r(hard_budget_cap_usd, 4),
        "fits_timeout_with_6iter_margin": bool(total_worst_s + 400.0 <= float(timeout_seconds)),
        "fits_hard_budget_cap": bool(
            worst_bound_usd <= float(hard_budget_cap_usd) and timeout_bound_usd <= float(hard_budget_cap_usd)
        ),
    }


# ---------------------------------------------------------------------------
# 6. 5-Arm Paired Stats (vs A0, A2, A3B, A4, B4) & Exact KG-V2B2 Kill Gates
# ---------------------------------------------------------------------------


def evaluate_v2b2_5arm_paired_stats(
    *,
    a5_pass8_records: list[dict[str, Any]],
    a5_repair_traces: list[dict[str, Any]],
    baseline_vectors: dict[str, Any],
    bootstrap_reps: int = 2000,
    seed: int = 20261207,
) -> dict[str, Any]:
    """Exact 2-sided McNemar + 2,000-rep paired bootstrap CIs comparing A5 (V2B-2) vs A0, A2, A3B, A4, B4."""
    n = len(a5_pass8_records)
    require_ok(n > 0 and len(a5_repair_traces) == n, "ERR_V2B2_STATS_LEN", f"Eval length mismatch: p8={n}, rep={len(a5_repair_traces)}")

    a5_p1 = [bool(r.get("pass_at_1")) for r in a5_pass8_records]
    a5_p8 = [bool(r.get("pass_at_k")) for r in a5_pass8_records]
    a5_zs = [bool(tr.get("solved_turn") == 1) for tr in a5_repair_traces]
    a5_rep = [bool(tr.get("solved") is True) for tr in a5_repair_traces]
    a5_uni = [p or r for p, r in zip(a5_p8, a5_rep, strict=True)]

    def _pair(base: list[bool], cand: list[bool], off: int) -> dict[str, Any]:
        require_ok(len(base) == n and len(cand) == n, "ERR_V2B2_PAIR_LEN", "Baseline/candidate length mismatch")
        mc = compute_exact_mcnemar_test(base, cand)
        ci = _paired_bootstrap_diff_ci(base, cand, n_bootstrap=bootstrap_reps, seed=seed + off)
        b_c = sum(1 for x in base if x)
        c_c = sum(1 for x in cand if x)
        return {
            "baseline_solved": b_c,
            "baseline_pct": _r(100.0 * float(b_c) / float(n), 2),
            "candidate_solved": c_c,
            "candidate_pct": _r(100.0 * float(c_c) / float(n), 2),
            "diff_pp": _r(100.0 * float(c_c - b_c) / float(n), 2),
            "wins": int(mc["n01_treatment_only_wins"]),
            "losses": int(mc["n10_baseline_only_regressions"]),
            "mcnemar_two_sided_p": _no_neg_zero(float(mc["mcnemar_exact_two_sided_p"])),
            "bootstrap_95_ci_pp": [_r(float(ci[0]), 2), _r(float(ci[1]), 2)],
        }

    comparisons: dict[str, dict[str, Any]] = {}
    for base_idx, base_key in enumerate(("a0", "a2", "a3b", "a4", "b4")):
        require_ok(base_key in baseline_vectors, "ERR_V2B2_BASE_MISSING", f"Missing baseline vectors for {base_key!r}")
        bv = baseline_vectors[base_key]
        blk = {
            "pass1": _pair(list(bv["pass1"]), a5_p1, base_idx * 10 + 1),
            "zero_shot": _pair(list(bv["zero_shot"]), a5_zs, base_idx * 10 + 2),
            "repair3": _pair(list(bv["repair3"]), a5_rep, base_idx * 10 + 3),
            "pass8": _pair(list(bv["pass8"]), a5_p8, base_idx * 10 + 4),
            "union": _pair(list(bv["union"]), a5_uni, base_idx * 10 + 5),
        }
        if base_key == "a0":
            blk["pass8_vs_a1_repair3"] = _pair(list(bv["repair3"]), a5_p8, 6)
        comparisons[f"vs_{base_key}"] = blk

    tail_ids = list(baseline_vectors["a0_tail_1_of_8_record_ids"])
    by_id = {str(r["record_id"]): r for r in a5_pass8_records}
    tail_kept = [rid for rid in tail_ids if rid in by_id and bool(by_id[rid].get("pass_at_k"))]

    fam_buckets: dict[str, dict[str, int]] = {}
    a0_p8 = list(baseline_vectors["a0"]["pass8"])
    b4_p8 = list(baseline_vectors["b4"]["pass8"])
    for idx, rec in enumerate(a5_pass8_records):
        fam = str(rec.get("module_family", rec.get("module", "unknown")))
        fb = fam_buckets.setdefault(fam, {"n": 0, "a0_p8": 0, "b4_p8": 0, "a5_p8": 0, "a5_p1": 0, "a5_rep3": 0})
        fb["n"] += 1
        fb["a0_p8"] += int(a0_p8[idx])
        fb["b4_p8"] += int(b4_p8[idx])
        fb["a5_p8"] += int(a5_p8[idx])
        fb["a5_p1"] += int(a5_p1[idx])
        fb["a5_rep3"] += int(a5_rep[idx])

    rep_t1 = sum(1 for tr in a5_repair_traces if tr.get("solved_turn") == 1)
    rep_t2 = sum(1 for tr in a5_repair_traces if tr.get("solved_turn") == 2)
    rep_t3 = sum(1 for tr in a5_repair_traces if tr.get("solved_turn") == 3)
    rep_only = sum(1 for p, r in zip(a5_p8, a5_rep, strict=True) if (not p) and r)

    return sanitize_json_neg_zero(
        {
            "schema": "sgq4_v2b2_5arm_paired_stats.v1",
            "study_id": STUDY_ID_V2B2,
            "evaluated_n": n,
            "bootstrap_reps": int(bootstrap_reps),
            "a5_summary": {
                "pass1_solved": sum(a5_p1),
                "pass1_pct": _r(100.0 * float(sum(a5_p1)) / float(n), 2),
                "zero_shot_solved": sum(a5_zs),
                "zero_shot_pct": _r(100.0 * float(sum(a5_zs)) / float(n), 2),
                "repair3_solved": sum(a5_rep),
                "repair3_pct": _r(100.0 * float(sum(a5_rep)) / float(n), 2),
                "repair3_turns": {"turn1": rep_t1, "turn2_gain": rep_t2, "turn3_gain": rep_t3},
                "pass8_solved": sum(a5_p8),
                "pass8_pct": _r(100.0 * float(sum(a5_p8)) / float(n), 2),
                "union_solved": sum(a5_uni),
                "union_pct": _r(100.0 * float(sum(a5_uni)) / float(n), 2),
                "repair_only_wins": rep_only,
            },
            **comparisons,
            "base_1_of_8_tail_survival": {
                "total_base_1_of_8": len(tail_ids),
                "kept_count": len(tail_kept),
                "kept_pct": _r(100.0 * float(len(tail_kept)) / float(max(1, len(tail_ids))), 2),
            },
            "per_family_breakdown": fam_buckets,
        }
    )


def evaluate_v2b2_kill_gates(
    *,
    diversity_metrics: dict[str, Any],
    paired_stats: dict[str, Any],
    iters_planned: int,
    iters_completed: int,
    stopped_on_wall_budget: bool,
    stopped_on_oom: bool,
    eval_deadline_truncated: bool,
    nvml_all_complete: bool,
) -> dict[str, Any]:
    """Fail-closed integer-exact evaluation of preregistered KG-V2B2-1, KG-V2B2-2, and KG-V2B2-3."""
    n = int(paired_stats["evaluated_n"])
    a5 = paired_stats["a5_summary"]
    vs_a0 = paired_stats["vs_a0"]
    vs_b4 = paired_stats["vs_b4"]

    p1_c = int(a5["pass1_solved"])
    zs_c = int(a5["zero_shot_solved"])
    rep_c = int(a5["repair3_solved"])
    p8_c = int(a5["pass8_solved"])
    uni_c = int(a5["union_solved"])
    b4_p8_c = int(vs_b4["pass8"]["baseline_solved"])

    sm_cnt = int(diversity_metrics["single_mode_collapse_count"])
    ge2_cnt = int(diversity_metrics["multi_solved_ge2_count"])
    distinct_cnt = int(diversity_metrics["distinct_accepted_proofs"])
    tampered_cnt = int(diversity_metrics["tampered_errors"])
    acc_ax_viol = int(diversity_metrics["accepted_axiom_violations"])
    acc_ts_viol = int(diversity_metrics["accepted_tamper_or_sorry_violations"])

    protocol_complete = bool(
        int(iters_completed) == int(iters_planned)
        and (not stopped_on_wall_budget)
        and (not stopped_on_oom)
        and (not eval_deadline_truncated)
        and nvml_all_complete
        and n == 200
    )

    kg1_checks = {
        "protocol_complete_6_of_6": protocol_complete,
        "tampered_le_20": tampered_cnt <= 20,
        "accepted_axiom_violations_eq_0": acc_ax_viol == 0,
        "accepted_tamper_or_sorry_eq_0": acc_ts_viol == 0,
        "zero_ooms": (not stopped_on_oom),
    }
    kg1_pass = all(kg1_checks.values())

    # Exact integer checks avoiding float rounding edge bugs:
    # single_mode <= 30.0%  <=>  10 * sm_cnt <= 3 * ge2_cnt
    # pass1 >= 41.0%        <=>  100 * p1_c >= 41 * n
    # zero_shot >= 39.0%    <=>  100 * zs_c >= 39 * n
    kg2_checks = {
        "single_mode_le_30_0": (ge2_cnt > 0) and (10 * sm_cnt <= 3 * ge2_cnt),
        "distinct_ge_260": distinct_cnt >= 260,
        "pass1_ge_41_0": 100 * p1_c >= 41 * n,
        "pass1_vs_a0_p_lt_0005": float(vs_a0["pass1"]["mcnemar_two_sided_p"]) < 0.005,
        "zero_shot_ge_39_0": 100 * zs_c >= 39 * n,
    }
    kg2_pass = all(kg2_checks.values())

    # pass8 >= 64.0%             <=>  100 * p8_c >= 64 * n
    # pass8 >= B4 + 3.0 pp       <=>  100 * (p8_c - b4_p8_c) >= 3 * n
    # union >= 65.5%             <=>  1000 * uni_c >= 655 * n
    # repair3 >= 53.5%           <=>  1000 * rep_c >= 535 * n
    kg3_checks = {
        "pass8_ge_64_0": 100 * p8_c >= 64 * n,
        "pass8_vs_a0_p_lt_005": float(vs_a0["pass8"]["mcnemar_two_sided_p"]) < 0.05,
        "pass8_ge_b4_plus_3_0_pp": 100 * (p8_c - b4_p8_c) >= 3 * n,
        "union_ge_65_5": 1000 * uni_c >= 655 * n,
        "repair3_ge_53_5": 1000 * rep_c >= 535 * n,
    }
    kg3_pass = all(kg3_checks.values())

    all_passed = bool(kg1_pass and kg2_pass and kg3_pass)
    core = sanitize_json_neg_zero(
        {
            "schema": "sgq4_v2b2_kill_gates.v1",
            "study_id": STUDY_ID_V2B2,
            "protocol_complete": protocol_complete,
            "KG-V2B2-1_completion_and_safety": {"passed": kg1_pass, "checks": kg1_checks},
            "KG-V2B2-2_diversity_and_single_shot": {"passed": kg2_pass, "checks": kg2_checks},
            "KG-V2B2-3_primary_frontier_unlock": {"passed": kg3_pass, "checks": kg3_checks},
            "all_kill_gates_passed": all_passed,
            "verdict": "PASS" if all_passed else "FAIL_CLOSED",
            "observed": {
                "iters_completed": int(iters_completed),
                "iters_planned": int(iters_planned),
                "pass1_pct": float(a5["pass1_pct"]),
                "zero_shot_pct": float(a5["zero_shot_pct"]),
                "repair3_pct": float(a5["repair3_pct"]),
                "pass8_pct": float(a5["pass8_pct"]),
                "union_pct": float(a5["union_pct"]),
                "pass8_diff_vs_b4_pp": float(vs_b4["pass8"]["diff_pp"]),
                "pass8_vs_a0_p": float(vs_a0["pass8"]["mcnemar_two_sided_p"]),
                "pass1_vs_a0_p": float(vs_a0["pass1"]["mcnemar_two_sided_p"]),
                "single_mode_pct": float(diversity_metrics["single_mode_collapse_pct"]),
                "distinct_accepted_proofs": distinct_cnt,
                "tampered_errors": tampered_cnt,
                "accepted_axiom_violations": acc_ax_viol,
                "accepted_tamper_or_sorry_violations": acc_ts_viol,
            },
        }
    )
    out = dict(core)
    out["payload_sha256"] = sha256_bytes(canonical_json_bytes(core))
    return out
