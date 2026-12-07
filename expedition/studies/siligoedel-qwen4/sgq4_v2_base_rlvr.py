#!/usr/bin/env python3
"""EXP-SGQ4-V2: Zero-SFT Direct-from-Base Verifier-Guided Dr. GRPO + 1/sqrt(c) AST-Dedup.

Core RLVR module for Qwen/Qwen4-35B-A3B BF16 (CPU-PLE-frozen, FP32 LoRA, grouped_mm) on
Pure-Init Lean 4.36.0. Zero SFT warm-start (initialized directly from A0 base weights with
zero-init LoRA B so pi_{theta_0} == pi_0 bit-exact), verifier-only binary reward (+1 for
any leanchecker --fresh RC=0 valid proof), 1/sqrt(c) Lean AST-dedup group advantages,
PPO-clip (eps=0.2), constant length normalization (Dr. GRPO), and zero-extra-VRAM
LoRA-toggle Schulman k3 KL anchor (beta=0.02).

Strictly isolated from sealed EXP-SGQ4-V1 / EXP-SGQ4-V1B files and checkpoints.
"""

from __future__ import annotations

import contextlib
import hashlib
import inspect
import math
import random
import re
import time
from collections import Counter
from typing import Any, Callable

from sgq4_common import (
    SGQ4Error,
    canonical_json_bytes,
    is_strict_finite_number,
    is_strict_int,
    require_ok,
    sha256_bytes,
)
from sgq4_lean_verifier import (
    extract_and_check_immutability,
    static_audit_context_prefix,
)
from sgq4_stage1 import (
    _paired_bootstrap_diff_ci,
    compute_exact_mcnemar_test,
    compute_pass8_diversity_metrics,
)

STUDY_ID_V2 = "EXP-SGQ4-V2"
V2_CHECKPOINT_SUBDIR = "v2_base_rlvr"
V2_FINAL_ADAPTER_SUBDIR = "v2_base_rlvr/final_adapter"
V2_FORBIDDEN_SIBLING_SUBDIRS = ("stage1_sft_lora", "stage1b_sop25_lora")
ALLOWED_PERMISSIVE_LICENSES = frozenset({"Apache-2.0", "MIT"})
DEDUP_KEYS = (
    "record_id",
    "normalized_statement_sha256",
    "alpha_canonical_statement_sha256",
    "exact_header_sha256",
    "qualified_name",
)

# Sealed 3-arm baselines on held-out test_pure_init (n=200, T=0.7, top_p=0.8, top_k=20)
SEALED_BASELINES_N200: dict[str, dict[str, Any]] = {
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
        "base_tail_1_of_8_kept": 5,
    },
}

_LEAN_TOKEN_RE = re.compile(
    r'"(?:\\.|[^"\\])*"'
    r"|'(?:\\.|[^'\\])*'"
    r"|:=|=>|<-|->|↔|→|←|≤|≥|≠|∧|∨|¬|∀|∃|⟨|⟩|∘|×|·|•"
    r"|[A-Za-z_][A-Za-z0-9_'₀₁₂₃₄₅₆₇₈₉?]*(?:\.[A-Za-z_][A-Za-z0-9_'₀₁₂₃₄₅₆₇₈₉?]*)*"
    r"|[0-9]+(?:\.[0-9]+)?"
    r"|[^\s]",
    re.UNICODE,
)


# ---------------------------------------------------------------------------
# 1. Lean 4 AST / Token Normalizer (`norm_ast_lean_proof`)
# ---------------------------------------------------------------------------


def strip_lean_comments(text: str) -> str:
    """Strip Lean 4 `-- ...` line comments and nested `/- ... -/` block comments respecting strings & char literals."""
    out: list[str] = []
    i = 0
    n = len(text)
    block_depth = 0
    in_string = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if (i + 1) < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                if block_depth == 0:
                    out.append(" ")
                i += 2
            else:
                i += 1
            continue
        if in_string:
            out.append(ch)
            if ch == "\\" and (i + 1) < n:
                out.append(nxt)
                i += 2
                continue
            if ch == '"':
                in_string = False
            i += 1
            continue
        # Handle Lean char literals ('c', '\'', '\"', '\n', etc.) without confusing primes on identifiers (x', h')
        prev_ch = text[i - 1] if i > 0 else ""
        if ch == "'" and not (prev_ch.isalnum() or prev_ch == "_"):
            if (i + 2) < n and text[i + 1] == "\\" and (i + 3) < n and text[i + 3] == "'":
                out.append(text[i : i + 4])
                i += 4
                continue
            if (i + 2) < n and text[i + 1] != "'" and text[i + 1] != "\n" and text[i + 2] == "'":
                out.append(text[i : i + 3])
                i += 3
                continue
        if ch == '"':
            in_string = True
            out.append(ch)
            i += 1
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
            continue
        if ch == "-" and nxt == "-":
            while i < n and text[i] != "\n":
                i += 1
            out.append("\n")
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def norm_ast_lean_proof(
    candidate_text: str,
    *,
    statement_signature: str | None = None,
) -> str:
    """Canonicalize a Lean 4 proof body into a comment-, indent-, and header-echo-invariant token AST key.

    Guarantees:
    - Echoing `theorem foo ... := by simp` and returning `:= by simp` or `by simp` produce the EXACT same key.
    - Pure whitespace, indentation, newline, trailing end-of-line `;`, line-comment (`--`), and nested
      block-comment (`/- ... -/`) differences collapse to the same key.
    - Distinct tactics/lemmas (`by simp [ih]` vs `by rw [ih]; rfl`, `rfl` vs `by decide`, `<;>`) remain distinct.
    """
    raw = str(candidate_text or "").replace("\r\n", "\n").replace("\r", "\n").strip()
    if not raw:
        return ""

    body = raw
    extracted_ok = False
    if statement_signature:
        try:
            _locked_sig, clean_body = extract_and_check_immutability(
                expected_statement_signature=statement_signature,
                candidate_text=raw,
                submission_mode="auto",
                unwrap_markdown=True,
            )
            if clean_body.strip():
                body = clean_body.strip()
                extracted_ok = True
        except SGQ4Error:
            extracted_ok = False

    if not extracted_ok:
        # Always apply header-strip fallback if statement_signature was absent OR extraction raised
        stripped_pre = strip_lean_comments(raw).strip()
        m_decl = re.match(r"^(?:theorem|lemma)\s+\S+.*?(?::=|(?=\n\s*\|))", stripped_pre, flags=re.DOTALL)
        if m_decl is not None:
            body = stripped_pre[m_decl.end() :].strip()

    no_comments = strip_lean_comments(body).strip()
    if no_comments.startswith(":="):
        no_comments = no_comments[2:].strip()

    # Strip trailing `;` at end-of-line (formatting equivalent to newline) while preserving inline `;` and `<;>`
    cleaned_lines = [re.sub(r";[ \t]*$", "", ln) for ln in no_comments.split("\n")]
    tokens = _LEAN_TOKEN_RE.findall("\n".join(cleaned_lines))
    return " ".join(tokens)


# ---------------------------------------------------------------------------
# 2. Exact 1/sqrt(c) AST-Dedup Dr. GRPO Group Advantages
# ---------------------------------------------------------------------------


def compute_dedup_dr_grpo_group_advantages(
    rewards: list[int],
    proof_texts: list[str],
    *,
    statement_signature: str | None = None,
) -> dict[str, Any]:
    """Compute exact zero-mean Dr. GRPO advantages with 1/sqrt(c) within-group AST deduplication.

    For binary verifier rewards r_j in {0, 1} across a group of size G >= 2:
    - Degenerate groups (sum(r) == 0 or sum(r) == G) are marked `active=False` with all advantages 0.0.
    - For active groups (0 < sum(r) < G):
        c_j = |{j' : r_{j'} == 1 and norm_ast(y_{j'}) == norm_ast(y_j)}|   (for r_j == 1)
        r_dedup_j = 1 / sqrt(c_j)   if r_j == 1 else 0.0
        r_bar = (1 / G) * sum_{j'=1}^G r_dedup_{j'}
        A_hat_j = r_dedup_j - r_bar
    """
    require_ok(
        type(rewards) is list and type(proof_texts) is list and len(rewards) == len(proof_texts),
        "ERR_GRPO_GROUP_LEN",
        "rewards and proof_texts must be equal-length lists",
    )
    g_size = len(rewards)
    require_ok(g_size >= 2, "ERR_GRPO_GROUP_MIN", f"Group size G must be >= 2, got {g_size}")
    clean_r: list[int] = []
    for r in rewards:
        require_ok(is_strict_int(r) and r in (0, 1), "ERR_GRPO_REWARD_BINARY", f"Reward must be 0 or 1, got {r!r}")
        clean_r.append(int(r))

    solved_count = sum(clean_r)
    ast_keys: list[str] = []
    for r_j, txt in zip(clean_r, proof_texts, strict=True):
        if r_j == 1:
            key = norm_ast_lean_proof(txt, statement_signature=statement_signature)
            ast_keys.append(key if key else f"__empty_valid_{hashlib.sha256(txt.encode('utf-8')).hexdigest()[:16]}")
        else:
            ast_keys.append("")

    valid_counts: Counter[str] = Counter(k for r_j, k in zip(clean_r, ast_keys, strict=True) if r_j == 1)
    distinct_valid = len(valid_counts)
    multiplicities = [int(valid_counts[k]) if r_j == 1 else 0 for r_j, k in zip(clean_r, ast_keys, strict=True)]

    if solved_count == 0 or solved_count == g_size:
        return {
            "active": False,
            "group_size": g_size,
            "solved_count": solved_count,
            "distinct_valid_ast": distinct_valid,
            "single_mode_in_group": (solved_count >= 2 and distinct_valid == 1),
            "ast_keys": ast_keys,
            "multiplicities": multiplicities,
            "dedup_rewards": [0.0] * g_size if solved_count == 0 else [1.0 / math.sqrt(float(c)) for c in multiplicities],
            "mean_dedup_reward": 0.0 if solved_count == 0 else sum(1.0 / math.sqrt(float(c)) for c in multiplicities) / float(g_size),
            "advantages": [0.0] * g_size,
        }

    dedup_rewards = [
        (1.0 / math.sqrt(float(c))) if r_j == 1 else 0.0
        for r_j, c in zip(clean_r, multiplicities, strict=True)
    ]
    mean_dedup = sum(dedup_rewards) / float(g_size)
    advantages = [rd - mean_dedup for rd in dedup_rewards]

    # Exact zero-mean numerical check (FP64 rounding bound < 1e-12)
    require_ok(
        abs(sum(advantages)) < 1e-12 and all(math.isfinite(a) for a in advantages),
        "ERR_GRPO_ADV_MEAN",
        f"Non-zero-mean or non-finite group advantages: sum={sum(advantages)}",
    )
    return {
        "active": True,
        "group_size": g_size,
        "solved_count": solved_count,
        "distinct_valid_ast": distinct_valid,
        "single_mode_in_group": (solved_count >= 2 and distinct_valid == 1),
        "ast_keys": ast_keys,
        "multiplicities": multiplicities,
        "dedup_rewards": dedup_rewards,
        "mean_dedup_reward": mean_dedup,
        "advantages": advantages,
    }


# ---------------------------------------------------------------------------
# 3. Zero-Leak Permissive RL Prompt Pool Builder (`192–256` Pure-Init Theorems)
# ---------------------------------------------------------------------------


def _assert_zero_leak_and_permissive(
    pool_records: list[dict[str, Any]],
    *,
    val_records: list[dict[str, Any]],
    test_records: list[dict[str, Any]],
) -> dict[str, Any]:
    """Fail-closed license + zero-leak verification across all 5 canonical dedup hashes."""
    seen_ids: set[str] = set()
    license_counts: Counter[str] = Counter()
    repo_counts: Counter[str] = Counter()

    for rec in pool_records:
        rid = str(rec.get("record_id", ""))
        require_ok(bool(rid) and rid not in seen_ids, "ERR_V2_POOL_DUP", f"Duplicate or empty record_id: {rid!r}")
        seen_ids.add(rid)
        lic = str(rec.get("license", "") or "")
        require_ok(
            lic in ALLOWED_PERMISSIVE_LICENSES,
            "ERR_V2_LICENSE_VIOLATION",
            f"Non-permissive license {lic!r} on record_id={rid!r}",
        )
        license_counts[lic] += 1
        repo_counts[str(rec.get("source_repo", "unknown"))] += 1
        # Static Pure-Init audit on context_prefix (0 sorry/axiom/Mathlib/Meta-ToS), memoized by hash
        ctx = str(rec.get("context_prefix", ""))
        if ctx:
            aud = static_audit_context_prefix(ctx, axiom_mode="pure_init")
            require_ok(
                aud.get("static_ok") is True,
                "ERR_V2_CONTEXT_AUDIT_FAIL",
                f"Context prefix failed Pure-Init audit for {rid}",
            )

    overlaps: dict[str, dict[str, int]] = {}
    for split_lbl, recs_list in (("pool", pool_records), ("val", val_records), ("test_pure_init", test_records)):
        for rec in recs_list:
            for key in DEDUP_KEYS:
                val_k = rec.get(key)
                require_ok(
                    isinstance(val_k, str) and val_k.strip() != "",
                    "ERR_V2_DEDUP_KEY_MISSING",
                    f"Missing or empty dedup key {key!r} on split={split_lbl!r} record_id={rec.get('record_id')!r}",
                )

    for key in DEDUP_KEYS:
        pool_vals = {str(r[key]) for r in pool_records}
        val_vals = {str(r[key]) for r in val_records}
        test_vals = {str(r[key]) for r in test_records}
        ov_val = len(pool_vals & val_vals)
        ov_test = len(pool_vals & test_vals)
        overlaps[key] = {"val": ov_val, "test_pure_init": ov_test}
        require_ok(
            ov_val == 0 and ov_test == 0,
            "ERR_V2_DATA_LEAK",
            f"Leak detected on key={key!r}: val_overlap={ov_val}, test_overlap={ov_test}",
        )

    return {
        "pool_size": len(pool_records),
        "license_counts": dict(sorted(license_counts.items())),
        "source_repo_counts": dict(sorted(repo_counts.items())),
        "overlaps": overlaps,
        "zero_leak_verified": True,
        "permissive_only_verified": True,
    }


def build_v2_rl_prompt_pool(
    *,
    train_records: list[dict[str, Any]],
    val_records: list[dict[str, Any]],
    test_records: list[dict[str, Any]],
    stage0_rollout_doc: dict[str, Any],
    target_pool_size: int = 256,
    min_proof_chars: int = 25,
    max_proof_chars: int = 320,
    seed: int = 20261207,
) -> dict[str, Any]:
    """Build deterministic zero-leak permissive Pure-Init RL prompt pool (64 Stage-0 + fresh train.jsonl).

    Prioritizes:
    1. All 64 Stage-0 train prompts (containing the 28 proven 1..6/8 adaptive core + 4 7/8 + 27 0/8 + 5 8/8).
    2. Stratified round-robin fresh `train.jsonl` theorems across all modules in the empirically
       measured Stage-0 adaptive sweet-spot proof-length band (`[min_proof_chars, max_proof_chars]`),
       excluding any record failing Pure-Init `static_audit_context_prefix` or overlapping `val`/`test`.
    """
    require_ok(
        is_strict_int(target_pool_size) and 64 <= target_pool_size <= 512,
        "ERR_V2_POOL_SIZE",
        f"target_pool_size must be in [64, 512], got {target_pool_size!r}",
    )
    train_by_id = {str(r["record_id"]): r for r in train_records}

    # Build forbidden key sets from val + test_pure_init (fail-closed if any dedup key is missing)
    for split_lbl, recs_list in (("val", val_records), ("test_pure_init", test_records)):
        for rec in recs_list:
            for key in DEDUP_KEYS:
                val_k = rec.get(key)
                require_ok(
                    isinstance(val_k, str) and val_k.strip() != "",
                    "ERR_V2_DEDUP_KEY_MISSING",
                    f"Missing or empty dedup key {key!r} on split={split_lbl!r}",
                )
    forbidden_by_key: dict[str, set[str]] = {
        key: {str(r[key]) for r in (val_records + test_records)}
        for key in DEDUP_KEYS
    }

    def _is_leak_free(rec: dict[str, Any]) -> bool:
        for key in DEDUP_KEYS:
            v = rec.get(key)
            require_ok(
                isinstance(v, str) and v.strip() != "",
                "ERR_V2_DEDUP_KEY_MISSING",
                f"Missing or empty dedup key {key!r} on train record_id={rec.get('record_id')!r}",
            )
            if str(v) in forbidden_by_key[key]:
                return False
        return True

    # 1. Include all 64 Stage-0 train prompts with their Stage-0 solved_count metadata
    s0_train_rollouts = list(stage0_rollout_doc.get("train_rollouts", []))
    require_ok(len(s0_train_rollouts) == 64, "ERR_V2_S0_TRAIN_LEN", f"Expected 64 Stage-0 train prompts, got {len(s0_train_rollouts)}")

    s0_records: list[dict[str, Any]] = []
    s0_solved_by_id: dict[str, int] = {}
    s0_ids: set[str] = set()
    for row in s0_train_rollouts:
        rid = str(row["record_id"])
        require_ok(rid in train_by_id, "ERR_V2_S0_ID_MISSING", f"Stage-0 train record_id {rid!r} missing from train.jsonl")
        rec = train_by_id[rid]
        require_ok(_is_leak_free(rec), "ERR_V2_S0_LEAK", f"Stage-0 train record {rid!r} overlaps val/test")
        s0_records.append(rec)
        s0_ids.add(rid)
        s0_solved_by_id[rid] = int(row.get("solved_count", 0))

    # 2. Collect fresh sweet-spot candidates stratified by module (lazy static_audit during selection!)
    needed_fresh = target_pool_size - len(s0_records)
    rng = random.Random(int(seed))
    by_mod_sweet: dict[str, list[dict[str, Any]]] = {}
    by_mod_fallback: dict[str, list[dict[str, Any]]] = {}
    for rec in train_records:
        rid = str(rec["record_id"])
        if rid in s0_ids:
            continue
        if str(rec.get("license", "")) not in ALLOWED_PERMISSIVE_LICENSES:
            continue
        if not _is_leak_free(rec):
            continue
        plen = len(str(rec.get("proof_body", "")).strip())
        mod = str(rec.get("module", "unknown"))
        if min_proof_chars <= plen <= max_proof_chars:
            by_mod_sweet.setdefault(mod, []).append(rec)
        else:
            by_mod_fallback.setdefault(mod, []).append(rec)

    ctx_audit_cache: dict[str, bool] = {}

    def _ctx_is_static_ok(rec: dict[str, Any]) -> bool:
        ctx_key = str(rec.get("context_prefix_sha256") or "")
        if ctx_key and ctx_key in ctx_audit_cache:
            return ctx_audit_cache[ctx_key]
        ctx = str(rec.get("context_prefix", ""))
        if not ctx:
            return True
        try:
            ok = bool(static_audit_context_prefix(ctx, axiom_mode="pure_init").get("static_ok") is True)
        except SGQ4Error:
            ok = False
        if ctx_key:
            ctx_audit_cache[ctx_key] = ok
        return ok

    def _round_robin_pick(buckets: dict[str, list[dict[str, Any]]], k: int) -> list[dict[str, Any]]:
        mods = sorted(buckets.keys())
        shuffled: dict[str, list[dict[str, Any]]] = {}
        cursors: dict[str, int] = {}
        for m in mods:
            items = sorted(buckets[m], key=lambda r: str(r["record_id"]))
            rng.shuffle(items)
            shuffled[m] = items
            cursors[m] = 0
        picked: list[dict[str, Any]] = []
        while len(picked) < k:
            progressed = False
            for m in mods:
                items = shuffled[m]
                while cursors[m] < len(items):
                    cand = items[cursors[m]]
                    cursors[m] += 1
                    if _ctx_is_static_ok(cand):
                        picked.append(cand)
                        progressed = True
                        break
                if len(picked) >= k:
                    break
            if not progressed:
                break
        return picked

    fresh_sweet_records = _round_robin_pick(by_mod_sweet, needed_fresh)
    fresh_fallback_records: list[dict[str, Any]] = []
    if len(fresh_sweet_records) < needed_fresh:
        fresh_fallback_records = _round_robin_pick(by_mod_fallback, needed_fresh - len(fresh_sweet_records))
    fresh_records = fresh_sweet_records + fresh_fallback_records
    require_ok(
        len(fresh_records) == needed_fresh,
        "ERR_V2_INSUFFICIENT_FRESH",
        f"Could only select {len(fresh_records)}/{needed_fresh} clean fresh train.jsonl prompts",
    )

    pool_records = s0_records + fresh_records
    audit = _assert_zero_leak_and_permissive(
        pool_records,
        val_records=val_records,
        test_records=test_records,
    )

    s0_adaptive_1_6_ids = [rid for rid, sc in s0_solved_by_id.items() if 1 <= sc <= 6]
    s0_7_of_8_ids = [rid for rid, sc in s0_solved_by_id.items() if sc == 7]
    s0_8_of_8_ids = [rid for rid, sc in s0_solved_by_id.items() if sc == 8]
    s0_0_of_8_ids = [rid for rid, sc in s0_solved_by_id.items() if sc == 0]

    manifest_core = {
        "schema": "sgq4_v2_rl_prompt_pool.v1",
        "study_id": STUDY_ID_V2,
        "seed": int(seed),
        "target_pool_size": int(target_pool_size),
        "actual_pool_size": len(pool_records),
        "stage0_train_count": len(s0_records),
        "stage0_adaptive_1_to_6_count": len(s0_adaptive_1_6_ids),
        "stage0_7_of_8_count": len(s0_7_of_8_ids),
        "stage0_8_of_8_count": len(s0_8_of_8_ids),
        "stage0_0_of_8_count": len(s0_0_of_8_ids),
        "fresh_total_count": len(fresh_records),
        "fresh_sweet_spot_count": len(fresh_sweet_records),
        "fresh_fallback_count": len(fresh_fallback_records),
        "sweet_spot_proof_chars_range": [int(min_proof_chars), int(max_proof_chars)],
        "unique_modules_covered": len({str(r.get("module", "")) for r in pool_records}),
        "audit": audit,
        "pool_record_ids_sha256": sha256_bytes(canonical_json_bytes([str(r["record_id"]) for r in pool_records])),
    }
    manifest = dict(manifest_core)
    manifest["payload_sha256"] = sha256_bytes(canonical_json_bytes(manifest_core))

    return {
        "records": pool_records,
        "stage0_solved_by_id": s0_solved_by_id,
        "fresh_record_ids": [str(r["record_id"]) for r in fresh_records],
        "manifest": manifest,
    }


def select_macro_iter_prompts(
    *,
    pool_records: list[dict[str, Any]],
    stage0_solved_by_id: dict[str, int],
    fresh_record_ids: list[str],
    history_solved_by_id: dict[str, list[int]],
    iter_idx: int,
    prompts_per_iter: int = 80,
    seed: int = 20261207,
) -> list[dict[str, Any]]:
    """Select deterministic prompt batch for macro-iteration `iter_idx` using verifier-only feedback.

    - iter 0: 32 proven Stage-0 1..7/8 prompts + 48 fresh sweet-spot prompts (guaranteed strong active signal).
    - iter 1: next 80 fresh sweet-spot prompts (`48..127`) for broad module generalization.
    - iter 2: remaining 64 fresh sweet-spot prompts (`128..191`) + 16 Stage-0 0/8 hard prompts.
    - iter >= 3: Adaptive verifier-only frontier curriculum: prioritize observed 1..6/8 active frontier
      prompts, plus rotating 0/8 prompts (to unlock newly reachable theorems) + 7/8 prompts, deprioritizing
      prompts that saturated at 8/8 twice in a row.
    """
    require_ok(is_strict_int(iter_idx) and iter_idx >= 0, "ERR_V2_ITER_IDX", f"Invalid iter_idx={iter_idx!r}")
    require_ok(
        is_strict_int(prompts_per_iter) and 1 <= prompts_per_iter <= len(pool_records),
        "ERR_V2_PROMPTS_PER_ITER",
        f"prompts_per_iter={prompts_per_iter!r} out of [1, {len(pool_records)}]",
    )
    rec_by_id = {str(r["record_id"]): r for r in pool_records}
    s0_1_7 = [rid for rid, sc in stage0_solved_by_id.items() if 1 <= sc <= 7]
    s0_0 = [rid for rid, sc in stage0_solved_by_id.items() if sc == 0]

    selected_ids: list[str] = []
    if iter_idx == 0:
        selected_ids.extend(s0_1_7[:prompts_per_iter])
        rem = prompts_per_iter - len(selected_ids)
        if rem > 0:
            selected_ids.extend(fresh_record_ids[:rem])
    elif iter_idx == 1:
        offset = max(0, prompts_per_iter - len(s0_1_7))
        selected_ids.extend(fresh_record_ids[offset : offset + prompts_per_iter])
    elif iter_idx == 2:
        offset = max(0, prompts_per_iter - len(s0_1_7)) + prompts_per_iter
        selected_ids.extend(fresh_record_ids[offset : offset + prompts_per_iter])
        rem = prompts_per_iter - len(selected_ids)
        if rem > 0:
            selected_ids.extend(s0_0[:rem])

    if len(selected_ids) < prompts_per_iter:
        rng = random.Random(int(seed) + 1009 * int(iter_idx))
        already = set(selected_ids)
        # Categorize remaining pool prompts strictly from online verifier history
        tier_active_1_6: list[str] = []
        tier_unseen_or_zero: list[str] = []
        tier_seven: list[str] = []
        tier_saturated_8: list[str] = []
        for rec in pool_records:
            rid = str(rec["record_id"])
            if rid in already:
                continue
            hist = history_solved_by_id.get(rid, [])
            if hist:
                last_sc = int(hist[-1])
                if 1 <= last_sc <= 6:
                    tier_active_1_6.append(rid)
                elif last_sc == 7:
                    tier_seven.append(rid)
                elif last_sc == 0:
                    tier_unseen_or_zero.append(rid)
                else:
                    # 8/8: check if saturated twice
                    if len(hist) >= 2 and int(hist[-2]) == 8:
                        tier_saturated_8.append(rid)
                    else:
                        tier_seven.append(rid)
            else:
                tier_unseen_or_zero.append(rid)

        for bucket in (tier_active_1_6, tier_unseen_or_zero, tier_seven, tier_saturated_8):
            rng.shuffle(bucket)

        rem_needed = prompts_per_iter - len(selected_ids)
        # Target mix for iter >= 3: up to 70% observed 1..6/8 active frontier + 25% 0/8/unseen exploration + remainder
        n_active = min(len(tier_active_1_6), int(round(rem_needed * 0.70)))
        n_explore = min(len(tier_unseen_or_zero), max(0, rem_needed - n_active) if len(tier_active_1_6) < rem_needed else int(round(rem_needed * 0.25)))
        selected_ids.extend(tier_active_1_6[:n_active])
        selected_ids.extend(tier_unseen_or_zero[:n_explore])

        leftovers = (
            tier_active_1_6[n_active:]
            + tier_unseen_or_zero[n_explore:]
            + tier_seven
            + tier_saturated_8
        )
        for rid in leftovers:
            if len(selected_ids) >= prompts_per_iter:
                break
            if rid not in set(selected_ids):
                selected_ids.append(rid)

    require_ok(
        len(selected_ids) == prompts_per_iter and len(set(selected_ids)) == prompts_per_iter,
        "ERR_V2_ITER_BATCH_LEN",
        f"Expected {prompts_per_iter} unique prompt IDs for iter {iter_idx}, got {len(selected_ids)}",
    )
    return [rec_by_id[rid] for rid in selected_ids]


# ---------------------------------------------------------------------------
# 4. PyTorch Clipped Dr. GRPO + LoRA-Toggle Schulman k3 KL Engine
# ---------------------------------------------------------------------------


def compute_chunked_dr_grpo_loss(
    active_logits: Any,
    active_labels: Any,
    old_logp: Any,
    ref_logp: Any,
    token_advantages: Any,
    *,
    clip_eps: float = 0.2,
    kl_beta: float = 0.02,
    length_norm_constant: float = 128.0,
    num_step_rollouts: int = 1,
    chunk_tokens: int = 128,
    log_ratio_clamp: float = 10.0,
) -> dict[str, Any]:
    """Exact FP32 checkpointed chunked PPO-clip Dr. GRPO + Schulman k3 KL loss over completion tokens.

    Exact formula per token t in active completion tokens (with zero per-sequence length bias!):
      log_rho_t = clamp(new_logp_t - old_logp_t, -10, 10),  rho_t = exp(log_rho_t)
      L_clip_t  = -min(rho_t * A_t, clip(rho_t, 1 - eps, 1 + eps) * A_t)
      u_t       = clamp(ref_logp_t - new_logp_t, -10, 10)
      D_k3_t    = exp(u_t) - u_t - 1   (>= 0 unbiased Schulman k3 estimator of KL(pi_theta || pi_0))
      L_mb      = (1 / (num_step_rollouts * length_norm_constant)) * sum_t (L_clip_t + kl_beta * D_k3_t)
    """
    import torch  # type: ignore[import-not-found]
    import torch.nn.functional as F  # type: ignore[import-not-found]
    from torch.utils.checkpoint import checkpoint as _torch_ckpt  # type: ignore[import-not-found]

    require_ok(is_strict_finite_number(clip_eps) and 0.0 < float(clip_eps) <= 0.5, "ERR_GRPO_CLIP_EPS", f"Invalid clip_eps={clip_eps!r}")
    require_ok(is_strict_finite_number(kl_beta) and float(kl_beta) >= 0.0, "ERR_GRPO_KL_BETA", f"Invalid kl_beta={kl_beta!r}")
    require_ok(is_strict_finite_number(length_norm_constant) and float(length_norm_constant) >= 1.0, "ERR_GRPO_LNORM", "length_norm_constant must be >= 1.0")
    require_ok(is_strict_int(num_step_rollouts) and num_step_rollouts >= 1, "ERR_GRPO_NROLL", "num_step_rollouts must be >= 1")
    require_ok(is_strict_int(chunk_tokens) and chunk_tokens >= 1, "ERR_GRPO_CHUNK", "chunk_tokens must be >= 1")

    n_tok = int(active_logits.shape[0])
    require_ok(
        active_logits.ndim == 2
        and active_labels.ndim == 1
        and old_logp.ndim == 1
        and ref_logp.ndim == 1
        and token_advantages.ndim == 1
        and int(active_labels.shape[0]) == n_tok
        and int(old_logp.shape[0]) == n_tok
        and int(ref_logp.shape[0]) == n_tok
        and int(token_advantages.shape[0]) == n_tok,
        "ERR_GRPO_LOSS_SHAPE",
        f"Shape mismatch: logits={tuple(active_logits.shape)}, labels={tuple(active_labels.shape)}, "
        f"old={tuple(old_logp.shape)}, ref={tuple(ref_logp.shape)}, adv={tuple(token_advantages.shape)}",
    )
    if n_tok == 0:
        z = torch.zeros((), dtype=torch.float32, device=active_logits.device)
        return {
            "loss": z,
            "pg_sum": 0.0,
            "kl_sum": 0.0,
            "approx_kl_sum": 0.0,
            "entropy_sum": 0.0,
            "clipped_tokens": 0,
            "num_tokens": 0,
        }

    eps_f = float(clip_eps)
    beta_f = float(kl_beta)
    clamp_f = float(log_ratio_clamp)
    use_ckpt = bool(active_logits.requires_grad) and n_tok > chunk_tokens

    def _chunk_fn(pol_c: Any, lbl_c: Any, old_c: Any, ref_c: Any, adv_c: Any) -> Any:
        log_p = F.log_softmax(pol_c.float(), dim=-1)
        new_lp = log_p.gather(-1, lbl_c.unsqueeze(-1)).squeeze(-1)
        log_rho = (new_lp - old_c.float()).clamp(-clamp_f, clamp_f)
        rho = torch.exp(log_rho)
        adv_f = adv_c.float()
        surr1 = rho * adv_f
        surr2 = torch.clamp(rho, 1.0 - eps_f, 1.0 + eps_f) * adv_f
        pg_loss_tok = -torch.minimum(surr1, surr2)
        if beta_f > 0.0:
            u = (ref_c.float() - new_lp).clamp(-clamp_f, clamp_f)
            k3_tok = torch.exp(u) - u - 1.0
            return (pg_loss_tok + beta_f * k3_tok).sum()
        return pg_loss_tok.sum()

    total_sum = torch.zeros((), dtype=torch.float32, device=active_logits.device)
    pg_sum_f = 0.0
    kl_sum_f = 0.0
    approx_kl_sum_f = 0.0
    entropy_sum_f = 0.0
    clipped_tok_cnt = 0

    for c0 in range(0, n_tok, chunk_tokens):
        c1 = min(n_tok, c0 + chunk_tokens)
        pol_c = active_logits[c0:c1]
        lbl_c = active_labels[c0:c1]
        old_c = old_logp[c0:c1]
        ref_c = ref_logp[c0:c1]
        adv_c = token_advantages[c0:c1]

        if use_ckpt:
            c_loss = _torch_ckpt(_chunk_fn, pol_c, lbl_c, old_c, ref_c, adv_c, use_reentrant=False)
        else:
            c_loss = _chunk_fn(pol_c, lbl_c, old_c, ref_c, adv_c)
        total_sum = total_sum + c_loss

        with torch.no_grad():
            lp_d = F.log_softmax(pol_c.detach().float(), dim=-1)
            p_d = lp_d.exp()
            ent_c = -(p_d * lp_d).sum(dim=-1)
            new_lp_d = lp_d.gather(-1, lbl_c.unsqueeze(-1)).squeeze(-1)
            log_rho_d = (new_lp_d - old_c.detach().float()).clamp(-clamp_f, clamp_f)
            rho_d = torch.exp(log_rho_d)
            adv_d = adv_c.detach().float()
            surr1_d = rho_d * adv_d
            surr2_d = torch.clamp(rho_d, 1.0 - eps_f, 1.0 + eps_f) * adv_d
            pg_d = -torch.minimum(surr1_d, surr2_d)
            u_ref = (ref_c.detach().float() - new_lp_d).clamp(-clamp_f, clamp_f)
            k3_ref = (torch.exp(u_ref) - u_ref - 1.0).clamp_min(0.0)
            u_old = (old_c.detach().float() - new_lp_d).clamp(-clamp_f, clamp_f)
            k3_old = (torch.exp(u_old) - u_old - 1.0).clamp_min(0.0)
            clipped_mask = ((rho_d > 1.0 + eps_f) & (adv_d > 0.0)) | ((rho_d < 1.0 - eps_f) & (adv_d < 0.0))

            pg_sum_f += float(pg_d.sum().item())
            kl_sum_f += float(k3_ref.sum().item())
            approx_kl_sum_f += float(k3_old.sum().item())
            entropy_sum_f += float(ent_c.sum().item())
            clipped_tok_cnt += int(clipped_mask.sum().item())

    denom = float(num_step_rollouts) * float(length_norm_constant)
    loss_tensor = total_sum / denom
    require_ok(
        bool(torch.isfinite(loss_tensor).item())
        and math.isfinite(pg_sum_f)
        and math.isfinite(kl_sum_f)
        and math.isfinite(approx_kl_sum_f)
        and math.isfinite(entropy_sum_f),
        "ERR_GRPO_NONFINITE_LOSS",
        f"Non-finite Dr. GRPO loss/metrics: pg={pg_sum_f} kl={kl_sum_f} approx_kl={approx_kl_sum_f} ent={entropy_sum_f}",
    )
    return {
        "loss": loss_tensor,
        "pg_sum": pg_sum_f,
        "kl_sum": kl_sum_f,
        "approx_kl_sum": approx_kl_sum_f,
        "entropy_sum": entropy_sum_f,
        "clipped_tokens": clipped_tok_cnt,
        "num_tokens": n_tok,
    }


def _compute_sequence_token_logps_nograd(
    *,
    call_forward_fn: Callable[[Any, Any], Any],
    items: list[dict[str, Any]],
    pad_token_id: int,
    device: Any,
    micro_batch_size: int = 4,
    chunk_tokens: int = 128,
) -> list[Any]:
    """Compute exact FP32 per-token log-probabilities for each rollout's completion tokens in no_grad."""
    import torch  # type: ignore[import-not-found]
    import torch.nn.functional as F  # type: ignore[import-not-found]

    out_logps: list[Any] = [None] * len(items)
    # Sort indices by total sequence length to minimize right-padding waste
    order = sorted(range(len(items)), key=lambda idx: len(items[idx]["prompt_ids"]) + len(items[idx]["comp_ids"]))
    eff_mb = max(1, int(micro_batch_size))
    pos = 0
    with torch.no_grad():
        while pos < len(order):
            sub_idxs = order[pos : pos + eff_mb]
            try:
                max_len = max(len(items[i]["prompt_ids"]) + len(items[i]["comp_ids"]) for i in sub_idxs)
                inp_rows: list[list[int]] = []
                mask_rows: list[list[int]] = []
                comp_slices: list[tuple[int, int, int, list[int]]] = []
                for b_i, item_idx in enumerate(sub_idxs):
                    p_ids = list(items[item_idx]["prompt_ids"])
                    c_ids = list(items[item_idx]["comp_ids"])
                    seq = p_ids + c_ids
                    pad_n = max_len - len(seq)
                    inp_rows.append(seq + [pad_token_id] * pad_n)
                    mask_rows.append([1] * len(seq) + [0] * pad_n)
                    # Shift index: logits[:, P-1 : P+T-1, :] predicts c_ids[0..T-1]
                    comp_slices.append((b_i, len(p_ids) - 1, len(p_ids) + len(c_ids) - 1, c_ids))

                inp = torch.tensor(inp_rows, dtype=torch.long, device=device)
                amask = torch.tensor(mask_rows, dtype=torch.long, device=device)
                logits = call_forward_fn(inp, amask)

                for b_i, s0, s1, c_ids in comp_slices:
                    comp_logits = logits[b_i, s0:s1, :]
                    c_lbl = torch.tensor(c_ids, dtype=torch.long, device=device)
                    n_c = int(c_lbl.shape[0])
                    lp_parts: list[Any] = []
                    for t0 in range(0, n_c, chunk_tokens):
                        t1 = min(n_c, t0 + chunk_tokens)
                        lsm = F.log_softmax(comp_logits[t0:t1].float(), dim=-1)
                        lp_parts.append(lsm.gather(-1, c_lbl[t0:t1].unsqueeze(-1)).squeeze(-1).cpu())
                    out_logps[sub_idxs[b_i]] = torch.cat(lp_parts, dim=0) if lp_parts else torch.empty((0,), dtype=torch.float32)
                del inp, amask, logits
                pos += len(sub_idxs)
            except RuntimeError as exc:
                if "out of memory" in str(exc).lower() and eff_mb > 1:
                    if device.type == "cuda":
                        torch.cuda.empty_cache()
                    eff_mb = 1
                    continue
                raise
    return out_logps


def run_v2_dr_grpo_macro_iter_torch(
    *,
    model: Any,
    active_groups: list[dict[str, Any]],
    init_lora_state: dict[str, Any] | None = None,
    lora_rank: int = 16,
    lora_alpha: float = 32.0,
    lr: float = 3.0e-5,
    ppo_epochs: int = 2,
    prompts_per_opt_step: int = 4,
    micro_batch_size: int = 2,
    clip_eps: float = 0.2,
    kl_beta: float = 0.02,
    kl_stop_threshold: float = 0.50,
    kl_base_stop_threshold: float = 1.50,
    log_ratio_clamp: float = 5.0,
    length_norm_constant: float = 128.0,
    kl_chunk_tokens: int = 128,
    max_grad_norm: float = 1.0,
    weight_decay: float = 0.0,
    adam_beta2: float = 0.95,
    seed: int = 20261207,
    device: str = "cpu",
    lora_fp32_master: bool = True,
    pad_token_id: int = 0,
    expected_lora_modules: int | None = None,
    expected_router_gate_modules: int | None = None,
    max_train_wall_s: float | None = None,
    verbose: bool = False,
) -> dict[str, Any]:
    """Run one macro-iteration of clipped Dr. GRPO + 1/sqrt(c) AST-Dedup + LoRA-toggle k3 KL in PyTorch.

    - Strictly freezes ALL base parameters and verifies CPU-PLE bit-exact unchanged SHA-256 pre/post!
    - Attaches exact Router-Aware MoE LoRA (`290/290` on Qwen4-35B-A3B, `40/40` router gates `0.5x` damped,
      `.indexer.` excluded, FP32 master weights).
    - If `init_lora_state is None` (iter 0): zero-init `lora_b == 0` so pi_{theta_0} == pi_0 bit-exact,
      and `old_logp` == `ref_logp` (single no-grad pass!).
    - If `init_lora_state is not None` (iter k >= 1): loads prior `adapter_lora.safetensors` weights cleanly,
      computes exact `old_logp` with LoRA enabled and exact `ref_logp` under `_disable_lora_adapters()`.
    - Returns trained `lora_state_cpu`, `lora_meta`, and complete step/KL/entropy/clip telemetry.
    """
    import torch  # type: ignore[import-not-found]
    import torch.nn as nn  # type: ignore[import-not-found]
    import torch.nn.functional as F  # type: ignore[import-not-found]
    from modal_sgq4_stage01 import (
        QWEN4_ARCH_SPEC,
        _is_excluded_from_lora,
        freeze_ple_parameters,
    )

    require_ok(is_strict_int(lora_rank) and 2 <= lora_rank <= 64, "ERR_LORA_RANK", "lora_rank out of bounds")
    require_ok(is_strict_int(ppo_epochs) and 1 <= ppo_epochs <= 8, "ERR_GRPO_EPOCHS", "ppo_epochs must be in [1, 8]")
    require_ok(is_strict_int(prompts_per_opt_step) and prompts_per_opt_step >= 1, "ERR_GRPO_PSTEP", "prompts_per_opt_step >= 1")
    require_ok(is_strict_int(micro_batch_size) and 1 <= micro_batch_size <= 16, "ERR_GRPO_MB", "micro_batch_size in [1, 16]")
    require_ok(is_strict_finite_number(lr) and float(lr) > 0.0, "ERR_GRPO_LR", "lr must be > 0")
    require_ok(is_strict_finite_number(clip_eps) and 0.0 < float(clip_eps) <= 0.5, "ERR_GRPO_CLIP", "clip_eps in (0, 0.5]")
    require_ok(is_strict_finite_number(kl_beta) and float(kl_beta) >= 0.0, "ERR_GRPO_KL_BETA", "kl_beta >= 0")

    # 1. Freeze ALL base parameters & hash CPU-PLE before training
    for p in model.parameters():
        p.requires_grad = False
    ple_pre = freeze_ple_parameters(model)
    require_ok(ple_pre["frozen_ple_tensors"] >= 1, "ERR_PLE_NOT_FOUND", "Model missing PLE parameters to freeze")

    # 2. Attach exact Router-Aware MoE LoRA (identical schema to Stage-1/Stage-1B merge pipeline!)
    class _V2MoELoRALinear(nn.Module):
        def __init__(self, base_linear: nn.Linear, rank: int, alpha: float, is_router_gate: bool, fp32_master: bool) -> None:
            super().__init__()
            self.base = base_linear
            self.rank = rank
            self.is_router_gate = is_router_gate
            self.in_features = int(base_linear.in_features)
            self.out_features = int(base_linear.out_features)
            self.scale = (alpha / float(rank)) * (0.5 if is_router_gate else 1.0)
            self.lora_enabled = True
            dt = torch.float32 if fp32_master else base_linear.weight.dtype
            dev = base_linear.weight.device
            self.lora_a = nn.Parameter(torch.empty((rank, self.in_features), dtype=dt, device=dev))
            self.lora_b = nn.Parameter(torch.zeros((self.out_features, rank), dtype=dt, device=dev))
            nn.init.kaiming_uniform_(self.lora_a, a=math.sqrt(5.0))

        def forward(self, x: Any) -> Any:
            base_out = self.base(x)
            if not self.lora_enabled:
                return base_out
            a_w = self.lora_a.to(dtype=x.dtype)
            b_w = self.lora_b.to(dtype=x.dtype)
            return base_out + ((x @ a_w.t()) @ b_w.t()) * self.scale

    class _V2MoELoRAGate(nn.Module):
        def __init__(self, base_gate: nn.Module, rank: int, alpha: float, fp32_master: bool) -> None:
            super().__init__()
            self.base = base_gate
            self.rank = rank
            self.is_router_gate = True
            self.out_features = int(base_gate.weight.shape[0])
            self.in_features = int(base_gate.weight.shape[1])
            self.scale = (alpha / float(rank)) * 0.5
            self.lora_enabled = True
            dt = torch.float32 if fp32_master else base_gate.weight.dtype
            dev = base_gate.weight.device
            self.lora_a = nn.Parameter(torch.empty((rank, self.in_features), dtype=dt, device=dev))
            self.lora_b = nn.Parameter(torch.zeros((self.out_features, rank), dtype=dt, device=dev))
            nn.init.kaiming_uniform_(self.lora_a, a=math.sqrt(5.0))

        def forward(self, hidden_states: Any) -> tuple[Any, Any, Any]:
            if not self.lora_enabled:
                return self.base(hidden_states)
            base_logits, _base_scores, base_indices = self.base(hidden_states)
            h = hidden_states.reshape(-1, self.in_features)
            a_w = self.lora_a.to(dtype=h.dtype)
            b_w = self.lora_b.to(dtype=h.dtype)
            lora_logits = ((h @ a_w.t()) @ b_w.t()) * self.scale
            router_logits = base_logits + lora_logits.to(dtype=base_logits.dtype)
            router_probs = F.softmax(router_logits, dtype=torch.float32, dim=-1)
            top_k = int(base_indices.shape[-1])
            router_top_value, router_indices = torch.topk(router_probs, top_k, dim=-1)
            norm_topk = bool(
                getattr(
                    self.base,
                    "norm_topk_prob",
                    getattr(getattr(self.base, "config", None), "norm_topk_prob", False),
                )
            )
            if norm_topk:
                router_top_value = router_top_value / router_top_value.sum(dim=-1, keepdim=True)
            return router_logits, router_top_value.to(router_logits.dtype), router_indices

    def _is_topk_router_gate(m: Any, m_name: str) -> bool:
        return (
            not isinstance(m, nn.Linear)
            and m_name.endswith("mlp.gate")
            and hasattr(m, "weight")
            and isinstance(getattr(m, "weight"), torch.Tensor)
            and getattr(m, "weight").ndim == 2
            and hasattr(m, "top_k")
        )

    torch.manual_seed(int(seed))
    target_device = torch.device(device)
    target_suffixes = QWEN4_ARCH_SPEC["lora_target_modules"]
    lora_modules: dict[str, Any] = {}
    excluded_lora_candidates = 0
    router_gate_lora_count = 0

    for mod_name, mod in list(model.named_modules()):
        is_lin = isinstance(mod, nn.Linear)
        is_gate_mod = _is_topk_router_gate(mod, mod_name)
        if not ((is_lin or is_gate_mod) and any(mod_name.endswith(sfx) for sfx in target_suffixes)):
            continue
        if _is_excluded_from_lora(mod_name) or mod.weight.device != target_device:
            excluded_lora_candidates += 1
            continue
        parent_name, _, leaf = mod_name.rpartition(".")
        parent = model.get_submodule(parent_name) if parent_name else model
        if is_lin:
            eff_r = min(lora_rank, min(int(mod.in_features), int(mod.out_features)))
            is_rg = mod_name.endswith("mlp.gate")
            wrapped: Any = _V2MoELoRALinear(
                mod,
                rank=eff_r,
                alpha=float(lora_alpha),
                is_router_gate=is_rg,
                fp32_master=lora_fp32_master,
            )
            if is_rg:
                router_gate_lora_count += 1
        else:
            eff_r = min(lora_rank, min(int(mod.weight.shape[0]), int(mod.weight.shape[1])))
            wrapped = _V2MoELoRAGate(
                mod,
                rank=eff_r,
                alpha=float(lora_alpha),
                fp32_master=lora_fp32_master,
            )
            router_gate_lora_count += 1
        setattr(parent, leaf, wrapped)
        lora_modules[mod_name] = wrapped

    require_ok(len(lora_modules) > 0, "ERR_LORA_NO_TARGETS", "No LoRA targets matched")
    if expected_lora_modules is not None:
        require_ok(
            len(lora_modules) == int(expected_lora_modules),
            "ERR_LORA_COUNT_MISMATCH",
            f"Expected {expected_lora_modules} LoRA modules, got {len(lora_modules)}",
        )
    if expected_router_gate_modules is not None:
        require_ok(
            router_gate_lora_count == int(expected_router_gate_modules),
            "ERR_LORA_ROUTER_COUNT_MISMATCH",
            f"Expected {expected_router_gate_modules} router-gate LoRA modules, got {router_gate_lora_count}",
        )

    # Load previous macro-iteration LoRA weights when iter_k >= 1
    loaded_prev_adapter = False
    if init_lora_state is not None:
        with torch.no_grad():
            for mod_name, lmod in lora_modules.items():
                ka = f"{mod_name}.lora_a"
                kb = f"{mod_name}.lora_b"
                require_ok(
                    ka in init_lora_state and kb in init_lora_state,
                    "ERR_V2_PREV_LORA_MISSING",
                    f"Missing prior LoRA tensors for {mod_name}",
                )
                lmod.lora_a.copy_(init_lora_state[ka].to(device=lmod.lora_a.device, dtype=lmod.lora_a.dtype))
                lmod.lora_b.copy_(init_lora_state[kb].to(device=lmod.lora_b.device, dtype=lmod.lora_b.dtype))
        loaded_prev_adapter = True

    @contextlib.contextmanager
    def _disable_lora_adapters() -> Any:
        was_tr = bool(model.training)
        prev_flags = {mn: bool(lm.lora_enabled) for mn, lm in lora_modules.items()}
        try:
            for lm in lora_modules.values():
                lm.lora_enabled = False
            model.eval()
            yield
        finally:
            for mn, lm in lora_modules.items():
                lm.lora_enabled = prev_flags[mn]
            if was_tr:
                model.train()

    fwd_params = set(inspect.signature(model.forward).parameters.keys())
    accepts_attention_mask = "attention_mask" in fwd_params
    accepts_use_cache = "use_cache" in fwd_params

    def _call_model_forward(input_ids: Any, attention_mask: Any | None = None) -> Any:
        kw: dict[str, Any] = {}
        if accepts_attention_mask and attention_mask is not None:
            kw["attention_mask"] = attention_mask
        if accepts_use_cache:
            kw["use_cache"] = False
        out = model(input_ids, **kw) if kw else model(input_ids)
        return out.logits if hasattr(out, "logits") else out

    # 3. Flatten valid-length rollouts from active groups (0 < sum(r) < G)
    flat_items: list[dict[str, Any]] = []
    group_slices: list[tuple[int, int]] = []
    for grp in active_groups:
        rollouts = list(grp.get("rollouts", []))
        if not rollouts:
            continue
        start_i = len(flat_items)
        for ro in rollouts:
            p_ids = [int(t) for t in ro.get("prompt_token_ids", [])]
            c_ids = [int(t) for t in ro.get("completion_token_ids", [])]
            if len(p_ids) < 1 or len(c_ids) < 1:
                continue
            flat_items.append(
                {
                    "record_id": str(grp.get("record_id", "")),
                    "prompt_ids": p_ids,
                    "comp_ids": c_ids,
                    "reward": int(ro["reward"]),
                    "advantage": float(ro["advantage"]),
                }
            )
        if len(flat_items) > start_i:
            group_slices.append((start_i, len(flat_items)))

    lora_meta: dict[str, dict[str, Any]] = {}
    trainable_params: list[Any] = []
    for mod_name in sorted(lora_modules.keys()):
        lmod = lora_modules[mod_name]
        trainable_params.extend([lmod.lora_a, lmod.lora_b])
        lora_meta[mod_name] = {
            "in_features": int(lmod.in_features),
            "out_features": int(lmod.out_features),
            "rank": int(lmod.rank),
            "scale": float(lmod.scale),
            "is_router_gate": bool(lmod.is_router_gate),
        }

    def _export_lora_state_cpu() -> dict[str, Any]:
        return {
            k: v
            for mod_name in sorted(lora_modules.keys())
            for k, v in (
                (f"{mod_name}.lora_a", lora_modules[mod_name].lora_a.detach().cpu().contiguous()),
                (f"{mod_name}.lora_b", lora_modules[mod_name].lora_b.detach().cpu().contiguous()),
            )
        }

    if not group_slices:
        ple_post = freeze_ple_parameters(model)
        require_ok(ple_post["ple_weights_sha256"] == ple_pre["ple_weights_sha256"], "ERR_PLE_MUTATED", "PLE mutated")
        return {
            "schema": "sgq4_v2_grpo_iter_result.v1",
            "active_groups_used": 0,
            "active_rollouts_used": 0,
            "opt_steps_completed": 0,
            "ppo_epochs_completed": 0,
            "early_stopped_on_kl": False,
            "stopped_on_wall_budget": False,
            "stopped_on_oom": False,
            "train_tokens_processed": 0,
            "loaded_prev_adapter": loaded_prev_adapter,
            "old_ref_max_abs_diff_init": 0.0,
            "step_metrics": [],
            "lora_attached_modules": len(lora_modules),
            "lora_router_gate_modules": router_gate_lora_count,
            "lora_excluded_candidates": excluded_lora_candidates,
            "trainable_lora_params": sum(int(p.numel()) for p in trainable_params),
            "ple_frozen_tensors": int(ple_post["frozen_ple_tensors"]),
            "ple_weights_sha256": str(ple_post["ple_weights_sha256"]),
            "ple_bit_exact_unchanged": True,
            "lora_state_cpu": _export_lora_state_cpu(),
            "lora_meta": lora_meta,
        }

    # 4. Precompute exact `ref_logp` (frozen pi_0 via LoRA-toggle) & `old_logp` (start-of-iter policy)
    t_train0 = time.monotonic()
    tokens_processed = 0
    # Use identical `micro_batch_size` for no-grad logp passes and training so GEMM/padding shapes match exactly
    # and peak VRAM stays ~71 GiB (zero fragmentation / CUBLAS_STATUS_ALLOC_FAILED on long MoE sequences!).
    nograd_mb = max(1, int(micro_batch_size))
    model.eval()
    with _disable_lora_adapters():
        ref_logps = _compute_sequence_token_logps_nograd(
            call_forward_fn=_call_model_forward,
            items=flat_items,
            pad_token_id=pad_token_id,
            device=target_device,
            micro_batch_size=nograd_mb,
            chunk_tokens=kl_chunk_tokens,
        )
    tokens_processed += sum(len(it["prompt_ids"]) + len(it["comp_ids"]) for it in flat_items)
    if target_device.type == "cuda":
        torch.cuda.empty_cache()

    # Always compute `old_logps` on the real LoRA-enabled forward path (NEVER clone ref_logps!)
    # so iter 0 genuinely measures and certifies `pi_{theta_0} == pi_0` end-to-end (including TopKRouter gates).
    model.eval()
    old_logps = _compute_sequence_token_logps_nograd(
        call_forward_fn=_call_model_forward,
        items=flat_items,
        pad_token_id=pad_token_id,
        device=target_device,
        micro_batch_size=nograd_mb,
        chunk_tokens=kl_chunk_tokens,
    )
    tokens_processed += sum(len(it["prompt_ids"]) + len(it["comp_ids"]) for it in flat_items)
    if target_device.type == "cuda":
        torch.cuda.empty_cache()
    old_ref_max_diff = max(
        float((o - r).abs().max().item()) if o.numel() > 0 else 0.0
        for o, r in zip(old_logps, ref_logps, strict=True)
    )
    if not loaded_prev_adapter:
        require_ok(
            old_ref_max_diff <= 1e-5,
            "ERR_V2_ZERO_INIT_MISMATCH",
            f"Iter 0 zero-init pi_theta0 != pi_0: measured max|old_logp - ref_logp|={old_ref_max_diff}",
        )

    for idx, it in enumerate(flat_items):
        it["old_logp"] = old_logps[idx]
        it["ref_logp"] = ref_logps[idx]

    # 5. Clipped Dr. GRPO optimization over `ppo_epochs`
    opt = torch.optim.AdamW(
        trainable_params,
        lr=float(lr),
        betas=(0.9, float(adam_beta2)),
        weight_decay=float(weight_decay),
    )

    def _collate_grpo_micro_batch(sub_items: list[dict[str, Any]]) -> tuple[Any, Any, Any, Any, Any, Any, int]:
        max_len = max(len(it["prompt_ids"]) + len(it["comp_ids"]) for it in sub_items)
        inp_rows: list[list[int]] = []
        mask_rows: list[list[int]] = []
        lbl_rows: list[list[int]] = []
        old_list: list[Any] = []
        ref_list: list[Any] = []
        adv_list: list[float] = []
        tok_cnt = 0
        for it in sub_items:
            p_ids = it["prompt_ids"]
            c_ids = it["comp_ids"]
            seq = p_ids + c_ids
            pad_n = max_len - len(seq)
            inp_rows.append(seq + [pad_token_id] * pad_n)
            mask_rows.append([1] * len(seq) + [0] * pad_n)
            lbl_rows.append([-100] * len(p_ids) + c_ids + [-100] * pad_n)
            old_list.append(it["old_logp"])
            ref_list.append(it["ref_logp"])
            adv_list.extend([float(it["advantage"])] * len(c_ids))
            tok_cnt += len(seq)
        inp = torch.tensor(inp_rows, dtype=torch.long, device=target_device)
        amask = torch.tensor(mask_rows, dtype=torch.long, device=target_device)
        lbl = torch.tensor(lbl_rows, dtype=torch.long, device=target_device)
        old_cat = torch.cat(old_list, dim=0).to(device=target_device, dtype=torch.float32)
        ref_cat = torch.cat(ref_list, dim=0).to(device=target_device, dtype=torch.float32)
        adv_cat = torch.tensor(adv_list, dtype=torch.float32, device=target_device)
        return inp, amask, lbl, old_cat, ref_cat, adv_cat, tok_cnt

    rng = random.Random(int(seed))
    step_metrics: list[dict[str, Any]] = []
    opt_steps_completed = 0
    ppo_epochs_completed = 0
    early_stopped_on_kl = False
    stopped_on_wall_budget = False
    stopped_on_oom = False
    eff_micro = int(micro_batch_size)
    model.train()

    for ep in range(ppo_epochs):
        if early_stopped_on_kl or stopped_on_wall_budget or stopped_on_oom:
            break
        order_g = list(range(len(group_slices)))
        rng.shuffle(order_g)
        epoch_completed_cleanly = True
        for b0 in range(0, len(order_g), prompts_per_opt_step):
            if max_train_wall_s is not None and opt_steps_completed > 0 and (time.monotonic() - t_train0) >= float(max_train_wall_s):
                stopped_on_wall_budget = True
                epoch_completed_cleanly = False
                break
            batch_g_idxs = order_g[b0 : b0 + prompts_per_opt_step]
            step_items: list[dict[str, Any]] = []
            for gi in batch_g_idxs:
                s0, s1 = group_slices[gi]
                step_items.extend(flat_items[s0:s1])
            if not step_items:
                continue
            if eff_micro > 1:
                step_items = sorted(step_items, key=lambda it: len(it["prompt_ids"]) + len(it["comp_ids"]))

            opt.zero_grad(set_to_none=True)
            n_step_rollouts = len(step_items)
            pg_sum_step = 0.0
            kl_sum_step = 0.0
            approx_kl_sum_step = 0.0
            ent_sum_step = 0.0
            clipped_step = 0
            comp_tok_step = 0
            pos = 0
            oom_abort_step = False

            while pos < n_step_rollouts:
                sub = step_items[pos : pos + eff_micro]
                try:
                    inp, amask, lbl, old_cat, ref_cat, adv_cat, sub_toks = _collate_grpo_micro_batch(sub)
                    shift_labels = lbl[:, 1:]
                    active_mask = shift_labels != -100
                    expected_comp_toks = sum(len(it["comp_ids"]) for it in sub)
                    require_ok(
                        int(active_mask.sum().item()) == expected_comp_toks,
                        "ERR_GRPO_MASK_ALIGN",
                        f"Active token count {int(active_mask.sum().item())} != expected {expected_comp_toks}",
                    )
                    logits = _call_model_forward(inp, amask)
                    active_logits = logits[:, :-1, :][active_mask]
                    active_labels = shift_labels[active_mask]
                    del logits

                    loss_out = compute_chunked_dr_grpo_loss(
                        active_logits=active_logits,
                        active_labels=active_labels,
                        old_logp=old_cat,
                        ref_logp=ref_cat,
                        token_advantages=adv_cat,
                        clip_eps=float(clip_eps),
                        kl_beta=float(kl_beta),
                        length_norm_constant=float(length_norm_constant),
                        num_step_rollouts=n_step_rollouts,
                        chunk_tokens=int(kl_chunk_tokens),
                        log_ratio_clamp=float(log_ratio_clamp),
                    )
                    loss_out["loss"].backward()
                    pg_sum_step += float(loss_out["pg_sum"])
                    kl_sum_step += float(loss_out["kl_sum"])
                    approx_kl_sum_step += float(loss_out["approx_kl_sum"])
                    ent_sum_step += float(loss_out["entropy_sum"])
                    clipped_step += int(loss_out["clipped_tokens"])
                    comp_tok_step += int(loss_out["num_tokens"])
                    tokens_processed += sub_toks
                    pos += len(sub)
                    del inp, amask, lbl, old_cat, ref_cat, adv_cat, shift_labels, active_mask, active_logits, active_labels, loss_out
                except RuntimeError as oom_exc:
                    err_low = str(oom_exc).lower()
                    if ("out of memory" in err_low) or ("cublas_status_alloc_failed" in err_low):
                        opt.zero_grad(set_to_none=True)
                        if target_device.type == "cuda":
                            torch.cuda.empty_cache()
                        if eff_micro > 1:
                            # Restart the ENTIRE step cleanly at eff_micro=1 so partial grads are never double-counted!
                            eff_micro = 1
                            pos = 0
                            pg_sum_step = 0.0
                            kl_sum_step = 0.0
                            approx_kl_sum_step = 0.0
                            ent_sum_step = 0.0
                            clipped_step = 0
                            comp_tok_step = 0
                            if verbose:
                                print("[SGQ4-V2][train] OOM at micro_batch>1; zeroing grads & restarting step at micro_batch=1", flush=True)
                            continue
                        stopped_on_oom = True
                        oom_abort_step = True
                        epoch_completed_cleanly = False
                        break
                    raise

            if oom_abort_step:
                break

            grad_norm_val = 0.0
            if max_grad_norm > 0.0:
                gn = torch.nn.utils.clip_grad_norm_(trainable_params, max_norm=float(max_grad_norm))
                grad_norm_val = float(gn.detach().cpu().item()) if isinstance(gn, torch.Tensor) else float(gn)
            require_ok(math.isfinite(grad_norm_val), "ERR_GRPO_NONFINITE_GRAD", f"Non-finite grad norm: {grad_norm_val}")
            opt.step()
            opt_steps_completed += 1

            inv_comp = 1.0 / float(max(1, comp_tok_step))
            inv_dr = 1.0 / float(n_step_rollouts * float(length_norm_constant))
            mean_kl_ref = kl_sum_step * inv_comp
            mean_approx_kl = approx_kl_sum_step * inv_comp
            mean_ent = ent_sum_step * inv_comp
            clip_frac = float(clipped_step) * inv_comp
            step_rec = {
                "step": opt_steps_completed,
                "epoch": ep + 1,
                "rollouts": n_step_rollouts,
                "comp_tokens": comp_tok_step,
                "dr_grpo_pg_loss": round(pg_sum_step * inv_dr, 6),
                "dr_grpo_kl_term": round(float(kl_beta) * kl_sum_step * inv_dr, 6),
                "mean_k3_kl_to_base": round(mean_kl_ref, 6),
                "mean_approx_kl_to_old": round(mean_approx_kl, 6),
                "mean_policy_entropy": round(mean_ent, 6),
                "clip_fraction": round(clip_frac, 6),
                "grad_norm": round(grad_norm_val, 6),
                "lr": float(lr),
            }
            step_metrics.append(step_rec)
            if verbose:
                print(
                    f"[SGQ4-V2][step {opt_steps_completed}] ep={ep + 1}/{ppo_epochs} "
                    f"pg={step_rec['dr_grpo_pg_loss']:.5f} kl_base={mean_kl_ref:.5f} "
                    f"kl_old={mean_approx_kl:.5f} ent={mean_ent:.4f} clip={clip_frac:.4f} "
                    f"gn={grad_norm_val:.4f}",
                    flush=True,
                )
            hit_old_kl = float(kl_stop_threshold) > 0.0 and opt_steps_completed >= 2 and mean_approx_kl > float(kl_stop_threshold)
            hit_base_kl = float(kl_base_stop_threshold) > 0.0 and opt_steps_completed >= 2 and mean_kl_ref > float(kl_base_stop_threshold)
            if hit_old_kl or hit_base_kl:
                early_stopped_on_kl = True
                if verbose:
                    print(
                        f"[SGQ4-V2][kl_guard] kl_old={mean_approx_kl:.5f} (lim={kl_stop_threshold}) "
                        f"kl_base={mean_kl_ref:.5f} (lim={kl_base_stop_threshold}); stopping remaining steps",
                        flush=True,
                    )
                break
        if epoch_completed_cleanly:
            ppo_epochs_completed += 1

    # 6. Verify CPU-PLE weights remained bit-exact unchanged!
    ple_post = freeze_ple_parameters(model)
    ple_unchanged = ple_post["ple_weights_sha256"] == ple_pre["ple_weights_sha256"]
    require_ok(ple_unchanged, "ERR_PLE_MUTATED", "CPU-PLE weights changed during Dr. GRPO update!")

    return {
        "schema": "sgq4_v2_grpo_iter_result.v1",
        "active_groups_used": len(group_slices),
        "active_rollouts_used": len(flat_items),
        "opt_steps_completed": opt_steps_completed,
        "ppo_epochs_completed": ppo_epochs_completed,
        "early_stopped_on_kl": early_stopped_on_kl,
        "stopped_on_wall_budget": stopped_on_wall_budget,
        "stopped_on_oom": stopped_on_oom,
        "train_tokens_processed": int(tokens_processed),
        "loaded_prev_adapter": loaded_prev_adapter,
        "old_ref_max_abs_diff_init": round(old_ref_max_diff, 8),
        "mean_k3_kl_to_base_last": step_metrics[-1]["mean_k3_kl_to_base"] if step_metrics else 0.0,
        "mean_approx_kl_to_old_last": step_metrics[-1]["mean_approx_kl_to_old"] if step_metrics else 0.0,
        "mean_policy_entropy_first": step_metrics[0]["mean_policy_entropy"] if step_metrics else 0.0,
        "mean_policy_entropy_last": step_metrics[-1]["mean_policy_entropy"] if step_metrics else 0.0,
        "clip_fraction_mean": round(
            sum(m["clip_fraction"] for m in step_metrics) / float(len(step_metrics)), 6
        ) if step_metrics else 0.0,
        "step_metrics": step_metrics,
        "lora_attached_modules": len(lora_modules),
        "lora_router_gate_modules": router_gate_lora_count,
        "lora_excluded_candidates": excluded_lora_candidates,
        "trainable_lora_params": sum(int(p.numel()) for p in trainable_params),
        "ple_frozen_tensors": int(ple_post["frozen_ple_tensors"]),
        "ple_weights_sha256": str(ple_post["ple_weights_sha256"]),
        "ple_bit_exact_unchanged": ple_unchanged,
        "lora_state_cpu": _export_lora_state_cpu(),
        "lora_meta": lora_meta,
    }


# ---------------------------------------------------------------------------
# 5. Separated Multi-Iteration NVML Telemetry Aggregation
# ---------------------------------------------------------------------------


def aggregate_nvml_phase_summaries(
    phase_summaries: list[dict[str, Any]],
    *,
    phase_name: str,
    token_metric_unit: str,
) -> dict[str, Any]:
    """Combine multiple per-iteration NvmlEnergyMonitor summaries into an exact separated phase ledger."""
    from modal_sgq4_stage01 import NVML_DISCLAIMER

    require_ok(type(phase_summaries) is list and len(phase_summaries) > 0, "ERR_NVML_AGG_EMPTY", f"Empty NVML list for {phase_name}")
    total_dur = 0.0
    total_energy_j = 0.0
    total_tokens = 0
    total_samples = 0
    pwr_ok = 0
    pwr_fail = 0
    thr_ok = 0
    thr_fail = 0
    max_w = 0.0
    max_t = 0.0
    weighted_temp_sum = 0.0
    throttle_union = 0
    throttle_supported = False
    all_complete = True
    all_avail = True

    for s in phase_summaries:
        if not bool(s.get("nvml_available", False)):
            all_avail = False
        if not bool(s.get("telemetry_complete", False)):
            all_complete = False
        dur = float(s.get("duration_s", 0.0) or 0.0)
        ej = float(s.get("energy_j_run", 0.0) or 0.0)
        toks = int(s.get("total_tokens", 0) or 0)
        sc = int(s.get("sample_count", 0) or 0)
        total_dur += dur
        total_energy_j += ej
        total_tokens += toks
        total_samples += sc
        pwr_ok += int(s.get("pwr_ok_cnt", 0) or 0)
        pwr_fail += int(s.get("pwr_fail_cnt", 0) or 0)
        thr_ok += int(s.get("thr_ok_cnt", 0) or 0)
        thr_fail += int(s.get("thr_fail_cnt", 0) or 0)
        max_w = max(max_w, float(s.get("nvml_max_power_w", 0.0) or 0.0))
        max_t = max(max_t, float(s.get("nvml_max_temp_c", 0.0) or 0.0))
        weighted_temp_sum += float(s.get("nvml_mean_temp_c", 0.0) or 0.0) * float(sc)
        if s.get("throttle_supported"):
            throttle_supported = True
            hx = s.get("throttle_mask_u64_hex")
            if isinstance(hx, str) and hx.startswith("0x"):
                throttle_union |= int(hx, 16)

    avg_w = total_energy_j / max(total_dur, 1e-6)
    mean_t = weighted_temp_sum / float(max(total_samples, 1))
    energy_wh = total_energy_j / 3600.0
    toks_eff = max(total_tokens, 1)
    j_per_tok = total_energy_j / float(toks_eff)
    tok_per_j = float(toks_eff) / max(total_energy_j, 1e-9)
    total_polls = pwr_ok + pwr_fail
    pwr_valid_ratio = float(pwr_ok) / float(total_polls) if total_polls > 0 else 0.0

    phys_ok = (
        all_avail
        and all_complete
        and total_samples >= 30
        and pwr_fail == 0
        and pwr_valid_ratio == 1.0
        and 1.0 <= avg_w <= 800.0
        and 0.0 < mean_t <= max_t <= 115.0
        and total_dur > 0.0
        and total_tokens > 0
    )
    return {
        "schema": "sgq4_v2_nvml_phase_aggregate.v1",
        "phase_name": phase_name,
        "segments_aggregated": len(phase_summaries),
        "nvml_available": all_avail,
        "telemetry_complete": bool(phys_ok),
        "sample_count": total_samples,
        "pwr_ok_cnt": pwr_ok,
        "pwr_fail_cnt": pwr_fail,
        "pwr_valid_ratio": round(pwr_valid_ratio, 6),
        "throttle_supported": throttle_supported,
        "thr_ok_cnt": thr_ok,
        "thr_fail_cnt": thr_fail,
        "throttle_mask_u64_hex": f"0x{throttle_union:016x}" if throttle_supported else None,
        "duration_s": round(total_dur, 4),
        "total_tokens": total_tokens,
        "token_metric_unit": token_metric_unit,
        "nvml_avg_power_w": round(avg_w, 3),
        "nvml_max_power_w": round(max_w, 3),
        "nvml_mean_temp_c": round(mean_t, 2),
        "nvml_max_temp_c": round(max_t, 2),
        "energy_j_run": round(total_energy_j, 4),
        "energy_wh_run": round(energy_wh, 6),
        "energy_j_per_tok": round(j_per_tok, 6),
        "energy_tok_per_j": round(tok_per_j, 6),
        "disclaimer": NVML_DISCLAIMER,
    }


# ---------------------------------------------------------------------------
# 6. Exact 4-Arm Paired Stats, 1/8 Tail Survival, & KG-V2-1/2/3 Kill Gates
# ---------------------------------------------------------------------------


def evaluate_v2_paired_stats_and_tail(
    *,
    a4_pass8_records: list[dict[str, Any]],
    a4_repair_traces: list[dict[str, Any]],
    a0_pass1_solved: list[bool],
    a0_pass8_solved: list[bool],
    a0_zero_shot_solved: list[bool],
    a0_repair3_solved: list[bool],
    a0_tail_1_of_8_record_ids: list[str],
    a2_vectors: dict[str, list[bool]] | None = None,
    a3b_vectors: dict[str, list[bool]] | None = None,
    bootstrap_reps: int = 2000,
    seed: int = 20261207,
) -> dict[str, Any]:
    """Compute exact 4-arm paired McNemar + 2,000-rep bootstrap CIs and Stage-0 1/8 tail survival."""
    n = len(a4_pass8_records)
    require_ok(
        n > 0
        and len(a4_repair_traces) == n
        and len(a0_pass1_solved) == n
        and len(a0_pass8_solved) == n
        and len(a0_zero_shot_solved) == n
        and len(a0_repair3_solved) == n,
        "ERR_V2_STATS_LEN",
        f"Misaligned paired test vectors (n={n})",
    )

    a4_p1 = [bool(r.get("pass_at_1")) for r in a4_pass8_records]
    a4_p8 = [bool(r.get("pass_at_k")) for r in a4_pass8_records]
    a4_zs = [bool(tr.get("solved_turn") == 1) for tr in a4_repair_traces]
    a4_rep = [bool(tr.get("solved") is True) for tr in a4_repair_traces]
    a4_union = [p or r for p, r in zip(a4_p8, a4_rep, strict=True)]
    a0_union = [p or r for p, r in zip(a0_pass8_solved, a0_repair3_solved, strict=True)]

    a4_by_id = {str(r["record_id"]): r for r in a4_pass8_records}
    require_ok(
        len(a0_tail_1_of_8_record_ids) == int(SEALED_BASELINES_N200["A0_base"]["base_tail_1_of_8_total"]),
        "ERR_V2_TAIL_DENOM",
        f"Expected {SEALED_BASELINES_N200['A0_base']['base_tail_1_of_8_total']} Stage-0 1/8 tail IDs, got {len(a0_tail_1_of_8_record_ids)}",
    )
    tail_kept_ids = [rid for rid in a0_tail_1_of_8_record_ids if rid in a4_by_id and bool(a4_by_id[rid].get("pass_at_k"))]
    tail_lost_ids = [rid for rid in a0_tail_1_of_8_record_ids if rid not in set(tail_kept_ids)]

    def _pair_block(base: list[bool], cand: list[bool], offset: int) -> dict[str, Any]:
        mc = compute_exact_mcnemar_test(base, cand)
        ci_bounds = _paired_bootstrap_diff_ci(base, cand, n_bootstrap=bootstrap_reps, seed=seed + offset)
        return {
            "baseline_solved": sum(1 for x in base if x),
            "baseline_pct": round(100.0 * sum(1 for x in base if x) / float(n), 2),
            "candidate_solved": sum(1 for x in cand if x),
            "candidate_pct": round(100.0 * sum(1 for x in cand if x) / float(n), 2),
            "diff_pp": round(100.0 * (sum(1 for x in cand if x) - sum(1 for x in base if x)) / float(n), 2),
            "wins": int(mc["n01_treatment_only_wins"]),
            "losses": int(mc["n10_baseline_only_regressions"]),
            "mcnemar_two_sided_p": float(mc["mcnemar_exact_two_sided_p"]),
            "bootstrap_95_ci_pp": [round(float(ci_bounds[0]), 2), round(float(ci_bounds[1]), 2)],
        }

    vs_a0 = {
        "pass1": _pair_block(a0_pass1_solved, a4_p1, 1),
        "zero_shot": _pair_block(a0_zero_shot_solved, a4_zs, 2),
        "repair3": _pair_block(a0_repair3_solved, a4_rep, 3),
        "pass8": _pair_block(a0_pass8_solved, a4_p8, 4),
        "union": _pair_block(a0_union, a4_union, 5),
        "pass8_vs_a1_repair3": _pair_block(a0_repair3_solved, a4_p8, 6),
    }

    vs_a2: dict[str, Any] | None = None
    if a2_vectors is not None and all(len(a2_vectors.get(k, [])) == n for k in ("pass1", "zero_shot", "repair3", "pass8", "union")):
        vs_a2 = {
            "pass1": _pair_block(a2_vectors["pass1"], a4_p1, 11),
            "zero_shot": _pair_block(a2_vectors["zero_shot"], a4_zs, 12),
            "repair3": _pair_block(a2_vectors["repair3"], a4_rep, 13),
            "pass8": _pair_block(a2_vectors["pass8"], a4_p8, 14),
            "union": _pair_block(a2_vectors["union"], a4_union, 15),
        }

    vs_a3b: dict[str, Any] | None = None
    if a3b_vectors is not None and all(len(a3b_vectors.get(k, [])) == n for k in ("pass1", "zero_shot", "repair3", "pass8", "union")):
        vs_a3b = {
            "pass1": _pair_block(a3b_vectors["pass1"], a4_p1, 21),
            "zero_shot": _pair_block(a3b_vectors["zero_shot"], a4_zs, 22),
            "repair3": _pair_block(a3b_vectors["repair3"], a4_rep, 23),
            "pass8": _pair_block(a3b_vectors["pass8"], a4_p8, 24),
            "union": _pair_block(a3b_vectors["union"], a4_union, 25),
        }

    # Per-family breakdown if records carry module_family
    fam_buckets: dict[str, dict[str, int]] = {}
    for idx, rec in enumerate(a4_pass8_records):
        fam = str(rec.get("module_family", rec.get("module", "unknown")))
        fb = fam_buckets.setdefault(fam, {"n": 0, "a0_p8": 0, "a4_p8": 0, "a0_rep3": 0, "a4_rep3": 0, "a4_p1": 0})
        fb["n"] += 1
        fb["a0_p8"] += int(a0_pass8_solved[idx])
        fb["a4_p8"] += int(a4_p8[idx])
        fb["a0_rep3"] += int(a0_repair3_solved[idx])
        fb["a4_rep3"] += int(a4_rep[idx])
        fb["a4_p1"] += int(a4_p1[idx])

    return {
        "schema": "sgq4_v2_4arm_paired_stats.v1",
        "study_id": STUDY_ID_V2,
        "evaluated_n": n,
        "bootstrap_reps": int(bootstrap_reps),
        "a4_summary": {
            "pass1_count": sum(1 for x in a4_p1 if x),
            "pass1_pct": round(100.0 * sum(1 for x in a4_p1 if x) / float(n), 2),
            "zero_shot_count": sum(1 for x in a4_zs if x),
            "zero_shot_pct": round(100.0 * sum(1 for x in a4_zs if x) / float(n), 2),
            "repair3_count": sum(1 for x in a4_rep if x),
            "repair3_pct": round(100.0 * sum(1 for x in a4_rep if x) / float(n), 2),
            "pass8_count": sum(1 for x in a4_p8 if x),
            "pass8_pct": round(100.0 * sum(1 for x in a4_p8 if x) / float(n), 2),
            "union_count": sum(1 for x in a4_union if x),
            "union_pct": round(100.0 * sum(1 for x in a4_union if x) / float(n), 2),
            "repair_only_wins_over_pass8": sum(1 for p, r in zip(a4_p8, a4_rep, strict=True) if (not p) and r),
        },
        "base_1_of_8_tail_survival": {
            "total_base_1_of_8": len(a0_tail_1_of_8_record_ids),
            "kept_count": len(tail_kept_ids),
            "lost_count": len(tail_lost_ids),
            "survival_pct": round(100.0 * float(len(tail_kept_ids)) / float(max(1, len(a0_tail_1_of_8_record_ids))), 2),
            "kept_record_ids": tail_kept_ids,
            "lost_record_ids": tail_lost_ids,
        },
        "vs_a0_base": vs_a0,
        "vs_a2_plain_sft": vs_a2,
        "vs_a3b_sop25_sft": vs_a3b,
        "per_family_breakdown": fam_buckets,
    }


def evaluate_v2_kill_gates(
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
    """Evaluate exact preregistered EXP-SGQ4-V2 kill gates KG-V2-1, KG-V2-2, KG-V2-3 (fail-closed)."""
    protocol_complete = (
        int(iters_completed) == int(iters_planned)
        and int(iters_planned) >= 1
        and (not bool(stopped_on_wall_budget))
        and (not bool(stopped_on_oom))
        and (not bool(eval_deadline_truncated))
        and int(paired_stats["evaluated_n"]) == 200
        and bool(nvml_all_complete)
    )

    sm_pct = float(diversity_metrics["single_mode_collapse_pct"])
    multi_ge2_cnt = int(diversity_metrics.get("multi_solved_ge2_count", 0))
    distinct = int(diversity_metrics["distinct_accepted_proofs"])
    acc_ax_viols = int(diversity_metrics["accepted_axiom_violations"])
    acc_tamper_viols = int(diversity_metrics.get("accepted_tamper_or_sorry_violations", 0))

    a4_s = paired_stats["a4_summary"]
    vs_a0 = paired_stats["vs_a0_base"]
    tail = paired_stats["base_1_of_8_tail_survival"]

    p1_pct = float(a4_s["pass1_pct"])
    p1_p = float(vs_a0["pass1"]["mcnemar_two_sided_p"])
    zs_pct = float(a4_s["zero_shot_pct"])
    p8_pct = float(a4_s["pass8_pct"])
    p8_p = float(vs_a0["pass8"]["mcnemar_two_sided_p"])
    union_pct = float(a4_s["union_pct"])
    tail_kept = int(tail["kept_count"])
    tail_total = int(tail["total_base_1_of_8"])

    kg1_checks = {
        "protocol_complete": protocol_complete,
        "multi_solved_ge2_nonempty": multi_ge2_cnt >= 1,
        "single_mode_le_30_0": (multi_ge2_cnt >= 1) and (sm_pct <= 30.0),
        "distinct_proofs_ge_240": distinct >= 240,
        "accepted_axiom_violations_eq_0": acc_ax_viols == 0,
        "accepted_tamper_or_sorry_violations_eq_0": acc_tamper_viols == 0,
    }
    kg1_pass = all(kg1_checks.values())

    kg2_checks = {
        "pass1_ge_39_0": p1_pct >= 39.0,
        "pass1_mcnemar_vs_a0_lt_0_01": (p1_pct > float(vs_a0["pass1"]["baseline_pct"])) and (p1_p < 0.01),
        "zero_shot_ge_38_0": zs_pct >= 38.0,
    }
    kg2_pass = all(kg2_checks.values())

    kg3_checks = {
        "pass8_ge_64_0": p8_pct >= 64.0,
        "pass8_mcnemar_vs_a0_lt_0_05": (p8_pct > float(vs_a0["pass8"]["baseline_pct"])) and (p8_p < 0.05),
        "union_ge_65_5": union_pct >= 65.5,
        "tail_1_of_8_denom_eq_20": tail_total == 20,
        "tail_1_of_8_survival_ge_14_of_20": (tail_total == 20) and (tail_kept >= 14),
    }
    kg3_pass = all(kg3_checks.values())

    all_pass = kg1_pass and kg2_pass and kg3_pass
    core = {
        "schema": "sgq4_v2_kill_gates.v1",
        "study_id": STUDY_ID_V2,
        "protocol_complete": protocol_complete,
        "KG-V2-1_anti_collapse": {"passed": kg1_pass, "checks": kg1_checks},
        "KG-V2-2_single_shot": {"passed": kg2_pass, "checks": kg2_checks},
        "KG-V2-3_primary_frontier": {"passed": kg3_pass, "checks": kg3_checks},
        "all_kill_gates_passed": all_pass,
        "verdict": "PASS_FRONTIER_UNLOCK" if all_pass else ("PARTIAL_DIVERSITY_PRESERVED" if kg1_pass else "FAIL_CLOSED"),
        "observed": {
            "single_mode_collapse_pct": sm_pct,
            "single_mode_ast_pct": float(diversity_metrics.get("single_mode_ast_pct", sm_pct)),
            "multi_solved_ge2_count": multi_ge2_cnt,
            "distinct_accepted_proofs": distinct,
            "distinct_accepted_ast_proofs": int(diversity_metrics.get("distinct_accepted_ast_proofs", distinct)),
            "accepted_axiom_violations": acc_ax_viols,
            "accepted_tamper_or_sorry_violations": acc_tamper_viols,
            "rejected_disallowed_axiom_errors": int(diversity_metrics.get("rejected_disallowed_axiom_errors", 0)),
            "tampered_errors": int(diversity_metrics.get("tampered_errors", 0)),
            "banned_sorry_errors": int(diversity_metrics.get("banned_sorry_errors", 0)),
            "pass1_pct": p1_pct,
            "pass1_mcnemar_p_vs_a0": p1_p,
            "zero_shot_pct": zs_pct,
            "repair3_pct": float(a4_s["repair3_pct"]),
            "pass8_pct": p8_pct,
            "pass8_mcnemar_p_vs_a0": p8_p,
            "union_pct": union_pct,
            "tail_1_of_8_kept": tail_kept,
            "tail_1_of_8_total": int(tail["total_base_1_of_8"]),
        },
    }
    res = dict(core)
    res["payload_sha256"] = sha256_bytes(canonical_json_bytes(core))
    return res


def compute_v2_iter_lr(
    iter_idx: int,
    num_iters: int,
    *,
    lr_max: float = 3.0e-5,
    lr_min: float = 1.0e-5,
) -> float:
    """Cosine decay schedule across macro-iterations `0 .. num_iters - 1`."""
    require_ok(is_strict_int(iter_idx) and is_strict_int(num_iters) and num_iters >= 1 and 0 <= iter_idx < num_iters, "ERR_V2_LR_SCHED", "Invalid iter_idx/num_iters")
    if num_iters == 1:
        return float(lr_max)
    frac = float(iter_idx) / float(num_iters - 1)
    return float(lr_min) + 0.5 * (float(lr_max) - float(lr_min)) * (1.0 + math.cos(math.pi * frac))


def compute_v2_diversity_metrics(pass8_records: list[dict[str, Any]]) -> dict[str, Any]:
    """Compute apples-to-apples Stage-0/1/1B diversity metrics plus AST-normalized uniqueness & tamper soundness check."""
    base = compute_pass8_diversity_metrics(pass8_records)
    accepted_tamper_or_sorry = 0
    distinct_ast_total = 0
    single_mode_ast_count = 0
    multi_ge2 = 0
    for rec in pass8_records:
        sc = int(rec.get("solved_count", 0))
        sig = rec.get("statement_signature")
        v_proofs = [str(p).strip() for p in rec.get("verified_proofs", []) if str(p).strip()]
        ast_set = {norm_ast_lean_proof(p, statement_signature=sig) for p in v_proofs if p}
        if sc > 0:
            distinct_ast_total += len(ast_set)
        if sc >= 2:
            multi_ge2 += 1
            if len(ast_set) == 1:
                single_mode_ast_count += 1
        for av in rec.get("attempt_verdicts", []):
            if bool(av.get("verified", False)):
                ec = str(av.get("error_code", "") or "")
                if ec in ("ERR_STATEMENT_TAMPERED", "ERR_BANNED_SORRY", "ERR_DISALLOWED_AXIOM") or av.get("leanchecker_fresh_ok") is False:
                    accepted_tamper_or_sorry += 1
    out = dict(base)
    out["accepted_tamper_or_sorry_violations"] = accepted_tamper_or_sorry
    out["distinct_accepted_ast_proofs"] = distinct_ast_total
    out["single_mode_ast_pct"] = round(100.0 * float(single_mode_ast_count) / float(multi_ge2), 2) if multi_ge2 > 0 else 0.0
    return out


def validate_v2_isolated_checkpoint_dir(subdir_name: str) -> None:
    """Fail-closed guard ensuring V2 NEVER touches sealed Stage-1 or Stage-1B checkpoint subdirs."""
    clean = str(subdir_name or "").strip().strip("/")
    require_ok(
        clean == V2_CHECKPOINT_SUBDIR or clean.startswith(f"{V2_CHECKPOINT_SUBDIR}/"),
        "ERR_V2_CKPT_SUBDIR",
        f"EXP-SGQ4-V2 must write exclusively under {V2_CHECKPOINT_SUBDIR!r}, got {subdir_name!r}",
    )
    for bad in V2_FORBIDDEN_SIBLING_SUBDIRS:
        require_ok(
            bad not in clean,
            "ERR_V2_FORBIDDEN_SIBLING_CKPT",
            f"Refusing to touch sealed sibling checkpoint subdir {bad!r}",
        )
