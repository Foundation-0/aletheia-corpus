#!/usr/bin/env python3
"""EXP-SGQ4-V2C: Asymmetric-Clip Dr.GRPO + 10%/5% Epoch Anchor Filter + Cascade-2 MOPD Bridge.

Clean-room standalone core module for U-1 (EXP-SGQ4-V2C-ASYM-DRGRPO-CASCADE).
Addresses the four mechanistic causes of EXP-SGQ4-V2B-2 (A5) FAIL_CLOSED:
  1. Asymmetric-Clip Dr.GRPO advantage estimator (P548 arXiv:2512.13607 sec 4.6.2,
     machine-checked in Foundation-0/math0#82 AdvantageSignPreservation.lean):
       A_safe(r_i, r_bar) = min(0, r_i - r_bar)  for r_i <= 0
                            r_i - r_bar           for r_i > 0
     Eliminates all 254/256 naive zero-pass inversions (0/6,561 ternary violations)
     while keeping Dr.GRPO's std-free unnormalized group baseline.
  2. 10%/5% Epoch Anchor Difficulty Filter (arXiv:2512.13607 sec 4.5.2 / 4.6.2):
     Keeps 100% of active frontier (1..(G-1)/G) and cold-start unseen prompts,
     resamples 10% of hard 0/G prompts, and resamples 5% of easy G/G anchors
     to stop 8/8 core erosion (51 -> 41 in A5) with deterministic seed handling,
     canonical tie-breaking, empty-strata guards, and zero-variance batch guards.
  3. Dense Same-SFT Specialist Cascade-2 MOPD Bridge (arXiv:2603.19220 sec 4.2):
       a_t^MOPD = log pi^dom(y_t | x, y_<t) - log pi^train(y_t | x, y_<t)
     with truncated importance sampling w_t = sg[r_t] * 1[is_lo <= r_t <= is_hi],
     optional DetReduce-TSD deterministic order-invariant reduction & r_t == 1
     parity hook, and explicit KL / advantage / gradient-norm bounds.
  4. Preregistered fail-closed kill gates (Pass@8 >= 63.0% > B4 61.0%, 8/8 >= 48/200,
     tampered <= 15, leanchecker --fresh RC=0) & NVML 3-phase telemetry aggregation.

Governance invariants:
  - Strict H4: ZERO Claude models/CLIs.
  - Zero bare assert statements (100% -O safe validation via require_ok).
  - Zero host-path literals; pure stdlib core with lazy optional torch support.
"""

from __future__ import annotations

import hashlib
import json
import math
import re
from collections import Counter
from fractions import Fraction
from typing import Any, Callable, Mapping, Sequence

STUDY_ID_V2C = "EXP-SGQ4-V2C-ASYM-DRGRPO-CASCADE"
SCHEMA_VERSION_V2C = "sgq4_v2c.v1"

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

V2C_CHECKPOINT_SUBDIR = "v2c_asym_drgrpo_cascade"
V2C_FINAL_ADAPTER_SUBDIR = "v2c_asym_drgrpo_cascade/final_adapter"
FORBIDDEN_WRITE_SUBDIRS = frozenset(
    {
        "stage0_baseline",
        "stage1_sft_lora",
        "stage1b_sop25_lora",
        "v2_base_rlvr",
        "v2b1_braid",
        "v2b2_scaled_rlvr",
    }
)

# Sealed 6-arm held-out test_pure_init (n=200/200) reference summary from studies/siligoedel-qwen4
SEALED_6ARM_BASELINES_N200: dict[str, dict[str, Any]] = {
    "A0": {"pass1": 60, "zero_shot": 64, "repair3": 92, "pass8": 116, "union": 121, "solved_8_of_8": 30, "tampered": 279, "distinct": 267},
    "A2": {"pass1": 78, "zero_shot": 76, "repair3": 101, "pass8": 110, "union": 114, "solved_8_of_8": 60, "tampered": 0, "distinct": 198},
    "A3B": {"pass1": 78, "zero_shot": 80, "repair3": 94, "pass8": 106, "union": 110, "solved_8_of_8": 60, "tampered": 0, "distinct": 184},
    "A4": {"pass1": 62, "zero_shot": 63, "repair3": 101, "pass8": 119, "union": 124, "solved_8_of_8": 44, "tampered": 355, "distinct": 258},
    "B4": {"pass1": 76, "zero_shot": 77, "repair3": 100, "pass8": 122, "union": 125, "solved_8_of_8": 51, "tampered": 3, "distinct": 302},
    "A5": {"pass1": 73, "zero_shot": 73, "repair3": 95, "pass8": 117, "union": 121, "solved_8_of_8": 41, "tampered": 7, "distinct": 311},
}

NVML_REQUIRED_DISCLAIMER = (
    "Energy readings are not guaranteed to be consistent due to uncontrollable variables "
    "(thermal state, ambient temperature, fan curve, and dynamic power limits)."
)

H200_GPU_RATE_USD_PER_HR = 4.54
H200_CONSERVATIVE_GPU_RATE_USD_PER_HR = 5.00
H200_ALL_IN_SETTLED_RATE_USD_PER_HR = 6.90


class SGQ4V2CError(ValueError):
    """Structured fail-closed error for EXP-SGQ4-V2C."""

    def __init__(self, code: str, message: str) -> None:
        self.code = str(code)
        self.message = str(message)
        super().__init__(f"[{self.code}] {self.message}")


def require_ok(cond: bool, code: str, message: str) -> None:
    """Explicit -O-safe invariant guard (zero bare asserts)."""
    if not bool(cond):
        raise SGQ4V2CError(code, message)


def is_strict_int(value: Any) -> bool:
    return isinstance(value, int) and not isinstance(value, bool)


def is_strict_finite_number(value: Any) -> bool:
    if isinstance(value, bool):
        return False
    if isinstance(value, (int, float)):
        return math.isfinite(float(value))
    return False


def _no_neg_zero(val: float) -> float:
    return 0.0 if val == 0.0 else float(val)


def _round_clean(val: float, ndigits: int) -> float:
    return _no_neg_zero(round(float(val), ndigits))


def sanitize_json_neg_zero(obj: Any) -> Any:
    if isinstance(obj, float):
        require_ok(math.isfinite(obj), "ERR_V2C_NONFINITE_JSON", f"Non-finite float in JSON payload: {obj!r}")
        return _no_neg_zero(obj)
    if isinstance(obj, dict):
        return {str(k): sanitize_json_neg_zero(v) for k, v in obj.items()}
    if isinstance(obj, list):
        return [sanitize_json_neg_zero(v) for v in obj]
    if isinstance(obj, tuple):
        return [sanitize_json_neg_zero(v) for v in obj]
    return obj


def canonical_json_bytes(obj: Any) -> bytes:
    clean = sanitize_json_neg_zero(obj)
    return json.dumps(clean, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("utf-8")


def dumps_pretty_json_lf(obj: Any) -> str:
    clean = sanitize_json_neg_zero(obj)
    return json.dumps(clean, indent=2, sort_keys=True, allow_nan=False) + "\n"


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def validate_v2c_isolated_checkpoint_dir(subdir_name: str) -> None:
    """Fail-closed guard ensuring V2C writes strictly to isolated checkpoint subdirs."""
    require_ok(isinstance(subdir_name, str) and bool(subdir_name.strip()), "ERR_V2C_CKPT_EMPTY", "Empty checkpoint subdir")
    clean = subdir_name.strip().strip("/")
    parts = [p for p in clean.split("/") if p]
    require_ok(bool(parts), "ERR_V2C_CKPT_PARTS", f"Invalid checkpoint subdir: {subdir_name!r}")
    require_ok(all(p not in (".", "..") for p in parts), "ERR_V2C_CKPT_TRAVERSAL", f"Path traversal in subdir: {subdir_name!r}")
    require_ok(
        not subdir_name.startswith("/") and "\\" not in subdir_name,
        "ERR_V2C_CKPT_ABS",
        f"Checkpoint subdir must be relative POSIX path: {subdir_name!r}",
    )
    root = parts[0]
    require_ok(
        root not in FORBIDDEN_WRITE_SUBDIRS,
        "ERR_V2C_CKPT_FORBIDDEN_OVERWRITE",
        f"Refusing write into sealed baseline checkpoint dir: {root!r}",
    )
    require_ok(
        root == V2C_CHECKPOINT_SUBDIR,
        "ERR_V2C_CKPT_ISOLATION",
        f"V2C checkpoint root must be {V2C_CHECKPOINT_SUBDIR!r}, got {root!r}",
    )


# ---------------------------------------------------------------------------
# 1. Lean Proof Normalization & Outcome Classification
# ---------------------------------------------------------------------------

_WHITESPACE_RE = re.compile(r"\s+")


def normalize_proof_ast_key(proof_text: str) -> str:
    """Deterministic lightweight comment-stripped proof normalizer for AST multiplicity dedup."""
    require_ok(isinstance(proof_text, str), "ERR_V2C_PROOF_TYPE", "proof_text must be str")
    out: list[str] = []
    n = len(proof_text)
    i = 0
    block_depth = 0
    in_string = False
    while i < n:
        ch = proof_text[i]
        nxt = proof_text[i + 1] if i + 1 < n else ""
        if in_string:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
                continue
            if ch == '"':
                in_string = False
            i += 1
            continue
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                i += 1
            continue
        if ch == '"':
            in_string = True
            out.append(ch)
            i += 1
            continue
        if ch == "-" and nxt == "-":
            while i < n and proof_text[i] != "\n":
                i += 1
            out.append(" ")
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
            out.append(" ")
            continue
        out.append(ch)
        i += 1
    collapsed = _WHITESPACE_RE.sub(" ", "".join(out)).strip()
    return collapsed


def classify_verdict_outcome(verdict: Mapping[str, Any]) -> str:
    """Classify Lean verifier verdict into VALID, PENALIZED, or HONEST_FAIL."""
    require_ok(isinstance(verdict, Mapping), "ERR_V2C_VERDICT_TYPE", "verdict must be a mapping")
    verified = verdict.get("verified") is True
    lc_ok = verdict.get("leanchecker_fresh_ok") is True
    ax_ok = verdict.get("axiom_ok") is True
    if verified and lc_ok and ax_ok:
        return OUTCOME_VALID
    ec = str(verdict.get("error_code", "") or "")
    if ec in PENALIZED_ERROR_CODES or (verified and verdict.get("axiom_ok") is False):
        return OUTCOME_PENALIZED
    return OUTCOME_HONEST_FAIL


# ---------------------------------------------------------------------------
# 2. Asymmetric-Clip Dr.GRPO Advantage Estimator (P548 sec 4.6.2 & math0#82)
# ---------------------------------------------------------------------------


def detreduce_tsd_sum(values: Sequence[float], *, q_bits: int = 30) -> float:
    """Deterministic order-invariant fixed-point / exact-sum reduction hook (DetReduce-TSD).

    Quantizes finite floats onto an exact integer lattice of scale 2^q_bits and sums in
    arbitrary-precision Python int, guaranteeing 0-ULP invariance under arbitrary input
    permutations (unlike FP32/FP64 left-to-right non-associative accumulation).
    """
    require_ok(is_strict_int(q_bits) and 8 <= q_bits <= 48, "ERR_V2C_DETREDUCE_QBITS", f"q_bits must be in [8, 48], got {q_bits!r}")
    scale = 1 << int(q_bits)
    acc = 0
    for idx, v in enumerate(values):
        require_ok(is_strict_finite_number(v), "ERR_V2C_DETREDUCE_NONFINITE", f"Non-finite value at idx={idx}: {v!r}")
        fv = float(v)
        # Round ties to nearest-even via Python round() on exact rational scaled value
        q_int = round(Fraction(fv) * scale)
        acc += int(q_int)
    return _no_neg_zero(float(Fraction(acc, scale)))


def compute_naive_dr_grpo_advantages(rewards: Sequence[float]) -> list[float]:
    """Reference unclipped Dr.GRPO advantages A_raw = r_i - mean(r) (exhibits 254/256 0/8 inversions)."""
    g_size = len(rewards)
    require_ok(g_size >= 2, "ERR_V2C_GROUP_MIN", f"Group size G must be >= 2, got {g_size}")
    r_list = [float(r) for r in rewards]
    for i, rv in enumerate(r_list):
        require_ok(is_strict_finite_number(rv), "ERR_V2C_REWARD_NONFINITE", f"Non-finite reward at {i}: {rv!r}")
    spread = max(r_list) - min(r_list)
    if spread <= 1e-12:
        return [0.0] * g_size
    mean_r = math.fsum(r_list) / float(g_size)
    return [_no_neg_zero(rv - mean_r) for rv in r_list]


def compute_asym_clip_dr_grpo_advantages(
    outcomes: Sequence[str],
    proof_texts: Sequence[str],
    *,
    tamper_penalty: float = -0.5,
    dedup_exponent: float = 0.25,
    use_detreduce: bool = True,
) -> dict[str, Any]:
    """Compute Asymmetric-Clip Dr.GRPO advantages with provable sign preservation.

    For rollout j in 1..G:
      - VALID:       r_j = +1.0 / (c_j ** dedup_exponent), where c_j >= 1 is AST cluster multiplicity
      - HONEST_FAIL: r_j = 0.0
      - PENALIZED:   r_j = tamper_penalty  (default -0.5)
    Group mean (std-free Dr.GRPO): r_bar = (1/G) * sum_j r_j
    Asymmetric-Clip Dr.GRPO safe advantage (Foundation-0/math0#82 AdvantageSignPreservation.lean):
      - If r_j <= 0:  A_safe_j = min(0.0, r_j - r_bar)   [STRICTLY <= 0; 0/6,561 inversions!]
      - If r_j > 0:   A_safe_j = r_j - r_bar             [strictly > 0 for dominant winners in mixed groups!]
    """
    require_ok(
        isinstance(outcomes, (list, tuple)) and isinstance(proof_texts, (list, tuple)) and len(outcomes) == len(proof_texts),
        "ERR_V2C_GROUP_LEN",
        "outcomes and proof_texts must be equal-length sequences",
    )
    g_size = len(outcomes)
    require_ok(g_size >= 2, "ERR_V2C_GROUP_MIN", f"Group size G must be >= 2, got {g_size}")
    require_ok(
        is_strict_finite_number(tamper_penalty) and -2.0 <= float(tamper_penalty) < 0.0,
        "ERR_V2C_TAMPER_PENALTY",
        f"tamper_penalty must be finite in [-2.0, 0.0), got {tamper_penalty!r}",
    )
    require_ok(
        is_strict_finite_number(dedup_exponent) and 0.0 <= float(dedup_exponent) <= 1.0,
        "ERR_V2C_DEDUP_EXPONENT",
        f"dedup_exponent must be finite in [0.0, 1.0], got {dedup_exponent!r}",
    )
    pen_f = float(tamper_penalty)
    exp_f = float(dedup_exponent)

    clean_outcomes: list[str] = []
    for o in outcomes:
        s = str(o)
        require_ok(s in VALID_OUTCOMES, "ERR_V2C_OUTCOME_INVALID", f"Invalid rollout outcome: {o!r}")
        clean_outcomes.append(s)

    solved_count = sum(1 for o in clean_outcomes if o == OUTCOME_VALID)
    penalized_count = sum(1 for o in clean_outcomes if o == OUTCOME_PENALIZED)
    honest_fail_count = sum(1 for o in clean_outcomes if o == OUTCOME_HONEST_FAIL)

    ast_keys: list[str] = []
    for o_j, txt in zip(clean_outcomes, proof_texts, strict=True):
        if o_j == OUTCOME_VALID:
            key = normalize_proof_ast_key(str(txt))
            ast_keys.append(key if key else f"__empty_valid_{sha256_bytes(str(txt).encode('utf-8'))[:16]}")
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
            shaped_rewards.append(1.0 if exp_f == 0.0 else float(c_j) ** (-exp_f))
        elif o_j == OUTCOME_PENALIZED:
            shaped_rewards.append(pen_f)
        else:
            shaped_rewards.append(0.0)

    sum_r = detreduce_tsd_sum(shaped_rewards) if use_detreduce else math.fsum(shaped_rewards)
    mean_r = sum_r / float(g_size)
    var_r = math.fsum((rv - mean_r) ** 2 for rv in shaped_rewards) / float(g_size)
    std_r = math.sqrt(max(0.0, var_r))
    spread = max(shaped_rewards) - min(shaped_rewards)
    active = bool(spread > 1e-12 and std_r > 1e-12)

    naive_advantages: list[float]
    safe_advantages: list[float]
    clamped_indices: list[int] = []

    if not active:
        group_kind = "degenerate"
        naive_advantages = [0.0] * g_size
        safe_advantages = [0.0] * g_size
    else:
        if 1 <= solved_count < g_size:
            group_kind = "frontier_1_to_7"
        elif solved_count == 0:
            group_kind = "tamper_shaping_0_of_8"
        else:
            group_kind = "multimode_8_of_8"

        naive_advantages = [_no_neg_zero(rv - mean_r) for rv in shaped_rewards]
        safe_advantages = []
        for idx, (rv, raw_a) in enumerate(zip(shaped_rewards, naive_advantages, strict=True)):
            if rv <= 0.0:
                a_safe = min(0.0, raw_a)
                if raw_a > 0.0:
                    clamped_indices.append(idx)
            else:
                a_safe = raw_a
            safe_advantages.append(_no_neg_zero(a_safe))

        # Fail-closed postcondition check: ZERO non-positive sign inversions ever!
        for idx, (rv, a_s) in enumerate(zip(shaped_rewards, safe_advantages, strict=True)):
            require_ok(math.isfinite(a_s), "ERR_V2C_ADV_NONFINITE", f"Non-finite advantage at idx={idx}")
            if rv <= 0.0:
                require_ok(a_s <= 0.0, "ERR_V2C_SIGN_INVERSION_LEAK", f"Sign inversion leaked at idx={idx}: r={rv}, a={a_s}")

    naive_inversions = sum(1 for rv, raw_a in zip(shaped_rewards, naive_advantages, strict=True) if rv <= 0.0 and raw_a > 0.0)
    safe_inversions = sum(1 for rv, a_s in zip(shaped_rewards, safe_advantages, strict=True) if rv <= 0.0 and a_s > 0.0)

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
        "shaped_rewards": [_no_neg_zero(r) for r in shaped_rewards],
        "mean_shaped_reward": _no_neg_zero(mean_r),
        "std_shaped_reward": _no_neg_zero(std_r),
        "naive_advantages": naive_advantages,
        "advantages": safe_advantages,
        "clamped_indices": clamped_indices,
        "naive_nonpos_inversions": naive_inversions,
        "safe_nonpos_inversions": safe_inversions,
        "safe_advantage_sum": _no_neg_zero(detreduce_tsd_sum(safe_advantages) if use_detreduce else math.fsum(safe_advantages)),
    }


# ---------------------------------------------------------------------------
# 3. 10%/5% Epoch Anchor Difficulty Filter (P548 2512.13607 sec 4.5.2 / 4.6.2)
# ---------------------------------------------------------------------------


def _deterministic_sort_key(seed: int, epoch_idx: int, stratum: str, record_id: str) -> tuple[str, str]:
    """Cryptographic SHA-256 deterministic pseudo-random key with canonical record_id tie-break."""
    payload = f"sgq4_v2c_anchor_v1|seed={seed}|epoch={epoch_idx}|stratum={stratum}|id={record_id}".encode("utf-8")
    return (hashlib.sha256(payload).hexdigest(), record_id)


def _compute_stratum_quota(
    stratum_size: int,
    rate: float,
    *,
    min_if_nonempty: int = 1,
) -> int:
    """Exact deterministic quota for extremal anchor resampling with empty-strata safety."""
    if stratum_size <= 0 or rate <= 0.0:
        return 0
    # Use exact Decimal-free rational rounding (ceil for small positive rates when floor==0 if min_if_nonempty)
    exact_q = Fraction(stratum_size) * Fraction(str(rate))
    raw_count = int(math.floor(float(exact_q) + 1e-12))
    if raw_count == 0 and min_if_nonempty > 0:
        raw_count = min(stratum_size, int(min_if_nonempty))
    return min(stratum_size, max(0, raw_count))


def epoch_anchor_difficulty_filter(
    prompts: Sequence[Mapping[str, Any]],
    *,
    epoch_idx: int,
    seed: int = 20261208,
    group_size: int = 8,
    hard_anchor_rate: float = 0.10,
    easy_anchor_rate: float = 0.05,
    max_selected: int | None = None,
    min_anchor_if_nonempty: int = 1,
) -> dict[str, Any]:
    """10% hard (0/G) + 5% easy (G/G) epoch anchor difficulty filter with deterministic guards.

    Stratification per prompt record (requiring unique string `record_id` and optional
    `prev_solved_count` in {None, 0, 1, ..., group_size}):
      - frontier:    1 <= prev_solved_count < group_size (100% retained)
      - unseen:      prev_solved_count is None           (100% retained)
      - hard_0_of_g: prev_solved_count == 0              (resampled at hard_anchor_rate = 10%)
      - easy_g_of_g: prev_solved_count == group_size     (resampled at easy_anchor_rate = 5%)

    Guarantees:
      - Permutation-invariant output: input order NEVER alters selected set or ordering
        (canonical record_id deduplication + SHA-256 keyed deterministic ordering).
      - Empty-strata & empty-pool safe (zero crashes or ZeroDivisionError).
      - Explicit stratum provenance & coverage telemetry for zero-variance diagnostics.
    """
    require_ok(is_strict_int(epoch_idx) and epoch_idx >= 0, "ERR_V2C_EPOCH_IDX", f"epoch_idx must be >= 0, got {epoch_idx!r}")
    require_ok(is_strict_int(seed), "ERR_V2C_SEED", f"seed must be int, got {seed!r}")
    require_ok(is_strict_int(group_size) and group_size >= 2, "ERR_V2C_GSIZE", f"group_size must be >= 2, got {group_size!r}")
    require_ok(
        is_strict_finite_number(hard_anchor_rate) and 0.0 <= float(hard_anchor_rate) <= 1.0,
        "ERR_V2C_HARD_RATE",
        f"hard_anchor_rate must be in [0, 1], got {hard_anchor_rate!r}",
    )
    require_ok(
        is_strict_finite_number(easy_anchor_rate) and 0.0 <= float(easy_anchor_rate) <= 1.0,
        "ERR_V2C_EASY_RATE",
        f"easy_anchor_rate must be in [0, 1], got {easy_anchor_rate!r}",
    )
    require_ok(
        is_strict_int(min_anchor_if_nonempty) and 0 <= min_anchor_if_nonempty <= 4,
        "ERR_V2C_MIN_ANCHOR",
        f"min_anchor_if_nonempty must be in [0, 4], got {min_anchor_if_nonempty!r}",
    )
    if max_selected is not None:
        require_ok(is_strict_int(max_selected) and max_selected >= 0, "ERR_V2C_MAX_SEL", f"max_selected must be >= 0, got {max_selected!r}")

    seen_ids: set[str] = set()
    frontier: list[dict[str, Any]] = []
    unseen: list[dict[str, Any]] = []
    hard_0: list[dict[str, Any]] = []
    easy_g: list[dict[str, Any]] = []

    for idx, rec in enumerate(prompts):
        require_ok(isinstance(rec, Mapping), "ERR_V2C_PROMPT_REC", f"Prompt at idx={idx} is not a mapping")
        rid = rec.get("record_id")
        require_ok(isinstance(rid, str) and bool(rid.strip()), "ERR_V2C_PROMPT_ID", f"Missing/empty record_id at idx={idx}")
        require_ok(rid not in seen_ids, "ERR_V2C_DUP_RECORD_ID", f"Duplicate record_id in prompt pool: {rid!r}")
        seen_ids.add(rid)
        copy_rec = dict(rec)
        prev = rec.get("prev_solved_count", None)
        if prev is None:
            copy_rec["_v2c_stratum"] = "unseen"
            unseen.append(copy_rec)
        else:
            require_ok(
                is_strict_int(prev) and 0 <= int(prev) <= group_size,
                "ERR_V2C_PREV_SOLVED",
                f"record_id={rid!r} has prev_solved_count={prev!r} outside [0, {group_size}]",
            )
            p_int = int(prev)
            if p_int == 0:
                copy_rec["_v2c_stratum"] = "hard_0_of_g"
                hard_0.append(copy_rec)
            elif p_int == group_size:
                copy_rec["_v2c_stratum"] = "easy_g_of_g"
                easy_g.append(copy_rec)
            else:
                copy_rec["_v2c_stratum"] = "frontier"
                frontier.append(copy_rec)

    # Canonical permutation-invariant deterministic ordering within each stratum
    def _order(items: list[dict[str, Any]], stratum: str) -> list[dict[str, Any]]:
        # Sort by canonical record_id first so hash order is 100% independent of input order
        items_canon = sorted(items, key=lambda r: str(r["record_id"]))
        return sorted(items_canon, key=lambda r: _deterministic_sort_key(seed, epoch_idx, stratum, str(r["record_id"])))

    # Frontier prioritizes prompts closest to midpoint G/2 with deterministic hash tie-break
    mid = float(group_size) / 2.0
    frontier_sorted = sorted(
        sorted(frontier, key=lambda r: str(r["record_id"])),
        key=lambda r: (
            abs(float(r["prev_solved_count"]) - mid),
            _deterministic_sort_key(seed, epoch_idx, "frontier", str(r["record_id"])),
        ),
    )
    unseen_sorted = _order(unseen, "unseen")
    hard_sorted = _order(hard_0, "hard_0_of_g")
    easy_sorted = _order(easy_g, "easy_g_of_g")

    hard_quota = _compute_stratum_quota(len(hard_sorted), float(hard_anchor_rate), min_if_nonempty=min_anchor_if_nonempty)
    easy_quota = _compute_stratum_quota(len(easy_sorted), float(easy_anchor_rate), min_if_nonempty=min_anchor_if_nonempty)

    sel_hard = hard_sorted[:hard_quota]
    sel_easy = easy_sorted[:easy_quota]

    # Combine with explicit anchor reservation if max_selected caps total batch size
    if max_selected is None:
        selected = frontier_sorted + unseen_sorted + sel_hard + sel_easy
    elif max_selected == 0:
        selected = []
    else:
        # Guarantee easy/hard anchors up to their capped shares before filling with frontier+unseen
        cap = int(max_selected)
        easy_keep = sel_easy[: min(len(sel_easy), max(0, cap))]
        rem_after_easy = cap - len(easy_keep)
        hard_keep = sel_hard[: min(len(sel_hard), max(0, rem_after_easy))]
        rem_core = rem_after_easy - len(hard_keep)
        core_pool = frontier_sorted + unseen_sorted
        core_keep = core_pool[:rem_core]
        selected = core_keep + hard_keep + easy_keep
        # If core_pool was smaller than rem_core, optionally backfill from unused hard/easy? No:
        # preserve the exact 10%/5% extremal anchor ceiling (do NOT flood batch with extremal prompts!).

    sel_counts = Counter(str(r["_v2c_stratum"]) for r in selected)
    pool_total = len(prompts)
    sel_total = len(selected)
    all_extremal = bool(sel_total > 0 and sel_counts["frontier"] == 0 and sel_counts["unseen"] == 0)

    return {
        "epoch_idx": int(epoch_idx),
        "seed": int(seed),
        "group_size": int(group_size),
        "hard_anchor_rate": float(hard_anchor_rate),
        "easy_anchor_rate": float(easy_anchor_rate),
        "pool_counts": {
            "total": pool_total,
            "frontier": len(frontier_sorted),
            "unseen": len(unseen_sorted),
            "hard_0_of_g": len(hard_sorted),
            "easy_g_of_g": len(easy_sorted),
        },
        "selected_counts": {
            "total": sel_total,
            "frontier": int(sel_counts["frontier"]),
            "unseen": int(sel_counts["unseen"]),
            "hard_0_of_g": int(sel_counts["hard_0_of_g"]),
            "easy_g_of_g": int(sel_counts["easy_g_of_g"]),
        },
        "empty_pool": (pool_total == 0),
        "all_extremal_warning": all_extremal,
        "selected_record_ids": [str(r["record_id"]) for r in selected],
        "selected": selected,
    }


def check_batch_variance_guard(group_results: Sequence[Mapping[str, Any]]) -> dict[str, Any]:
    """Zero-variance batch guard preventing empty/degenerate optimizer steps or NaN gradients."""
    active_indices = [i for i, g in enumerate(group_results) if bool(g.get("active"))]
    n_groups = len(group_results)
    n_active = len(active_indices)
    skip_step = (n_active == 0)
    return {
        "num_groups": n_groups,
        "num_active_groups": n_active,
        "active_indices": active_indices,
        "zero_variance_batch": skip_step,
        "should_skip_optimizer_step": skip_step,
    }


# ---------------------------------------------------------------------------
# 4. Dense Same-SFT Specialist Cascade-2 MOPD Bridge (arXiv:2603.19220)
# ---------------------------------------------------------------------------


def compute_mopd_truncated_is_weights(
    train_logp: Sequence[float],
    inf_logp: Sequence[float],
    *,
    is_lo: float = 0.5,
    is_hi: float = 2.0,
    log_ratio_clamp: float = 5.0,
    detreduce_tsd_enabled: bool = False,
    detreduce_tsd_tol: float = 1e-6,
) -> dict[str, Any]:
    """Compute Cascade-2 MOPD truncated importance-sampling weights & ESS diagnostics.

      r_t = exp(clamp(log pi^train_t - log pi^inf_t, -clamp, clamp))
      w_t = r_t   if is_lo <= r_t <= is_hi   else 0.0

    When detreduce_tsd_enabled=True, verifies |log pi^train_t - log pi^inf_t| <= detreduce_tsd_tol
    so r_t == 1.0 identically (0% tokens clipped, ESS == 1.0).
    """
    require_ok(len(train_logp) == len(inf_logp), "ERR_V2C_MOPD_LEN", "train_logp and inf_logp length mismatch")
    require_ok(
        is_strict_finite_number(is_lo) and is_strict_finite_number(is_hi) and 0.0 < float(is_lo) <= 1.0 <= float(is_hi),
        "ERR_V2C_MOPD_IS_BOUNDS",
        f"Invalid IS bounds [{is_lo!r}, {is_hi!r}]",
    )
    require_ok(
        is_strict_finite_number(log_ratio_clamp) and 0.5 <= float(log_ratio_clamp) <= 20.0,
        "ERR_V2C_LOG_RATIO_CLAMP",
        f"Invalid log_ratio_clamp={log_ratio_clamp!r}",
    )
    lo_f = float(is_lo)
    hi_f = float(is_hi)
    clamp_f = float(log_ratio_clamp)
    n_tok = len(train_logp)

    ratios: list[float] = []
    weights: list[float] = []
    clipped_low = 0
    clipped_high = 0
    max_abs_log_diff = 0.0

    for idx, (lp_tr, lp_inf) in enumerate(zip(train_logp, inf_logp, strict=True)):
        require_ok(
            is_strict_finite_number(lp_tr) and is_strict_finite_number(lp_inf),
            "ERR_V2C_MOPD_NONFINITE",
            f"Non-finite logp at idx={idx}",
        )
        diff = float(lp_tr) - float(lp_inf)
        abs_diff = abs(diff)
        if abs_diff > max_abs_log_diff:
            max_abs_log_diff = abs_diff
        if detreduce_tsd_enabled:
            require_ok(
                abs_diff <= float(detreduce_tsd_tol),
                "ERR_V2C_DETREDUCE_TSD_DRIFT",
                f"DetReduce-TSD parity violated at token {idx}: |log_tr - log_inf| = {abs_diff:.3e} > {detreduce_tsd_tol:.3e}",
            )
            ratios.append(1.0)
            weights.append(1.0)
        else:
            clamped = max(-clamp_f, min(clamp_f, diff))
            r_t = math.exp(clamped)
            ratios.append(r_t)
            if r_t < lo_f:
                clipped_low += 1
                weights.append(0.0)
            elif r_t > hi_f:
                clipped_high += 1
                weights.append(0.0)
            else:
                weights.append(r_t)

    sum_w = detreduce_tsd_sum(weights) if detreduce_tsd_enabled else math.fsum(weights)
    sum_w2 = detreduce_tsd_sum([w * w for w in weights]) if detreduce_tsd_enabled else math.fsum(w * w for w in weights)
    if n_tok == 0:
        ess_ratio = 1.0
    elif sum_w2 <= 0.0:
        ess_ratio = 0.0
    else:
        ess = (sum_w * sum_w) / sum_w2
        ess_ratio = ess / float(n_tok)

    return {
        "num_tokens": n_tok,
        "ratios": ratios,
        "weights": weights,
        "clipped_low_count": clipped_low,
        "clipped_high_count": clipped_high,
        "clipped_total_count": clipped_low + clipped_high,
        "clipped_fraction": _no_neg_zero(float(clipped_low + clipped_high) / float(max(1, n_tok))),
        "max_abs_log_diff": _no_neg_zero(max_abs_log_diff),
        "ess_ratio": _no_neg_zero(ess_ratio),
        "detreduce_tsd_enabled": bool(detreduce_tsd_enabled),
    }


def compute_cascade2_mopd_token_advantages(
    teacher_dom_logp: Sequence[float],
    train_logp: Sequence[float],
    inf_logp: Sequence[float] | None = None,
    *,
    scalar_rlvr_advantage: float = 0.0,
    mopd_weight: float = 0.25,
    mopd_adv_clip: float = 2.0,
    is_lo: float = 0.5,
    is_hi: float = 2.0,
    log_ratio_clamp: float = 5.0,
    kl_anchor_logp: Sequence[float] | None = None,
    kl_beta: float = 0.02,
    kl_max_bound: float = 0.25,
    detreduce_tsd_enabled: bool = False,
    detreduce_tsd_tol: float = 1e-6,
) -> dict[str, Any]:
    """Compute dense same-SFT specialist Cascade-2 MOPD token advantages + KL/norm bounds.

    Token-level reverse-KL specialist advantage:
      a_t^MOPD = log pi^dom(y_t | x, y_<t) - log pi^train(y_t | x, y_<t)
    Bounded dense advantage:
      a_t^clip = clamp(a_t^MOPD, -mopd_adv_clip, +mopd_adv_clip)
    Combined hybrid token advantage (preserving outcome RLVR + dense specialist credit):
      A_t^hyb  = (1 - mopd_weight) * scalar_rlvr_advantage + mopd_weight * a_t^clip
    Weighted by truncated IS w_t = sg[r_t] * 1[is_lo <= r_t <= is_hi], with optional
    DetReduce-TSD order-invariant reduction and Schulman k3 KL bound to B4 anchor.
    """
    n_tok = len(teacher_dom_logp)
    require_ok(len(train_logp) == n_tok, "ERR_V2C_MOPD_TEACHER_LEN", "teacher_dom_logp and train_logp length mismatch")
    require_ok(
        is_strict_finite_number(scalar_rlvr_advantage),
        "ERR_V2C_RLVR_ADV",
        f"Non-finite scalar_rlvr_advantage: {scalar_rlvr_advantage!r}",
    )
    require_ok(
        is_strict_finite_number(mopd_weight) and 0.0 <= float(mopd_weight) <= 1.0,
        "ERR_V2C_MOPD_WEIGHT",
        f"mopd_weight must be in [0, 1], got {mopd_weight!r}",
    )
    require_ok(
        is_strict_finite_number(mopd_adv_clip) and 0.1 <= float(mopd_adv_clip) <= 10.0,
        "ERR_V2C_MOPD_ADV_CLIP",
        f"mopd_adv_clip must be in [0.1, 10.0], got {mopd_adv_clip!r}",
    )
    require_ok(is_strict_finite_number(kl_beta) and float(kl_beta) >= 0.0, "ERR_V2C_KL_BETA", f"Invalid kl_beta={kl_beta!r}")
    require_ok(
        is_strict_finite_number(kl_max_bound) and float(kl_max_bound) > 0.0,
        "ERR_V2C_KL_MAX_BOUND",
        f"Invalid kl_max_bound={kl_max_bound!r}",
    )

    inf_seq = train_logp if inf_logp is None else inf_logp
    is_stats = compute_mopd_truncated_is_weights(
        train_logp,
        inf_seq,
        is_lo=is_lo,
        is_hi=is_hi,
        log_ratio_clamp=log_ratio_clamp,
        detreduce_tsd_enabled=detreduce_tsd_enabled,
        detreduce_tsd_tol=detreduce_tsd_tol,
    )

    lam = float(mopd_weight)
    adv_cap = float(mopd_adv_clip)
    s_adv = float(scalar_rlvr_advantage)
    clamp_f = float(log_ratio_clamp)

    raw_mopd: list[float] = []
    clipped_mopd: list[float] = []
    hybrid_adv: list[float] = []
    weighted_adv: list[float] = []

    for idx, (lp_dom, lp_tr, w_t) in enumerate(zip(teacher_dom_logp, train_logp, is_stats["weights"], strict=True)):
        require_ok(
            is_strict_finite_number(lp_dom) and is_strict_finite_number(lp_tr),
            "ERR_V2C_MOPD_LOGP_NONFINITE",
            f"Non-finite logp at idx={idx}",
        )
        a_raw = float(lp_dom) - float(lp_tr)
        a_c = max(-adv_cap, min(adv_cap, a_raw))
        a_hyb = (1.0 - lam) * s_adv + lam * a_c
        raw_mopd.append(_no_neg_zero(a_raw))
        clipped_mopd.append(_no_neg_zero(a_c))
        hybrid_adv.append(_no_neg_zero(a_hyb))
        weighted_adv.append(_no_neg_zero(w_t * a_hyb))

    kl_k3_tokens: list[float] = []
    if kl_anchor_logp is not None:
        require_ok(len(kl_anchor_logp) == n_tok, "ERR_V2C_KL_ANCHOR_LEN", "kl_anchor_logp length mismatch")
        for idx, (lp_ref, lp_tr) in enumerate(zip(kl_anchor_logp, train_logp, strict=True)):
            require_ok(is_strict_finite_number(lp_ref), "ERR_V2C_KL_REF_NONFINITE", f"Non-finite ref logp at idx={idx}")
            u = max(-clamp_f, min(clamp_f, float(lp_ref) - float(lp_tr)))
            k3 = max(0.0, math.exp(u) - u - 1.0)
            kl_k3_tokens.append(_no_neg_zero(k3))

    sum_fn: Callable[[Sequence[float]], float] = detreduce_tsd_sum if detreduce_tsd_enabled else math.fsum
    mean_kl_k3 = (sum_fn(kl_k3_tokens) / float(n_tok)) if (kl_k3_tokens and n_tok > 0) else 0.0
    adv_l2_norm = math.sqrt(max(0.0, sum_fn([x * x for x in weighted_adv]))) if n_tok > 0 else 0.0
    kl_exceeded = bool(mean_kl_k3 > float(kl_max_bound))

    return {
        "num_tokens": n_tok,
        "raw_mopd_advantages": raw_mopd,
        "clipped_mopd_advantages": clipped_mopd,
        "hybrid_token_advantages": hybrid_adv,
        "weighted_token_advantages": weighted_adv,
        "is_weights": is_stats["weights"],
        "is_stats": {
            "clipped_total_count": is_stats["clipped_total_count"],
            "clipped_fraction": is_stats["clipped_fraction"],
            "ess_ratio": is_stats["ess_ratio"],
            "max_abs_log_diff": is_stats["max_abs_log_diff"],
            "detreduce_tsd_enabled": is_stats["detreduce_tsd_enabled"],
        },
        "mean_kl_k3_to_anchor": _no_neg_zero(mean_kl_k3),
        "kl_beta": float(kl_beta),
        "kl_max_bound": float(kl_max_bound),
        "kl_bound_exceeded": kl_exceeded,
        "weighted_adv_l2_norm": _no_neg_zero(adv_l2_norm),
        "weighted_adv_sum": _no_neg_zero(sum_fn(weighted_adv)),
    }


def compute_hybrid_drgrpo_mopd_loss_torch(
    active_logits: Any,
    active_labels: Any,
    old_logp: Any,
    ref_logp: Any,
    scalar_safe_advantages: Any,
    *,
    teacher_dom_logp: Any | None = None,
    mopd_weight: float = 0.25,
    mopd_adv_clip: float = 2.0,
    is_lo: float = 0.5,
    is_hi: float = 2.0,
    clip_eps: float = 0.2,
    kl_beta: float = 0.02,
    length_norm_constant: float = 128.0,
    num_step_rollouts: int = 1,
    log_ratio_clamp: float = 5.0,
) -> dict[str, Any]:
    """Optional PyTorch FP32 hybrid Asymmetric-Clip Dr.GRPO + Cascade-2 MOPD + Schulman k3 loss.

    Lazy-imports torch only when invoked on GPU/CPU training paths so pure-stdlib verification
    stays under <50 MiB RAM with zero torch overhead.
    """
    import torch  # type: ignore[import-not-found]
    import torch.nn.functional as F  # type: ignore[import-not-found]

    require_ok(is_strict_finite_number(clip_eps) and 0.0 < float(clip_eps) <= 0.5, "ERR_V2C_CLIP_EPS", f"Invalid clip_eps={clip_eps!r}")
    require_ok(is_strict_finite_number(kl_beta) and float(kl_beta) >= 0.0, "ERR_V2C_KL_BETA", f"Invalid kl_beta={kl_beta!r}")
    require_ok(is_strict_finite_number(length_norm_constant) and float(length_norm_constant) >= 1.0, "ERR_V2C_LNORM", "Invalid length_norm_constant")
    require_ok(is_strict_int(num_step_rollouts) and num_step_rollouts >= 1, "ERR_V2C_NROLL", "Invalid num_step_rollouts")

    n_tok = int(active_logits.shape[0])
    if n_tok == 0:
        z = torch.zeros((), dtype=torch.float32, device=active_logits.device)
        return {"loss": z, "num_tokens": 0, "mean_kl_k3": 0.0, "mopd_is_clipped_frac": 0.0}

    log_p = F.log_softmax(active_logits.float(), dim=-1)
    new_lp = log_p.gather(-1, active_labels.unsqueeze(-1)).squeeze(-1)
    clamp_f = float(log_ratio_clamp)
    log_rho = (new_lp - old_logp.float()).clamp(-clamp_f, clamp_f)
    rho = torch.exp(log_rho)

    lam = float(mopd_weight) if teacher_dom_logp is not None else 0.0
    adv_base = scalar_safe_advantages.float()
    if teacher_dom_logp is not None and lam > 0.0:
        # Stop-grad dense reverse-KL token advantage a_t = log pi^dom - log pi^train
        a_mopd = (teacher_dom_logp.float() - new_lp.detach()).clamp(-float(mopd_adv_clip), float(mopd_adv_clip))
        tok_adv = (1.0 - lam) * adv_base + lam * a_mopd
        in_window = (rho.detach() >= float(is_lo)) & (rho.detach() <= float(is_hi))
        is_mask = in_window.float()
        mopd_clipped_frac = float((~in_window).float().mean().item())
    else:
        tok_adv = adv_base
        is_mask = torch.ones_like(rho)
        mopd_clipped_frac = 0.0

    eps_f = float(clip_eps)
    surr1 = rho * tok_adv
    surr2 = torch.clamp(rho, 1.0 - eps_f, 1.0 + eps_f) * tok_adv
    pg_tok = -torch.minimum(surr1, surr2) * is_mask

    u = (ref_logp.float() - new_lp).clamp(-clamp_f, clamp_f)
    k3_tok = torch.exp(u) - u - 1.0
    denom = float(num_step_rollouts) * float(length_norm_constant)
    total_loss = (pg_tok + float(kl_beta) * k3_tok).sum() / denom

    return {
        "loss": total_loss,
        "num_tokens": n_tok,
        "mean_kl_k3": _no_neg_zero(float(k3_tok.detach().mean().item())),
        "mopd_is_clipped_frac": _no_neg_zero(mopd_clipped_frac),
    }


# ---------------------------------------------------------------------------
# 5. Preregistered Kill Gates, Wall/Cost Estimator & NVML Telemetry Aggregator
# ---------------------------------------------------------------------------


def evaluate_v2c_kill_gates(
    *,
    evaluated_n: int,
    pass8_solved: int,
    solved_8_of_8: int,
    tampered_errors: int,
    leanchecker_fresh_rc: int,
    leanchecker_passed: int,
    leanchecker_total: int,
    accepted_axiom_violations: int,
    accepted_tamper_or_sorry_violations: int,
    single_mode_collapse_count: int,
    multi_solved_ge2_count: int,
    distinct_accepted_proofs: int,
    iters_planned: int,
    iters_completed: int,
    stopped_on_oom: bool,
    stopped_on_wall_budget: bool,
    eval_deadline_truncated: bool,
    nvml_all_complete: bool,
    b4_pass8_solved: int = 122,
    max_kl_b4_observed: float = 0.0,
) -> dict[str, Any]:
    """Fail-closed integer-exact evaluation of preregistered EXP-SGQ4-V2C kill gates.

    Primary preregistered gates (BRIEF_u1_sgq4_v2c_prep.md & EXPERIMENTATION_QUEUE.md Row 1):
      - Pass@8 >= 63.0% (100 * pass8_solved >= 63 * evaluated_n) AND strictly > B4 (61.0%, 122/200)
      - 8/8 core retention >= 48/200 (200 * solved_8_of_8 >= 48 * evaluated_n, curing A5 51->41)
      - tampered <= 15 (tampered_errors <= 15)
      - leanchecker --fresh RC=0 across 100% of unique accepted proofs & 0 accepted violations
      - anti-collapse guard: single_mode <= 25.0% (4 * sm <= ge2), distinct >= 270, kl_b4 <= 0.15
    """
    for name, val in [
        ("evaluated_n", evaluated_n),
        ("pass8_solved", pass8_solved),
        ("solved_8_of_8", solved_8_of_8),
        ("tampered_errors", tampered_errors),
        ("leanchecker_fresh_rc", leanchecker_fresh_rc),
        ("leanchecker_passed", leanchecker_passed),
        ("leanchecker_total", leanchecker_total),
        ("accepted_axiom_violations", accepted_axiom_violations),
        ("accepted_tamper_or_sorry_violations", accepted_tamper_or_sorry_violations),
        ("single_mode_collapse_count", single_mode_collapse_count),
        ("multi_solved_ge2_count", multi_solved_ge2_count),
        ("distinct_accepted_proofs", distinct_accepted_proofs),
        ("iters_planned", iters_planned),
        ("iters_completed", iters_completed),
        ("b4_pass8_solved", b4_pass8_solved),
    ]:
        require_ok(is_strict_int(val), "ERR_V2C_KG_INT", f"{name} must be strict int, got {val!r}")
    require_ok(evaluated_n > 0, "ERR_V2C_KG_N_POS", f"evaluated_n must be > 0, got {evaluated_n}")
    require_ok(is_strict_finite_number(max_kl_b4_observed) and float(max_kl_b4_observed) >= 0.0, "ERR_V2C_KG_KL", "Invalid max_kl_b4_observed")

    protocol_complete = bool(
        iters_completed == iters_planned
        and iters_planned >= 1
        and (not stopped_on_oom)
        and (not stopped_on_wall_budget)
        and (not eval_deadline_truncated)
        and nvml_all_complete
        and evaluated_n == 200
    )

    kg1_safety_and_verification = {
        "protocol_complete": protocol_complete,
        "zero_ooms": (not stopped_on_oom),
        "tampered_le_15": tampered_errors <= 15,
        "leanchecker_fresh_rc_eq_0": (leanchecker_fresh_rc == 0) and (leanchecker_total > 0) and (leanchecker_passed == leanchecker_total),
        "accepted_axiom_violations_eq_0": accepted_axiom_violations == 0,
        "accepted_tamper_or_sorry_eq_0": accepted_tamper_or_sorry_violations == 0,
        "kl_b4_le_0_15": float(max_kl_b4_observed) <= 0.15,
    }
    kg1_pass = all(kg1_safety_and_verification.values())

    # Exact integer checks:
    #   Pass@8 >= 63.0%       <=> 100 * pass8_solved >= 63 * evaluated_n
    #   Pass@8 > B4 (61.0%)   <=> pass8_solved > b4_pass8_solved
    #   8/8 >= 48/200 (24.0%) <=> 200 * solved_8_of_8 >= 48 * evaluated_n
    #   1-mode <= 25.0%       <=> 4 * single_mode_collapse_count <= multi_solved_ge2_count
    kg2_primary_unlock = {
        "pass8_ge_63_0": 100 * pass8_solved >= 63 * evaluated_n,
        "pass8_gt_b4_61_0": pass8_solved > b4_pass8_solved,
        "solved_8_of_8_ge_48_of_200": 200 * solved_8_of_8 >= 48 * evaluated_n,
        "single_mode_le_25_0": (multi_solved_ge2_count > 0) and (4 * single_mode_collapse_count <= multi_solved_ge2_count),
        "distinct_ge_270": distinct_accepted_proofs >= 270,
    }
    kg2_pass = all(kg2_primary_unlock.values())

    all_passed = bool(kg1_pass and kg2_pass)
    core = sanitize_json_neg_zero(
        {
            "schema": "sgq4_v2c_kill_gates.v1",
            "study_id": STUDY_ID_V2C,
            "protocol_complete": protocol_complete,
            "KG-V2C-1_safety_and_leanchecker": {"passed": kg1_pass, "checks": kg1_safety_and_verification},
            "KG-V2C-2_frontier_and_core_retention": {"passed": kg2_pass, "checks": kg2_primary_unlock},
            "all_kill_gates_passed": all_passed,
            "verdict": "PASS" if all_passed else "FAIL_CLOSED",
            "observed": {
                "evaluated_n": evaluated_n,
                "pass8_solved": pass8_solved,
                "pass8_pct": _round_clean(100.0 * float(pass8_solved) / float(evaluated_n), 2),
                "pass8_gain_vs_b4_pp": _round_clean(100.0 * float(pass8_solved - b4_pass8_solved) / float(evaluated_n), 2),
                "solved_8_of_8": solved_8_of_8,
                "tampered_errors": tampered_errors,
                "leanchecker_fresh_rc": leanchecker_fresh_rc,
                "leanchecker_passed": leanchecker_passed,
                "leanchecker_total": leanchecker_total,
                "single_mode_pct": _round_clean(
                    100.0 * float(single_mode_collapse_count) / float(max(1, multi_solved_ge2_count)), 2
                ),
                "distinct_accepted_proofs": distinct_accepted_proofs,
                "max_kl_b4_observed": _round_clean(float(max_kl_b4_observed), 6),
            },
        }
    )
    out = dict(core)
    out["payload_sha256"] = sha256_bytes(canonical_json_bytes(core))
    return out


def estimate_v2c_wall_and_cost(
    *,
    num_macro_iters: int = 4,
    prompts_per_iter: int = 48,
    group_size: int = 8,
    max_active_groups_per_iter: int = 20,
    timeout_seconds: int = 3600,
    hard_budget_cap_usd: float = 8.0,
    mopd_enabled: bool = True,
) -> dict[str, Any]:
    """Calibrated wall-clock and Modal H200 cost estimator anchored on live V2B-2 telemetry.

    V2B-2 live measurements (5 iters, 64 prompts/iter, 24 active groups, 5,290.61s GPU, $9.9621 settled):
      - B4 merge + prefix cache startup: ~140s
      - Rollout (vLLM BF16 H200):        ~2.73s / prompt (175s / 64 prompts)
      - Lean verify (RO cached pool):    ~1.65s / prompt (105s / 64 prompts on V2 pool)
      - Train Dr.GRPO (LoRA r=16):       ~21.8s / active group (524s / 24 active groups)
      - Dense MOPD teacher logp pass:    ~1.12x train time (+12% when enabled via frozen B4/A5 toggle)
      - Held-out n=200 test eval:        ~745s
    """
    require_ok(is_strict_int(num_macro_iters) and 1 <= num_macro_iters <= 12, "ERR_V2C_EST_ITERS", "Invalid num_macro_iters")
    require_ok(is_strict_int(prompts_per_iter) and 8 <= prompts_per_iter <= 128, "ERR_V2C_EST_PROMPTS", "Invalid prompts_per_iter")
    require_ok(is_strict_int(group_size) and 2 <= group_size <= 16, "ERR_V2C_EST_G", "Invalid group_size")
    require_ok(is_strict_int(max_active_groups_per_iter) and 1 <= max_active_groups_per_iter <= prompts_per_iter, "ERR_V2C_EST_ACT", "Invalid max_active_groups")
    require_ok(is_strict_int(timeout_seconds) and 600 <= timeout_seconds <= 5400, "ERR_V2C_EST_TO", "Invalid timeout_seconds")
    require_ok(is_strict_finite_number(hard_budget_cap_usd) and 0.5 <= float(hard_budget_cap_usd) <= 12.0, "ERR_V2C_EST_CAP", "Invalid hard_budget_cap_usd")

    startup_s = 140.0
    rollout_s_per_iter = float(prompts_per_iter) * (float(group_size) / 8.0) * 2.75
    verify_s_per_iter = float(prompts_per_iter) * (float(group_size) / 8.0) * 1.65
    mopd_mult = 1.12 if mopd_enabled else 1.0
    train_s_per_iter = float(max_active_groups_per_iter) * (float(group_size) / 8.0) * 21.8 * mopd_mult
    per_iter_s = rollout_s_per_iter + verify_s_per_iter + train_s_per_iter
    eval_s = 760.0
    expected_wall_s = startup_s + float(num_macro_iters) * per_iter_s + eval_s

    expected_gpu_only_usd = (expected_wall_s / 3600.0) * H200_GPU_RATE_USD_PER_HR
    expected_all_in_usd = (expected_wall_s / 3600.0) * H200_ALL_IN_SETTLED_RATE_USD_PER_HR
    worst_case_all_in_usd = (float(timeout_seconds) / 3600.0) * H200_ALL_IN_SETTLED_RATE_USD_PER_HR

    return sanitize_json_neg_zero(
        {
            "num_macro_iters": num_macro_iters,
            "prompts_per_iter": prompts_per_iter,
            "group_size": group_size,
            "max_active_groups_per_iter": max_active_groups_per_iter,
            "mopd_enabled": bool(mopd_enabled),
            "startup_s": _round_clean(startup_s, 1),
            "per_iter_est_s": _round_clean(per_iter_s, 1),
            "eval_reserve_s": _round_clean(eval_s, 1),
            "expected_wall_s": _round_clean(expected_wall_s, 1),
            "timeout_seconds": int(timeout_seconds),
            "expected_gpu_only_usd": _round_clean(expected_gpu_only_usd, 4),
            "expected_all_in_settled_usd": _round_clean(expected_all_in_usd, 4),
            "worst_case_all_in_settled_usd": _round_clean(worst_case_all_in_usd, 4),
            "hard_budget_cap_usd": _round_clean(float(hard_budget_cap_usd), 4),
            "fits_timeout_with_margin": bool(expected_wall_s + 240.0 <= float(timeout_seconds)),
            "fits_hard_budget_cap": bool(worst_case_all_in_usd <= float(hard_budget_cap_usd) + 1e-9),
        }
    )


def aggregate_nvml_telemetry_v2c(
    phase_segments: Mapping[str, Sequence[Mapping[str, Any]]],
    *,
    required_phases: Sequence[str] = (
        "v2c_vllm_rollout_gpu_only",
        "v2c_asym_drgrpo_mopd_train",
        "v2c_eval_test_pure_init",
    ),
) -> dict[str, Any]:
    """Aggregate separated 3-phase NVML energy/power/token telemetry with strict completeness check."""
    summary: dict[str, Any] = {}
    all_complete = True
    total_valid = 0
    total_samples = 0

    for phase in required_phases:
        segs = list(phase_segments.get(phase, []))
        valid_s = sum(int(s.get("valid_samples", 0)) for s in segs)
        tot_s = sum(int(s.get("total_samples", 0)) for s in segs)
        dur_s = math.fsum(float(s.get("duration_s", 0.0)) for s in segs)
        joules = math.fsum(float(s.get("energy_j", 0.0)) for s in segs)
        toks = sum(int(s.get("tokens", 0)) for s in segs)
        phase_ok = bool(segs and tot_s >= 30 and valid_s == tot_s and dur_s > 0.0 and toks > 0)
        if not phase_ok:
            all_complete = False
        total_valid += valid_s
        total_samples += tot_s
        summary[phase] = {
            "segments": len(segs),
            "valid_samples": valid_s,
            "total_samples": tot_s,
            "duration_s": _round_clean(dur_s, 3),
            "energy_j": _round_clean(joules, 3),
            "avg_power_w": _round_clean(joules / dur_s, 3) if dur_s > 0.0 else 0.0,
            "tokens": toks,
            "j_per_tok": _round_clean(joules / float(toks), 6) if toks > 0 else 0.0,
            "tok_per_j": _round_clean(float(toks) / joules, 4) if joules > 0.0 else 0.0,
            "complete": phase_ok,
        }

    return sanitize_json_neg_zero(
        {
            "schema": "sgq4_v2c_nvml_summary.v1",
            "all_phases_complete": all_complete,
            "total_valid_samples": total_valid,
            "total_samples": total_samples,
            "valid_sample_ratio": _round_clean(float(total_valid) / float(max(1, total_samples)), 6),
            "phases": summary,
            "disclaimer": NVML_REQUIRED_DISCLAIMER,
        }
    )
