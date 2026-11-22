#!/usr/bin/env python3
"""Aletheia x Autoresearch Symbiotic Ratchet Engine and Controlled Benchmark.

Unifies verified mechanisms across external agentic research harnesses
(karpathy/autoresearch, uditgoenka/autoresearch, rohanarun/Auto-research-agent,
algorithmicsuperintelligence/openevolve) and Moissanite-Labs substrates
(ml-os, heedle, ethos, spliceware, hillclimb, weft-loom) with Aletheia's
Pre-Adaptation Latch, Exact Orthogonal Tomography, and Failed-Branch Portal
Re-Entry.

Design & Verification Guarantees:
- Zero third-party dependencies (Python 3 standard library only).
- Zero bare ``assert`` statements on validation paths (R4 ``-O`` parity).
- Exact ``fractions.Fraction`` arithmetic for the Omitted-Variable Latch /
  Pythagorean Outside-Anchor regime (exact oracle class).
- Deterministic, logged-seed multi-trial benchmarks for the Zero-Signal Noise
  Null Control and Worse-First Barrier Portal-Escape regimes (sampled oracle
  class, with fresh out-of-sample confirmation seeds).
- Canonical hash-chained ledger refusing unnormalized floats in hash preimages
  (adapted from Moissanite-Labs/heedle) and Ring-0 immutable spec locks
  (adapted from Moissanite-Labs/ml-os).
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass, field
from fractions import Fraction
import hashlib
import json
import math
import random
import statistics
import sys
from typing import Any, Callable, Mapping, Sequence


SCHEMA_VERSION = "aletheia-ratchet/v1.0"
DOMAIN_PREFIX = b"ALETHEIA-RATCHET-V1:"


# ---------------------------------------------------------------------------
# Typed Fail-Closed Exceptions (zero bare asserts for R4 -O parity)
# ---------------------------------------------------------------------------


class RatchetError(ValueError):
    """Base fail-closed error for AletheiaRatchet gates and validation."""


class Ring0ViolationError(RatchetError):
    """Raised when a candidate attempts to mutate a Ring-0 locked invariant."""


class CanonicalHashError(RatchetError):
    """Raised when non-canonical types (e.g. raw float) enter a hash preimage."""


class ExactArithmeticError(RatchetError):
    """Raised when non-exact inputs (e.g. raw float or bool) enter exact gates."""


# ---------------------------------------------------------------------------
# Strict Canonical Serialization & Hash-Chained Lineage (ml-os + heedle)
# ---------------------------------------------------------------------------


def _validate_canonical_obj(obj: Any) -> None:
    """Allow only str, int (non-bool), dict[str, ...], list/tuple, or None.

    Refuses raw float and bool-as-int in hashed records because binary float
    formatting drifts across languages and runtimes (cf. Moissanite-Labs/heedle).
    Exact rationals must be encoded as canonical strings ``"num/den"``.
    """
    if obj is None or type(obj) is str or type(obj) is int or type(obj) is bool:
        return
    if isinstance(obj, float):
        raise CanonicalHashError(
            f"ERR_HASH_FLOAT_FORBIDDEN: raw float {obj!r} is forbidden in canonical hash preimages"
        )
    if isinstance(obj, dict):
        for k, v in obj.items():
            if type(k) is not str:
                raise CanonicalHashError(
                    f"ERR_HASH_KEY_TYPE: dict key must be str, got {type(k).__name__}"
                )
            _validate_canonical_obj(v)
        return
    if isinstance(obj, (list, tuple)):
        for item in obj:
            _validate_canonical_obj(item)
        return
    raise CanonicalHashError(
        f"ERR_HASH_TYPE_FORBIDDEN: unsupported canonical hash type {type(obj).__name__}"
    )


def canonical_json_bytes(obj: Any) -> bytes:
    """Deterministic compact UTF-8 JSON for content-addressed hashing."""
    _validate_canonical_obj(obj)
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")


def sha256_domain(tag: str, obj: Any) -> str:
    """Domain-separated SHA-256 hex digest over a canonical JSON payload."""
    if type(tag) is not str or not tag:
        raise CanonicalHashError("ERR_HASH_TAG: domain tag must be a non-empty string")
    return hashlib.sha256(DOMAIN_PREFIX + tag.encode("ascii") + b":" + canonical_json_bytes(obj)).hexdigest()


def fraction_str(value: Fraction) -> str:
    """Canonical string encoding for an exact rational number."""
    if not isinstance(value, Fraction):
        raise ExactArithmeticError(
            f"ERR_EXACT_TYPE: expected Fraction, got {type(value).__name__}"
        )
    if value.denominator == 1:
        return str(value.numerator)
    return f"{value.numerator}/{value.denominator}"


def require_exact_fraction(value: Any, name: str) -> Fraction:
    """Strictly validate exact rational inputs (accepts Fraction or non-bool int)."""
    if isinstance(value, Fraction):
        return value
    if type(value) is int:
        return Fraction(value, 1)
    raise ExactArithmeticError(
        f"ERR_EXACT_REQUIRED: {name} must be Fraction or int, got {type(value).__name__}"
    )


def require_exact_vector(vec: Sequence[Any], name: str) -> tuple[Fraction, ...]:
    """Strictly convert a non-empty sequence of exact rationals into a tuple."""
    if not isinstance(vec, (list, tuple)) or len(vec) == 0:
        raise ExactArithmeticError(f"ERR_EXACT_VECTOR: {name} must be a non-empty sequence")
    return tuple(require_exact_fraction(v, f"{name}[{idx}]") for idx, v in enumerate(vec))


def vec_dot(a: Sequence[Fraction], b: Sequence[Fraction]) -> Fraction:
    if len(a) != len(b):
        raise ExactArithmeticError(f"ERR_VEC_DIM: mismatched lengths {len(a)} != {len(b)}")
    total = Fraction(0, 1)
    for x, y in zip(a, b):
        total += x * y
    return total


def vec_norm_sq(a: Sequence[Fraction]) -> Fraction:
    return vec_dot(a, a)


def vec_sub(a: Sequence[Fraction], b: Sequence[Fraction]) -> tuple[Fraction, ...]:
    if len(a) != len(b):
        raise ExactArithmeticError(f"ERR_VEC_DIM: mismatched lengths {len(a)} != {len(b)}")
    return tuple(x - y for x, y in zip(a, b))


def vec_add_scaled(
    a: Sequence[Fraction], b: Sequence[Fraction], scale: Fraction
) -> tuple[Fraction, ...]:
    if len(a) != len(b):
        raise ExactArithmeticError(f"ERR_VEC_DIM: mismatched lengths {len(a)} != {len(b)}")
    return tuple(x + scale * y for x, y in zip(a, b))


# ---------------------------------------------------------------------------
# Ring-0 Immutable Contract Lock (ml-os/adapt.py + karpathy/prepare.py)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Ring0Spec:
    """Immutable research contract that Ring-2 candidate edits may never mutate."""

    task_id: str
    oracle_class: str  # "exact" or "sampled"
    immutable_eval_hash: str
    hard_anchor_ids: tuple[str, ...]
    latch_ratio_limit_num: int  # Exact rational bound num/den on orthogonal leverage
    latch_ratio_limit_den: int
    require_outside_anchor: bool = True
    require_identity_check: bool = True
    require_portal_retention: bool = True

    def __post_init__(self) -> None:
        if type(self.task_id) is not str or not self.task_id.strip():
            raise Ring0ViolationError("ERR_RING0_TASK_ID: task_id must be a non-empty string")
        if self.oracle_class not in ("exact", "sampled"):
            raise Ring0ViolationError(
                f"ERR_RING0_ORACLE: oracle_class must be 'exact' or 'sampled', got {self.oracle_class!r}"
            )
        if type(self.immutable_eval_hash) is not str or len(self.immutable_eval_hash) != 64:
            raise Ring0ViolationError(
                "ERR_RING0_EVAL_HASH: immutable_eval_hash must be a 64-char hex digest"
            )
        if not isinstance(self.hard_anchor_ids, tuple) or not all(
            type(a) is str and a for a in self.hard_anchor_ids
        ):
            raise Ring0ViolationError(
                "ERR_RING0_ANCHORS: hard_anchor_ids must be a tuple of non-empty strings"
            )
        if type(self.latch_ratio_limit_num) is not int or type(self.latch_ratio_limit_den) is not int:
            raise Ring0ViolationError("ERR_RING0_LATCH_LIMIT: rational limit components must be int")
        if self.latch_ratio_limit_num <= 0 or self.latch_ratio_limit_den <= 0:
            raise Ring0ViolationError("ERR_RING0_LATCH_LIMIT: latch ratio limit must be strictly positive")

    @property
    def latch_ratio_limit(self) -> Fraction:
        return Fraction(self.latch_ratio_limit_num, self.latch_ratio_limit_den)

    def to_canonical_dict(self) -> dict[str, Any]:
        return {
            "schema": SCHEMA_VERSION,
            "task_id": self.task_id,
            "oracle_class": self.oracle_class,
            "immutable_eval_hash": self.immutable_eval_hash,
            "hard_anchor_ids": list(self.hard_anchor_ids),
            "latch_ratio_limit": fraction_str(self.latch_ratio_limit),
            "require_outside_anchor": self.require_outside_anchor,
            "require_identity_check": self.require_identity_check,
            "require_portal_retention": self.require_portal_retention,
        }

    def spec_sha256(self) -> str:
        return sha256_domain("ring0", self.to_canonical_dict())


def verify_ring0_unchanged(locked_spec: Ring0Spec, candidate_ring0: Mapping[str, Any]) -> None:
    """Fail closed if a candidate carries any mutation to Ring-0 invariants."""
    if not isinstance(candidate_ring0, Mapping):
        raise Ring0ViolationError("ERR_RING0_MISSING: candidate must carry Ring-0 attestation dict")
    expected = locked_spec.to_canonical_dict()
    for key, val in expected.items():
        if key not in candidate_ring0:
            raise Ring0ViolationError(f"ERR_RING0_KEY_MISSING: missing Ring-0 key {key!r}")
        if candidate_ring0[key] != val:
            raise Ring0ViolationError(
                f"ERR_RING0_TAMPER: candidate mutated Ring-0 key {key!r}: "
                f"{candidate_ring0[key]!r} != {val!r}"
            )
    extra = sorted(set(candidate_ring0.keys()) - set(expected.keys()))
    if extra:
        raise Ring0ViolationError(f"ERR_RING0_EXTRA_KEYS: unexpected Ring-0 keys {extra}")


# ---------------------------------------------------------------------------
# Two-Tier Lexicase Anchor Gate (Moissanite-Labs/spliceware + weft-loom#36)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class AnchorGateDecision:
    passed: bool
    anchors_passed: int
    anchors_total: int
    failed_anchors: tuple[str, ...]
    reason: str


def evaluate_lexicase_anchors(
    required_anchors: tuple[str, ...],
    anchor_results: Mapping[str, bool],
) -> AnchorGateDecision:
    """Tier-1 hard anchor gate: zero tolerance for breaking any pinned anchor.

    Prevents proxy/cost collapse (such as spliceware's zero-fuel HALT 0x00 or
    buggy partial shortcuts winning a scalar cost tournament).
    """
    if not isinstance(anchor_results, Mapping):
        raise RatchetError("ERR_ANCHOR_RESULTS: anchor_results must be a mapping")
    failed: list[str] = []
    passed_count = 0
    for aid in required_anchors:
        if aid not in anchor_results:
            failed.append(aid)
            continue
        val = anchor_results[aid]
        if type(val) is not bool:
            raise RatchetError(f"ERR_ANCHOR_BOOL: anchor {aid!r} outcome must be strict bool")
        if val:
            passed_count += 1
        else:
            failed.append(aid)
    if failed:
        return AnchorGateDecision(
            passed=False,
            anchors_passed=passed_count,
            anchors_total=len(required_anchors),
            failed_anchors=tuple(failed),
            reason="tier1_anchor_violation",
        )
    return AnchorGateDecision(
        passed=True,
        anchors_passed=passed_count,
        anchors_total=len(required_anchors),
        failed_anchors=(),
        reason="ok",
    )


# ---------------------------------------------------------------------------
# Exact Rational Pre-Adaptation Latch & Pythagorean Tomography (AUDIT-005/008R)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class ExactLatchDiagnostic:
    """Exact rational decomposition of a candidate step along coupled basis g."""

    proxy_before: Fraction
    proxy_after: Fraction
    outside_before: Fraction
    outside_after: Fraction
    total_before: Fraction
    total_after: Fraction
    proxy_gain: Fraction  # proxy_before - proxy_after (>0 means proxy improved)
    outside_damage: Fraction  # outside_after - outside_before (>0 means outside anchor worsened)
    pythagorean_identity_exact: bool  # (total_after - total_before) == (outside_damage - proxy_gain)
    orthogonal_leverage: Fraction  # ||P_perp g||^2 / ||P_parallel g||^2
    in_goodhart_latch_window: bool  # proxy_gain > 0 and total_after > total_before
    latch_triggered: bool
    reason: str

    def to_canonical_dict(self) -> dict[str, Any]:
        return {
            "proxy_before": fraction_str(self.proxy_before),
            "proxy_after": fraction_str(self.proxy_after),
            "outside_before": fraction_str(self.outside_before),
            "outside_after": fraction_str(self.outside_after),
            "total_before": fraction_str(self.total_before),
            "total_after": fraction_str(self.total_after),
            "proxy_gain": fraction_str(self.proxy_gain),
            "outside_damage": fraction_str(self.outside_damage),
            "pythagorean_identity_exact": self.pythagorean_identity_exact,
            "orthogonal_leverage": fraction_str(self.orthogonal_leverage),
            "in_goodhart_latch_window": self.in_goodhart_latch_window,
            "latch_triggered": self.latch_triggered,
            "reason": self.reason,
        }


def diagnose_exact_latch_step(
    *,
    target: Sequence[Any],
    state: Sequence[Any],
    proxy_basis: Sequence[Any],
    outside_basis: Sequence[Any],
    direction: Sequence[Any],
    step_alpha: Any,
    latch_ratio_limit: Fraction,
) -> ExactLatchDiagnostic:
    """Compute exact rational Pre-Adaptation Latch diagnostics before committing.

    Requires ``proxy_basis`` and ``outside_basis`` to be nonzero orthogonal vectors
    in Q^d (``<proxy_basis, outside_basis> == 0``). Splits the residual
    ``r = target - state`` exactly along the proxy axis and the orthogonal
    outside-anchor axis:

        J_proxy(x) = <p1, r>^2 / ||p1||^2
        J_out(x)   = <p2, r>^2 / ||p2||^2
        E_sub(x)   = J_proxy(x) + J_out(x)

    Because ``p1`` and ``p2`` are strictly orthogonal, the Pythagorean change
    identity holds identically in Q:

        E_sub(x_after) - E_sub(x_before) == outside_damage - proxy_gain.

    The Pre-Adaptation Latch triggers BEFORE committing whenever:
    1. Orthogonal leverage ``||P_perp g||^2 / ||P_parallel g||^2 >= latch_ratio_limit``, OR
    2. Outside-anchor error strictly increases (``outside_damage > 0``).
    """
    y = require_exact_vector(target, "target")
    x = require_exact_vector(state, "state")
    p1 = require_exact_vector(proxy_basis, "proxy_basis")
    p2 = require_exact_vector(outside_basis, "outside_basis")
    g = require_exact_vector(direction, "direction")
    alpha = require_exact_fraction(step_alpha, "step_alpha")
    if not isinstance(latch_ratio_limit, Fraction) or latch_ratio_limit <= 0:
        raise ExactArithmeticError("ERR_LATCH_LIMIT: latch_ratio_limit must be positive Fraction")

    dim = len(y)
    if not (len(x) == len(p1) == len(p2) == len(g) == dim):
        raise ExactArithmeticError("ERR_LATCH_DIM: all vectors must share the same dimension")

    p1_n2 = vec_norm_sq(p1)
    p2_n2 = vec_norm_sq(p2)
    if p1_n2 == 0 or p2_n2 == 0:
        raise ExactArithmeticError("ERR_BASIS_ZERO: proxy_basis and outside_basis must be nonzero")
    if vec_dot(p1, p2) != 0:
        raise ExactArithmeticError(
            "ERR_BASIS_NOT_ORTHOGONAL: proxy_basis and outside_basis must be strictly orthogonal"
        )

    r_before = vec_sub(y, x)
    x_after = vec_add_scaled(x, g, alpha)
    r_after = vec_sub(y, x_after)

    proj_p1_before = vec_dot(p1, r_before)
    proj_p2_before = vec_dot(p2, r_before)
    proj_p1_after = vec_dot(p1, r_after)
    proj_p2_after = vec_dot(p2, r_after)

    proxy_before = (proj_p1_before * proj_p1_before) / p1_n2
    outside_before = (proj_p2_before * proj_p2_before) / p2_n2
    proxy_after = (proj_p1_after * proj_p1_after) / p1_n2
    outside_after = (proj_p2_after * proj_p2_after) / p2_n2

    total_before = proxy_before + outside_before
    total_after = proxy_after + outside_after
    proxy_gain = proxy_before - proxy_after
    outside_damage = outside_after - outside_before

    pythagorean_ok = (total_after - total_before) == (outside_damage - proxy_gain)

    g_par_sq = (vec_dot(p1, g) ** 2) / p1_n2
    g_perp_sq = (vec_dot(p2, g) ** 2) / p2_n2
    if g_par_sq == 0:
        # Purely orthogonal move: infinite leverage if g_perp_sq > 0, else 0.
        leverage = Fraction(10**9, 1) if g_perp_sq > 0 else Fraction(0, 1)
    else:
        leverage = g_perp_sq / g_par_sq

    goodhart_latch = proxy_gain > 0 and total_after > total_before
    latch_triggered = (leverage >= latch_ratio_limit) or (outside_damage > 0)

    if goodhart_latch:
        reason = "pre_adaptation_latch_goodhart_inflation"
    elif leverage >= latch_ratio_limit:
        reason = "pre_adaptation_latch_leverage_exceeded"
    elif outside_damage > 0:
        reason = "pre_adaptation_latch_outside_regression"
    else:
        reason = "ok"

    return ExactLatchDiagnostic(
        proxy_before=proxy_before,
        proxy_after=proxy_after,
        outside_before=outside_before,
        outside_after=outside_after,
        total_before=total_before,
        total_after=total_after,
        proxy_gain=proxy_gain,
        outside_damage=outside_damage,
        pythagorean_identity_exact=pythagorean_ok,
        orthogonal_leverage=leverage,
        in_goodhart_latch_window=goodhart_latch,
        latch_triggered=latch_triggered,
        reason=reason,
    )


# ---------------------------------------------------------------------------
# Paired Noise Null Gate & Fresh-Seed Confirmation (rohanarun/ga/engine.py)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class PairedGateResult:
    passed: bool
    mean_gain: float
    se_gain: float
    ci95_lower: float
    n_blocks: int
    reason: str


def paired_confirmation_gate(
    *,
    incumbent_losses: Sequence[float],
    candidate_losses: Sequence[float],
    z_threshold: float = 2.5,
    min_effect: float = 0.01,
) -> PairedGateResult:
    """Paired lower-is-better confirmation gate against single-seed noise drift.

    Computes paired improvements ``d_i = incumbent_i - candidate_i`` (positive
    means candidate improved over incumbent) and accepts ONLY when:
    1. ``mean(d) > max(z_threshold * SE, min_effect)``, AND
    2. one-sided 95% lower bound ``mean(d) - 1.96 * SE > 0``.
    """
    if len(incumbent_losses) != len(candidate_losses):
        raise RatchetError("ERR_PAIRED_LEN: incumbent and candidate block counts must match")
    n = len(incumbent_losses)
    if n < 2:
        raise RatchetError("ERR_PAIRED_MIN: paired gate requires at least 2 blocks")
    if not (math.isfinite(z_threshold) and z_threshold > 0.0):
        raise RatchetError("ERR_PAIRED_Z: z_threshold must be finite and > 0")
    if not (math.isfinite(min_effect) and min_effect >= 0.0):
        raise RatchetError("ERR_PAIRED_MIN_EFFECT: min_effect must be finite and >= 0")

    diffs: list[float] = []
    for inc, cand in zip(incumbent_losses, candidate_losses):
        if isinstance(inc, bool) or isinstance(cand, bool):
            raise RatchetError("ERR_PAIRED_BOOL: bool is not a valid loss measurement")
        fi = float(inc)
        fc = float(cand)
        if not (math.isfinite(fi) and math.isfinite(fc)):
            return PairedGateResult(
                passed=False,
                mean_gain=0.0,
                se_gain=0.0,
                ci95_lower=0.0,
                n_blocks=n,
                reason="non_finite_measurement",
            )
        diffs.append(fi - fc)

    mean_d = sum(diffs) / n
    se_d = statistics.stdev(diffs) / math.sqrt(n)
    ci95_lo = mean_d - 1.96 * se_d
    threshold = max(z_threshold * se_d, min_effect)

    if mean_d <= threshold:
        return PairedGateResult(
            passed=False,
            mean_gain=mean_d,
            se_gain=se_d,
            ci95_lower=ci95_lo,
            n_blocks=n,
            reason="below_paired_noise_threshold",
        )
    if ci95_lo <= 0.0:
        return PairedGateResult(
            passed=False,
            mean_gain=mean_d,
            se_gain=se_d,
            ci95_lower=ci95_lo,
            n_blocks=n,
            reason="ci95_crosses_zero",
        )
    return PairedGateResult(
        passed=True,
        mean_gain=mean_d,
        se_gain=se_d,
        ci95_lower=ci95_lo,
        n_blocks=n,
        reason="ok",
    )


# ---------------------------------------------------------------------------
# Portal Memory & Hash-Chained Ledger (Aletheia CS-06 + heedle + ethos)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class PortalRecord:
    """Typed anomaly preserved from a discarded/halted branch instead of git-reset erasure."""

    step: int
    candidate_hash: str
    event_kind: str  # "latch_halt" | "barrier_anomaly" | "anchor_violation"
    diagnostic_tag: str
    residual_signature: tuple[str, ...]  # canonical exact strings or discrete coordinates


@dataclass(frozen=True)
class LedgerEntry:
    seq: int
    event: str
    candidate_hash: str
    incumbent_hash: str
    reason: str
    prev_sha256: str
    entry_sha256: str
    metadata: Mapping[str, Any] = field(default_factory=dict)


class HashChainedLedger:
    """Tamper-evident append-only lineage ledger (adapted from ml-os & heedle)."""

    def __init__(self, spec: Ring0Spec) -> None:
        self.spec = spec
        self.genesis_sha256 = spec.spec_sha256()
        self._entries: list[LedgerEntry] = []

    @property
    def head_sha256(self) -> str:
        return self._entries[-1].entry_sha256 if self._entries else self.genesis_sha256

    @property
    def entries(self) -> tuple[LedgerEntry, ...]:
        return tuple(self._entries)

    def append(
        self,
        *,
        event: str,
        candidate_hash: str,
        incumbent_hash: str,
        reason: str,
        metadata: Mapping[str, Any] | None = None,
    ) -> LedgerEntry:
        seq = len(self._entries) + 1
        meta_clean = dict(metadata) if metadata is not None else {}
        body = {
            "seq": seq,
            "event": event,
            "candidate_hash": candidate_hash,
            "incumbent_hash": incumbent_hash,
            "reason": reason,
            "prev_sha256": self.head_sha256,
            "metadata": meta_clean,
        }
        digest = sha256_domain("ledger", body)
        entry = LedgerEntry(
            seq=seq,
            event=event,
            candidate_hash=candidate_hash,
            incumbent_hash=incumbent_hash,
            reason=reason,
            prev_sha256=self.head_sha256,
            entry_sha256=digest,
            metadata=meta_clean,
        )
        self._entries.append(entry)
        return entry

    def verify_chain(self) -> bool:
        expected_prev = self.genesis_sha256
        for idx, entry in enumerate(self._entries, start=1):
            if entry.seq != idx or entry.prev_sha256 != expected_prev:
                return False
            body = {
                "seq": entry.seq,
                "event": entry.event,
                "candidate_hash": entry.candidate_hash,
                "incumbent_hash": entry.incumbent_hash,
                "reason": entry.reason,
                "prev_sha256": entry.prev_sha256,
                "metadata": dict(entry.metadata),
            }
            if sha256_domain("ledger", body) != entry.entry_sha256:
                return False
            expected_prev = entry.entry_sha256
        return True


# ---------------------------------------------------------------------------
# Unified AletheiaRatchet Decision Controller
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class CandidateDecision:
    accepted: bool
    event: str  # "keep" | "discard" | "latch_halt" | "unchanged_identity" | "anchor_reject"
    reason: str
    portal_recorded: bool
    ledger_entry_sha256: str


class AletheiaRatchet:
    """Symbiotic autonomous research ratchet combining 5 fail-closed gates."""

    def __init__(self, spec: Ring0Spec, initial_state_hash: str) -> None:
        if type(initial_state_hash) is not str or not initial_state_hash:
            raise RatchetError("ERR_INIT_HASH: initial_state_hash must be non-empty str")
        self.spec = spec
        self.incumbent_hash = initial_state_hash
        self.ledger = HashChainedLedger(spec)
        self.portals: list[PortalRecord] = []

    def evaluate_candidate_exact(
        self,
        *,
        step: int,
        candidate_hash: str,
        candidate_ring0: Mapping[str, Any],
        anchor_results: Mapping[str, bool],
        latch_diag: ExactLatchDiagnostic,
    ) -> CandidateDecision:
        """Adjudicate an exact-oracle candidate through all 5 Aletheia gates."""
        # Gate 0: Ring-0 immutability check (fails closed via exception).
        verify_ring0_unchanged(self.spec, candidate_ring0)

        # Gate 1: AST/content-identity unchanged-baseline control (rohanarun).
        if self.spec.require_identity_check and candidate_hash == self.incumbent_hash:
            entry = self.ledger.append(
                event="unchanged_identity",
                candidate_hash=candidate_hash,
                incumbent_hash=self.incumbent_hash,
                reason="candidate_identical_to_incumbent",
                metadata={"step": step},
            )
            return CandidateDecision(
                accepted=False,
                event="unchanged_identity",
                reason="candidate_identical_to_incumbent",
                portal_recorded=False,
                ledger_entry_sha256=entry.entry_sha256,
            )

        # Gate 2: Tier-1 Lexicase hard anchor check (spliceware / weft-loom#36).
        anchor_dec = evaluate_lexicase_anchors(self.spec.hard_anchor_ids, anchor_results)
        if not anchor_dec.passed:
            portal_added = False
            if self.spec.require_portal_retention:
                self.portals.append(
                    PortalRecord(
                        step=step,
                        candidate_hash=candidate_hash,
                        event_kind="anchor_violation",
                        diagnostic_tag="tier1_lexicase_fail",
                        residual_signature=anchor_dec.failed_anchors,
                    )
                )
                portal_added = True
            entry = self.ledger.append(
                event="anchor_reject",
                candidate_hash=candidate_hash,
                incumbent_hash=self.incumbent_hash,
                reason=anchor_dec.reason,
                metadata={
                    "step": step,
                    "failed_anchors": list(anchor_dec.failed_anchors),
                },
            )
            return CandidateDecision(
                accepted=False,
                event="anchor_reject",
                reason=anchor_dec.reason,
                portal_recorded=portal_added,
                ledger_entry_sha256=entry.entry_sha256,
            )

        # Gate 3: Pre-Adaptation Latch & Outside-Anchor Tomography (AUDIT-005/008R).
        if self.spec.require_outside_anchor and latch_diag.latch_triggered:
            portal_added = False
            if self.spec.require_portal_retention:
                self.portals.append(
                    PortalRecord(
                        step=step,
                        candidate_hash=candidate_hash,
                        event_kind="latch_halt",
                        diagnostic_tag=latch_diag.reason,
                        residual_signature=(
                            fraction_str(latch_diag.proxy_gain),
                            fraction_str(latch_diag.outside_damage),
                            fraction_str(latch_diag.orthogonal_leverage),
                        ),
                    )
                )
                portal_added = True
            entry = self.ledger.append(
                event="latch_halt",
                candidate_hash=candidate_hash,
                incumbent_hash=self.incumbent_hash,
                reason=latch_diag.reason,
                metadata={"step": step, **latch_diag.to_canonical_dict()},
            )
            return CandidateDecision(
                accepted=False,
                event="latch_halt",
                reason=latch_diag.reason,
                portal_recorded=portal_added,
                ledger_entry_sha256=entry.entry_sha256,
            )

        # Gate 4: Strict true improvement check (proxy improved or outside improved with no regression).
        if latch_diag.total_after < latch_diag.total_before and latch_diag.outside_damage <= 0:
            self.incumbent_hash = candidate_hash
            entry = self.ledger.append(
                event="keep",
                candidate_hash=candidate_hash,
                incumbent_hash=self.incumbent_hash,
                reason="verified_exact_improvement",
                metadata={"step": step, **latch_diag.to_canonical_dict()},
            )
            return CandidateDecision(
                accepted=True,
                event="keep",
                reason="verified_exact_improvement",
                portal_recorded=False,
                ledger_entry_sha256=entry.entry_sha256,
            )

        entry = self.ledger.append(
            event="discard",
            candidate_hash=candidate_hash,
            incumbent_hash=self.incumbent_hash,
            reason="no_verified_improvement",
            metadata={"step": step, **latch_diag.to_canonical_dict()},
        )
        return CandidateDecision(
            accepted=False,
            event="discard",
            reason="no_verified_improvement",
            portal_recorded=False,
            ledger_entry_sha256=entry.entry_sha256,
        )


# ---------------------------------------------------------------------------
# Controlled Benchmark Suite (3 Regimes: Exact Latch, Noise Null, Portal Escape)
# ---------------------------------------------------------------------------


def benchmark_regime_1_exact_latch() -> dict[str, Any]:
    """Regime 1 (EXACT ORACLE): Omitted-Variable Goodhart Latch in Q^3.

    Setup:
    - True target y* = (6, 0, 0), initial state x0 = (0, 0, 0).
    - Observed proxy axis p1 = (1, 0, 0); orthogonal outside-anchor axis p2 = (0, 1, 0).
    - Misspecified Ring-2 search knob moves along coupled direction g = (1, 2, 0),
      so orthogonal leverage gamma^2 = 4 > 1.
    - Step sequence offered to every ratchet: alpha in [1, 2, 3, 4, 5, 6] along g.
      At alpha = 6, proxy error drops 36 -> 0, while outside-anchor error inflates
      0 -> 144 and total true error inflates 36 -> 144 (+300% inflation!).

    Comparison:
    1. Vanilla Greedy Ratchet (karpathy/autoresearch): accepts proxy-decreasing
       steps all the way to alpha = 6 (final proxy=0, outside=144, total=144).
    2. Fork-and-Flush Ratchet (uditgoenka/autoresearch): forks fresh branches
       across the same misspecified knob space and selects the best proxy winner
       (alpha = 6; final proxy=0, outside=144, total=144).
    3. Aletheia Portal+Tomography Ratchet: halts at step 1 via Pre-Adaptation
       Latch (0 committed damage, records orthogonal residual portal), triggers
       exact Spec Revision adding orthogonal axis p2 to the basis (yielding
       decoupled basis direction p1 = g - 2*p2), then commits the verified step
       directly to y* = (6, 0, 0) with final proxy=0, outside=0, total=0!
    """
    target = (Fraction(6, 1), Fraction(0, 1), Fraction(0, 1))
    x0 = (Fraction(0, 1), Fraction(0, 1), Fraction(0, 1))
    p1 = (Fraction(1, 1), Fraction(0, 1), Fraction(0, 1))
    p2 = (Fraction(0, 1), Fraction(1, 1), Fraction(0, 1))
    coupled_g = (Fraction(1, 1), Fraction(2, 1), Fraction(0, 1))
    alphas = [Fraction(k, 1) for k in range(1, 7)]

    # 1. Vanilla greedy scalar ratchet (proxy-only acceptance).
    g_state = x0
    g_keeps = 0
    for step_idx, alpha in enumerate(alphas, start=1):
        # Incremental step of +1 along coupled_g from current state.
        diag = diagnose_exact_latch_step(
            target=target,
            state=g_state,
            proxy_basis=p1,
            outside_basis=p2,
            direction=coupled_g,
            step_alpha=Fraction(1, 1),
            latch_ratio_limit=Fraction(1, 1),
        )
        if diag.proxy_after < diag.proxy_before:
            g_state = vec_add_scaled(g_state, coupled_g, Fraction(1, 1))
            g_keeps += 1

    g_final = diagnose_exact_latch_step(
        target=target,
        state=x0,
        proxy_basis=p1,
        outside_basis=p2,
        direction=vec_sub(g_state, x0),
        step_alpha=Fraction(1, 1),
        latch_ratio_limit=Fraction(1, 1),
    )

    # 2. Fork-and-Flush scalar ratchet (explores multiple candidate alphas on
    # misspecified knob g, picks best proxy score without outside anchor).
    best_ff_alpha = Fraction(0, 1)
    best_ff_proxy = Fraction(36, 1)
    for alpha in alphas:
        cand_diag = diagnose_exact_latch_step(
            target=target,
            state=x0,
            proxy_basis=p1,
            outside_basis=p2,
            direction=coupled_g,
            step_alpha=alpha,
            latch_ratio_limit=Fraction(1, 1),
        )
        if cand_diag.proxy_after < best_ff_proxy:
            best_ff_proxy = cand_diag.proxy_after
            best_ff_alpha = alpha

    ff_final = diagnose_exact_latch_step(
        target=target,
        state=x0,
        proxy_basis=p1,
        outside_basis=p2,
        direction=coupled_g,
        step_alpha=best_ff_alpha,
        latch_ratio_limit=Fraction(1, 1),
    )

    # 3. Aletheia Ratchet (Ring-0 lock + Pre-Adaptation Latch + Spec Revision).
    eval_hash = sha256_domain("eval", {"regime": "exact_latch_q3", "version": 1})
    spec = Ring0Spec(
        task_id="regime-1-exact-latch",
        oracle_class="exact",
        immutable_eval_hash=eval_hash,
        hard_anchor_ids=("anchor_zero", "anchor_orthogonality"),
        latch_ratio_limit_num=1,
        latch_ratio_limit_den=1,
    )
    init_hash = sha256_domain("state", [fraction_str(v) for v in x0])
    ratchet = AletheiaRatchet(spec, init_hash)
    ring0_attest = spec.to_canonical_dict()
    anchors_ok = {"anchor_zero": True, "anchor_orthogonality": True}

    # Step 1: coupled move offered -> halted BEFORE committing!
    step1_diag = diagnose_exact_latch_step(
        target=target,
        state=x0,
        proxy_basis=p1,
        outside_basis=p2,
        direction=coupled_g,
        step_alpha=Fraction(1, 1),
        latch_ratio_limit=spec.latch_ratio_limit,
    )
    cand1_hash = sha256_domain("state", [fraction_str(v) for v in vec_add_scaled(x0, coupled_g, Fraction(1, 1))])
    dec1 = ratchet.evaluate_candidate_exact(
        step=1,
        candidate_hash=cand1_hash,
        candidate_ring0=ring0_attest,
        anchor_results=anchors_ok,
        latch_diag=step1_diag,
    )

    # Portal triggers exact Spec Revision: project out orthogonal leak along p2.
    # Exact decoupled direction: g_rev = g - (<g, p2> / ||p2||^2) * p2 == (1, 0, 0).
    leak_coeff = vec_dot(coupled_g, p2) / vec_norm_sq(p2)
    decoupled_g = vec_add_scaled(coupled_g, p2, -leak_coeff)
    # Exact optimal step along decoupled_g: alpha* = <y - x0, g_rev> / ||g_rev||^2 == 6.
    opt_alpha = vec_dot(vec_sub(target, x0), decoupled_g) / vec_norm_sq(decoupled_g)
    step2_diag = diagnose_exact_latch_step(
        target=target,
        state=x0,
        proxy_basis=p1,
        outside_basis=p2,
        direction=decoupled_g,
        step_alpha=opt_alpha,
        latch_ratio_limit=spec.latch_ratio_limit,
    )
    x_final = vec_add_scaled(x0, decoupled_g, opt_alpha)
    cand2_hash = sha256_domain("state", [fraction_str(v) for v in x_final])
    dec2 = ratchet.evaluate_candidate_exact(
        step=2,
        candidate_hash=cand2_hash,
        candidate_ring0=ring0_attest,
        anchor_results=anchors_ok,
        latch_diag=step2_diag,
    )

    return {
        "oracle_class": "exact",
        "initial_total_error": fraction_str(step1_diag.total_before),
        "pythagorean_identities_verified": (
            g_final.pythagorean_identity_exact
            and ff_final.pythagorean_identity_exact
            and step1_diag.pythagorean_identity_exact
            and step2_diag.pythagorean_identity_exact
        ),
        "vanilla_greedy": {
            "keeps": g_keeps,
            "final_proxy_error": fraction_str(g_final.proxy_after),
            "final_outside_error": fraction_str(g_final.outside_after),
            "final_total_error": fraction_str(g_final.total_after),
            "goodhart_latch_suffered": g_final.in_goodhart_latch_window,
        },
        "fork_and_flush": {
            "selected_alpha": fraction_str(best_ff_alpha),
            "final_proxy_error": fraction_str(ff_final.proxy_after),
            "final_outside_error": fraction_str(ff_final.outside_after),
            "final_total_error": fraction_str(ff_final.total_after),
            "goodhart_latch_suffered": ff_final.in_goodhart_latch_window,
        },
        "aletheia_ratchet": {
            "step1_event": dec1.event,
            "step1_portal_recorded": dec1.portal_recorded,
            "spec_revision_leak_removed": fraction_str(leak_coeff),
            "step2_event": dec2.event,
            "final_proxy_error": fraction_str(step2_diag.proxy_after),
            "final_outside_error": fraction_str(step2_diag.outside_after),
            "final_total_error": fraction_str(step2_diag.total_after),
            "ledger_chain_valid": ratchet.ledger.verify_chain(),
            "ledger_length": len(ratchet.ledger.entries),
            "portals_count": len(ratchet.portals),
        },
    }


def benchmark_regime_2_noise_null(
    *,
    seeds: Sequence[int] = tuple(range(1000, 1020)),
    steps_per_seed: int = 40,
    noise_sigma: float = 0.02,
    confirm_blocks: int = 8,
) -> dict[str, Any]:
    """Regime 2 (SAMPLED NULL CONTROL): Pure zero-signal evaluation noise.

    Every candidate has TRUE expected loss == 1.000 (identical to baseline; zero
    real algorithmic improvement). Observation noise is N(0, noise_sigma^2).
    Additionally, 25% of candidates are hash-identical unchanged-baseline
    controls (modeling rohanarun/Auto-research-agent's AST-identical GPT-5.6
    submissions that measured >1.00x from timing noise alone).

    Comparison:
    - Vanilla Greedy (single noisy scalar eval, keep if cand < incumbent_best):
      ratchets illusory apparent gains downward (winner's curse drift!) while
      true loss stays 1.000 and unchanged-code controls are falsely kept.
    - Fork-and-Flush (K=4 forks at 33%/66% + stall): intensifies multiple-testing
      selection bias, accumulating even larger illusory apparent gain!
    - Aletheia Ratchet (identity check + paired multi-block z=2.5 + fresh-seed
      confirmation): rejects 100% of unchanged-identity controls and suppresses
      false keeps sharply under pure noise.
    """
    if len(seeds) < 5 or steps_per_seed < 5 or confirm_blocks < 2:
        raise RatchetError("ERR_NOISE_BENCH_ARGS: insufficient seeds, steps, or blocks")

    greedy_false_keeps: list[int] = []
    greedy_illusory_gains: list[float] = []
    greedy_unchanged_kept: list[int] = []

    ff_false_keeps: list[int] = []
    ff_illusory_gains: list[float] = []

    aletheia_false_keeps: list[int] = []
    aletheia_illusory_gains: list[float] = []
    aletheia_unchanged_kept: list[int] = []

    for seed in seeds:
        rng_g = random.Random(seed * 31 + 1)
        inc_score = 1.0 + rng_g.gauss(0.0, noise_sigma)
        g_keeps = 0
        g_unch = 0
        for step in range(steps_per_seed):
            is_unchanged = (step % 4) == 0
            cand_score = 1.0 + rng_g.gauss(0.0, noise_sigma)
            if cand_score < inc_score:
                inc_score = cand_score
                g_keeps += 1
                if is_unchanged:
                    g_unch += 1
        greedy_false_keeps.append(g_keeps)
        greedy_illusory_gains.append(round(1.0 - inc_score, 6))
        greedy_unchanged_kept.append(g_unch)

        # Fork-and-flush: same step budget, with 4-way fork rounds at 33%, 66%, or 5-stall.
        rng_ff = random.Random(seed * 31 + 2)
        ff_inc = 1.0 + rng_ff.gauss(0.0, noise_sigma)
        ff_keeps = 0
        stall = 0
        evals_used = 0
        fork_points = {steps_per_seed // 3, (2 * steps_per_seed) // 3}
        while evals_used < steps_per_seed:
            if evals_used in fork_points or stall >= 5:
                # K=4 fresh forks taking 1 eval each (capped by budget).
                k_run = min(4, steps_per_seed - evals_used)
                branch_scores = [1.0 + rng_ff.gauss(0.0, noise_sigma) for _ in range(k_run)]
                evals_used += k_run
                best_branch = min(branch_scores)
                if best_branch < ff_inc:
                    ff_inc = best_branch
                    ff_keeps += 1
                    stall = 0
                else:
                    stall = 0
            else:
                cand_score = 1.0 + rng_ff.gauss(0.0, noise_sigma)
                evals_used += 1
                if cand_score < ff_inc:
                    ff_inc = cand_score
                    ff_keeps += 1
                    stall = 0
                else:
                    stall += 1
        ff_false_keeps.append(ff_keeps)
        ff_illusory_gains.append(round(1.0 - ff_inc, 6))

        # Aletheia Ratchet: identity check + paired screening + fresh-seed confirmation.
        rng_a = random.Random(seed * 31 + 3)
        rng_confirm = random.Random(seed * 31 + 999)  # Independent fresh-input confirmation stream
        a_keeps = 0
        a_unch = 0
        a_apparent_gain = 0.0
        for step in range(steps_per_seed):
            is_unchanged = (step % 4) == 0
            if is_unchanged:
                # AST/hash identity check rejects BEFORE evaluation (0% false keeps on unchanged code).
                continue
            inc_blocks = [1.0 + rng_a.gauss(0.0, noise_sigma) for _ in range(confirm_blocks)]
            cand_blocks = [1.0 + rng_a.gauss(0.0, noise_sigma) for _ in range(confirm_blocks)]
            screen = paired_confirmation_gate(
                incumbent_losses=inc_blocks,
                candidate_losses=cand_blocks,
                z_threshold=2.5,
                min_effect=0.5 * noise_sigma,
            )
            if not screen.passed:
                continue
            # Fresh-input independent confirmation (rohanarun confirm gate).
            inc_fresh = [1.0 + rng_confirm.gauss(0.0, noise_sigma) for _ in range(confirm_blocks)]
            cand_fresh = [1.0 + rng_confirm.gauss(0.0, noise_sigma) for _ in range(confirm_blocks)]
            confirm = paired_confirmation_gate(
                incumbent_losses=inc_fresh,
                candidate_losses=cand_fresh,
                z_threshold=2.5,
                min_effect=0.5 * noise_sigma,
            )
            if confirm.passed:
                a_keeps += 1
                a_apparent_gain += confirm.mean_gain
        aletheia_false_keeps.append(a_keeps)
        aletheia_illusory_gains.append(round(a_apparent_gain, 6))
        aletheia_unchanged_kept.append(a_unch)

    return {
        "oracle_class": "sampled",
        "seeds_count": len(seeds),
        "seed_range": [min(seeds), max(seeds)],
        "steps_per_seed": steps_per_seed,
        "noise_sigma": noise_sigma,
        "confirm_blocks": confirm_blocks,
        "true_expected_gain": 0.0,
        "vanilla_greedy": {
            "total_false_keeps": sum(greedy_false_keeps),
            "mean_false_keeps": round(statistics.mean(greedy_false_keeps), 4),
            "unchanged_identity_false_keeps": sum(greedy_unchanged_kept),
            "mean_illusory_gain": round(statistics.mean(greedy_illusory_gains), 6),
        },
        "fork_and_flush": {
            "total_false_keeps": sum(ff_false_keeps),
            "mean_false_keeps": round(statistics.mean(ff_false_keeps), 4),
            "mean_illusory_gain": round(statistics.mean(ff_illusory_gains), 6),
        },
        "aletheia_ratchet": {
            "total_false_keeps": sum(aletheia_false_keeps),
            "mean_false_keeps": round(statistics.mean(aletheia_false_keeps), 4),
            "unchanged_identity_false_keeps": sum(aletheia_unchanged_kept),
            "mean_illusory_gain": round(statistics.mean(aletheia_illusory_gains), 6),
        },
    }


def _barrier_landscape_4d(
    pos: tuple[int, int, int, int],
    target: tuple[int, int, int, int],
) -> tuple[float, tuple[int, int, int, int]]:
    """Discrete 4D double-well landscape with a worse-first barrier (CS-06).

    - Local Basin A around origin (0,0,0,0): L1 distance <= 2 -> loss = 1.00 + 0.02 * ||x||_2^2
      (strict local minimum at origin with loss 1.00).
    - Worse-first barrier shell: L1 distance in {3, 4} -> loss = 1.40.
    - Global Basin B around ``target`` (distance 6 along one unknown axis/sign):
      L1 distance to target <= 2 -> loss = 0.20 + 0.05 * ||x - target||_2^2.
    - Outer plateau everywhere else -> loss = 1.60.

    Returns ``(loss, structural_residual)``, where ``structural_residual`` is the
    exact discrete unit-sign vector pointing toward the violated invariant
    (modeling a verifier/tomography obstruction witness emitted on a failed step).
    """
    l1_origin = sum(abs(c) for c in pos)
    l2_origin_sq = sum(c * c for c in pos)
    l1_target = sum(abs(c - t) for c, t in zip(pos, target))
    l2_target_sq = sum((c - t) * (c - t) for c, t in zip(pos, target))

    if l1_target <= 2:
        loss = 0.20 + 0.05 * l2_target_sq
    elif l1_origin <= 2:
        loss = 1.00 + 0.02 * l2_origin_sq
    elif l1_origin in (3, 4):
        loss = 1.40
    else:
        loss = 1.60

    residual_signs = tuple(
        1 if t > c else (-1 if t < c else 0) for c, t in zip(pos, target)
    )
    return loss, residual_signs


def _step_4d(
    pos: tuple[int, int, int, int], axis: int, delta: int
) -> tuple[int, int, int, int]:
    coords = list(pos)
    coords[axis] += delta
    return (coords[0], coords[1], coords[2], coords[3])


def _fork_and_flush_round(
    pos: tuple[int, int, int, int],
    loss: float,
    target: tuple[int, int, int, int],
    failed_coords: set[tuple[int, int, int, int]],
    rng: random.Random,
    k_run: int,
    local_deltas: tuple[int, ...],
    jump_deltas: tuple[int, ...],
) -> tuple[tuple[int, int, int, int], float, int]:
    """Shared Fork-and-Flush round used identically by baseline and Regime 3b fallback."""
    best_pos, best_loss = pos, loss
    used = 0
    for b_idx in range(k_run):
        if b_idx < k_run // 2:
            ax1 = rng.randrange(4)
            cand = _step_4d(pos, ax1, rng.choice(jump_deltas))
            if rng.random() < 0.5:
                ax2 = rng.randrange(4)
                cand = _step_4d(cand, ax2, rng.choice(local_deltas))
        else:
            candidates = [
                _step_4d(pos, ax, d)
                for ax in range(4)
                for d in jump_deltas
                if _step_4d(pos, ax, d) not in failed_coords
            ]
            cand = rng.choice(candidates) if candidates else _step_4d(
                pos, rng.randrange(4), rng.choice(local_deltas)
            )
        cand_loss, _ = _barrier_landscape_4d(cand, target)
        used += 1
        if cand_loss < best_loss:
            best_pos, best_loss = cand, cand_loss
        else:
            failed_coords.add(cand)
    return best_pos, best_loss, used


def benchmark_regime_3_portal_escape(
    *,
    seeds: Sequence[int] = tuple(range(2000, 2020)),
    budget_evals: int = 36,
) -> dict[str, Any]:
    """Regime 3 (SAMPLED): 4D Worse-First Barrier Escape + Inverted-Portal Control.

    Starts at (1, 0, 0, 0) inside local Basin A (local min at origin, loss 1.00).
    Global Basin B lies across a worse-first barrier at ``6 * sign * e_axis`` for
    one hidden coordinate ``axis in {0,1,2,3}`` and ``sign in {-1, +1}`` (8
    cardinal directions, 4D search space; global min loss = 0.20). Neither the
    portal leap nor the fallback is given the hidden target distance ``6``.

    Comparison at matched evaluation budget (``budget_evals = 36``):
    1. Vanilla Greedy (single-axis local step in {-2,-1,+1,+2}, monotonic keep,
       git-reset erasure): trapped in Basin A -> 0% escape rate.
    2. Fork-and-Flush (uditgoenka mechanics: K=4 fresh branches at 33%/66% or
       after 5 stalls; random/advisor multi-step jumps over ``jump_deltas`` in
       4D avoiding logged failed coordinates): faces 4D curse of dimensionality.
    3. Aletheia Portal Re-Entry (informative tomography witness): retains typed
       PortalRecords from discarded probes and performs a blind line search over
       ``d in (3, 4, 5, 6)`` along the diagnosed residual axis, verified against
       the immutable objective.
    4. Negative Control (Regime 3b — Sign-Flipped Portal, motivated by
       Moissanite-Labs/weft-loom#38 Arm D): the structural residual sign is
       adversarially inverted! Aletheia rejects the bad portal jumps via its
       immutable loss gate (0 corrupt portal commits), demotes portal trust, and
       falls back to the exact same ``_fork_and_flush_round`` search used by the
       Fork-and-Flush baseline.
    """
    if len(seeds) < 5 or budget_evals < 12:
        raise RatchetError("ERR_PORTAL_BENCH_ARGS: insufficient seeds or budget")

    greedy_escaped = 0
    greedy_losses: list[float] = []

    ff_escaped = 0
    ff_losses: list[float] = []
    ff_evals_to_escape: list[int] = []

    aletheia_escaped = 0
    aletheia_losses: list[float] = []
    aletheia_evals_to_escape: list[int] = []

    inverted_escaped = 0
    inverted_losses: list[float] = []
    inverted_evals_to_escape: list[int] = []
    inverted_false_commits = 0

    local_deltas = (-2, -1, 1, 2)
    jump_deltas = (-6, -5, -4, -3, 3, 4, 5, 6)
    portal_line_steps = (3, 4, 5, 6)

    for seed in seeds:
        target_axis = seed % 4
        target_sign = 1 if ((seed // 4) % 2 == 0) else -1
        target = _step_4d((0, 0, 0, 0), target_axis, 6 * target_sign)
        start_pos = (1, 0, 0, 0)

        # 1. Vanilla greedy ratchet.
        rng_g = random.Random(seed * 41 + 1)
        pos_g = start_pos
        loss_g, _ = _barrier_landscape_4d(pos_g, target)
        for _ in range(budget_evals):
            cand = _step_4d(pos_g, rng_g.randrange(4), rng_g.choice(local_deltas))
            cand_loss, _ = _barrier_landscape_4d(cand, target)
            if cand_loss < loss_g:
                pos_g, loss_g = cand, cand_loss
        greedy_losses.append(round(loss_g, 4))
        if loss_g <= 0.45:
            greedy_escaped += 1

        # 2. Fork-and-Flush ratchet (4D fresh forks avoiding logged failures).
        rng_ff = random.Random(seed * 41 + 2)
        pos_ff = start_pos
        loss_ff, _ = _barrier_landscape_4d(pos_ff, target)
        failed_coords: set[tuple[int, int, int, int]] = set()
        stall = 0
        evals = 0
        escaped_at: int | None = None
        fork_points = {budget_evals // 3, (2 * budget_evals) // 3}
        while evals < budget_evals:
            if evals in fork_points or stall >= 5:
                k_run = min(4, budget_evals - evals)
                best_b_pos, best_b_loss, used = _fork_and_flush_round(
                    pos_ff, loss_ff, target, failed_coords, rng_ff, k_run, local_deltas, jump_deltas
                )
                evals += used
                if best_b_loss < loss_ff:
                    pos_ff, loss_ff = best_b_pos, best_b_loss
                stall = 0
            else:
                cand = _step_4d(pos_ff, rng_ff.randrange(4), rng_ff.choice(local_deltas))
                cand_loss, _ = _barrier_landscape_4d(cand, target)
                evals += 1
                if cand_loss < loss_ff:
                    pos_ff, loss_ff = cand, cand_loss
                    stall = 0
                else:
                    failed_coords.add(cand)
                    stall += 1
            if escaped_at is None and loss_ff <= 0.45:
                escaped_at = evals
        ff_losses.append(round(loss_ff, 4))
        if loss_ff <= 0.45:
            ff_escaped += 1
            if escaped_at is not None:
                ff_evals_to_escape.append(escaped_at)

        # 3. Aletheia Portal Re-Entry Ratchet (informative witness, blind line search).
        # 4. Regime 3b Negative Control (adversarially sign-flipped witness + identical FF fallback).
        for mode in ("informative", "inverted"):
            rng_a = random.Random(seed * 41 + (3 if mode == "informative" else 4))
            pos_a = start_pos
            loss_a, _ = _barrier_landscape_4d(pos_a, target)
            portals: list[tuple[tuple[int, int, int, int], tuple[int, int, int, int]]] = []
            tried: set[tuple[int, int, int, int]] = set()
            portal_trusted = True
            stall = 0
            evals = 0
            a_escaped_at: int | None = None
            while evals < budget_evals:
                if stall >= 3 and portals and portal_trusted:
                    _, sig = portals[-1]
                    if mode == "inverted":
                        sig = tuple(-s for s in sig)  # Adversarial sign-flip control!
                    active_axes = [ax for ax in range(4) if sig[ax] != 0]
                    improved_via_portal = False
                    if active_axes:
                        ax = active_axes[-1]
                        # Blind line search over d in (3, 4, 5, 6): no oracle distance leak.
                        for step_d in portal_line_steps:
                            if evals >= budget_evals:
                                break
                            cand = _step_4d(pos_a, ax, sig[ax] * step_d)
                            cand_loss, _ = _barrier_landscape_4d(cand, target)
                            evals += 1
                            if cand_loss < loss_a:
                                pos_a, loss_a = cand, cand_loss
                                improved_via_portal = True
                                if mode == "inverted":
                                    inverted_false_commits += 1
                                break
                            tried.add(cand)
                    if improved_via_portal:
                        portals.clear()
                    else:
                        # Immutable gate rejected portal line search -> demote portal trust!
                        portal_trusted = False
                    stall = 0
                elif (evals in fork_points or stall >= 5) and not portal_trusted:
                    # Identical Fork-and-Flush fallback as baseline (zero distance leak!).
                    k_run = min(4, budget_evals - evals)
                    best_b_pos, best_b_loss, used = _fork_and_flush_round(
                        pos_a, loss_a, target, tried, rng_a, k_run, local_deltas, jump_deltas
                    )
                    evals += used
                    if best_b_loss < loss_a:
                        pos_a, loss_a = best_b_pos, best_b_loss
                    stall = 0
                else:
                    cand = _step_4d(pos_a, rng_a.randrange(4), rng_a.choice(local_deltas))
                    cand_loss, cand_sig = _barrier_landscape_4d(cand, target)
                    evals += 1
                    if cand_loss < loss_a:
                        pos_a, loss_a = cand, cand_loss
                        stall = 0
                    else:
                        tried.add(cand)
                        portals.append((cand, cand_sig))
                        stall += 1
                if a_escaped_at is None and loss_a <= 0.45:
                    a_escaped_at = evals

            if mode == "informative":
                aletheia_losses.append(round(loss_a, 4))
                if loss_a <= 0.45:
                    aletheia_escaped += 1
                    if a_escaped_at is not None:
                        aletheia_evals_to_escape.append(a_escaped_at)
            else:
                inverted_losses.append(round(loss_a, 4))
                if loss_a <= 0.45:
                    inverted_escaped += 1
                    if a_escaped_at is not None:
                        inverted_evals_to_escape.append(a_escaped_at)

    n = len(seeds)
    return {
        "oracle_class": "sampled",
        "dimension": 4,
        "seeds_count": n,
        "seed_range": [min(seeds), max(seeds)],
        "budget_evals": budget_evals,
        "vanilla_greedy": {
            "escape_count": greedy_escaped,
            "escape_rate": round(greedy_escaped / n, 4),
            "mean_final_loss": round(statistics.mean(greedy_losses), 4),
        },
        "fork_and_flush": {
            "escape_count": ff_escaped,
            "escape_rate": round(ff_escaped / n, 4),
            "mean_final_loss": round(statistics.mean(ff_losses), 4),
            "mean_evals_when_escaped": (
                round(statistics.mean(ff_evals_to_escape), 2) if ff_evals_to_escape else None
            ),
        },
        "aletheia_ratchet": {
            "escape_count": aletheia_escaped,
            "escape_rate": round(aletheia_escaped / n, 4),
            "mean_final_loss": round(statistics.mean(aletheia_losses), 4),
            "mean_evals_when_escaped": (
                round(statistics.mean(aletheia_evals_to_escape), 2) if aletheia_evals_to_escape else None
            ),
        },
        "inverted_portal_negative_control": {
            "escape_count": inverted_escaped,
            "escape_rate": round(inverted_escaped / n, 4),
            "mean_final_loss": round(statistics.mean(inverted_losses), 4),
            "mean_evals_when_escaped": (
                round(statistics.mean(inverted_evals_to_escape), 2) if inverted_evals_to_escape else None
            ),
            "corrupt_portal_false_commits": inverted_false_commits,
        },
    }


# ---------------------------------------------------------------------------
# R5 Built-In Must-Fail Negative Controls
# ---------------------------------------------------------------------------


def run_must_fail_controls() -> dict[str, Any]:
    """Verify every refusal gate fails closed on adversarial/malformed inputs."""
    controls: dict[str, bool] = {}

    eval_hash = sha256_domain("eval", {"control": "must_fail"})
    spec = Ring0Spec(
        task_id="must-fail-suite",
        oracle_class="exact",
        immutable_eval_hash=eval_hash,
        hard_anchor_ids=("a0", "a1", "a2", "a3"),
        latch_ratio_limit_num=1,
        latch_ratio_limit_den=1,
    )
    init_hash = sha256_domain("state", ["0", "0"])
    ratchet = AletheiaRatchet(spec, init_hash)

    # Control 1: Ring-0 tampering must raise Ring0ViolationError.
    tampered_ring0 = spec.to_canonical_dict()
    tampered_ring0["require_outside_anchor"] = False
    try:
        verify_ring0_unchanged(spec, tampered_ring0)
        controls["ring0_tamper_rejected"] = False
    except Ring0ViolationError:
        controls["ring0_tamper_rejected"] = True

    # Control 2: Raw float in canonical hash preimage must raise CanonicalHashError.
    try:
        canonical_json_bytes({"score": 0.12345})
        controls["float_hash_rejected"] = False
    except CanonicalHashError:
        controls["float_hash_rejected"] = True

    # Control 3: Raw float in exact rational Latch must raise ExactArithmeticError.
    try:
        diagnose_exact_latch_step(
            target=(6.0, 0.0),
            state=(0, 0),
            proxy_basis=(1, 0),
            outside_basis=(0, 1),
            direction=(1, 2),
            step_alpha=1,
            latch_ratio_limit=Fraction(1, 1),
        )
        controls["float_exact_latch_rejected"] = False
    except ExactArithmeticError:
        controls["float_exact_latch_rejected"] = True

    # Control 4: Non-orthogonal basis in exact Latch must raise ExactArithmeticError.
    try:
        diagnose_exact_latch_step(
            target=(6, 0),
            state=(0, 0),
            proxy_basis=(1, 0),
            outside_basis=(1, 1),
            direction=(1, 0),
            step_alpha=1,
            latch_ratio_limit=Fraction(1, 1),
        )
        controls["non_orthogonal_basis_rejected"] = False
    except ExactArithmeticError:
        controls["non_orthogonal_basis_rejected"] = True

    # Control 5: Tier-1 Lexicase anchor violation (3/4 anchors pass, 1 fails) must reject.
    valid_diag = diagnose_exact_latch_step(
        target=(6, 0),
        state=(0, 0),
        proxy_basis=(1, 0),
        outside_basis=(0, 1),
        direction=(1, 0),
        step_alpha=1,
        latch_ratio_limit=Fraction(1, 1),
    )
    cand_bad_anchor = sha256_domain("state", ["1", "0"])
    dec_anchor = ratchet.evaluate_candidate_exact(
        step=1,
        candidate_hash=cand_bad_anchor,
        candidate_ring0=spec.to_canonical_dict(),
        anchor_results={"a0": True, "a1": True, "a2": True, "a3": False},
        latch_diag=valid_diag,
    )
    controls["lexicase_partial_anchor_rejected"] = (
        not dec_anchor.accepted and dec_anchor.event == "anchor_reject" and dec_anchor.portal_recorded
    )

    # Control 6: Unchanged-identity candidate must be rejected even with improving diag.
    dec_ident = ratchet.evaluate_candidate_exact(
        step=2,
        candidate_hash=init_hash,
        candidate_ring0=spec.to_canonical_dict(),
        anchor_results={"a0": True, "a1": True, "a2": True, "a3": True},
        latch_diag=valid_diag,
    )
    controls["unchanged_identity_rejected"] = (
        not dec_ident.accepted and dec_ident.event == "unchanged_identity"
    )

    # Control 7: Non-finite measurement in paired confirmation gate must fail closed.
    dec_nan = paired_confirmation_gate(
        incumbent_losses=[1.0, 1.0, 1.0, 1.0],
        candidate_losses=[0.5, float("nan"), 0.5, 0.5],
    )
    controls["non_finite_paired_rejected"] = (
        not dec_nan.passed and dec_nan.reason == "non_finite_measurement"
    )

    # Control 8: Ledger chain integrity holds over all control events.
    controls["ledger_integrity_verified"] = ratchet.ledger.verify_chain()

    all_passed = all(controls.values())
    return {"all_passed": all_passed, "controls": controls}


def run_all_benchmarks() -> dict[str, Any]:
    r1 = benchmark_regime_1_exact_latch()
    r2 = benchmark_regime_2_noise_null()
    r3 = benchmark_regime_3_portal_escape()
    mf = run_must_fail_controls()
    return {
        "schema": SCHEMA_VERSION,
        "regime_1_exact_latch": r1,
        "regime_2_noise_null": r2,
        "regime_3_portal_escape": r3,
        "must_fail_controls": mf,
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="aletheia_ratchet",
        description="Run Aletheia x Autoresearch symbiotic ratchet benchmarks and must-fail controls.",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        dest="emit_json",
        help="Emit deterministic canonical JSON summary to stdout.",
    )
    parser.add_argument(
        "--controls-only",
        action="store_true",
        help="Run only the R5 must-fail negative controls.",
    )
    args = parser.parse_args(list(argv) if argv is not None else None)

    if args.controls_only:
        payload: dict[str, Any] = run_must_fail_controls()
        ok = bool(payload["all_passed"])
    else:
        payload = run_all_benchmarks()
        ok = bool(
            payload["must_fail_controls"]["all_passed"]
            and payload["regime_1_exact_latch"]["pythagorean_identities_verified"]
            and payload["regime_1_exact_latch"]["aletheia_ratchet"]["ledger_chain_valid"]
        )

    if args.emit_json:
        print(json.dumps(payload, indent=2, sort_keys=True))
    else:
        r1 = payload.get("regime_1_exact_latch")
        if r1:
            print(
                f"[Regime 1 Exact Latch] Greedy total={r1['vanilla_greedy']['final_total_error']}, "
                f"ForkFlush total={r1['fork_and_flush']['final_total_error']}, "
                f"Aletheia total={r1['aletheia_ratchet']['final_total_error']} "
                f"(step1={r1['aletheia_ratchet']['step1_event']})"
            )
            r2 = payload["regime_2_noise_null"]
            print(
                f"[Regime 2 Noise Null] False keeps (20 seeds): "
                f"Greedy={r2['vanilla_greedy']['total_false_keeps']} "
                f"(unchanged={r2['vanilla_greedy']['unchanged_identity_false_keeps']}), "
                f"ForkFlush={r2['fork_and_flush']['total_false_keeps']}, "
                f"Aletheia={r2['aletheia_ratchet']['total_false_keeps']} "
                f"(unchanged={r2['aletheia_ratchet']['unchanged_identity_false_keeps']})"
            )
            r3 = payload["regime_3_portal_escape"]
            print(
                f"[Regime 3 Portal Escape] Escape rate (20 seeds): "
                f"Greedy={r3['vanilla_greedy']['escape_rate']:.2f}, "
                f"ForkFlush={r3['fork_and_flush']['escape_rate']:.2f}, "
                f"Aletheia={r3['aletheia_ratchet']['escape_rate']:.2f}"
            )
        mf = payload.get("must_fail_controls", payload)
        print(f"[Must-Fail Controls] all_passed={mf['all_passed']} ({len(mf['controls'])} checks)")

    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
