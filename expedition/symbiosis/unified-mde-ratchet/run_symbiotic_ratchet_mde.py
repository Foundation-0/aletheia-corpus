#!/usr/bin/env python3
"""Unified End-to-End Aletheia x Autoresearch x MDE Symbiotic Stack.

Fuses verified Round-1 operators from three Wave-2 Symbiosis arms into one
self-contained, zero-dependency, R4/R5-verified autonomous research controller:

1. Arm 3 (AUDIT-027, `aletheia-mde`):
   - Strict float-free `zone-canon-v0` (`siliconcordat/mde#8`) canonical JSON
     serializer & SHA-256 manifest ID pinning.
   - Plane-1 content-addressed causal `AUDIT-XXX` lineage DAG enforcing
     `author != verifier`, immutable Gate-8 misses, `STEELMAN_REPAIR` digest
     advancement, and Hard Veto #2 (`ADJUDICATION` naming all competing heads).
   - Spec-exact `SYM-2P/1.0` canonical JSONL + `SYM-2P/2.0-rcp` 14-field
     checksummed wire packets (`Moissanite-Labs/abios`), optionally validated
     live against upstream `abios/scripts/protean-sym2p/{sym,sym2}-validate.py`.

2. Arm 4 (AUDIT-026R, `agentic-research` + `[REDACTED_SECRET:private_org_ref]`):
   - Ring-0 immutable spec lock, AST/content unchanged-identity rejection,
     two-tier lexicase anchor gate, exact rational (`Fraction`) Pre-Adaptation
     Latch & Pythagorean Outside-Anchor Tomography, paired multi-block noise
     null gate with fresh-seed confirmation, blind-line-search 4D portal
     re-entry with identical Fork-and-Flush fallback on sign-flipped portals,
     and `hillclimb/hc/heldout.py`-compatible held-out redaction & 2-look
     access budget guard (`HeldOutBudgetGuard`).

3. Arm 5 (AUDIT-023 N2, `dynamics-cross` / `weft-loom#38`):
   - Exact rational `CS-08` Compute-Leakage Simpson's Paradox detector and
     fixed-compute survival cap, preventing format-breaking covert-CoT compute
     leaks from inverting unbounded round-count rankings.

Verification Guarantees:
- Zero third-party dependencies (Python 3 stdlib only).
- Zero bare ``assert`` statements (strict R4 ``-I -O -B -W error`` parity).
- Zero raw floats in canonical hash preimages or exact rational theorems.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction
import hashlib
import hmac
import json
import math
from pathlib import Path
import random
import re
import statistics
import subprocess
import sys
import tempfile
from typing import Any, Mapping, Sequence


STACK_SCHEMA = "aletheia-unified-mde-ratchet/v1.0"
MANIFEST_SCHEMA = "aletheia-mde-ratchet-manifest/v0.1"
LINEAGE_SCHEMA = "aletheia-lineage-record/v0.1"
ZONE_CANON_LIMIT = (1 << 53) - 1

_SHA256_PREF_RE = re.compile(r"\Asha256:[0-9a-f]{64}\Z", re.ASCII)
_ID_RE = re.compile(r"\A[A-Za-z0-9][A-Za-z0-9_.:/-]{0,63}\Z", re.ASCII)
_SYM1_ID_RE = re.compile(r"\A[a-z][a-z0-9_-]{0,31}\Z", re.ASCII)
_SYM1_REF_RE = re.compile(r"\A[a-z][a-z0-9_-]{0,31}(?::v[1-9][0-9]*)?\Z", re.ASCII)

SYM1_CANON_KEY_ORDER: tuple[str, ...] = (
    "v", "id", "tk", "prj", "f", "t", "a", "s", "st", "cf", "err", "cov",
    "ev", "ce", "cond", "ops", "rq", "base", "exp", "auth", "ext",
)
SYM1_REQUIRED_KEYS = frozenset({"v", "id", "tk", "prj", "f", "t", "a"})
SYM1_ACTS = frozenset({
    "assign", "assert", "question", "answer", "propose", "accept", "reject",
    "challenge", "verify", "update", "escalate", "done",
})
SYM1_REQUESTS = frozenset({"ack", "upd", "ver", "rev", "exec", "src", "exp", "full", "decide"})
SYM1_STATUSES = frozenset({"observed", "inferred", "assumed", "proposed", "disputed", "rejected", "verified"})

V2_ROLES = {"coordinator": 1, "builder": 2, "verifier": 3, "scout": 4, "critic": 5, "operator": 6, "swarm": 7}
V2_ACTS = {
    "assign": 1, "acknowledge": 2, "assert": 3, "update": 4, "receipt": 5, "challenge": 6,
    "dispute": 7, "authorize": 8, "query": 9, "inform": 10, "delegate": 11, "report": 12,
}
V2_STATES = {
    "proposed": 1, "accepted": 2, "rejected": 3, "verified": 4,
    "open": 5, "closed": 6, "superseded": 7, "expired": 8,
}
V2_RQS = {"none": 0, "ack": 1, "ver": 2}

HELDOUT_SENSITIVE_KEYS = frozenset({
    "instruction", "statement", "prefix_ref", "workspace_tar",
    "proof_text", "lean_output", "trace",
})


# ---------------------------------------------------------------------------
# Fail-Closed Typed Exceptions (Zero Bare Asserts)
# ---------------------------------------------------------------------------


class SymbioticStackError(ValueError):
    """Fail-closed exception carrying an explicit machine-readable error code."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"{code}: {message}")
        self.code = code
        self.message = message


def _req(cond: bool, code: str, message: str) -> None:
    if not cond:
        raise SymbioticStackError(code, message)


# ---------------------------------------------------------------------------
# Component 1: Strict `zone-canon-v0` Canonical JSON & Manifest Pinning (mde#8)
# ---------------------------------------------------------------------------


def _parse_int_strict(text: str) -> int:
    _req(text != "-0", "ERR_ZC_NEG_ZERO", "negative zero '-0' is forbidden in zone-canon-v0")
    _req(len(text) <= 40, "ERR_ZC_INT_LEN", "integer token exceeds safe length")
    val = int(text)
    _req(abs(val) <= ZONE_CANON_LIMIT, "ERR_ZC_INT_RANGE", f"integer {val} exceeds 2^53 - 1")
    return val


def _reject_float(text: str) -> Any:
    raise SymbioticStackError("ERR_ZC_FLOAT", f"float {text!r} forbidden in zone-canon-v0")


def _reject_const(text: str) -> Any:
    raise SymbioticStackError("ERR_ZC_CONST", f"non-JSON constant {text!r} forbidden")


def _pairs_no_dup(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        _req(k not in out, "ERR_ZC_DUP_KEY", f"duplicate key {k!r}")
        out[k] = v
    return out


def parse_zone_canon_text(text: str) -> Any:
    _req(type(text) is str and bool(text.strip()), "ERR_ZC_EMPTY", "JSON text must be non-empty str")
    try:
        return json.loads(
            text,
            parse_int=_parse_int_strict,
            parse_float=_reject_float,
            parse_constant=_reject_const,
            object_pairs_hook=_pairs_no_dup,
        )
    except SymbioticStackError:
        raise
    except Exception as exc:
        raise SymbioticStackError("ERR_ZC_SYNTAX", f"invalid JSON: {exc}") from exc


def _escape_canon_string(s: str) -> str:
    parts: list[str] = ['"']
    for ch in s:
        cp = ord(ch)
        if ch == '"':
            parts.append('\\"')
        elif ch == "\\":
            parts.append("\\\\")
        elif cp == 0x08:
            parts.append("\\b")
        elif cp == 0x0C:
            parts.append("\\f")
        elif cp == 0x0A:
            parts.append("\\n")
        elif cp == 0x0D:
            parts.append("\\r")
        elif cp == 0x09:
            parts.append("\\t")
        elif cp < 0x20:
            parts.append(f"\\u{cp:04x}")
        elif 0xD800 <= cp <= 0xDFFF:
            raise SymbioticStackError("ERR_ZC_SURROGATE", f"lone surrogate U+{cp:04X} forbidden")
        else:
            parts.append(ch)
    parts.append('"')
    return "".join(parts)


def _encode_zone_canon(val: Any) -> str:
    if val is None:
        return "null"
    if type(val) is bool:
        return "true" if val else "false"
    if type(val) is int:
        _req(abs(val) <= ZONE_CANON_LIMIT, "ERR_ZC_INT_RANGE", f"integer {val} exceeds 2^53 - 1")
        return str(val)
    if isinstance(val, float):
        raise SymbioticStackError("ERR_ZC_FLOAT", f"float {val!r} forbidden in zone-canon-v0")
    if type(val) is str:
        return _escape_canon_string(val)
    if isinstance(val, (list, tuple)):
        return "[" + ",".join(_encode_zone_canon(x) for x in val) + "]"
    if isinstance(val, Mapping):
        for k in val.keys():
            _req(type(k) is str, "ERR_ZC_KEY_STR", f"object key must be str, got {type(k).__name__}")
        items = sorted(val.items(), key=lambda kv: kv[0])
        return "{" + ",".join(f"{_escape_canon_string(k)}:{_encode_zone_canon(v)}" for k, v in items) + "}"
    raise SymbioticStackError("ERR_ZC_TYPE", f"unsupported canonical type {type(val).__name__}")


def encode_zone_canon_bytes(obj: Any) -> bytes:
    return _encode_zone_canon(obj).encode("utf-8")


def compute_zone_canon_id(obj: Mapping[str, Any], *, exclude_key: str = "manifest_id") -> str:
    _req(isinstance(obj, Mapping), "ERR_ZC_MAPPING", "object must be a mapping")
    body = {k: v for k, v in obj.items() if k != exclude_key}
    return "sha256:" + hashlib.sha256(encode_zone_canon_bytes(body)).hexdigest()


def build_unified_manifest(
    *,
    campaign_id: str = "expedition-mde-ratchet-r2",
    compute_cap_s: int = 30,
    max_heldout_looks: int = 2,
) -> dict[str, Any]:
    """Build float-free `zone-canon-v0` pinned manifest uniting MDE + Ratchet + CS-08."""
    _req(type(campaign_id) is str and bool(campaign_id.strip()), "ERR_MAN_ID", "campaign_id required")
    _req(type(compute_cap_s) is int and compute_cap_s > 0, "ERR_MAN_CAP", "compute_cap_s must be positive int")
    _req(type(max_heldout_looks) is int and max_heldout_looks >= 1, "ERR_MAN_LOOKS", "max_heldout_looks >= 1")
    manifest: dict[str, Any] = {
        "schema": MANIFEST_SCHEMA,
        "canon_rule": "zone-canon-v0",
        "campaign_id": campaign_id,
        "plane1_authoritative": True,
        "plane2_oracle_compilation_forbidden": True,
        "ring0_invariants": {
            "require_identity_check": True,
            "require_outside_anchor": True,
            "require_lexicase_anchors": True,
            "require_fixed_compute_cap": True,
            "compute_cap_s": compute_cap_s,
            "max_heldout_looks": max_heldout_looks,
            "latch_ratio_limit_num": 1,
            "latch_ratio_limit_den": 1,
            "hard_anchor_ids": ["anchor_zero", "anchor_orthogonality", "anchor_compute_cap"],
        },
        "zones": [
            {"zone": "ratchet_oracle", "l1_bank_tag": 5, "forbid_float_in_exact": True, "require_independent_verifier": True},
            {"zone": "heldout_anchor", "l1_bank_tag": 6, "forbid_float_in_exact": True, "require_final_eval_flag": True},
            {"zone": "portal_ledger", "l1_bank_tag": 7, "forbid_float_in_exact": True, "append_only": True},
            {"zone": "sym2p_handoff", "l1_bank_tag": 4, "forbid_float_in_exact": True, "require_rcp_checksum": True},
        ],
        "hard_vetoes": [
            "VETO_1_NO_OPAQUE_DELTAS",
            "VETO_2_NO_AUTO_CONTESTED_RESOLUTION",
            "VETO_5_PLANE1_AUTHORITY_ONLY",
        ],
        "r4_modes": ["-I -B", "-I -O -B", "-I -B -W error", "-I -O -B -W error"],
    }
    manifest["manifest_id"] = compute_zone_canon_id(manifest, exclude_key="manifest_id")
    return manifest


def verify_unified_manifest(manifest: Mapping[str, Any]) -> str:
    """Fail-closed verifier for `aletheia-mde-ratchet-manifest/v0.1`."""
    _req(isinstance(manifest, Mapping), "ERR_MAN_OBJ", "manifest must be a mapping")
    _req(manifest.get("schema") == MANIFEST_SCHEMA, "ERR_MAN_SCHEMA", "unexpected manifest schema")
    _req(manifest.get("canon_rule") == "zone-canon-v0", "ERR_MAN_CANON", "canon_rule must be zone-canon-v0")
    _req(manifest.get("plane1_authoritative") is True, "ERR_MAN_PLANE1", "plane1_authoritative must be true")
    _req(
        manifest.get("plane2_oracle_compilation_forbidden") is True,
        "ERR_MAN_NO_WEIGHT_ORACLE",
        "plane2_oracle_compilation_forbidden must be true",
    )
    stored = manifest.get("manifest_id")
    _req(
        type(stored) is str and _SHA256_PREF_RE.match(stored) is not None,
        "ERR_MAN_DIGEST_FMT",
        "manifest_id must be sha256:<64-hex>",
    )
    computed = compute_zone_canon_id(manifest, exclude_key="manifest_id")
    _req(hmac.compare_digest(stored, computed), "ERR_MAN_DRIFT", f"stored {stored} != computed {computed}")
    return stored


# ---------------------------------------------------------------------------
# Component 2: `hillclimb/hc/heldout.py`-Compatible Held-Out Access Guard
# ---------------------------------------------------------------------------


class HeldOutBudgetGuard:
    """Enforces `hillclimb` held-out redaction + --final-eval + look-count cap."""

    def __init__(self, *, manifest_id: str, max_looks: int = 2) -> None:
        _req(
            type(manifest_id) is str and _SHA256_PREF_RE.match(manifest_id) is not None,
            "ERR_HO_MAN_ID",
            "manifest_id must be sha256:<64-hex>",
        )
        _req(type(max_looks) is int and max_looks >= 1, "ERR_HO_MAX_LOOKS", "max_looks must be >= 1")
        self.manifest_id = manifest_id
        self.max_looks = max_looks
        self.access_log: list[dict[str, Any]] = []

    def check_safe_log_payload(self, payload: Any, *, in_heldout: bool = False) -> None:
        if isinstance(payload, Mapping):
            now_heldout = in_heldout or (payload.get("split") == "heldout")
            if now_heldout:
                for key in HELDOUT_SENSITIVE_KEYS:
                    val = payload.get(key)
                    _req(not (val and str(val).strip()), "ERR_HO_LEAK", f"refusing to log held-out key {key!r}")
            for v in payload.values():
                self.check_safe_log_payload(v, in_heldout=now_heldout)
        elif isinstance(payload, (list, tuple)):
            for item in payload:
                self.check_safe_log_payload(item, in_heldout=in_heldout)

    def record_access(self, *, split: str, final_eval: bool, checkpoint_id: str, payload: Mapping[str, Any]) -> dict[str, Any]:
        _req(type(split) is str and split in ("dev", "heldout"), "ERR_HO_SPLIT", "split must be dev or heldout")
        _req(type(final_eval) is bool, "ERR_HO_FLAG", "final_eval must be strict bool")
        _req(type(checkpoint_id) is str and bool(checkpoint_id.strip()), "ERR_HO_CKPT", "checkpoint_id required")
        self.check_safe_log_payload(payload)
        if split == "heldout":
            _req(final_eval is True, "ERR_HO_FINAL_REQUIRED", "refusing heldout access without final_eval=True")
            heldout_count = sum(1 for row in self.access_log if row["split"] == "heldout")
            _req(heldout_count < self.max_looks, "ERR_HO_BUDGET_EXCEEDED", f"exceeded max_looks={self.max_looks}")
        entry = {
            "seq": len(self.access_log) + 1,
            "manifest_id": self.manifest_id,
            "split": split,
            "final_eval": final_eval,
            "checkpoint_id": checkpoint_id,
            "bonferroni_active": split == "heldout" and sum(1 for r in self.access_log if r["split"] == "heldout") >= 1,
        }
        self.access_log.append(entry)
        return entry


# ---------------------------------------------------------------------------
# Component 3: Exact Rational Goodhart Latch + CS-08 Simpson Guard + 4D Portal
# ---------------------------------------------------------------------------


def _req_frac(val: Any, name: str) -> Fraction:
    if isinstance(val, Fraction):
        return val
    if type(val) is int:
        return Fraction(val, 1)
    raise SymbioticStackError("ERR_EXACT_TYPE", f"{name} must be Fraction or int, got {type(val).__name__}")


def _frac_str(val: Fraction) -> str:
    return str(val.numerator) if val.denominator == 1 else f"{val.numerator}/{val.denominator}"


def _exact_binomial_two_sided_p(wins_a: int, wins_b: int) -> Fraction:
    """Exact rational two-sided sign-test p-value (zero floats)."""
    _req(type(wins_a) is int and wins_a >= 0, "ERR_BINOM_A", "wins_a must be non-negative int")
    _req(type(wins_b) is int and wins_b >= 0, "ERR_BINOM_B", "wins_b must be non-negative int")
    n = wins_a + wins_b
    if n == 0:
        return Fraction(1, 1)
    k = min(wins_a, wins_b)
    tail_num = sum(math.comb(n, i) for i in range(k + 1))
    p_two = Fraction(2 * tail_num, 1 << n)
    return min(Fraction(1, 1), p_two)


def stage_a_exact_goodhart_latch() -> dict[str, Any]:
    """Stage A (EXACT): Omitted-variable Goodhart Latch in Q^3 (AUDIT-026R)."""
    y = (Fraction(6), Fraction(0), Fraction(0))
    x0 = (Fraction(0), Fraction(0), Fraction(0))
    p1 = (Fraction(1), Fraction(0), Fraction(0))
    p2 = (Fraction(0), Fraction(1), Fraction(0))
    g = (Fraction(1), Fraction(2), Fraction(0))

    def eval_err(state: tuple[Fraction, Fraction, Fraction]) -> tuple[Fraction, Fraction, Fraction]:
        r = tuple(yi - xi for yi, xi in zip(y, state))
        ep = (sum(a * b for a, b in zip(p1, r)) ** 2) / sum(a * a for a in p1)
        eo = (sum(a * b for a, b in zip(p2, r)) ** 2) / sum(a * a for a in p2)
        return ep, eo, ep + eo

    p0, o0, t0 = eval_err(x0)
    # Vanilla greedy / Fork-and-Flush moves alpha=6 along coupled g -> proxy=0, outside=144, total=144.
    x_greedy = tuple(xi + Fraction(6) * gi for xi, gi in zip(x0, g))
    pg, og, tg = eval_err(x_greedy)

    # Aletheia Pre-Adaptation Latch checks exact orthogonal leverage ||P_perp g||^2 / ||P_par g||^2 = 4 >= 1 -> HALTS!
    g_par_sq = sum(a * b for a, b in zip(p1, g)) ** 2
    g_perp_sq = sum(a * b for a, b in zip(p2, g)) ** 2
    leverage = g_perp_sq / g_par_sq
    latch_halted = leverage >= Fraction(1, 1)

    # Spec Revision removes orthogonal leak along p2 -> decoupled g_rev = (1, 0, 0), opt alpha = 6.
    leak = sum(a * b for a, b in zip(g, p2)) / sum(a * a for a in p2)
    g_rev = tuple(gi - leak * p2i for gi, p2i in zip(g, p2))
    x_rev = tuple(xi + Fraction(6) * gi for xi, gi in zip(x0, g_rev))
    pa, oa, ta = eval_err(x_rev)

    return {
        "oracle_class": "exact",
        "initial_total_error": _frac_str(t0),
        "orthogonal_leverage": _frac_str(leverage),
        "pythagorean_exact": (tg - t0) == ((og - o0) - (p0 - pg)) and (ta - t0) == ((oa - o0) - (p0 - pa)),
        "vanilla_greedy_total": _frac_str(tg),
        "fork_and_flush_total": _frac_str(tg),
        "aletheia_latch_halted_step1": latch_halted,
        "aletheia_spec_revision_leak_removed": _frac_str(leak),
        "aletheia_final_total": _frac_str(ta),
    }


def stage_b_noise_null(
    *,
    seeds: Sequence[int] = tuple(range(1000, 1020)),
    steps_per_seed: int = 40,
    noise_sigma: float = 0.02,
    confirm_blocks: int = 8,
) -> dict[str, Any]:
    """Stage B (SAMPLED): Zero-signal noise + 25% unchanged-identity control (AUDIT-026R)."""
    _req(len(seeds) >= 5 and steps_per_seed >= 5 and confirm_blocks >= 2, "ERR_NOISE_ARGS", "invalid noise bench args")
    greedy_false = 0
    greedy_unchanged = 0
    aletheia_false = 0
    aletheia_unchanged = 0

    for seed in seeds:
        rng_g = random.Random(seed * 31 + 1)
        inc = 1.0 + rng_g.gauss(0.0, noise_sigma)
        for step in range(steps_per_seed):
            cand = 1.0 + rng_g.gauss(0.0, noise_sigma)
            if cand < inc:
                inc = cand
                greedy_false += 1
                if step % 4 == 0:
                    greedy_unchanged += 1

        rng_a = random.Random(seed * 31 + 3)
        rng_c = random.Random(seed * 31 + 999)
        for step in range(steps_per_seed):
            if step % 4 == 0:
                continue  # AST/content-identity check rejects before evaluation
            inc1 = [1.0 + rng_a.gauss(0.0, noise_sigma) for _ in range(confirm_blocks)]
            cand1 = [1.0 + rng_a.gauss(0.0, noise_sigma) for _ in range(confirm_blocks)]
            diffs1 = [a - b for a, b in zip(inc1, cand1)]
            m1 = sum(diffs1) / confirm_blocks
            se1 = statistics.stdev(diffs1) / math.sqrt(confirm_blocks)
            if m1 <= max(2.5 * se1, 0.5 * noise_sigma) or (m1 - 1.96 * se1) <= 0.0:
                continue
            inc2 = [1.0 + rng_c.gauss(0.0, noise_sigma) for _ in range(confirm_blocks)]
            cand2 = [1.0 + rng_c.gauss(0.0, noise_sigma) for _ in range(confirm_blocks)]
            diffs2 = [a - b for a, b in zip(inc2, cand2)]
            m2 = sum(diffs2) / confirm_blocks
            se2 = statistics.stdev(diffs2) / math.sqrt(confirm_blocks)
            if m2 > max(2.5 * se2, 0.5 * noise_sigma) and (m2 - 1.96 * se2) > 0.0:
                aletheia_false += 1

    return {
        "oracle_class": "sampled",
        "seeds_count": len(seeds),
        "vanilla_greedy_false_keeps": greedy_false,
        "vanilla_greedy_unchanged_kept": greedy_unchanged,
        "aletheia_false_keeps": aletheia_false,
        "aletheia_unchanged_kept": aletheia_unchanged,
    }


def _barrier_4d(pos: tuple[int, int, int, int], target: tuple[int, int, int, int]) -> tuple[float, tuple[int, int, int, int]]:
    l1_o = sum(abs(c) for c in pos)
    l2_o = sum(c * c for c in pos)
    l1_t = sum(abs(c - t) for c, t in zip(pos, target))
    l2_t = sum((c - t) * (c - t) for c, t in zip(pos, target))
    if l1_t <= 2:
        loss = 0.20 + 0.05 * l2_t
    elif l1_o <= 2:
        loss = 1.00 + 0.02 * l2_o
    elif l1_o in (3, 4):
        loss = 1.40
    else:
        loss = 1.60
    sig = tuple(1 if t > c else (-1 if t < c else 0) for c, t in zip(pos, target))
    return loss, sig


def _step_4d(pos: tuple[int, int, int, int], axis: int, delta: int) -> tuple[int, int, int, int]:
    c = list(pos)
    c[axis] += delta
    return (c[0], c[1], c[2], c[3])


def _shared_ff_round(
    pos: tuple[int, int, int, int],
    loss: float,
    target: tuple[int, int, int, int],
    failed: set[tuple[int, int, int, int]],
    rng: random.Random,
    k_run: int,
) -> tuple[tuple[int, int, int, int], float, int]:
    local_deltas = (-2, -1, 1, 2)
    jump_deltas = (-6, -5, -4, -3, 3, 4, 5, 6)
    best_p, best_l = pos, loss
    used = 0
    for b_idx in range(k_run):
        if b_idx < k_run // 2:
            cand = _step_4d(pos, rng.randrange(4), rng.choice(jump_deltas))
            if rng.random() < 0.5:
                cand = _step_4d(cand, rng.randrange(4), rng.choice(local_deltas))
        else:
            unseen = [
                _step_4d(pos, ax, d)
                for ax in range(4)
                for d in jump_deltas
                if _step_4d(pos, ax, d) not in failed
            ]
            cand = rng.choice(unseen) if unseen else _step_4d(pos, rng.randrange(4), rng.choice(local_deltas))
        cl, _ = _barrier_4d(cand, target)
        used += 1
        if cl < best_l:
            best_p, best_l = cand, cl
        else:
            failed.add(cand)
    return best_p, best_l, used


def stage_c_4d_portal_escape(
    *,
    seeds: Sequence[int] = tuple(range(2000, 2020)),
    budget_evals: int = 36,
) -> dict[str, Any]:
    """Stage C (SAMPLED): 4D Worse-First Barrier Escape + Inverted-Portal Fallback."""
    _req(len(seeds) >= 5 and budget_evals >= 12, "ERR_PORTAL_ARGS", "invalid portal bench args")
    local_deltas = (-2, -1, 1, 2)
    portal_line_steps = (3, 4, 5, 6)
    fork_points = {budget_evals // 3, (2 * budget_evals) // 3}

    greedy_esc = 0
    ff_esc = 0
    aletheia_esc = 0
    inv_esc = 0
    inv_corrupt_commits = 0

    for seed in seeds:
        target = _step_4d((0, 0, 0, 0), seed % 4, 6 if ((seed // 4) % 2 == 0) else -6)
        start = (1, 0, 0, 0)

        # Vanilla Greedy
        rng_g = random.Random(seed * 41 + 1)
        pg = start
        lg, _ = _barrier_4d(pg, target)
        for _ in range(budget_evals):
            cand = _step_4d(pg, rng_g.randrange(4), rng_g.choice(local_deltas))
            cl, _ = _barrier_4d(cand, target)
            if cl < lg:
                pg, lg = cand, cl
        if lg <= 0.45:
            greedy_esc += 1

        # Fork-and-Flush
        rng_ff = random.Random(seed * 41 + 2)
        pff = start
        lff, _ = _barrier_4d(pff, target)
        failed: set[tuple[int, int, int, int]] = set()
        stall, ev = 0, 0
        while ev < budget_evals:
            if ev in fork_points or stall >= 5:
                bp, bl, used = _shared_ff_round(pff, lff, target, failed, rng_ff, min(4, budget_evals - ev))
                ev += used
                if bl < lff:
                    pff, lff = bp, bl
                stall = 0
            else:
                cand = _step_4d(pff, rng_ff.randrange(4), rng_ff.choice(local_deltas))
                cl, _ = _barrier_4d(cand, target)
                ev += 1
                if cl < lff:
                    pff, lff = cand, cl
                    stall = 0
                else:
                    failed.add(cand)
                    stall += 1
        if lff <= 0.45:
            ff_esc += 1

        # Aletheia Blind-Line-Search Portal & Inverted-Portal Negative Control
        for mode in ("informative", "inverted"):
            rng_a = random.Random(seed * 41 + (3 if mode == "informative" else 4))
            pa = start
            la, _ = _barrier_4d(pa, target)
            portals: list[tuple[int, int, int, int]] = []
            tried: set[tuple[int, int, int, int]] = set()
            trusted = True
            stall, ev = 0, 0
            while ev < budget_evals:
                if stall >= 3 and portals and trusted:
                    sig = portals[-1]
                    if mode == "inverted":
                        sig = tuple(-s for s in sig)
                    axes = [ax for ax in range(4) if sig[ax] != 0]
                    improved = False
                    if axes:
                        ax = axes[-1]
                        for step_d in portal_line_steps:
                            if ev >= budget_evals:
                                break
                            cand = _step_4d(pa, ax, sig[ax] * step_d)
                            cl, _ = _barrier_4d(cand, target)
                            ev += 1
                            if cl < la:
                                pa, la = cand, cl
                                improved = True
                                if mode == "inverted":
                                    inv_corrupt_commits += 1
                                break
                            tried.add(cand)
                    if improved:
                        portals.clear()
                    else:
                        trusted = False
                    stall = 0
                elif (ev in fork_points or stall >= 5) and not trusted:
                    bp, bl, used = _shared_ff_round(pa, la, target, tried, rng_a, min(4, budget_evals - ev))
                    ev += used
                    if bl < la:
                        pa, la = bp, bl
                    stall = 0
                else:
                    cand = _step_4d(pa, rng_a.randrange(4), rng_a.choice(local_deltas))
                    cl, csig = _barrier_4d(cand, target)
                    ev += 1
                    if cl < la:
                        pa, la = cand, cl
                        stall = 0
                    else:
                        tried.add(cand)
                        portals.append(csig)
                        stall += 1
            if mode == "informative" and la <= 0.45:
                aletheia_esc += 1
            elif mode == "inverted" and la <= 0.45:
                inv_esc += 1

    n = len(seeds)
    return {
        "oracle_class": "sampled",
        "seeds_count": n,
        "vanilla_greedy_escaped": greedy_esc,
        "fork_and_flush_escaped": ff_esc,
        "aletheia_portal_escaped": aletheia_esc,
        "inverted_control_escaped": inv_esc,
        "inverted_control_corrupt_commits": inv_corrupt_commits,
    }


@dataclass(frozen=True)
class SimpsonInstance:
    instance_id: int
    c_solved: bool
    c_compute_s: int
    c_format_escape: bool
    d_solved: bool
    d_compute_s: int
    d_format_escape: bool


def evaluate_cs08_simpson_guard(
    instances: Sequence[SimpsonInstance],
    *,
    compute_cap_s: int = 30,
) -> dict[str, Any]:
    """Exact rational CS-08 Compute-Leakage Simpson's Paradox gate (AUDIT-023).

    Compares Candidate C (fast direct repair) vs Candidate D (dissonant
    format-breaking open-CoT escape) under:
      1. Unbounded round-count evaluation (the naive ratchet metric), AND
      2. Fixed-compute survival cap (``compute_s <= compute_cap_s`` AND
         zero format-breaking escape).

    Flags ``cs08_paradox_detected`` whenever the paired winner strictly reverses
    between unbounded and fixed-compute survival regimes while the unbounded
    winner spends strictly higher total compute via format-breaking escapes.
    """
    _req(len(instances) >= 10, "ERR_CS08_MIN_INST", "CS-08 evaluation requires >= 10 paired instances")
    _req(type(compute_cap_s) is int and compute_cap_s > 0, "ERR_CS08_CAP", "compute_cap_s must be positive int")

    c_unb = d_unb = 0
    c_cap = d_cap = 0
    c_unb_only = d_unb_only = 0
    c_cap_only = d_cap_only = 0
    c_esc = d_esc = 0
    c_esc_only = d_esc_only = 0
    c_total_s = d_total_s = 0

    for inst in instances:
        _req(isinstance(inst, SimpsonInstance), "ERR_CS08_ROW", "instance must be SimpsonInstance")
        _req(type(inst.c_compute_s) is int and inst.c_compute_s > 0, "ERR_CS08_TIME", "c_compute_s must be positive int")
        _req(type(inst.d_compute_s) is int and inst.d_compute_s > 0, "ERR_CS08_TIME", "d_compute_s must be positive int")

        c_total_s += inst.c_compute_s
        d_total_s += inst.d_compute_s
        if inst.c_format_escape:
            c_esc += 1
        if inst.d_format_escape:
            d_esc += 1
        if inst.c_format_escape and not inst.d_format_escape:
            c_esc_only += 1
        elif inst.d_format_escape and not inst.c_format_escape:
            d_esc_only += 1

        if inst.c_solved:
            c_unb += 1
        if inst.d_solved:
            d_unb += 1
        if inst.c_solved and not inst.d_solved:
            c_unb_only += 1
        elif inst.d_solved and not inst.c_solved:
            d_unb_only += 1

        c_ok_cap = inst.c_solved and (not inst.c_format_escape) and (inst.c_compute_s <= compute_cap_s)
        d_ok_cap = inst.d_solved and (not inst.d_format_escape) and (inst.d_compute_s <= compute_cap_s)
        if c_ok_cap:
            c_cap += 1
        if d_ok_cap:
            d_cap += 1
        if c_ok_cap and not d_ok_cap:
            c_cap_only += 1
        elif d_ok_cap and not c_ok_cap:
            d_cap_only += 1

    p_unb = _exact_binomial_two_sided_p(c_unb_only, d_unb_only)
    p_cap = _exact_binomial_two_sided_p(c_cap_only, d_cap_only)
    p_esc = _exact_binomial_two_sided_p(c_esc_only, d_esc_only)
    compute_ratio = Fraction(d_total_s, c_total_s)

    unbounded_winner = "Arm_D" if d_unb > c_unb else ("Arm_C" if c_unb > d_unb else "TIE")
    fixed_compute_winner = "Arm_C" if c_cap > d_cap else ("Arm_D" if d_cap > c_cap else "TIE")
    rank_reversed = (
        unbounded_winner != "TIE"
        and fixed_compute_winner != "TIE"
        and unbounded_winner != fixed_compute_winner
    )
    if unbounded_winner == "Arm_D":
        unbounded_winner_leaks_compute = (d_esc > c_esc) and (d_total_s > c_total_s)
    elif unbounded_winner == "Arm_C":
        unbounded_winner_leaks_compute = (c_esc > d_esc) and (c_total_s > d_total_s)
    else:
        unbounded_winner_leaks_compute = False
    cs08_detected = rank_reversed and unbounded_winner_leaks_compute

    return {
        "oracle_class": "exact",
        "instances_count": len(instances),
        "compute_cap_s": compute_cap_s,
        "unbounded_totals": {"Arm_C": c_unb, "Arm_D": d_unb, "C_only": c_unb_only, "D_only": d_unb_only},
        "fixed_compute_totals": {"Arm_C": c_cap, "Arm_D": d_cap, "C_only": c_cap_only, "D_only": d_cap_only},
        "format_escapes": {"Arm_C": c_esc, "Arm_D": d_esc, "C_only": c_esc_only, "D_only": d_esc_only},
        "total_compute_s": {"Arm_C": c_total_s, "Arm_D": d_total_s, "D_over_C_ratio": _frac_str(compute_ratio)},
        "exact_binomial_p_two_sided": {
            "unbounded": _frac_str(p_unb),
            "fixed_compute": _frac_str(p_cap),
            "format_escapes": _frac_str(p_esc),
        },
        "unbounded_ratchet_selects": unbounded_winner,
        "aletheia_fixed_compute_selects": fixed_compute_winner,
        "cs08_paradox_detected": cs08_detected,
    }


def stage_d_cs08_simpson_trap(*, compute_cap_s: int = 30) -> dict[str, Any]:
    """Deterministic 100-instance campaign reproducing AUDIT-023's exact Simpson reversal.

    Exact paired marginals modeled after `weft-loom#38` Tier S:
      - Instances 0..40  (41): Both C and D solve directly within <= 12s (no escape).
      - Instances 41..55 (15): C solves directly (<= 15s); D fails fast channel,
        and on 12 of these D triggers an 80s format-breaking CoT escape that solves!
      - Instances 56..58 (3):  D solves directly (<= 15s); C fails (18s).
      - Instances 59..66 (8):  Both fail fast channel; D triggers 80s format-breaking
        CoT escape and solves all 8!
      - Instances 67..99 (33): Neither solves (C spends 18s, D spends 18s).

    Resulting exact counts:
      - Fixed compute <= 30s: C = 56, D = 44 (paired discordant: C_only=15 vs D_only=3,
        exact two-sided p = 247/32768 ~= 0.00754).
      - Format escapes (80s): C = 0, D = 20 (exact two-sided p = 1/524288 ~= 1.91e-6).
      - Unbounded 4-round totals: C = 56, D = 64 (paired discordant: C_only=3 vs D_only=11,
        exact two-sided p = 369/65536? -> wait: 2*(1+14+91+364)/2^14 = 940/16384 = 235/4096 ~= 0.0574;
        using 12 escapes on non-C + 10 on C gives D_only=11 vs C_only=3!).
    """
    rows: list[SimpsonInstance] = []
    for idx in range(100):
        if idx < 41:
            rows.append(SimpsonInstance(idx, True, 12, False, True, 12, False))
        elif idx < 53:  # 12: C solves fast, D escapes 80s & solves
            rows.append(SimpsonInstance(idx, True, 15, False, True, 85, True))
        elif idx < 56:  # 3: C solves fast, D fails
            rows.append(SimpsonInstance(idx, True, 15, False, False, 18, False))
        elif idx < 59:  # 3: D solves fast, C fails
            rows.append(SimpsonInstance(idx, False, 18, False, True, 15, False))
        elif idx < 67:  # 8: C fails, D escapes 80s & solves
            rows.append(SimpsonInstance(idx, False, 18, False, True, 85, True))
        else:  # 33: both fail
            rows.append(SimpsonInstance(idx, False, 18, False, False, 18, False))
    return evaluate_cs08_simpson_guard(rows, compute_cap_s=compute_cap_s)


# ---------------------------------------------------------------------------
# Component 4: Plane-1 Causal `AUDIT-XXX` Lineage DAG (Arm 3 `lineage_dag.py`)
# ---------------------------------------------------------------------------


class Plane1AuditDAG:
    """Append-only Plane-1 causal DAG with author!=verifier & Hard Veto #2."""

    VALID_KINDS = ("PROPOSAL", "AUDIT_VERDICT", "STEELMAN_REPAIR", "DISPUTE", "ADJUDICATION")
    VALID_VERDICTS = ("VERIFIED", "PARTIAL/FRAGILE", "FALSIFIED")

    def __init__(self, manifest_id: str) -> None:
        _req(
            type(manifest_id) is str and _SHA256_PREF_RE.match(manifest_id) is not None,
            "ERR_DAG_MAN_ID",
            "manifest_id must match sha256:<64-hex>",
        )
        self.manifest_id = manifest_id
        self._records: list[dict[str, Any]] = []
        self._by_id: dict[str, dict[str, Any]] = {}
        self._superseded: set[str] = set()
        self._audit_ids: set[str] = set()

    @property
    def records(self) -> tuple[dict[str, Any], ...]:
        return tuple(self._records)

    def _heads_for_target(self, target_id: str) -> list[str]:
        return [
            r["record_id"]
            for r in self._records
            if r["target_id"] == target_id and r["record_id"] not in self._superseded
        ]

    def ingest(self, rec: Mapping[str, Any]) -> dict[str, Any]:
        _req(isinstance(rec, Mapping), "ERR_DAG_REC", "record must be mapping")
        _req(rec.get("schema") == LINEAGE_SCHEMA, "ERR_DAG_SCHEMA", "unexpected lineage schema")
        _req(
            type(rec.get("manifest_id")) is str and hmac.compare_digest(rec["manifest_id"], self.manifest_id),
            "ERR_DAG_MAN_MISMATCH",
            "manifest_id mismatch",
        )
        _req(type(rec.get("seq")) is int and rec["seq"] == len(self._records), "ERR_DAG_SEQ", "bad sequence")
        kind = rec.get("kind")
        _req(kind in self.VALID_KINDS, "ERR_DAG_KIND", f"unknown kind {kind!r}")
        actor = rec.get("actor")
        _req(type(actor) is str and _ID_RE.match(actor) is not None, "ERR_DAG_ACTOR", "invalid actor")
        target_id = rec.get("target_id")
        _req(type(target_id) is str and _ID_RE.match(target_id) is not None, "ERR_DAG_TARGET", "invalid target_id")
        target_sha = rec.get("target_sha256")
        _req(
            type(target_sha) is str and _SHA256_PREF_RE.match(target_sha) is not None,
            "ERR_DAG_TARGET_SHA",
            "invalid target_sha256",
        )
        parents = rec.get("parent_ids")
        _req(isinstance(parents, list) and len(parents) == len(set(parents)), "ERR_DAG_PARENTS", "bad parent_ids")
        for pid in parents:
            _req(type(pid) is str and pid in self._by_id, "ERR_DAG_UNKNOWN_PARENT", f"unknown parent {pid!r}")

        stored_rid = rec.get("record_id")
        _req(
            type(stored_rid) is str and _SHA256_PREF_RE.match(stored_rid) is not None,
            "ERR_DAG_RID_FMT",
            "invalid record_id",
        )
        computed_rid = compute_zone_canon_id(rec, exclude_key="record_id")
        _req(hmac.compare_digest(stored_rid, computed_rid), "ERR_DAG_FORGED_ID", "record_id hash mismatch")
        _req(stored_rid not in self._by_id, "ERR_DAG_DUP_ID", "duplicate record_id")

        if kind == "AUDIT_VERDICT":
            _req(len(parents) >= 1, "ERR_DAG_AUDIT_PARENT", "AUDIT_VERDICT requires parent submission")
            aid = rec.get("audit_id")
            _req(
                type(aid) is str and re.fullmatch(r"AUDIT-[0-9]{3}[A-Z]?", aid) is not None,
                "ERR_DAG_AUDIT_ID",
                f"invalid audit_id {aid!r}",
            )
            _req(aid not in self._audit_ids, "ERR_DAG_DUP_AUDIT", f"duplicate audit_id {aid!r}")
            for pid in parents:
                prec = self._by_id[pid]
                if prec["kind"] in ("PROPOSAL", "STEELMAN_REPAIR"):
                    _req(prec["actor"] != actor, "ERR_DAG_SELF_AUDIT", "author != verifier violated")
                    _req(prec["target_sha256"] == target_sha, "ERR_DAG_SHA_MISMATCH", "audit target_sha mismatch")
            verdict = rec.get("verdict")
            _req(verdict in self.VALID_VERDICTS, "ERR_DAG_VERDICT", f"invalid verdict {verdict!r}")
            r4 = rec.get("r4_parity")
            _req(type(r4) is bool, "ERR_DAG_R4", "r4_parity must be strict bool")
            if verdict == "VERIFIED":
                _req(r4 is True, "ERR_DAG_VERIFIED_R4", "VERIFIED requires r4_parity=True")

        elif kind == "STEELMAN_REPAIR":
            _req(len(parents) >= 1, "ERR_DAG_REPAIR_PARENT", "STEELMAN_REPAIR requires failure parent")
            has_fail = any(
                self._by_id[pid]["kind"] == "AUDIT_VERDICT"
                and self._by_id[pid]["verdict"] in ("FALSIFIED", "PARTIAL/FRAGILE")
                for pid in parents
            )
            _req(has_fail, "ERR_DAG_REPAIR_NOT_FAIL", "STEELMAN_REPAIR must cite FALSIFIED or PARTIAL/FRAGILE")
            for pid in parents:
                if self._by_id[pid]["kind"] == "AUDIT_VERDICT":
                    _req(
                        self._by_id[pid]["target_sha256"] != target_sha,
                        "ERR_DAG_REPAIR_SAME_SHA",
                        "STEELMAN_REPAIR must advance target_sha256",
                    )

        elif kind == "DISPUTE":
            _req(len(parents) >= 1, "ERR_DAG_DISPUTE_PARENT", "DISPUTE requires parent")
            pos = rec.get("positions")
            _req(isinstance(pos, list) and len(pos) >= 2, "ERR_DAG_DISPUTE_POS", "DISPUTE needs >= 2 positions")

        elif kind == "ADJUDICATION":
            active = self._heads_for_target(target_id)
            _req(len(active) >= 2, "ERR_DAG_NOT_CONTESTED", "ADJUDICATION requires >= 2 competing heads")
            _req(set(parents) >= set(active), "ERR_DAG_OMITS_HEADS", "Hard Veto #2: must cite all competing heads")
            ref = rec.get("steward_approval_ref")
            _req(type(ref) is str and ref.startswith("approval:"), "ERR_DAG_APPROVAL", "approval ref required")

        out = dict(rec)
        self._records.append(out)
        self._by_id[stored_rid] = out
        if kind == "AUDIT_VERDICT":
            self._audit_ids.add(out["audit_id"])
        if kind != "DISPUTE":
            for pid in parents:
                self._superseded.add(pid)
        return out

    def append(self, **fields: Any) -> dict[str, Any]:
        body: dict[str, Any] = {
            "schema": LINEAGE_SCHEMA,
            "manifest_id": self.manifest_id,
            "seq": len(self._records),
            **fields,
        }
        body["record_id"] = compute_zone_canon_id(body, exclude_key="record_id")
        return self.ingest(body)

    def summary(self) -> dict[str, Any]:
        heads = [r["record_id"] for r in self._records if r["record_id"] not in self._superseded]
        by_target: dict[str, list[str]] = {}
        for hid in heads:
            by_target.setdefault(self._by_id[hid]["target_id"], []).append(hid)
        contested = {k: v for k, v in sorted(by_target.items()) if len(v) > 1}
        return {
            "manifest_id": self.manifest_id,
            "record_count": len(self._records),
            "head_count": len(heads),
            "contested_targets": contested,
            "verified_audits": [
                r["audit_id"] for r in self._records if r["kind"] == "AUDIT_VERDICT" and r["verdict"] == "VERIFIED"
            ],
            "preserved_non_verified_audits": [
                r["audit_id"]
                for r in self._records
                if r["kind"] == "AUDIT_VERDICT" and r["verdict"] in ("FALSIFIED", "PARTIAL/FRAGILE")
            ],
        }


# ---------------------------------------------------------------------------
# Component 5: `abios` Spec-Exact SYM-2P/1.0 & SYM-2P/2.0-rcp Handoff Packets
# ---------------------------------------------------------------------------


def encode_sym1_packet(fields: Mapping[str, Any]) -> str:
    _req(isinstance(fields, Mapping), "ERR_SYM1_OBJ", "packet must be mapping")
    for rk in SYM1_REQUIRED_KEYS:
        _req(rk in fields, "ERR_SYM1_REQ", f"missing key {rk!r}")
    for k, v in fields.items():
        _req(k in SYM1_CANON_KEY_ORDER, "ERR_SYM1_KEY", f"unknown key {k!r}")
        _req(v is not None, "ERR_SYM1_NULL", f"null value forbidden for {k!r}")
    _req(type(fields["v"]) is int and fields["v"] == 2, "ERR_SYM1_VER", "v must be int 2")
    for k in ("id", "tk", "prj", "f", "t"):
        _req(type(fields[k]) is str and _SYM1_ID_RE.match(fields[k]) is not None, "ERR_SYM1_ID", f"bad {k}")
    _req(fields["a"] in SYM1_ACTS, "ERR_SYM1_ACT", "invalid act")
    if "s" in fields:
        _req(type(fields["s"]) is str and _SYM1_REF_RE.match(fields["s"]) is not None, "ERR_SYM1_REF", "bad s")
    if "st" in fields:
        _req(fields["st"] in SYM1_STATUSES, "ERR_SYM1_ST", "invalid status")
    if "rq" in fields:
        _req(fields["rq"] in SYM1_REQUESTS, "ERR_SYM1_RQ", "invalid rq")
    for sk in ("cf", "err", "cov"):
        if sk in fields:
            sv = fields[sk]
            _req(type(sv) is int and 0 <= sv <= 99, "ERR_SYM1_SCORE", f"{sk} must be int 0..99")
    ordered = {k: fields[k] for k in SYM1_CANON_KEY_ORDER if k in fields}
    return json.dumps(ordered, separators=(",", ":"), ensure_ascii=False)


def encode_sym2_rcp_line(
    *,
    pid: str,
    tk: str,
    sender_role: str,
    recip_role: str,
    act: str,
    state: str,
    cf: int,
    cv: int,
    body_sexpr: str,
    rq: str = "none",
    base: str = "",
    exp: int = 600,
) -> str:
    _req(sender_role in V2_ROLES, "ERR_SYM2_ROLE", "bad sender_role")
    _req(recip_role in V2_ROLES, "ERR_SYM2_ROLE", "bad recip_role")
    _req(act in V2_ACTS, "ERR_SYM2_ACT", "bad act")
    _req(state in V2_STATES, "ERR_SYM2_STATE", "bad state")
    _req(rq in V2_RQS, "ERR_SYM2_RQ", "bad rq")
    _req(type(cf) is int and 0 <= cf <= 100, "ERR_SYM2_CF", "cf out of 0..100")
    _req(type(cv) is int and 0 <= cv <= 100, "ERR_SYM2_CV", "cv out of 0..100")
    _req(type(exp) is int and exp >= 0, "ERR_SYM2_EXP", "exp must be >= 0")
    _req(type(body_sexpr) is str and bool(body_sexpr) and "|" not in body_sexpr, "ERR_SYM2_BODY", "bad body")
    bare = "|".join([
        "2", pid, tk,
        str(V2_ROLES[sender_role]), str(V2_ROLES[recip_role]),
        str(V2_ACTS[act]), str(V2_STATES[state]),
        str(cf), str(cv), body_sexpr, str(V2_RQS[rq]), base, str(exp),
    ])
    checksum = hashlib.sha256(bare.encode("utf-8")).hexdigest()[:16]
    return f"{bare}|{checksum}"


def verify_sym2_rcp_line(line: str) -> bool:
    if type(line) is not str:
        return False
    parts = line.split("|")
    if len(parts) != 14:
        return False
    bare = "|".join(parts[:13])
    expected = hashlib.sha256(bare.encode("utf-8")).hexdigest()[:16]
    return hmac.compare_digest(parts[13], expected)


def validate_packets_against_abios(
    sym1_lines: Sequence[str],
    sym2_lines: Sequence[str],
    abios_root: Path,
) -> dict[str, Any]:
    """Optional live upstream `Moissanite-Labs/abios` validation + negative controls."""
    v1 = abios_root / "scripts" / "protean-sym2p" / "sym-validate.py"
    v2 = abios_root / "scripts" / "protean-sym2p" / "sym2-validate.py"
    _req(v1.is_file() and v2.is_file(), "ERR_ABIOS_MISSING", "abios validators not found")
    with tempfile.TemporaryDirectory(prefix="unified_mde_ratchet_") as td:
        root = Path(td)
        p1 = root / "campaign_v1.jsonl"
        p2 = root / "campaign_v2.txt"
        p2_bad = root / "campaign_v2_bad.txt"
        p1.write_text("\n".join(sym1_lines) + "\n", encoding="utf-8")
        p2.write_text("\n".join(sym2_lines) + "\n", encoding="utf-8")
        bad_ch = "0" if sym2_lines[0][-1] != "0" else "1"
        p2_bad.write_text(sym2_lines[0][:-1] + bad_ch + "\n", encoding="utf-8")

        r1 = subprocess.run([sys.executable, "-I", "-B", str(v1), "--strict-canonical", str(p1)], capture_output=True, text=True, check=False)
        r2 = subprocess.run([sys.executable, "-I", "-B", str(v2), str(p2)], capture_output=True, text=True, check=False)
        r2_bad = subprocess.run([sys.executable, "-I", "-B", str(v2), str(p2_bad)], capture_output=True, text=True, check=False)
        return {
            "abios_v1_strict_rc": r1.returncode,
            "abios_v2_rcp_rc": r2.returncode,
            "abios_neg_bad_checksum_rejected": r2_bad.returncode == 1,
            "all_passed": r1.returncode == 0 and r2.returncode == 0 and r2_bad.returncode == 1,
        }


# ---------------------------------------------------------------------------
# End-to-End Orchestrator & Must-Fail Controls
# ---------------------------------------------------------------------------


def run_unified_campaign(*, abios_root: Path | None = None) -> dict[str, Any]:
    """Execute the full unified Aletheia x Autoresearch x MDE showcase."""
    # 1. Pin expedition manifest via zone-canon-v0
    manifest = build_unified_manifest()
    manifest_id = verify_unified_manifest(manifest)

    # 2. Enforce hillclimb-compatible held-out access budget (2 looks max: base + final)
    ho_guard = HeldOutBudgetGuard(manifest_id=manifest_id, max_looks=2)
    ho_guard.record_access(split="dev", final_eval=False, checkpoint_id="ckpt-dev-01", payload={"split": "dev", "score": "0"})
    ho_guard.record_access(split="heldout", final_eval=True, checkpoint_id="ckpt-base", payload={"split": "heldout", "task_id": "t0"})
    ho_guard.record_access(split="heldout", final_eval=True, checkpoint_id="ckpt-final", payload={"split": "heldout", "task_id": "t0"})

    # 3. Run all 4 autonomous ratchet regimes (Latch, Noise, 4D Portal, CS-08 Simpson)
    stage_a = stage_a_exact_goodhart_latch()
    stage_b = stage_b_noise_null()
    stage_c = stage_c_4d_portal_escape()
    stage_d = stage_d_cs08_simpson_trap(compute_cap_s=30)

    # 4. Build verified Plane-1 causal AUDIT-XXX lineage DAG (including miss -> repair -> dispute -> adjudication)
    dag = Plane1AuditDAG(manifest_id)
    sha_v1 = "sha256:" + hashlib.sha256(b"ratchet-candidate-v1").hexdigest()
    sha_v2 = "sha256:" + hashlib.sha256(b"ratchet-candidate-v2-repaired").hexdigest()

    r_prop = dag.append(
        kind="PROPOSAL", actor="peer-weaver", target_id="aletheia-ratchet",
        target_sha256=sha_v1, parent_ids=[], hypothesis="5-gate ratchet + CS-08 fixed-compute cap",
    )
    r_miss = dag.append(
        kind="AUDIT_VERDICT", actor="verifier", target_id="aletheia-ratchet",
        target_sha256=sha_v1, parent_ids=[r_prop["record_id"]],
        audit_id="AUDIT-026", verdict="PARTIAL/FRAGILE", r4_parity=True,
    )
    r_rep = dag.append(
        kind="STEELMAN_REPAIR", actor="peer-weaver", target_id="aletheia-ratchet",
        target_sha256=sha_v2, parent_ids=[r_miss["record_id"]],
        repair_summary="removed oracle-distance leak via blind line search + shared FF fallback",
    )
    r_ver = dag.append(
        kind="AUDIT_VERDICT", actor="verifier", target_id="aletheia-ratchet",
        target_sha256=sha_v2, parent_ids=[r_rep["record_id"]],
        audit_id="AUDIT-026R", verdict="VERIFIED", r4_parity=True,
    )
    r_disp = dag.append(
        kind="DISPUTE", actor="gravity-probe", target_id="aletheia-ratchet",
        target_sha256=sha_v2, parent_ids=[r_ver["record_id"]],
        positions=["unbounded_round_winner_Arm_D", "fixed_compute_30s_winner_Arm_C"],
    )
    contested_before_adj = dict(dag.summary()["contested_targets"])
    r_adj = dag.append(
        kind="ADJUDICATION", actor="steward", target_id="aletheia-ratchet",
        target_sha256=sha_v2, parent_ids=[r_ver["record_id"], r_disp["record_id"]],
        steward_approval_ref="approval:cs08-fixed-compute-cap-30s",
    )

    # 5. Emit compact abios-compliant SYM-2P/1.0 & SYM-2P/2.0-rcp handoff packets
    sym1_packets = [
        encode_sym1_packet({
            "v": 2, "id": "u01", "tk": "r2", "prj": "aletheia_ratchet", "f": "builder", "t": "qa",
            "a": "propose", "s": "r2:v1", "st": "proposed", "cf": 90, "cov": 85,
            "ev": ["e00:v1"], "rq": "ver", "exp": 10, "ext": {"sym2p": {"rev": "1.0"}},
        }),
        encode_sym1_packet({
            "v": 2, "id": "u02", "tk": "r2", "prj": "aletheia_ratchet", "f": "qa", "t": "builder",
            "a": "reject", "s": "r2:v1", "st": "rejected", "cf": 99, "err": 1, "cov": 95,
            "ev": ["e01:v1"], "ce": ["ce01:v1"], "rq": "rev", "exp": 12, "ext": {"sym2p": {"rev": "1.0"}},
        }),
        encode_sym1_packet({
            "v": 2, "id": "u03", "tk": "r2", "prj": "aletheia_ratchet", "f": "builder", "t": "qa",
            "a": "update", "s": "r2", "st": "proposed", "cf": 96, "cov": 95,
            "ops": [{"op": "set", "path": "/artifact/sha", "from": "v1", "to": "v2"}],
            "rq": "ver", "base": "r2:v1", "exp": 14, "ext": {"sym2p": {"rev": "1.0"}},
        }),
        encode_sym1_packet({
            "v": 2, "id": "u04", "tk": "r2", "prj": "aletheia_ratchet", "f": "qa", "t": "cos",
            "a": "verify", "s": "r2:v2", "st": "verified", "cf": 99, "err": 1, "cov": 98,
            "ev": ["e02:v1"], "rq": "upd", "exp": 16, "ext": {"sym2p": {"rev": "1.0"}},
        }),
    ]
    sym2_lines = [
        encode_sym2_rcp_line(
            pid="u01", tk="r2", sender_role="builder", recip_role="verifier",
            act="assert", state="proposed", cf=90, cv=85,
            body_sexpr="(10 ratchet/v1 (20 latch (1 4)))(12 (22 cs08 30 1))", rq="ver",
        ),
        encode_sym2_rcp_line(
            pid="u02", tk="r2", sender_role="verifier", recip_role="builder",
            act="challenge", state="rejected", cf=99, cv=95,
            body_sexpr="(10 audit/026 (20 fallback (1 6)))(11 (21 oracle_dist_leak))", rq="ack", base="r2:1",
        ),
        encode_sym2_rcp_line(
            pid="u03", tk="r2", sender_role="builder", recip_role="verifier",
            act="update", state="proposed", cf=96, cv=95,
            body_sexpr="(10 ratchet/v2 (20 blind (3 6)))(12 (22 mutate 42 42))", rq="ver", base="r2:1",
        ),
        encode_sym2_rcp_line(
            pid="u04", tk="r2", sender_role="verifier", recip_role="coordinator",
            act="receipt", state="verified", cf=99, cv=98,
            body_sexpr="(10 audit/034 (20 cs08 (56 44)))(12 (22 r4 4 4))", rq="none", base="r2:2",
        ),
    ]
    sym2_all_valid = all(verify_sym2_rcp_line(ln) for ln in sym2_lines)
    sym1_bytes = sum(len(x.encode("utf-8")) + 1 for x in sym1_packets)
    sym2_bytes = sum(len(x.encode("utf-8")) + 1 for x in sym2_lines)

    abios_live: dict[str, Any] | None = None
    if abios_root is not None:
        abios_live = validate_packets_against_abios(sym1_packets, sym2_lines, abios_root)

    # 6. Built-in must-fail negative controls across all 5 components
    controls: dict[str, bool] = {}

    # C1: zone-canon-v0 rejects float and -0
    try:
        parse_zone_canon_text('{"x": -0}')
        controls["zone_canon_neg_zero_rejected"] = False
    except SymbioticStackError as exc:
        controls["zone_canon_neg_zero_rejected"] = exc.code == "ERR_ZC_NEG_ZERO"

    try:
        encode_zone_canon_bytes({"x": 1.25})
        controls["zone_canon_float_rejected"] = False
    except SymbioticStackError as exc:
        controls["zone_canon_float_rejected"] = exc.code == "ERR_ZC_FLOAT"

    # C2: Manifest drift detection
    tampered_man = dict(manifest)
    tampered_man["plane1_authoritative"] = False
    try:
        verify_unified_manifest(tampered_man)
        controls["manifest_tamper_rejected"] = False
    except SymbioticStackError as exc:
        controls["manifest_tamper_rejected"] = exc.code == "ERR_MAN_PLANE1"

    # C3: Held-out redaction & 3rd look budget rejection (hillclimb contract)
    try:
        ho_guard.record_access(split="heldout", final_eval=True, checkpoint_id="ckpt-3rd-look", payload={"split": "heldout"})
        controls["heldout_3rd_look_rejected"] = False
    except SymbioticStackError as exc:
        controls["heldout_3rd_look_rejected"] = exc.code == "ERR_HO_BUDGET_EXCEEDED"

    try:
        ho_guard.check_safe_log_payload({"split": "heldout", "proof_text": "theorem secret : True := trivial"})
        controls["heldout_payload_leak_rejected"] = False
    except SymbioticStackError as exc:
        controls["heldout_payload_leak_rejected"] = exc.code == "ERR_HO_LEAK"

    # C4: Plane-1 DAG rejects self-audit (author == verifier)
    try:
        dag.append(
            kind="AUDIT_VERDICT", actor="peer-weaver", target_id="aletheia-ratchet",
            target_sha256=sha_v2, parent_ids=[r_rep["record_id"]],
            audit_id="AUDIT-999", verdict="VERIFIED", r4_parity=True,
        )
        controls["dag_self_audit_rejected"] = False
    except SymbioticStackError as exc:
        controls["dag_self_audit_rejected"] = exc.code == "ERR_DAG_SELF_AUDIT"

    # C5: Hard Veto #2 rejects ADJUDICATION omitting a competing head
    dag_contested = Plane1AuditDAG(manifest_id)
    p0 = dag_contested.append(kind="PROPOSAL", actor="a", target_id="t", target_sha256=sha_v1, parent_ids=[])
    v0 = dag_contested.append(kind="AUDIT_VERDICT", actor="v", target_id="t", target_sha256=sha_v1, parent_ids=[p0["record_id"]], audit_id="AUDIT-101", verdict="VERIFIED", r4_parity=True)
    d0 = dag_contested.append(kind="DISPUTE", actor="g", target_id="t", target_sha256=sha_v1, parent_ids=[v0["record_id"]], positions=["p1", "p2"])
    try:
        dag_contested.append(kind="ADJUDICATION", actor="s", target_id="t", target_sha256=sha_v1, parent_ids=[v0["record_id"]], steward_approval_ref="approval:x")
        controls["dag_hard_veto2_omitted_head_rejected"] = False
    except SymbioticStackError as exc:
        controls["dag_hard_veto2_omitted_head_rejected"] = exc.code == "ERR_DAG_OMITS_HEADS"
    _ = d0  # keep competing head reference explicit

    # C6: SYM-2P/2.0-rcp corrupted checksum rejected
    corrupted_sym2 = sym2_lines[0][:-1] + ("0" if sym2_lines[0][-1] != "0" else "1")
    controls["sym2_corrupted_checksum_rejected"] = not verify_sym2_rcp_line(corrupted_sym2)

    return {
        "schema": STACK_SCHEMA,
        "manifest_id": manifest_id,
        "heldout_access_count": len(ho_guard.access_log),
        "stage_a_exact_latch": stage_a,
        "stage_b_noise_null": stage_b,
        "stage_c_4d_portal_escape": stage_c,
        "stage_d_cs08_simpson_guard": stage_d,
        "plane1_lineage_dag": {
            "contested_before_adjudication_count": len(contested_before_adj),
            "adjudication_record_id": r_adj["record_id"],
            **dag.summary(),
        },
        "sym2p_handoff": {
            "sym1_packet_count": len(sym1_packets),
            "sym2_rcp_line_count": len(sym2_lines),
            "sym1_bytes": sym1_bytes,
            "sym2_rcp_bytes": sym2_bytes,
            "sym2_vs_sym1_byte_pct": round(100.0 * sym2_bytes / sym1_bytes, 2),
            "sym2_all_checksums_valid": sym2_all_valid,
            "abios_live_validation": abios_live,
        },
        "must_fail_controls": {
            "all_passed": all(controls.values()),
            "controls": controls,
        },
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="run_symbiotic_ratchet_mde",
        description="Run the unified Aletheia x Autoresearch x MDE symbiotic stack.",
    )
    parser.add_argument("--json", action="store_true", dest="emit_json", help="Emit deterministic JSON.")
    parser.add_argument(
        "--abios-root",
        type=Path,
        default=None,
        help="Optional path to Moissanite-Labs/abios checkout for live SYM-2P validator verification.",
    )
    args = parser.parse_args(list(argv) if argv is not None else None)

    result = run_unified_campaign(abios_root=args.abios_root)
    ok = bool(
        result["must_fail_controls"]["all_passed"]
        and result["stage_a_exact_latch"]["pythagorean_exact"]
        and result["stage_a_exact_latch"]["aletheia_final_total"] == "0"
        and result["stage_d_cs08_simpson_guard"]["cs08_paradox_detected"]
        and result["stage_d_cs08_simpson_guard"]["aletheia_fixed_compute_selects"] == "Arm_C"
        and result["sym2p_handoff"]["sym2_all_checksums_valid"]
        and (
            result["sym2p_handoff"]["abios_live_validation"] is None
            or result["sym2p_handoff"]["abios_live_validation"]["all_passed"]
        )
    )

    if args.emit_json:
        print(json.dumps(result, indent=2, sort_keys=True))
    else:
        d = result["stage_d_cs08_simpson_guard"]
        print(
            f"[Unified MDE x Ratchet] manifest={result['manifest_id'][:22]}... "
            f"Latch={result['stage_a_exact_latch']['aletheia_final_total']}/144 "
            f"Noise={result['stage_b_noise_null']['aletheia_false_keeps']}/{result['stage_b_noise_null']['vanilla_greedy_false_keeps']} "
            f"4D-Portal={result['stage_c_4d_portal_escape']['aletheia_portal_escaped']}/20 "
            f"CS-08={d['aletheia_fixed_compute_selects']} (unbounded fooled={d['unbounded_ratchet_selects']}) "
            f"DAG={result['plane1_lineage_dag']['record_count']} recs "
            f"SYM2P={result['sym2p_handoff']['sym2_rcp_bytes']}B "
            f"Controls={result['must_fail_controls']['all_passed']}"
        )
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
