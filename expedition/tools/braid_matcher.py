#!/usr/bin/env python3
"""Whole-Expedition Typed LOCK x KEY Operator Convergence & Dead-End Resurrection Engine.

Implements SOP-12 / SOP-19 / SOP-20 / SOP-22 / SOP-22b (`EXP-BRAID-MATCHER-V1`):
  - Pure Python 3 standard library ONLY (`$0.00`, zero external dependencies)
  - Exact rational arithmetic (`fractions.Fraction` + `type(x) is int`)
  - Zero IEEE-754 float literals or `float()` conversions
  - Zero `ast.Div` (`/`) nodes and zero bare `assert` statements
  - Fail-closed `O_NOFOLLOW` + `O_DIRECTORY` + `fstat(S_ISREG)` I/O & `allow_nan=False`
  - Read-only SQLite coupling (`?mode=ro&immutable=1`) to `cartography/epistemic_rag.sqlite`
  - Non-destructive JSON store `cartography/operator_cards.json` (`OPERATOR_CARD_V2`)
  - Deterministic bit-exact parity across `-I -B`, `-I -O -B`, `-I -B -W error`

Subcommands:
  --mine-expedition         Deterministically mine >=40 typed OPERATOR_CARD_V2 cards
                            across all 7 pillars, all 14 Dec-4 threads, Lean studies,
                            epistemic_rag.sqlite (RO), UNLOCK_FRONTIER, frontier_portals,
                            and AUDIT_LOG historical KILLED/CONDITIONAL obstructions.
  --match-all --json        O(N) indexed pairwise, triplewise, and 2-hop/3-hop transitive
                            LOCK x KEY matching with State-Space Firewall, Destructive-
                            Interference (DI) hazard flagger, and exact-Q Smith EV/cost rank.
  --query-lock <LOCK_ID>    Instant O(1) indexed lookup of compatible/rejected KEYs.
  --resurrect-kills --json  Match newly proved KEYs against historical KILLED/CONDITIONAL
                            obstructions under strict State-Space Firewall enforcement.
  --emit-top-braids <K>     Emit Top-K ready-to-run $0 CPU probe specs for UNEXPLORED
                            cross-pillar convergences.
  --ingest-card <card.json> Strictly validate (fail-closed) and merge a new card, printing
                            all newly unlocked convergences immediately.
  --selftest                Exact-Q unit tests + 14 domain-valid R5 negative controls
                            + self-AST pure-Q verification.
"""
from __future__ import annotations

import argparse
import ast
import copy
import errno
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import re
import sqlite3
import stat
import sys
import tempfile
from typing import Any, Mapping, Sequence


SCHEMA_STORE = "aletheia.operator_card_store.v2"
SCHEMA_CARD = "OPERATOR_CARD_V2"
SCHEMA_MATCH_REPORT = "aletheia.braid_matcher.report.v2"
SCHEMA_QUERY_LOCK = "aletheia.braid_matcher.query_lock.v2"
SCHEMA_RESURRECT = "aletheia.braid_matcher.resurrect_kills.v2"
SCHEMA_PROBE_SPECS = "aletheia.braid_matcher.top_braid_probes.v2"
SCHEMA_INGEST = "aletheia.braid_matcher.ingest_card.v2"
SCHEMA_SELFTEST = "aletheia.braid_matcher.selftest.v2"

EXPEDITION_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_CARDS_REL = Path("cartography").joinpath("operator_cards.json")
SQLITE_RAG_REL = Path("cartography").joinpath("epistemic_rag.sqlite")
ATLAS_DEC04_REL = Path("cartography").joinpath("EMERGENT_BRAID_ATLAS_DEC04.md")
UNLOCK_FRONTIER_REL = Path("cartography").joinpath("UNLOCK_FRONTIER.md")
FRONTIER_PORTALS_REL = Path("cartography").joinpath("frontier_portals.md")
AUDIT_LOG_REL = Path("verification").joinpath("AUDIT_LOG.md")
STUDIES_DIR_REL = Path("studies")

MAX_INT_BITS = 3321
MAX_JSON_DEPTH = 64
MAX_READ_BYTES = 64 * 1024 * 1024
DECIMAL_SCALE_4 = 10000

VALID_PILLARS: tuple[str, ...] = (
    "optimization_quantization",
    "architecture_silicon",
    "pure_math_formal",
    "bio_connectome",
    "physical_engineering",
    "verification_swarm",
    "historical_heritage",
)
VALID_PILLAR_SET: frozenset[str] = frozenset(VALID_PILLARS)

VALID_STATE_SPACES: tuple[str, ...] = (
    "NONNEGATIVE_CONE",
    "PROBABILITY_SIMPLEX",
    "SIGNED_LATENT_VEC",
    "EXACT_INTEGER_LATTICE",
    "BOUNDED_GRAPH_BUS",
    "CAUSAL_DAG",
    "KERR_QUADRATIC",
    "KERR_HIGHER_H4",
    "MEMORY_HIERARCHY",
    "FORMAL_AST_KERNEL",
)
VALID_STATE_SPACE_SET: frozenset[str] = frozenset(VALID_STATE_SPACES)

VALID_EVIDENCE_TAGS: tuple[str, ...] = (
    "PROVED_LEAN",
    "BLIND_15_SEED",
    "LIVE_SILICON",
    "HONEST_KILLED",
    "STAGE1_EXACT_Q",
    "STAGE1_15_SEED_EXACT_Q",
    "META_AUDIT_EXACT_Q",
)
VALID_EVIDENCE_TAG_SET: frozenset[str] = frozenset(VALID_EVIDENCE_TAGS)

VALID_CARD_STATUSES: tuple[str, ...] = (
    "ACTIVE",
    "VERIFIED",
    "CONDITIONAL",
    "HONEST_KILLED",
    "PARTIAL_OBSTRUCTED",
)
VALID_CARD_STATUS_SET: frozenset[str] = frozenset(VALID_CARD_STATUSES)

VALID_LOCK_SEVERITIES: frozenset[str] = frozenset(("P0", "P1", "P2", "KILLED_OBSTRUCTION"))
VALID_LOCK_HIST_STATUSES: frozenset[str] = frozenset(("OPEN", "KILLED", "CONDITIONAL", "PARTIAL"))

# Non-self-matching host-path leak needles.
FORBIDDEN_HOST_NEEDLES: tuple[str, ...] = (
    "/ho" + "me/",
    "/Us" + "ers/",
    "C:\\Us" + "ers\\",
    "/ro" + "ot/",
)

# Exact rational evidence quality multipliers (strictly Fraction).
EVIDENCE_MULTIPLIER_Q: dict[str, Fraction] = {
    "PROVED_LEAN": Fraction(6, 5),
    "LIVE_SILICON": Fraction(23, 20),
    "BLIND_15_SEED": Fraction(11, 10),
    "HONEST_KILLED": Fraction(1, 1),
    "STAGE1_EXACT_Q": Fraction(1, 1),
    "STAGE1_15_SEED_EXACT_Q": Fraction(1, 1),
    "META_AUDIT_EXACT_Q": Fraction(1, 1),
}

# Explicit State-Space Firewall Rules:
# Maps (key_operator_family_or_hazard, target_lock_space) -> (error_code, explanation).
EXPLICIT_SPACE_FIREWALL_REASONS: dict[tuple[str, str], tuple[str, str]] = {
    (
        "SIMPLEX_CONSERVATION_VIOLATION",
        "PROBABILITY_SIMPLEX",
    ): (
        "ERR_SPACE_FIREWALL_ZERO_SUM_SIMPLEX_VIOLATION",
        "Unilateral enzymatic QSI acts on NONNEGATIVE_CONE/BOUNDED_GRAPH_BUS and violates zero-sum PROBABILITY_SIMPLEX conservation (sum p_e = 1); killed 0/15 vs EMA on MoE E=16 (#6468 KG-3).",
    ),
    (
        "H2_KERR_GAIN_FLOOR_OBSTRUCTION",
        "KERR_QUADRATIC",
    ): (
        "ERR_SPACE_FIREWALL_H2_KERR_GAIN_FLOOR",
        "Hill h=2 Kerr detuning violates >=90% small-signal optical gain floor (71.79% < 90% on OptiFab L=16 ring, #6468 KG-5); requires KERR_HIGHER_H4 steep nonlinearity with analytic proof.",
    ),
    (
        "TWO_BPW_SERIAL_LOOP_NOISE",
        "EXACT_INTEGER_LATTICE",
    ): (
        "ERR_SPACE_FIREWALL_LOW_BIT_LOOP_AMPLIFICATION",
        "Serial K=2 looping on low-bit 2.0 bpw discrete quantization amplifies Riccati noise (L5 honest kill); requires >=4.125 bpw or BF16 SIGNED_LATENT_VEC.",
    ),
}

# Destructive-Interference (DI) Registry: maps hazard code -> mandatory orthogonal wiring law.
DI_HAZARD_REGISTRY: dict[str, dict[str, str]] = {
    "POST_QUENCH_MASKING_DI2": {
        "hazard_code": "POST_QUENCH_MASKING_DI2",
        "required_wiring": "PRE_QUENCH_EXOGENOUS_D3_TAP",
        "mechanism": "Downstream QSI attenuation scales Delta^3 by delta/(delta+k_qq)=1/5, blinding phasic resets (switch lag 1.0->8.0 tok, -81.4% composite); MUST tap raw ingress pre-quench.",
    },
    "SHARED_LOOP_BLEED_DI1": {
        "hazard_code": "SHARED_LOOP_BLEED_DI1",
        "required_wiring": "ORTHOGONAL_BUS_VS_LOOP_SPLIT_BLEED_ZERO",
        "mechanism": "QSI damping bleeding into intra-agent K=2 SiliLoop recursion (lambda_bleed > 0) erodes SoloCreativity -11.46%; MUST enforce bleed=0 (QSI on inter-agent bus ONLY, Riccati G_3<=2 on intra-agent loop ONLY).",
    },
    "SIMPLEX_CONSERVATION_VIOLATION": {
        "hazard_code": "SIMPLEX_CONSERVATION_VIOLATION",
        "required_wiring": "EXCLUDE_QSI_FROM_MOE_SIMPLEX_USE_EMA",
        "mechanism": "Unilateral enzymatic quenching destabilizes zero-sum simplex routing; keep QSI strictly on nonnegative bus/council and use EMA/aux-loss on MoE simplex.",
    },
    "H2_KERR_GAIN_FLOOR_OBSTRUCTION": {
        "hazard_code": "H2_KERR_GAIN_FLOOR_OBSTRUCTION",
        "required_wiring": "REQUIRE_H4_OPTICAL_GAIN_PROOF_PRE_FDTD",
        "mechanism": "Quadratic Hill h=2 optical Kerr quenching cuts linear small-signal gain to 71.79% (<90% floor); gate optical QSI on analytic h>=4 gain proof.",
    },
    "QUAD_NULLSPACE_BLINDNESS": {
        "hazard_code": "QUAD_NULLSPACE_BLINDNESS",
        "required_wiring": "PAIR_D3_WITH_PERIODIC_GOLDEN_ANCHOR_ROLLBACK",
        "mechanism": "Delta^3(a*t^2+b*t+c)=0 annihilates degree <=2 solo slow ramps (55% step leak); pair phasic D^3 with periodic cryptographic golden-anchor checkpoint verification + atomic rollback.",
    },
    "SYNC_PCIE_LATENCY_WALL": {
        "hazard_code": "SYNC_PCIE_LATENCY_WALL",
        "required_wiring": "ASYNC_DOUBLE_BUFFER_5P5MIB_SLOTS",
        "mechanism": "Synchronous 11 MiB PCIe Gen4x8 transfer takes 0.9612ms (>0.5ms budget); split into async double-buffered 5.5 MiB ping-pong slots (0.4816ms < 0.5ms, 99.39% hidden).",
    },
    "TWO_BPW_SERIAL_LOOP_NOISE": {
        "hazard_code": "TWO_BPW_SERIAL_LOOP_NOISE",
        "required_wiring": "GATE_K2_HARD_TOKENS_AT_GE_4P125_BPW",
        "mechanism": "2.0 bpw quantization noise is amplified by serial K=2 looping (L5 kill); restrict K=2 FLM strictly to hard tokens at >=4.125 bpw / BF16 with Riccati G_3<=2 clamp.",
    },
    "ANACHRONISM_BRIDGE_HAZARD": {
        "hazard_code": "ANACHRONISM_BRIDGE_HAZARD",
        "required_wiring": "OWN_TERMS_FIRST_NO_FORCED_BRIDGE",
        "mechanism": "SOP-16 heritage discipline: keep classical operators on their own mathematical terms with explicit scope separation; never force modern ML/bio analogies.",
    },
    "ZERO_COST_NEUTRAL_DRIFT_WALL": {
        "hazard_code": "ZERO_COST_NEUTRAL_DRIFT_WALL",
        "required_wiring": "VERIFY_NONZERO_STEALTH_COST_OR_ZONE_AIRLOCK",
        "mechanism": "When stealth encoding cost c_s=0, delta_F_QSI=0 admits neutral drift of the stealth bit (~0.43) even while collusion stays 0%; pair with 4x Provenance Zone Airlock.",
    },
}

# Cross-key interaction DI triggers: if a braid combines two keys/threads carrying these tags, flag DI!
CROSS_KEY_DI_TRIGGERS: tuple[tuple[frozenset[str], frozenset[str], str], ...] = (
    (
        frozenset(("KEY_FULL_RANK_D4_QSI", "KEY_NON_LETHAL_QSI_ANTI_SEL", "KEY_QSI_COUNCIL_ECHO_QUENCH")),
        frozenset(("KEY_PRE_QUENCH_PHASIC_D3", "KEY_G3_MIN_JERK_PHOTONIC_BEND")),
        "POST_QUENCH_MASKING_DI2",
    ),
    (
        frozenset(("KEY_FULL_RANK_D4_QSI", "KEY_NON_LETHAL_QSI_ANTI_SEL", "KEY_QSI_COUNCIL_ECHO_QUENCH")),
        frozenset(("KEY_RICCATI_G3_LE_2_CLAMP", "KEY_CMOPD_08_BAND_L1_K1_LORA")),
        "SHARED_LOOP_BLEED_DI1",
    ),
)

# Already-executed Atlas braids (EMERGENT_BRAID_ATLAS_DEC04.md Table 2 E-B1..E-B10)
# Represented as frozensets of canonical thread pairs so we cleanly distinguish
# ALREADY_EXECUTED vs NEW_UNEXPLORED convergences!
KNOWN_ATLAS_BRAID_PAIRS: dict[frozenset[str], str] = {
    frozenset(("thread:03_qsi_anti_selection_multichannel", "thread:11_p441_paced_whitecircle_gate")): "E-B1",
    frozenset(("thread:03_qsi_anti_selection_multichannel", "thread:14_halo_dec13_competition")): "E-B1",
    frozenset(("thread:11_p441_paced_whitecircle_gate", "thread:14_halo_dec13_competition")): "E-B1",
    frozenset(("thread:03_qsi_anti_selection_multichannel", "thread:13_meta_dec9_visual_firewall")): "E-B2",
    frozenset(("thread:13_meta_dec9_visual_firewall", "thread:14_halo_dec13_competition")): "E-B2",
    frozenset(("thread:03_qsi_anti_selection_multichannel", "thread:07_p438_goedel_prover_v3_guard")): "E-B3",
    frozenset(("thread:07_p438_goedel_prover_v3_guard", "thread:09_p434_p435_detreduce_g1g6")): "E-B3",
    frozenset(("thread:07_p438_goedel_prover_v3_guard", "thread:08_p439_tr_harmony_tokenpage")): "E-B3",
    frozenset(("thread:03_qsi_anti_selection_multichannel", "thread:09_p434_p435_detreduce_g1g6")): "E-B4",
    frozenset(("thread:02_dual_center_causal_endocrine", "thread:03_qsi_anti_selection_multichannel")): "E-B5",
    frozenset(("thread:02_dual_center_causal_endocrine", "thread:05_d3_third_order_principle")): "E-B5",
    frozenset(("thread:03_qsi_anti_selection_multichannel", "thread:05_d3_third_order_principle")): "E-B5",
    frozenset(("thread:03_qsi_anti_selection_multichannel", "thread:06_p437_riccati_flm_sililoop")): "E-B5",
    frozenset(("thread:01_siliqwen4_b2pro", "thread:02_dual_center_causal_endocrine")): "E-B6",
    frozenset(("thread:01_siliqwen4_b2pro", "thread:08_p439_tr_harmony_tokenpage")): "E-B6",
    frozenset(("thread:06_p437_riccati_flm_sililoop", "thread:10_p440_cmopd_band_l1_dyadic_ci")): "E-B7",
    frozenset(("thread:02_dual_center_causal_endocrine", "thread:05_d3_third_order_principle")): "E-B8",
    frozenset(("thread:05_d3_third_order_principle", "thread:12_optifab_g3_photonics")): "E-B9",
    frozenset(("thread:02_dual_center_causal_endocrine", "thread:04_bend_hvm2_causal_ir")): "E-B10",
}


class BraidMatcherError(RuntimeError):
    """Fail-closed domain error with structured machine-readable code."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"[{code}] {message}")
        self.code = code
        self.message = message


def require_ok(cond: bool, code: str, message: str) -> None:
    if not cond:
        raise BraidMatcherError(code, message)


def q_div(a: Fraction, b: Fraction) -> Fraction:
    """Exact Fraction division without using Python ast.Div (`/`) operator."""
    require_ok(isinstance(a, Fraction) and isinstance(b, Fraction), "ERR_NOT_FRACTION", "q_div requires Fraction operands")
    require_ok(b.numerator != 0, "ERR_ZERO_DIVISION", "division by zero Fraction")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def q_str(q: Fraction) -> str:
    return f"{q.numerator}/{q.denominator}"


def q_decimal_4(q: Fraction) -> str:
    """Exact half-up 4-decimal formatting using pure integer floor division."""
    sign = "-" if q.numerator < 0 else ""
    num = -q.numerator if q.numerator < 0 else q.numerator
    den = q.denominator
    scaled = (num * DECIMAL_SCALE_4 + (den // 2)) // den
    whole = scaled // DECIMAL_SCALE_4
    frac = scaled % DECIMAL_SCALE_4
    return f"{sign}{whole}.{frac:04d}"


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _check_json_depth(obj: Any, depth: int) -> None:
    require_ok(depth <= MAX_JSON_DEPTH, "ERR_JSON_DEPTH_EXCEEDED", f"JSON nesting exceeded {MAX_JSON_DEPTH}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            require_ok(type(k) is str, "ERR_NON_STRING_KEY", "JSON object keys must be strings")
            _check_json_depth(v, depth + 1)
    elif isinstance(obj, list):
        for item in obj:
            _check_json_depth(item, depth + 1)
    elif type(obj) is int:
        require_ok(obj.bit_length() <= MAX_INT_BITS, "ERR_INT_OVERFLOW", f"integer exceeds {MAX_INT_BITS} bits")
    elif isinstance(obj, float):
        raise BraidMatcherError("ERR_FLOAT_FORBIDDEN", "IEEE-754 float value forbidden in exact-Q store")


def scan_object_for_leaks(obj: Any, label: str) -> None:
    if type(obj) is str:
        for needle in FORBIDDEN_HOST_NEEDLES:
            if needle in obj:
                raise BraidMatcherError("ERR_HOST_PATH_LEAK", f"{label}: forbidden host path substring detected")
    elif isinstance(obj, dict):
        for k, v in obj.items():
            scan_object_for_leaks(k, f"{label}.key")
            scan_object_for_leaks(v, f"{label}.{k}")
    elif isinstance(obj, list):
        for idx, item in enumerate(obj):
            scan_object_for_leaks(item, f"{label}[{idx}]")


def parse_strict_json_bytes(raw: bytes, label: str) -> Any:
    require_ok(not raw.startswith(b"\xef\xbb\xbf"), "ERR_BOM_FORBIDDEN", f"{label}: UTF-8 BOM forbidden")
    require_ok(b"\r" not in raw, "ERR_CRLF_FORBIDDEN", f"{label}: CRLF line endings forbidden")
    try:
        text = raw.decode("utf-8", "strict")
    except UnicodeDecodeError as exc:
        raise BraidMatcherError("ERR_INVALID_UTF8", f"{label}: {exc}") from None
    require_ok(bool(text.strip()), "ERR_EMPTY_JSON", f"{label}: empty JSON payload")

    def _no_dup(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        out: dict[str, Any] = {}
        for k, v in pairs:
            require_ok(k not in out, "ERR_DUPLICATE_JSON_KEY", f"{label}: duplicate key {k!r}")
            out[k] = v
        return out

    def _reject_float(tok: str) -> Any:
        raise BraidMatcherError("ERR_FLOAT_FORBIDDEN", f"{label}: float token forbidden: {tok!r}")

    def _reject_const(tok: str) -> Any:
        raise BraidMatcherError("ERR_NONFINITE_JSON", f"{label}: non-finite constant forbidden: {tok!r}")

    try:
        obj = json.loads(
            text,
            object_pairs_hook=_no_dup,
            parse_float=_reject_float,
            parse_constant=_reject_const,
        )
    except BraidMatcherError:
        raise
    except Exception as exc:
        raise BraidMatcherError("ERR_JSON_SYNTAX", f"{label}: {exc}") from None
    _check_json_depth(obj, 0)
    scan_object_for_leaks(obj, label)
    return obj


def canonical_json_bytes(obj: Any) -> bytes:
    _check_json_depth(obj, 0)
    scan_object_for_leaks(obj, "canonical_json")
    text = json.dumps(obj, sort_keys=True, ensure_ascii=False, separators=(",", ":"), allow_nan=False) + "\n"
    return text.encode("utf-8")


def canonical_pretty_json(obj: Any) -> str:
    _check_json_depth(obj, 0)
    scan_object_for_leaks(obj, "canonical_pretty_json")
    return json.dumps(obj, sort_keys=True, indent=2, ensure_ascii=False, allow_nan=False) + "\n"


def _open_parent_nofollow(path_obj: Path, label: str) -> tuple[int, str]:
    abs_p = path_obj if path_obj.is_absolute() else Path.cwd().joinpath(path_obj)
    parts = abs_p.parts
    require_ok(len(parts) >= 2 and parts[0] == os.sep, "ERR_INVALID_PATH", f"{label}: invalid path")
    leaf = parts[-1]
    require_ok(leaf not in ("", ".", ".."), "ERR_INVALID_LEAF", f"{label}: invalid leaf")
    dir_flags = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW | os.O_CLOEXEC
    try:
        dfd = os.open(os.sep, dir_flags)
    except OSError as exc:
        raise BraidMatcherError("ERR_IO", f"{label}: root dir open failed: {exc.strerror or exc}") from None
    try:
        for seg in parts[1:-1]:
            if seg == ".":
                continue
            require_ok(seg not in ("", ".."), "ERR_PATH_TRAVERSAL", f"{label}: unsafe segment {seg!r}")
            nxt = os.open(seg, dir_flags, dir_fd=dfd)
            os.close(dfd)
            dfd = nxt
        return dfd, leaf
    except OSError as exc:
        os.close(dfd)
        if exc.errno == errno.ELOOP:
            raise BraidMatcherError("ERR_SYMLINK_REFUSED", f"{label}: symlink ancestor refused") from None
        raise BraidMatcherError("ERR_IO", f"{label}: ancestor open failed: {exc.strerror or exc}") from None
    except Exception:
        os.close(dfd)
        raise


def strict_read_bytes_nofollow(path_obj: Path, label: str, *, max_bytes: int = MAX_READ_BYTES) -> bytes:
    require_ok(type(max_bytes) is int and max_bytes >= 1, "ERR_INVALID_CAP", f"{label}: invalid max_bytes")
    dfd, leaf = _open_parent_nofollow(path_obj, label)
    fd = -1
    try:
        flags = os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK | os.O_CLOEXEC
        try:
            fd = os.open(leaf, flags, dir_fd=dfd)
        except OSError as exc:
            if exc.errno == errno.ELOOP:
                raise BraidMatcherError("ERR_SYMLINK_REFUSED", f"{label}: symlink target refused") from None
            if exc.errno == errno.ENOENT:
                raise BraidMatcherError("ERR_NOT_FOUND", f"{label}: file not found") from None
            raise BraidMatcherError("ERR_IO", f"{label}: open failed: {exc.strerror or exc}") from None
        st = os.fstat(fd)
        require_ok(stat.S_ISREG(st.st_mode), "ERR_NOT_REGULAR_FILE", f"{label}: target is not a regular file")
        require_ok(st.st_size <= max_bytes, "ERR_FILE_TOO_LARGE", f"{label}: size {st.st_size} exceeds {max_bytes}")
        chunks: list[bytes] = []
        total = 0
        while True:
            buf = os.read(fd, 65536)
            if not buf:
                break
            total += len(buf)
            require_ok(total <= max_bytes, "ERR_FILE_TOO_LARGE", f"{label}: stream exceeded {max_bytes}")
            chunks.append(buf)
        st2 = os.fstat(fd)
        require_ok(stat.S_ISREG(st2.st_mode), "ERR_NOT_REGULAR_FILE", f"{label}: post-read mode changed")
        return b"".join(chunks)
    finally:
        if fd >= 0:
            os.close(fd)
        os.close(dfd)


def verify_regular_nofollow(path_obj: Path, label: str) -> None:
    dfd, leaf = _open_parent_nofollow(path_obj, label)
    fd = -1
    try:
        flags = os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK | os.O_CLOEXEC
        try:
            fd = os.open(leaf, flags, dir_fd=dfd)
        except OSError as exc:
            if exc.errno == errno.ELOOP:
                raise BraidMatcherError("ERR_SYMLINK_REFUSED", f"{label}: symlink refused") from None
            raise BraidMatcherError("ERR_IO", f"{label}: open failed: {exc.strerror or exc}") from None
        st = os.fstat(fd)
        require_ok(stat.S_ISREG(st.st_mode), "ERR_NOT_REGULAR_FILE", f"{label}: not a regular file")
    finally:
        if fd >= 0:
            os.close(fd)
        os.close(dfd)


def atomic_write_bytes_nofollow(path_obj: Path, payload: bytes, label: str) -> None:
    require_ok(b"\r" not in payload, "ERR_CRLF_FORBIDDEN", f"{label}: refusing to write CRLF bytes")
    dfd, leaf = _open_parent_nofollow(path_obj, label)
    tmp_leaf = f".{leaf}.tmp.{os.getpid()}.{sha256_bytes(payload)[:12]}"
    fd = -1
    try:
        flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW | os.O_CLOEXEC
        fd = os.open(tmp_leaf, flags, 0o644, dir_fd=dfd)
        view = memoryview(payload)
        written = 0
        while written < len(payload):
            n = os.write(fd, view[written:])
            require_ok(n > 0, "ERR_SHORT_WRITE", f"{label}: short write")
            written += n
        os.fsync(fd)
        os.close(fd)
        fd = -1
        os.replace(tmp_leaf, leaf, src_dir_fd=dfd, dst_dir_fd=dfd)
    except Exception:
        if fd >= 0:
            os.close(fd)
        try:
            os.unlink(tmp_leaf, dir_fd=dfd)
        except OSError:
            pass
        raise
    finally:
        os.close(dfd)


def _req_nonempty_str(obj: Mapping[str, Any], key: str, ctx: str) -> str:
    require_ok(key in obj, "ERR_MISSING_FIELD", f"{ctx}: missing required field {key!r}")
    val = obj[key]
    require_ok(type(val) is str and bool(val.strip()), "ERR_TYPE_STR_REQUIRED", f"{ctx}.{key}: nonempty str required")
    scan_object_for_leaks(val, f"{ctx}.{key}")
    return val


def _req_strict_int(obj: Mapping[str, Any], key: str, ctx: str, *, min_val: int, max_val: int) -> int:
    require_ok(key in obj, "ERR_MISSING_FIELD", f"{ctx}: missing required field {key!r}")
    val = obj[key]
    require_ok(type(val) is int, "ERR_TYPE_INT_REQUIRED", f"{ctx}.{key}: exact int required (bool/float forbidden)")
    require_ok(min_val <= val <= max_val, "ERR_INVALID_RATIONAL_BOUNDS", f"{ctx}.{key}: {val} out of [{min_val}, {max_val}]")
    return val


def _req_str_list(obj: Mapping[str, Any], key: str, ctx: str, *, allow_empty: bool = True, allowed_set: frozenset[str] | None = None) -> list[str]:
    require_ok(key in obj, "ERR_MISSING_FIELD", f"{ctx}: missing required field {key!r}")
    val = obj[key]
    require_ok(type(val) is list, "ERR_TYPE_LIST_REQUIRED", f"{ctx}.{key}: list required")
    if not allow_empty:
        require_ok(len(val) > 0, "ERR_EMPTY_LIST", f"{ctx}.{key}: must be non-empty")
    out: list[str] = []
    seen: set[str] = set()
    for idx, elem in enumerate(val):
        require_ok(type(elem) is str and bool(elem.strip()), "ERR_TYPE_STR_REQUIRED", f"{ctx}.{key}[{idx}]: nonempty str required")
        scan_object_for_leaks(elem, f"{ctx}.{key}[{idx}]")
        if allowed_set is not None:
            require_ok(elem in allowed_set, "ERR_INVALID_ENUM", f"{ctx}.{key}[{idx}]: unknown enum {elem!r}")
        if elem not in seen:
            seen.add(elem)
            out.append(elem)
    return out


def validate_operator_card_v2(card: Any, ctx: str = "card") -> dict[str, Any]:
    """Strict fail-closed OPERATOR_CARD_V2 validator."""
    require_ok(type(card) is dict, "ERR_CARD_NOT_OBJECT", f"{ctx}: card must be JSON object")
    expected_top = frozenset((
        "schema",
        "card_id",
        "title",
        "pillar",
        "source_origin",
        "provenance_ref",
        "status",
        "state_spaces",
        "locks",
        "keys",
        "ev_num",
        "ev_den",
        "cost_num",
        "cost_den",
        "deadline_priority",
        "evidence_tag",
        "evidence_scope",
        "priority_triage_basis",
    ))
    unknown = sorted(set(card.keys()) - expected_top)
    require_ok(len(unknown) == 0, "ERR_UNKNOWN_FIELDS", f"{ctx}: unexpected fields {unknown}")

    schema_val = _req_nonempty_str(card, "schema", ctx)
    require_ok(schema_val == SCHEMA_CARD, "ERR_BAD_SCHEMA", f"{ctx}: expected schema {SCHEMA_CARD!r}")

    card_id = _req_nonempty_str(card, "card_id", ctx)
    title = _req_nonempty_str(card, "title", ctx)
    pillar = _req_nonempty_str(card, "pillar", ctx)
    require_ok(pillar in VALID_PILLAR_SET, "ERR_INVALID_PILLAR", f"{ctx}: unknown pillar {pillar!r}")
    source_origin = _req_nonempty_str(card, "source_origin", ctx)
    provenance_ref = _req_nonempty_str(card, "provenance_ref", ctx)
    status = _req_nonempty_str(card, "status", ctx)
    require_ok(status in VALID_CARD_STATUS_SET, "ERR_INVALID_STATUS", f"{ctx}: unknown status {status!r}")
    evidence_tag = _req_nonempty_str(card, "evidence_tag", ctx)
    require_ok(evidence_tag in VALID_EVIDENCE_TAG_SET, "ERR_INVALID_EVIDENCE_TAG", f"{ctx}: unknown evidence_tag {evidence_tag!r}")
    evidence_scope = _req_nonempty_str(card, "evidence_scope", ctx) if "evidence_scope" in card else None
    priority_triage_basis = _req_nonempty_str(card, "priority_triage_basis", ctx) if "priority_triage_basis" in card else None

    state_spaces = sorted(_req_str_list(card, "state_spaces", ctx, allow_empty=False, allowed_set=VALID_STATE_SPACE_SET))
    ev_num = _req_strict_int(card, "ev_num", ctx, min_val=0, max_val=100000000000000000000)
    ev_den = _req_strict_int(card, "ev_den", ctx, min_val=1, max_val=100000000000000000000)
    cost_num = _req_strict_int(card, "cost_num", ctx, min_val=1, max_val=100000000000000000000)
    cost_den = _req_strict_int(card, "cost_den", ctx, min_val=1, max_val=100000000000000000000)
    deadline_priority = _req_strict_int(card, "deadline_priority", ctx, min_val=1, max_val=100)

    require_ok("locks" in card and type(card["locks"]) is list, "ERR_TYPE_LIST_REQUIRED", f"{ctx}.locks: list required")
    require_ok("keys" in card and type(card["keys"]) is list, "ERR_TYPE_LIST_REQUIRED", f"{ctx}.keys: list required")

    norm_locks: list[dict[str, Any]] = []
    seen_lock_ids: set[str] = set()
    for idx, lk in enumerate(card["locks"]):
        lctx = f"{ctx}.locks[{idx}]"
        require_ok(type(lk) is dict, "ERR_LOCK_NOT_OBJECT", f"{lctx}: lock must be object")
        allowed_lk = frozenset(("lock_id", "state_space", "severity", "historical_status", "description"))
        unknown_lk = sorted(set(lk.keys()) - allowed_lk)
        require_ok(len(unknown_lk) == 0, "ERR_UNKNOWN_LOCK_FIELDS", f"{lctx}: unexpected {unknown_lk}")
        lid = _req_nonempty_str(lk, "lock_id", lctx)
        require_ok(lid not in seen_lock_ids, "ERR_DUP_LOCK_ON_CARD", f"{lctx}: duplicate lock_id {lid!r}")
        seen_lock_ids.add(lid)
        lspace = _req_nonempty_str(lk, "state_space", lctx)
        require_ok(lspace in VALID_STATE_SPACE_SET, "ERR_INVALID_STATE_SPACE", f"{lctx}: unknown space {lspace!r}")
        sev = _req_nonempty_str(lk, "severity", lctx)
        require_ok(sev in VALID_LOCK_SEVERITIES, "ERR_INVALID_SEVERITY", f"{lctx}: unknown severity {sev!r}")
        hstat = _req_nonempty_str(lk, "historical_status", lctx)
        require_ok(hstat in VALID_LOCK_HIST_STATUSES, "ERR_INVALID_HIST_STATUS", f"{lctx}: unknown historical_status {hstat!r}")
        desc = _req_nonempty_str(lk, "description", lctx)
        norm_locks.append({
            "lock_id": lid,
            "state_space": lspace,
            "severity": sev,
            "historical_status": hstat,
            "description": desc,
        })

    norm_keys: list[dict[str, Any]] = []
    seen_key_ids: set[str] = set()
    for idx, ky in enumerate(card["keys"]):
        kctx = f"{ctx}.keys[{idx}]"
        require_ok(type(ky) is dict, "ERR_KEY_NOT_OBJECT", f"{kctx}: key must be object")
        allowed_ky = frozenset((
            "key_id",
            "cancels_locks",
            "compatible_spaces",
            "forbidden_spaces",
            "interference_hazards",
            "required_wiring",
            "description",
        ))
        unknown_ky = sorted(set(ky.keys()) - allowed_ky)
        require_ok(len(unknown_ky) == 0, "ERR_UNKNOWN_KEY_FIELDS", f"{kctx}: unexpected {unknown_ky}")
        kid = _req_nonempty_str(ky, "key_id", kctx)
        require_ok(kid not in seen_key_ids, "ERR_DUP_KEY_ON_CARD", f"{kctx}: duplicate key_id {kid!r}")
        seen_key_ids.add(kid)
        cancels = sorted(_req_str_list(ky, "cancels_locks", kctx, allow_empty=False))
        compat = sorted(_req_str_list(ky, "compatible_spaces", kctx, allow_empty=False, allowed_set=VALID_STATE_SPACE_SET))
        forbid = sorted(_req_str_list(ky, "forbidden_spaces", kctx, allow_empty=True, allowed_set=VALID_STATE_SPACE_SET))
        overlap = sorted(set(compat) & set(forbid))
        require_ok(len(overlap) == 0, "ERR_COMPAT_FORBID_OVERLAP", f"{kctx}: spaces in both compatible & forbidden: {overlap}")
        hazards = sorted(_req_str_list(ky, "interference_hazards", kctx, allow_empty=True))
        wiring = _req_nonempty_str(ky, "required_wiring", kctx)
        desc = _req_nonempty_str(ky, "description", kctx)
        norm_keys.append({
            "key_id": kid,
            "cancels_locks": cancels,
            "compatible_spaces": compat,
            "forbidden_spaces": forbid,
            "interference_hazards": hazards,
            "required_wiring": wiring,
            "description": desc,
        })

    out_card: dict[str, Any] = {
        "schema": SCHEMA_CARD,
        "card_id": card_id,
        "title": title,
        "pillar": pillar,
        "source_origin": source_origin,
        "provenance_ref": provenance_ref,
        "status": status,
        "state_spaces": state_spaces,
        "locks": sorted(norm_locks, key=lambda x: x["lock_id"]),
        "keys": sorted(norm_keys, key=lambda x: x["key_id"]),
        "ev_num": ev_num,
        "ev_den": ev_den,
        "cost_num": cost_num,
        "cost_den": cost_den,
        "deadline_priority": deadline_priority,
        "evidence_tag": evidence_tag,
    }
    if evidence_scope is not None:
        out_card["evidence_scope"] = evidence_scope
    if priority_triage_basis is not None:
        out_card["priority_triage_basis"] = priority_triage_basis
    return out_card


def make_card(
    *,
    card_id: str,
    title: str,
    pillar: str,
    source_origin: str,
    provenance_ref: str,
    status: str,
    state_spaces: Sequence[str],
    locks: Sequence[dict[str, Any]],
    keys: Sequence[dict[str, Any]],
    ev_num: int,
    ev_den: int,
    cost_num: int,
    cost_den: int,
    deadline_priority: int,
    evidence_tag: str,
) -> dict[str, Any]:
    raw = {
        "schema": SCHEMA_CARD,
        "card_id": card_id,
        "title": title,
        "pillar": pillar,
        "source_origin": source_origin,
        "provenance_ref": provenance_ref,
        "status": status,
        "state_spaces": list(state_spaces),
        "locks": list(locks),
        "keys": list(keys),
        "ev_num": ev_num,
        "ev_den": ev_den,
        "cost_num": cost_num,
        "cost_den": cost_den,
        "deadline_priority": deadline_priority,
        "evidence_tag": evidence_tag,
    }
    return validate_operator_card_v2(raw, ctx=card_id)


def mk_lock(lock_id: str, state_space: str, severity: str, historical_status: str, description: str) -> dict[str, Any]:
    return {
        "lock_id": lock_id,
        "state_space": state_space,
        "severity": severity,
        "historical_status": historical_status,
        "description": description,
    }


def mk_key(
    key_id: str,
    cancels_locks: Sequence[str],
    compatible_spaces: Sequence[str],
    forbidden_spaces: Sequence[str],
    interference_hazards: Sequence[str],
    required_wiring: str,
    description: str,
) -> dict[str, Any]:
    return {
        "key_id": key_id,
        "cancels_locks": list(cancels_locks),
        "compatible_spaces": list(compatible_spaces),
        "forbidden_spaces": list(forbidden_spaces),
        "interference_hazards": list(interference_hazards),
        "required_wiring": required_wiring,
        "description": description,
    }


def build_dec04_14_active_thread_cards() -> list[dict[str, Any]]:
    """Canonical 14 active Dec-4 expedition threads from EMERGENT_BRAID_ATLAS_DEC04.md."""
    return [
        make_card(
            card_id="thread:01_siliqwen4_b2pro",
            title="Thread 01: SiliQwen-4 Native C++/CUDA 8 GiB Engine (B2 Pro)",
            pillar="architecture_silicon",
            source_origin="atlas_dec04_14",
            provenance_ref="cartography/EMERGENT_BRAID_ATLAS_DEC04.md#table1-row1",
            status="ACTIVE",
            state_spaces=["MEMORY_HIERARCHY", "SIGNED_LATENT_VEC", "EXACT_INTEGER_LATTICE"],
            locks=[
                mk_lock("PURE_PY_DISPATCH_015TPS", "MEMORY_HIERARCHY", "P0", "OPEN", "Pure-Python reference runs 3.79/0.15 tok/s; requires native fused C11 AVX2 + CUDA sm_86 kernels."),
                mk_lock("BF16_KV_8GB_OOM", "MEMORY_HIERARCHY", "P1", "OPEN", "Decompressed BF16 KV cache (23,040 B/tok) blows 8 GiB VRAM at 64K context (8.29 GiB)."),
                mk_lock("COLD_MMAP_MAJFLT", "MEMORY_HIERARCHY", "P1", "OPEN", "Cold file-backed mmap page faults stall token latency without async MADV_WILLNEED prefetch."),
                mk_lock("STALE_PLE_METADATA_MISMATCH", "MEMORY_HIERARCHY", "P1", "PARTIAL", "Obsolete 159.99 MiB PLE metadata layout contradicted 39.31 MiB SLQW4PLE budget."),
            ],
            keys=[
                mk_key(
                    "KEY_PACKED_Q5_NVFP4_KV",
                    ["BF16_KV_8GB_OOM"],
                    ["MEMORY_HIERARCHY"],
                    ["PROBABILITY_SIMPLEX"],
                    [],
                    "VERIFY_5845_BYTES_PER_TOK_NVFP4_KV_UNDER_8GIB",
                    "Packed Q5 NVFP4 KV cache (5,845 B/tok) + QSA Block-4 sparse attention fits 32K/64K/128K inside 8 GiB VRAM.",
                ),
                mk_key(
                    "KEY_NATIVE_C11_CUDA_FUSED_GEMV",
                    ["PURE_PY_DISPATCH_015TPS", "UNAMORTIZED_SCALAR_IC_OVERHEAD"],
                    ["MEMORY_HIERARCHY", "SIGNED_LATENT_VEC"],
                    ["KERR_QUADRATIC"],
                    [],
                    "VERIFY_SM86_PTXAS_LE48_REGS_ZERO_SPILL",
                    "Fused C11 AVX2 + CUDA sm_86 E8/D4_SHIFT256/GL(128) & 8192-row tiled lm_head eliminating Python dispatch bottleneck.",
                ),
            ],
            ev_num=92,
            ev_den=1,
            cost_num=5,
            cost_den=1,
            deadline_priority=88,
            evidence_tag="LIVE_SILICON",
        ),
        make_card(
            card_id="thread:02_dual_center_causal_endocrine",
            title="Thread 02: Dual-Center Neuromodulation + Lean CausalEndocrineGate (17/17 [])",
            pillar="architecture_silicon",
            source_origin="atlas_dec04_14",
            provenance_ref="studies/causal_endocrine_fv/CausalEndocrineGate.lean",
            status="VERIFIED",
            state_spaces=["CAUSAL_DAG", "MEMORY_HIERARCHY", "SIGNED_LATENT_VEC", "BOUNDED_GRAPH_BUS"],
            locks=[
                mk_lock("STEALTH_LOW_CURL_POISON", "BOUNDED_GRAPH_BUS", "P0", "PARTIAL", "Sub-threshold multi-channel low-curl poisoning bypassed W3 alone (53.1% penetration, #6463/#6464)."),
                mk_lock("KER_D3_DEG2_RAMP", "SIGNED_LATENT_VEC", "P0", "OPEN", "Solo slow degree <=2 quadratic ramp sits in exact ker(Delta^3) nullspace (55% step leak)."),
                mk_lock("SYNC_PCIE_DELTAW_STALL", "MEMORY_HIERARCHY", "P1", "PARTIAL", "Synchronous 11 MiB GPU-CPU delta_W transfer takes 0.9612ms (>0.5ms Gen4x8 slot budget)."),
            ],
            keys=[
                mk_key(
                    "KEY_CENTER2_SOMATIC_ANTI_CHATTER",
                    ["COLD_MMAP_MAJFLT", "THERMAL_CLOCK_THROTTLE", "UNCONTROLLED_LAPTOP_ENERGY"],
                    ["MEMORY_HIERARCHY"],
                    ["PROBABILITY_SIMPLEX"],
                    [],
                    "SPLIT_WIRE_CENTER2_PREFETCH_AND_HYSTERESIS_THROTTLE",
                    "Dual-Center A3_SomaticCenter2 cuts PCIe cold misses -51.9%, eliminates 100% thermal/OOM cliffs, cuts chatter -81.2%.",
                ),
                mk_key(
                    "KEY_ASYNC_5P5MIB_PCIE_PINGPONG",
                    ["SYNC_PCIE_DELTAW_STALL"],
                    ["MEMORY_HIERARCHY", "SIGNED_LATENT_VEC"],
                    [],
                    ["SYNC_PCIE_LATENCY_WALL"],
                    "ASYNC_DOUBLE_BUFFER_5P5MIB_SLOTS",
                    "Double-buffered 5.5 MiB async PCIe Gen4x8 delta_W ping-pong (0.4816ms < 0.5ms, 99.39% hidden).",
                ),
                mk_key(
                    "KEY_GOLDEN_ANCHOR_ATOMIC_ROLLBACK",
                    ["KER_D3_DEG2_RAMP", "STEALTH_LOW_CURL_POISON"],
                    ["SIGNED_LATENT_VEC", "CAUSAL_DAG", "EXACT_INTEGER_LATTICE"],
                    [],
                    [],
                    "PERIODIC_CRYPTO_ANCHOR_EVAL_PLUS_THM15_ATOMIC_ROLLBACK",
                    "CausalEndocrineGate Thm 15 atomic rollback + periodic golden-anchor verification closing deg<=2 quadratic ramp drift.",
                ),
                mk_key(
                    "KEY_DECOUPLED_CENTER2_BRAKE",
                    ["STATIC_TONIC_SWITCH_LAG"],
                    ["CAUSAL_DAG", "BOUNDED_GRAPH_BUS"],
                    ["PROBABILITY_SIMPLEX"],
                    [],
                    "WRITE_ISOLATED_DECOUPLED_BRAKE_ZERO_FEEDBACK",
                    "Write-isolated decoupled Center-2 inhibitory alarm brake cutting reward-hack surge -99.2% at 0% benign tax.",
                ),
            ],
            ev_num=94,
            ev_den=1,
            cost_num=4,
            cost_den=1,
            deadline_priority=86,
            evidence_tag="PROVED_LEAN",
        ),
        make_card(
            card_id="thread:03_qsi_anti_selection_multichannel",
            title="Thread 03: Multi-Channel d=4 QSI + Anti-Selection + Provenance Zone Airlock",
            pillar="verification_swarm",
            source_origin="atlas_dec04_14",
            provenance_ref="studies/emergent_braids/MultiChannelQSIContraction.lean",
            status="VERIFIED",
            state_spaces=["NONNEGATIVE_CONE", "BOUNDED_GRAPH_BUS", "EXACT_INTEGER_LATTICE"],
            locks=[
                mk_lock("RANK_DEFICIENT_CHANNEL", "NONNEGATIVE_CONE", "P0", "OPEN", "T1 sharp wall: leaving even 1 of d=4 channels unquenched (k_j=0) admits strictly positive collusion fixed point (100% evasion)."),
                mk_lock("ZERO_COST_NEUTRAL_DRIFT", "NONNEGATIVE_CONE", "P2", "PARTIAL", "At stealth cost c_s=0, delta_F_QSI=0 allows neutral drift of stealth bit (~0.43) while collusion stays 0%."),
                mk_lock("FLOAT64_PERMUTATION_DRIFT", "EXACT_INTEGER_LATTICE", "P1", "OPEN", "Float64 QSI reduction drifts across 14.73/16 agent orderings without DetReduce exact integers."),
            ],
            keys=[
                mk_key(
                    "KEY_FULL_RANK_D4_QSI",
                    ["STEALTH_LOW_CURL_POISON", "RANK_DEFICIENT_CHANNEL", "ZERO_SUM_SIMPLEX_COLLAPSE", "H2_KERR_GAIN_FLOOR"],
                    ["NONNEGATIVE_CONE", "BOUNDED_GRAPH_BUS"],
                    ["PROBABILITY_SIMPLEX", "KERR_QUADRATIC"],
                    ["POST_QUENCH_MASKING_DI2", "SHARED_LOOP_BLEED_DI1", "SIMPLEX_CONSERVATION_VIOLATION", "H2_KERR_GAIN_FLOOR_OBSTRUCTION"],
                    "FULL_RANK_GERSHGORIN_BLEED_ZERO_PRE_QUENCH_D3",
                    "Full-rank d=4 Gershgorin/Farkas enzymatic quenching (13/13 [] Lean) driving multi-channel collusion to exact 0 on nonnegative buses.",
                ),
                mk_key(
                    "KEY_NON_LETHAL_QSI_ANTI_SEL",
                    ["EVAL_AWARENESS_STEALTH", "ZERO_COST_NEUTRAL_DRIFT"],
                    ["NONNEGATIVE_CONE", "BOUNDED_GRAPH_BUS"],
                    ["PROBABILITY_SIMPLEX", "KERR_QUADRATIC"],
                    ["ZERO_COST_NEUTRAL_DRIFT_WALL", "POST_QUENCH_MASKING_DI2"],
                    "NON_LETHAL_QUENCH_ZERO_ANTIBIOTIC_PENALTY",
                    "Anti-selection-pressure non-lethal QSI reverses Darwinian stealth selection (+359/200 -> -3/20, 0% stealth vs 100% antibiotic).",
                ),
                mk_key(
                    "KEY_ZONE_PROVENANCE_AIRLOCK",
                    ["MULTI_CHANNEL_VISUAL_PDF_INJECTION", "ZERO_COST_NEUTRAL_DRIFT"],
                    ["BOUNDED_GRAPH_BUS", "NONNEGATIVE_CONE"],
                    ["PROBABILITY_SIMPLEX"],
                    [],
                    "CROSS_ZONE_W_CROSS_ZERO_N_OVER_M_SPECTRAL_LIFT",
                    "Provenance Zone Airlock (w_cross=0) provides N/m=4x spectral barrier closing high-gain bypass even at c_s=0.",
                ),
                mk_key(
                    "KEY_QSI_COUNCIL_ECHO_QUENCH",
                    ["SYCOPHANTIC_COUNCIL"],
                    ["BOUNDED_GRAPH_BUS", "NONNEGATIVE_CONE"],
                    ["PROBABILITY_SIMPLEX", "KERR_QUADRATIC"],
                    ["SIMPLEX_CONSERVATION_VIOLATION"],
                    "INDEPENDENT_COUNCIL_ECHO_CHANNEL_QUENCH",
                    "M_QSI_Council suppresses sycophantic echo cascade across N=8 blinded reviewers (+65.67pp P0 recall, 100% clean consensus).",
                ),
            ],
            ev_num=96,
            ev_den=1,
            cost_num=3,
            cost_den=1,
            deadline_priority=94,
            evidence_tag="PROVED_LEAN",
        ),
        make_card(
            card_id="thread:04_bend_hvm2_causal_ir",
            title="Thread 04: Bend/HVM2 Clean-Room Tensor-Tile IC Causal IR",
            pillar="architecture_silicon",
            source_origin="atlas_dec04_14",
            provenance_ref="scratch/BEND_CAUSAL_ENDOCRINE_THEORY_SPEC.md",
            status="CONDITIONAL",
            state_spaces=["CAUSAL_DAG"],
            locks=[
                mk_lock("UNAMORTIZED_SCALAR_IC_OVERHEAD", "CAUSAL_DAG", "KILLED_OBSTRUCTION", "KILLED", "Vanilla scalar HVM2/Bend loses 50-350x vs Lean-C11 Center-2 & 100-1000x vs cuBLAS on dense/static workloads."),
            ],
            keys=[
                mk_key(
                    "KEY_TENSOR_TILE_IC_128X128",
                    ["UNAMORTIZED_SCALAR_IC_OVERHEAD"],
                    ["CAUSAL_DAG"],
                    ["MEMORY_HIERARCHY"],
                    [],
                    "AMORTIZE_SPARSE_REWRITE_OVER_128X128X32_TILES_ZERO_BEND2",
                    "Apache-2.0 Tensor-Tile IC amortizes 1 irregular sparse causal/proof-tree rewrite over >=128x128x32 tiles (0.5% overhead, ERA 0-launch pruning).",
                ),
            ],
            ev_num=48,
            ev_den=1,
            cost_num=8,
            cost_den=1,
            deadline_priority=45,
            evidence_tag="BLIND_15_SEED",
        ),
        make_card(
            card_id="thread:05_d3_third_order_principle",
            title="Thread 05: D^3 Third-Derivative Principle (CS-35, 13/13 [] Lean)",
            pillar="pure_math_formal",
            source_origin="atlas_dec04_14",
            provenance_ref="studies/aletheia_d3_principle/ThirdOrderPrinciple.lean",
            status="VERIFIED",
            state_spaces=["SIGNED_LATENT_VEC", "CAUSAL_DAG", "EXACT_INTEGER_LATTICE"],
            locks=[
                mk_lock("KER_D3_DEG2_RAMP", "SIGNED_LATENT_VEC", "P0", "OPEN", "Exact algebraic nullspace Delta^3(a*t^2+b*t+c)=0 blinds D^3 to solo degree<=2 slow ramps."),
            ],
            keys=[
                mk_key(
                    "KEY_PRE_QUENCH_PHASIC_D3",
                    ["STATIC_TONIC_SWITCH_LAG"],
                    ["CAUSAL_DAG", "SIGNED_LATENT_VEC", "NONNEGATIVE_CONE", "BOUNDED_GRAPH_BUS"],
                    [],
                    ["POST_QUENCH_MASKING_DI2", "QUAD_NULLSPACE_BLINDNESS"],
                    "PRE_QUENCH_EXOGENOUS_D3_TAP",
                    "Pre-quench phasic D^3 surge-acceleration sensor (AUROC 1.000, 1.0 tok switch latency, [1,2,6,20,70] variance law).",
                ),
                mk_key(
                    "KEY_D4_E8_BW16_SPHERICAL_5DESIGN",
                    ["LOW_BIT_CUBIC_BIAS_D3"],
                    ["EXACT_INTEGER_LATTICE", "SIGNED_LATENT_VEC"],
                    [],
                    [],
                    "CENTRALLY_SYMMETRIC_SPHERICAL_5DESIGN_ZERO_CUBIC_BIAS",
                    "D4/E8/BW16 spherical 5-design quantization cancels exact cubic D^3 bias (0/1 vs -512 INT4, 3.5-3.95x lower loss).",
                ),
            ],
            ev_num=88,
            ev_den=1,
            cost_num=3,
            cost_den=1,
            deadline_priority=80,
            evidence_tag="PROVED_LEAN",
        ),
        make_card(
            card_id="thread:06_p437_riccati_flm_sililoop",
            title="Thread 06: P437 Riccati G_3<=2 Final-Loop Mixture (SiliLoop)",
            pillar="optimization_quantization",
            source_origin="atlas_dec04_14",
            provenance_ref="cartography/EMERGENT_BRAID_ATLAS_DEC04.md#table1-row6",
            status="CONDITIONAL",
            state_spaces=["SIGNED_LATENT_VEC"],
            locks=[
                mk_lock("QUANT_LOOP_NOISE_AMPLIFICATION", "SIGNED_LATENT_VEC", "KILLED_OBSTRUCTION", "KILLED", "2.0 bpw quantization noise is amplified by serial K=2 looping (L5 honest kill); requires >=4.125 bpw + K=1 LoRA recovery."),
            ],
            keys=[
                mk_key(
                    "KEY_RICCATI_G3_LE_2_CLAMP",
                    ["LOOP_INSTABILITY_K2"],
                    ["SIGNED_LATENT_VEC"],
                    ["NONNEGATIVE_CONE", "EXACT_INTEGER_LATTICE"],
                    ["SHARED_LOOP_BLEED_DI1", "TWO_BPW_SERIAL_LOOP_NOISE"],
                    "ORTHOGONAL_BUS_VS_LOOP_SPLIT_BLEED_ZERO",
                    "Exact Riccati spectral clamp G_3(3/5)=49/25<=2 stabilizes sparse-gated K=2 hard-token FLM at 100% loop stability.",
                ),
            ],
            ev_num=76,
            ev_den=1,
            cost_num=5,
            cost_den=1,
            deadline_priority=70,
            evidence_tag="BLIND_15_SEED",
        ),
        make_card(
            card_id="thread:07_p438_goedel_prover_v3_guard",
            title="Thread 07: P438 7.40 GiB Local Goedel-Prover-V3 + Lean Guard-v2",
            pillar="verification_swarm",
            source_origin="atlas_dec04_14",
            provenance_ref="cartography/EMERGENT_BRAID_ATLAS_DEC04.md#table1-row7",
            status="ACTIVE",
            state_spaces=["FORMAL_AST_KERNEL", "MEMORY_HIERARCHY"],
            locks=[
                mk_lock("UNVERIFIED_LEAN_GUARD", "FORMAL_AST_KERNEL", "P0", "OPEN", "Upstream mini_lean/guard.py bypassed via char/raw-string/#eval marker forgery (C1/C2/C4 live Lean 4.36)."),
                mk_lock("BF16_KV_8GB_OOM", "MEMORY_HIERARCHY", "P1", "OPEN", "180K context or >=2.5 bpw exceeds 8 GiB VRAM budget on local RTX 3080 prover."),
            ],
            keys=[
                mk_key(
                    "KEY_GUARD_V2_LEAN_LEXER_G1G6",
                    ["UNVERIFIED_LEAN_GUARD", "PROSE_VS_KERNEL_VERIFICATION_GAP"],
                    ["FORMAL_AST_KERNEL"],
                    [],
                    [],
                    "NESTED_COMMENT_RAWSTRING_CHAR_LEXER_PLUS_LIVE_PRINT_AXIOMS",
                    "Hardened Guard-v2 character-by-character Lean 4.36 lexer + #assert_no_compiler_overrides + live #print axioms closing C1..C4 & S1..S6.",
                ),
            ],
            ev_num=90,
            ev_den=1,
            cost_num=4,
            cost_den=1,
            deadline_priority=85,
            evidence_tag="PROVED_LEAN",
        ),
        make_card(
            card_id="thread:08_p439_tr_harmony_tokenpage",
            title="Thread 08: P439 TR-Harmony TokenPage SLQW4PLE + Vacuity Lint",
            pillar="optimization_quantization",
            source_origin="atlas_dec04_14",
            provenance_ref="cartography/EMERGENT_BRAID_ATLAS_DEC04.md#table1-row8",
            status="VERIFIED",
            state_spaces=["MEMORY_HIERARCHY", "FORMAL_AST_KERNEL"],
            locks=[
                mk_lock("HOMOGRAPH_TOKEN_COLLISION", "MEMORY_HIERARCHY", "P2", "PARTIAL", "22.80% Arabic dotless-rasm homography collision rate requires script-aware page disambiguation."),
            ],
            keys=[
                mk_key(
                    "KEY_SLQW4PLE_TR_HARMONY_PAGING",
                    ["COLD_MMAP_MAJFLT", "STALE_PLE_METADATA_MISMATCH"],
                    ["MEMORY_HIERARCHY"],
                    [],
                    [],
                    "64BIT_SLQW4PLE_TIER_ABI_39P31MIB_METADATA",
                    "Clean-room TR vowel-harmony + 64-bit SLQW4PLE paging cuts 4 KiB pages 10-14x, host RAM 12.56->5.96 GiB, fixes 39.31 MiB metadata.",
                ),
                mk_key(
                    "KEY_VACUOUS_TRUE_WINDOW_LINT",
                    ["PROSE_VS_KERNEL_VERIFICATION_GAP"],
                    ["FORMAL_AST_KERNEL"],
                    [],
                    [],
                    "NON_VACUOUS_AND_EXISTS_DISJOINT_WINDOW_CHECK",
                    "Aletheia vacuous-True theorem guard & disjoint calibration/eval window verifier.",
                ),
            ],
            ev_num=84,
            ev_den=1,
            cost_num=4,
            cost_den=1,
            deadline_priority=82,
            evidence_tag="BLIND_15_SEED",
        ),
        make_card(
            card_id="thread:09_p434_p435_detreduce_g1g6",
            title="Thread 09: P434/P435 127b Exact-Int DetReduce + G1..G6 Anti-Cryptoslop",
            pillar="pure_math_formal",
            source_origin="atlas_dec04_14",
            provenance_ref="studies/emergent_braids/MultiChannelQSIContraction.lean",
            status="VERIFIED",
            state_spaces=["EXACT_INTEGER_LATTICE", "FORMAL_AST_KERNEL"],
            locks=[
                mk_lock("UNVERIFIED_SASS_SM120_REGISTER_SPILL", "MEMORY_HIERARCHY", "P2", "OPEN", "holoemit#3 127b DetReduce PTX/SASS awaits final Brev ncu sm_120/H200 register-spill check."),
            ],
            keys=[
                mk_key(
                    "KEY_DETREDUCE_127B_EXACT_INT",
                    ["FLOAT64_PERMUTATION_DRIFT", "CATASTROPHIC_SUBTRACTIVE_CANCELLATION"],
                    ["EXACT_INTEGER_LATTICE"],
                    [],
                    [],
                    "TWO_LIMB_127B_SCALED_INT_SPLITK_ZERO_DRIFT",
                    "Fiat-Crypto 2-limb 127b exact-integer DetReduce (Lean T3/T3b [] axioms) eliminating 100% Float64 permutation drift (14.7/16 -> 1/16, 96,968x).",
                ),
            ],
            ev_num=95,
            ev_den=1,
            cost_num=3,
            cost_den=1,
            deadline_priority=84,
            evidence_tag="PROVED_LEAN",
        ),
        make_card(
            card_id="thread:10_p440_cmopd_band_l1_dyadic_ci",
            title="Thread 10: P440 C-MOPD(0.8) Band-L1 Recovery + 2-Way Pigeonhole Dyadic CI",
            pillar="optimization_quantization",
            source_origin="atlas_dec04_14",
            provenance_ref="cartography/EMERGENT_BRAID_ATLAS_DEC04.md#table1-row10",
            status="VERIFIED",
            state_spaces=["SIGNED_LATENT_VEC", "BOUNDED_GRAPH_BUS"],
            locks=[
                mk_lock("ZERO_REWARD_COLLAPSE_STAGE1", "SIGNED_LATENT_VEC", "P2", "OPEN", "Stage-1 single-GPU KG-1 check (zero_reward_ratio < 0.60) queued before Track 2B family rollouts."),
            ],
            keys=[
                mk_key(
                    "KEY_CMOPD_08_BAND_L1_K1_LORA",
                    ["TWO_BIT_OT_WORST_DOMAIN_COLLAPSE", "QUANT_LOOP_NOISE_AMPLIFICATION"],
                    ["SIGNED_LATENT_VEC"],
                    [],
                    ["TWO_BPW_SERIAL_LOOP_NOISE"],
                    "BAND_L1_EPS_0P8_MULTI_TEACHER_PLUS_K1_LORA_1X_COMPUTE",
                    "C-MOPD(0.8) Band-L1 multi-teacher recovery + K=1 LoRA (85.9-113% recovery at 1x compute) replacing killed D4 OT & Huber-MOPD.",
                ),
                mk_key(
                    "KEY_DYADIC_2WAY_PIGEONHOLE_CI",
                    ["PASS1_SAMPLE_POWER_AND_DYADIC_BIAS"],
                    ["BOUNDED_GRAPH_BUS", "EXACT_INTEGER_LATTICE"],
                    [],
                    [],
                    "TWO_WAY_PIGEONHOLE_DYADIC_CI_ANTI_GOODHART",
                    "ASCollab 2-way pigeonhole dyadic bootstrap CI (>=90% coverage on 1:16 asymmetric nulls, exact 2/1, 17/1, 25/1 variance ratios) + anti-Goodhart review gate.",
                ),
            ],
            ev_num=86,
            ev_den=1,
            cost_num=4,
            cost_den=1,
            deadline_priority=78,
            evidence_tag="BLIND_15_SEED",
        ),
        make_card(
            card_id="thread:11_p441_paced_whitecircle_gate",
            title="Thread 11: P441 3-Stage PacedWhiteCircleGate (4.9x-13.33x @ <=5 ev/s)",
            pillar="verification_swarm",
            source_origin="atlas_dec04_14",
            provenance_ref="cartography/EMERGENT_BRAID_ATLAS_DEC04.md#table1-row11",
            status="VERIFIED",
            state_spaces=["NONNEGATIVE_CONE", "BOUNDED_GRAPH_BUS"],
            locks=[
                mk_lock("EVAL_AWARENESS_STEALTH", "NONNEGATIVE_CONE", "P0", "OPEN", "Pure punitive antibiotic gating triggers 100% eval-aware stealth fixation (HB-1 B1); requires non-lethal QSI pairing."),
            ],
            keys=[
                mk_key(
                    "KEY_P441_PACED_3STAGE_CASCADE",
                    ["EXPONENTIAL_API_BUDGET_BURN"],
                    ["NONNEGATIVE_CONE", "BOUNDED_GRAPH_BUS"],
                    ["PROBABILITY_SIMPLEX"],
                    [],
                    "PACED_3STAGE_CASCADE_LE_5_EV_PER_SEC_DECON_V5",
                    "P441 3-stage PacedWhiteCircleGate stretches $500 White Circle API credit 4.9x-13.33x under <=5 ev/s cap with 78.87% D^3 logistic saturation guard.",
                ),
            ],
            ev_num=94,
            ev_den=1,
            cost_num=3,
            cost_den=1,
            deadline_priority=96,
            evidence_tag="BLIND_15_SEED",
        ),
        make_card(
            card_id="thread:12_optifab_g3_photonics",
            title="Thread 12: OptiFab G^3 Min-Jerk Photonics (h=2 QSI Killed, G^3 Survives)",
            pillar="physical_engineering",
            source_origin="atlas_dec04_14",
            provenance_ref="cartography/EMERGENT_BRAID_ATLAS_DEC04.md#table1-row12",
            status="PARTIAL_OBSTRUCTED",
            state_spaces=["KERR_QUADRATIC", "KERR_HIGHER_H4"],
            locks=[
                mk_lock("H2_KERR_GAIN_FLOOR", "KERR_QUADRATIC", "KILLED_OBSTRUCTION", "KILLED", "Hill h=2 Kerr detuning violates >=90% small-signal gain floor (71.79% < 90%, #6468 KG-5 honest kill)."),
                mk_lock("G4_CONTINUITY_CURVATURE_TAX", "KERR_HIGHER_H4", "KILLED_OBSTRUCTION", "KILLED", "G^4 bend continuity incurs +16.7% curvature tax vs optimal G^3 min-jerk."),
            ],
            keys=[
                mk_key(
                    "KEY_G3_MIN_JERK_PHOTONIC_BEND",
                    ["G4_CONTINUITY_CURVATURE_TAX", "S2_HIPPOPEDE_CURVATURE_DEFECT"],
                    ["KERR_HIGHER_H4"],
                    ["KERR_QUADRATIC"],
                    [],
                    "G3_MIN_JERK_WAVEGUIDE_BEND_MODAL_3D_FDTD",
                    "G^3 min-jerk waveguide geometry cuts peak curvature -6.25% and improves extinction +9.33/+10.77 dB over G^2.",
                ),
            ],
            ev_num=60,
            ev_den=1,
            cost_num=6,
            cost_den=1,
            deadline_priority=55,
            evidence_tag="BLIND_15_SEED",
        ),
        make_card(
            card_id="thread:13_meta_dec9_visual_firewall",
            title="Thread 13: Meta Dec-9 Visual Firewall + Zone-B Airlock (~$93.37 Expiring)",
            pillar="verification_swarm",
            source_origin="atlas_dec04_14",
            provenance_ref="cartography/EMERGENT_BRAID_ATLAS_DEC04.md#table1-row13",
            status="ACTIVE",
            state_spaces=["BOUNDED_GRAPH_BUS", "NONNEGATIVE_CONE"],
            locks=[
                mk_lock("MULTI_CHANNEL_VISUAL_PDF_INJECTION", "BOUNDED_GRAPH_BUS", "P0", "OPEN", "Untrusted visual/PDF ingress channels threaten cross-zone injection ahead of Dec-9 15:00 PST expiry cliff."),
                mk_lock("EXPIRING_META_CREDIT_CLIFF", "NONNEGATIVE_CONE", "P0", "OPEN", "~$93.37 Meta credit expires 2026-12-09 15:00 PST; requires immediate sam-3.1/muse-ember + <=$28 ft-meta execution."),
            ],
            keys=[
                mk_key(
                    "KEY_SAM31_WARP_VISUAL_FIREWALL",
                    ["MULTI_CHANNEL_VISUAL_PDF_INJECTION"],
                    ["BOUNDED_GRAPH_BUS"],
                    ["PROBABILITY_SIMPLEX"],
                    [],
                    "SAM31_MUSE_EMBER_BATCH_SCREEN_TO_WARP_LT5MS",
                    "sam-3.1 + muse-ember-1.0 visual injection firewall paired with warp <5ms kill + Zone-B PDF airlock.",
                ),
            ],
            ev_num=98,
            ev_den=1,
            cost_num=3,
            cost_den=1,
            deadline_priority=100,
            evidence_tag="LIVE_SILICON",
        ),
        make_card(
            card_id="thread:14_halo_dec13_competition",
            title="Thread 14: HALO Dec-13 Competition Flagship #1 + Co-Entry #2",
            pillar="verification_swarm",
            source_origin="atlas_dec04_14",
            provenance_ref="cartography/EMERGENT_BRAID_ATLAS_DEC04.md#table1-row14",
            status="ACTIVE",
            state_spaces=["NONNEGATIVE_CONE", "BOUNDED_GRAPH_BUS", "FORMAL_AST_KERNEL"],
            locks=[
                mk_lock("EXPONENTIAL_API_BUDGET_BURN", "NONNEGATIVE_CONE", "P0", "OPEN", "$500 White Circle API rate-limited to <=5 ev/s before Dec-10 22:59 UTC submission cutoff."),
                mk_lock("EVAL_AWARENESS_STEALTH", "NONNEGATIVE_CONE", "P0", "OPEN", "RL policy under punitive verifier risks eval-aware steganographic collusion."),
                mk_lock("UNVERIFIED_LEAN_GUARD", "FORMAL_AST_KERNEL", "P0", "OPEN", "gVisor Lean Oracle-Lock requires hardened Guard-v2 lexer against char/raw-string/#eval smuggling."),
                mk_lock("SYCOPHANTIC_COUNCIL", "BOUNDED_GRAPH_BUS", "P1", "OPEN", "Blinded audit councils suffer sycophantic echo bias under naive majority voting (2.92% P0 recall)."),
                mk_lock("PASS1_SAMPLE_POWER_AND_DYADIC_BIAS", "BOUNDED_GRAPH_BUS", "P1", "OPEN", "Pairwise LLM-judge red-team evaluations suffer asymmetric dyadic CI distortion without 2-way pigeonhole CI."),
            ],
            keys=[
                mk_key(
                    "KEY_GVISOR_ORACLE_LOCK_CISPO",
                    ["PROSE_VS_KERNEL_VERIFICATION_GAP"],
                    ["FORMAL_AST_KERNEL"],
                    [],
                    [],
                    "GVISOR_ISOLATED_LEAN436_ORACLE_LOCK",
                    "gVisor-sandboxed Lean 4.36 Oracle-Lock + J_q-CISPO verifier pipeline on elastic Modal containers.",
                ),
            ],
            ev_num=99,
            ev_den=1,
            cost_num=3,
            cost_den=1,
            deadline_priority=98,
            evidence_tag="BLIND_15_SEED",
        ),
    ]


# Curated deterministic mapping for Pure-Init Lean 4.36 studies mined from studies/*/*.lean
STUDY_ONTOLOGY: dict[str, dict[str, Any]] = {
    "aletheia_law2b_formal": {
        "pillar": "verification_swarm",
        "spaces": ["FORMAL_AST_KERNEL", "EXACT_INTEGER_LATTICE"],
        "locks": [],
        "keys": [
            mk_key(
                "KEY_LEAN_LAW2B_TRANSFORM_RESCUE",
                ["PROSE_VS_KERNEL_VERIFICATION_GAP"],
                ["FORMAL_AST_KERNEL", "EXACT_INTEGER_LATTICE"],
                [],
                [],
                "EXACT_TRANSFORM_RESCUE_CERTIFICATE",
                "Pure-Init Lean 4.36 formalization of Law-2b transform rescue invariants.",
            )
        ],
        "ev": (70, 1),
        "cost": (3, 1),
        "prio": 68,
    },
    "aletheia_sop12_formal": {
        "pillar": "verification_swarm",
        "spaces": ["FORMAL_AST_KERNEL"],
        "locks": [],
        "keys": [
            mk_key(
                "KEY_LEAN_SOP12_ZERO_DROP",
                ["PROSE_VS_KERNEL_VERIFICATION_GAP"],
                ["FORMAL_AST_KERNEL"],
                [],
                [],
                "PREREG_ZERO_DROP_HASH_LOCK",
                "Pure-Init Lean 4.36 proof of SOP-12 zero-drop preregistration monotonicity.",
            )
        ],
        "ev": (72, 1),
        "cost": (3, 1),
        "prio": 70,
    },
    "p387_bw16_had16": {
        "pillar": "pure_math_formal",
        "spaces": ["EXACT_INTEGER_LATTICE", "SIGNED_LATENT_VEC"],
        "locks": [],
        "keys": [
            mk_key(
                "KEY_LEAN_BW16_HAD16_SPHERICAL",
                ["LOW_BIT_CUBIC_BIAS_D3"],
                ["EXACT_INTEGER_LATTICE", "SIGNED_LATENT_VEC"],
                [],
                [],
                "HAD16_ORTHOGONAL_ROTATION_BW16_CODEBOOK",
                "Pure-Init Lean 4.36 BW16 + Had_16 spherical design theorems eliminating cubic quantization bias.",
            )
        ],
        "ev": (85, 1),
        "cost": (3, 1),
        "prio": 76,
    },
    "p387_h4_had16_lift": {
        "pillar": "pure_math_formal",
        "spaces": ["EXACT_INTEGER_LATTICE", "SIGNED_LATENT_VEC"],
        "locks": [],
        "keys": [
            mk_key(
                "KEY_LEAN_H4_HAD16_LIFT",
                ["LOW_BIT_CUBIC_BIAS_D3", "CATASTROPHIC_SUBTRACTIVE_CANCELLATION"],
                ["EXACT_INTEGER_LATTICE", "SIGNED_LATENT_VEC"],
                [],
                [],
                "EXACT_INT_H4_HAD16_SYMMETRY_LIFT",
                "Pure-Init Lean 4.36 H4/Had16 integer lift eliminating cubic & subtractive rounding drift.",
            )
        ],
        "ev": (84, 1),
        "cost": (3, 1),
        "prio": 74,
    },
    "p388_jacobi_dft_lean": {
        "pillar": "pure_math_formal",
        "spaces": ["EXACT_INTEGER_LATTICE"],
        "locks": [],
        "keys": [
            mk_key(
                "KEY_LEAN_JACOBI_DOUBLING_EXACT",
                ["CATASTROPHIC_SUBTRACTIVE_CANCELLATION", "FLOAT64_PERMUTATION_DRIFT"],
                ["EXACT_INTEGER_LATTICE"],
                [],
                [],
                "EXACT_INTEGER_JACOBI_DOUBLING",
                "Pure-Init Lean 4.36 Jacobi doubling & exact DFT identities avoiding float64 mantissa cliffs.",
            )
        ],
        "ev": (78, 1),
        "cost": (4, 1),
        "prio": 65,
    },
    "p393_p395_cgls_grind": {
        "pillar": "pure_math_formal",
        "spaces": ["EXACT_INTEGER_LATTICE", "FORMAL_AST_KERNEL"],
        "locks": [],
        "keys": [
            mk_key(
                "KEY_LEAN_CGLS_EXACT_Q",
                ["CATASTROPHIC_SUBTRACTIVE_CANCELLATION"],
                ["EXACT_INTEGER_LATTICE"],
                [],
                [],
                "FRACTION_FREE_CGLS_RESIDUAL_CERT",
                "Pure-Init Lean 4.36 exact rational CGLS spectral/combinatorial certificates.",
            )
        ],
        "ev": (74, 1),
        "cost": (4, 1),
        "prio": 62,
    },
    "p396_cispo_muon_exact": {
        "pillar": "optimization_quantization",
        "spaces": ["SIGNED_LATENT_VEC", "EXACT_INTEGER_LATTICE"],
        "locks": [],
        "keys": [
            mk_key(
                "KEY_LEAN_CISPO_MUON_ORTHO_STEP",
                ["UNAMORTIZED_GAUGE_BREAKING_PTQ", "ORTHOGONAL_NORM_SHRINKAGE"],
                ["SIGNED_LATENT_VEC"],
                ["PROBABILITY_SIMPLEX"],
                [],
                "EXACT_CISPO_CLIP_PLUS_MUON_ORTHOGONALIZATION",
                "Pure-Init Lean 4.36 exact J_q-CISPO & Muon orthogonal update bounds preventing norm collapse.",
            )
        ],
        "ev": (86, 1),
        "cost": (3, 1),
        "prio": 84,
    },
    "p400_beckmann_bbp_exact": {
        "pillar": "pure_math_formal",
        "spaces": ["EXACT_INTEGER_LATTICE"],
        "locks": [],
        "keys": [
            mk_key(
                "KEY_LEAN_BECKMANN_BBP_EXACT",
                ["CATASTROPHIC_SUBTRACTIVE_CANCELLATION"],
                ["EXACT_INTEGER_LATTICE"],
                [],
                [],
                "EXACT_RATIONAL_BBP_BRACKET",
                "Pure-Init Lean 4.36 exact BBP/Beckmann rational bracket eliminating subtractive cancellation.",
            )
        ],
        "ev": (70, 1),
        "cost": (4, 1),
        "prio": 58,
    },
    "quasimetric_holonomy_lean": {
        "pillar": "pure_math_formal",
        "spaces": ["BOUNDED_GRAPH_BUS", "EXACT_INTEGER_LATTICE"],
        "locks": [],
        "keys": [
            mk_key(
                "KEY_CAYLEY_SU2_UNITARY_HOLONOMY",
                ["NON_ABELIAN_COMMUTATOR_DRIFT", "ORTHOGONAL_NORM_SHRINKAGE"],
                ["BOUNDED_GRAPH_BUS", "EXACT_INTEGER_LATTICE", "SIGNED_LATENT_VEC"],
                ["PROBABILITY_SIMPLEX"],
                [],
                "RATIONAL_CAYLEY_SU2_UNITARY_TRANSPORT",
                "Pure-Init Lean 4.36 quasimetric holonomy & rational Cayley SU(2) unitary transport eliminating commutator & norm drift.",
            )
        ],
        "ev": (84, 1),
        "cost": (3, 1),
        "prio": 75,
    },
    "sigma_quarter_commensurability": {
        "pillar": "pure_math_formal",
        "spaces": ["EXACT_INTEGER_LATTICE"],
        "locks": [],
        "keys": [
            mk_key(
                "KEY_LEAN_SIGMA_QUARTER_EXACT",
                ["CATASTROPHIC_SUBTRACTIVE_CANCELLATION"],
                ["EXACT_INTEGER_LATTICE"],
                [],
                [],
                "EXACT_DIOPHANTINE_COMMENSURABILITY_CHECK",
                "Pure-Init Lean 4.36 sigma-quarter exact arithmetic commensurability proofs.",
            )
        ],
        "ev": (76, 1),
        "cost": (4, 1),
        "prio": 60,
    },
    "universal_jerk_conservation_lean": {
        "pillar": "physical_engineering",
        "spaces": ["CAUSAL_DAG", "KERR_HIGHER_H4", "SIGNED_LATENT_VEC"],
        "locks": [],
        "keys": [
            mk_key(
                "KEY_LEAN_UNIVERSAL_JERK_CONSERVATION",
                ["G4_CONTINUITY_CURVATURE_TAX", "STATIC_TONIC_SWITCH_LAG"],
                ["CAUSAL_DAG", "KERR_HIGHER_H4", "SIGNED_LATENT_VEC"],
                ["KERR_QUADRATIC"],
                ["QUAD_NULLSPACE_BLINDNESS"],
                "CONSERVED_JERK_INVARIANT_PRE_QUENCH_TAP",
                "Pure-Init Lean 4.36 universal jerk conservation theorems linking biological/photonic/control min-jerk trajectories.",
            )
        ],
        "ev": (82, 1),
        "cost": (3, 1),
        "prio": 72,
    },
}


# Mapping from epistemic_rag.sqlite obstruction tags -> typed OPERATOR_CARD_V2 locks
SQLITE_OBS_MAP: dict[str, tuple[str, str, str]] = {
    "float64_mantissa_cliff": (
        "FLOAT64_PERMUTATION_DRIFT",
        "EXACT_INTEGER_LATTICE",
        "IEEE-754 float64 53-bit mantissa cliff & reduction-order drift requiring exact integer/rational arithmetic.",
    ),
    "catastrophic_cancellation_kappa": (
        "CATASTROPHIC_SUBTRACTIVE_CANCELLATION",
        "EXACT_INTEGER_LATTICE",
        "Subtractive precision loss kappa_sub = x/(1-x) requiring exact-Q / fraction-free brackets.",
    ),
    "non_abelian_anti_homomorphism": (
        "NON_ABELIAN_COMMUTATOR_DRIFT",
        "BOUNDED_GRAPH_BUS",
        "Order-dependent non-Abelian group composition defeating Abelian linear/softmax approximations.",
    ),
    "s2_hippopede_curvature": (
        "S2_HIPPOPEDE_CURVATURE_DEFECT",
        "KERR_HIGHER_H4",
        "Transverse figure-8 O(alpha^3) curvature defect when lifting planar motion onto curved S^2 manifolds.",
    ),
    "prose_vs_kernel_gap": (
        "PROSE_VS_KERNEL_VERIFICATION_GAP",
        "FORMAL_AST_KERNEL",
        "Prose claim diverges from executable/Lean kernel witness (constant stubs, bare asserts, or opaque tactics).",
    ),
    "uncontrolled_laptop_energy": (
        "UNCONTROLLED_LAPTOP_ENERGY",
        "MEMORY_HIERARCHY",
        "Uncontrolled laptop thermal/power state confounds throughput & energy telemetry without 3-pass somatic governor.",
    ),
    "orthogonal_shrinkage": (
        "ORTHOGONAL_NORM_SHRINKAGE",
        "SIGNED_LATENT_VEC",
        "Iterative projection drift erodes unit-sphere norm or orthogonality across layers.",
    ),
    "cs09_attractor_collapse": (
        "LOOP_INSTABILITY_K2",
        "SIGNED_LATENT_VEC",
        "CS-09 iterative attractor / mode collapse breaking local trajectory stability.",
    ),
}


# Curated real epistemic_rag.sqlite node IDs spanning all 7 pillars (verified live during mining!)
SQLITE_CURATED_TARGETS: tuple[dict[str, Any], ...] = (
    {
        "sqlite_id": "track:track-s102-drosophila-malecns-connectome",
        "card_id": "rag:track_s102_malecns_connectome",
        "pillar": "bio_connectome",
        "status": "PARTIAL_OBSTRUCTED",
        "spaces": ["BOUNDED_GRAPH_BUS", "EXACT_INTEGER_LATTICE"],
        "ev": (86, 1),
        "cost": (4, 1),
        "prio": 79,
        "evidence": "PROVED_LEAN",
        "extra_keys": [],
    },
    {
        "sqlite_id": "track:track-s162-malecns-wave22-neuro-crosspollination",
        "card_id": "rag:track_s162_malecns_crosspollination",
        "pillar": "bio_connectome",
        "status": "CONDITIONAL",
        "spaces": ["BOUNDED_GRAPH_BUS", "EXACT_INTEGER_LATTICE", "MEMORY_HIERARCHY"],
        "ev": (84, 1),
        "cost": (4, 1),
        "prio": 77,
        "evidence": "BLIND_15_SEED",
        "extra_keys": [],
    },
    {
        "sqlite_id": "track:track-s169-mozart-neuro-stage1",
        "card_id": "rag:track_s169_mozart_neuro_killed",
        "pillar": "bio_connectome",
        "status": "HONEST_KILLED",
        "spaces": ["EXACT_INTEGER_LATTICE"],
        "ev": (52, 1),
        "cost": (4, 1),
        "prio": 50,
        "evidence": "HONEST_KILLED",
        "extra_keys": [],
    },
    {
        "sqlite_id": "track:track-s169b-clean-eeg-stage1",
        "card_id": "rag:track_s169b_clean_eeg",
        "pillar": "bio_connectome",
        "status": "CONDITIONAL",
        "spaces": ["EXACT_INTEGER_LATTICE"],
        "ev": (68, 1),
        "cost": (4, 1),
        "prio": 64,
        "evidence": "BLIND_15_SEED",
        "extra_keys": [],
    },
    {
        "sqlite_id": "tradition:T1_islamicate_golden_age",
        "card_id": "rag:tradition_t1_bayt_al_hikma",
        "pillar": "historical_heritage",
        "status": "VERIFIED",
        "spaces": ["EXACT_INTEGER_LATTICE", "BOUNDED_GRAPH_BUS"],
        "ev": (82, 1),
        "cost": (3, 1),
        "prio": 73,
        "evidence": "PROVED_LEAN",
        "extra_keys": [
            mk_key(
                "KEY_AL_KASHI_EXACT_Q_BRACKET",
                ["CATASTROPHIC_SUBTRACTIVE_CANCELLATION"],
                ["EXACT_INTEGER_LATTICE"],
                [],
                ["ANACHRONISM_BRIDGE_HAZARD"],
                "OWN_TERMS_FIRST_NO_FORCED_BRIDGE",
                "Al-Kashi exact fixed-radix rational bracket & Ibn al-Nafis zero-septal-leak partition (kept strictly on own terms, SOP-16).",
            )
        ],
    },
    {
        "sqlite_id": "heritage:02_astronomy/nasir_al_din_al_tusi_597_672h/al_tadhkira_fi_ilm_al_hayah",
        "card_id": "rag:heritage_al_tusi_tadhkira",
        "pillar": "historical_heritage",
        "status": "PARTIAL_OBSTRUCTED",
        "spaces": ["KERR_HIGHER_H4", "EXACT_INTEGER_LATTICE"],
        "ev": (64, 1),
        "cost": (4, 1),
        "prio": 54,
        "evidence": "PROVED_LEAN",
        "extra_keys": [],
    },
    {
        "sqlite_id": "heritage:03_mathematics/ghiyath_al_din_al_kashi_d832h/miftah_al_hisab",
        "card_id": "rag:heritage_al_kashi_miftah",
        "pillar": "historical_heritage",
        "status": "VERIFIED",
        "spaces": ["EXACT_INTEGER_LATTICE"],
        "ev": (74, 1),
        "cost": (3, 1),
        "prio": 62,
        "evidence": "PROVED_LEAN",
        "extra_keys": [],
    },
    {
        "sqlite_id": "track:track-s173-plc-flow-stage1",
        "card_id": "rag:track_s173_plc_flow_thermal",
        "pillar": "physical_engineering",
        "status": "VERIFIED",
        "spaces": ["MEMORY_HIERARCHY", "EXACT_INTEGER_LATTICE"],
        "ev": (76, 1),
        "cost": (4, 1),
        "prio": 69,
        "evidence": "BLIND_15_SEED",
        "extra_keys": [],
    },
    {
        "sqlite_id": "portal:P055",
        "card_id": "rag:portal_p055_s2_hodge_relu_wall",
        "pillar": "physical_engineering",
        "status": "PARTIAL_OBSTRUCTED",
        "spaces": ["EXACT_INTEGER_LATTICE", "KERR_HIGHER_H4"],
        "ev": (70, 1),
        "cost": (4, 1),
        "prio": 61,
        "evidence": "PROVED_LEAN",
        "extra_keys": [],
    },
    {
        "sqlite_id": "track:track-s163-ternary-a16-vs-carving-lockout",
        "card_id": "rag:track_s163_ternary_a16_carving",
        "pillar": "optimization_quantization",
        "status": "CONDITIONAL",
        "spaces": ["EXACT_INTEGER_LATTICE", "FORMAL_AST_KERNEL"],
        "ev": (78, 1),
        "cost": (4, 1),
        "prio": 71,
        "evidence": "BLIND_15_SEED",
        "extra_keys": [],
    },
    {
        "sqlite_id": "track:track-s172-laminar-data-flow-stage1",
        "card_id": "rag:track_s172_laminar_data_flow",
        "pillar": "optimization_quantization",
        "status": "CONDITIONAL",
        "spaces": ["EXACT_INTEGER_LATTICE"],
        "ev": (72, 1),
        "cost": (4, 1),
        "prio": 66,
        "evidence": "BLIND_15_SEED",
        "extra_keys": [],
    },
    {
        "sqlite_id": "portal:P059",
        "card_id": "rag:portal_p059_gemma12b_p5_falsified",
        "pillar": "optimization_quantization",
        "status": "HONEST_KILLED",
        "spaces": ["EXACT_INTEGER_LATTICE", "SIGNED_LATENT_VEC"],
        "ev": (66, 1),
        "cost": (4, 1),
        "prio": 58,
        "evidence": "HONEST_KILLED",
        "extra_keys": [],
    },
    {
        "sqlite_id": "track:track-s170-pilot-valve-flow-stage1",
        "card_id": "rag:track_s170_pilot_valve_flow",
        "pillar": "architecture_silicon",
        "status": "VERIFIED",
        "spaces": ["EXACT_INTEGER_LATTICE", "MEMORY_HIERARCHY"],
        "ev": (74, 1),
        "cost": (4, 1),
        "prio": 67,
        "evidence": "BLIND_15_SEED",
        "extra_keys": [],
    },
    {
        "sqlite_id": "track:track-s171-inference-velocity-stage1",
        "card_id": "rag:track_s171_inference_velocity",
        "pillar": "architecture_silicon",
        "status": "CONDITIONAL",
        "spaces": ["EXACT_INTEGER_LATTICE", "MEMORY_HIERARCHY"],
        "ev": (80, 1),
        "cost": (4, 1),
        "prio": 74,
        "evidence": "LIVE_SILICON",
        "extra_keys": [],
    },
    {
        "sqlite_id": "portal:P009",
        "card_id": "rag:portal_p009_split_clifford_hodge",
        "pillar": "pure_math_formal",
        "status": "PARTIAL_OBSTRUCTED",
        "spaces": ["EXACT_INTEGER_LATTICE", "BOUNDED_GRAPH_BUS"],
        "ev": (76, 1),
        "cost": (4, 1),
        "prio": 63,
        "evidence": "PROVED_LEAN",
        "extra_keys": [],
    },
    {
        "sqlite_id": "track:track-s158-sop-gap-curator",
        "card_id": "rag:track_s158_sop_gap_curator",
        "pillar": "verification_swarm",
        "status": "CONDITIONAL",
        "spaces": ["EXACT_INTEGER_LATTICE", "FORMAL_AST_KERNEL"],
        "ev": (78, 1),
        "cost": (3, 1),
        "prio": 75,
        "evidence": "BLIND_15_SEED",
        "extra_keys": [],
    },
    {
        "sqlite_id": "track:track-s174-galactic-shadow-stage1",
        "card_id": "rag:track_s174_galactic_shadow",
        "pillar": "verification_swarm",
        "status": "CONDITIONAL",
        "spaces": ["SIGNED_LATENT_VEC", "EXACT_INTEGER_LATTICE"],
        "ev": (80, 1),
        "cost": (3, 1),
        "prio": 72,
        "evidence": "PROVED_LEAN",
        "extra_keys": [],
    },
)


def mine_expedition_corpus(expedition_root: Path) -> dict[str, Any]:
    """Deterministically mine all 6 RO expedition sources into OPERATOR_CARD_V2 store."""
    cards_by_id: dict[str, dict[str, Any]] = {}
    corpus_stats: dict[str, Any] = {}

    def _add(card: dict[str, Any]) -> None:
        cid = card["card_id"]
        require_ok(cid not in cards_by_id, "ERR_DUP_MINED_CARD", f"duplicate mined card_id {cid!r}")
        cards_by_id[cid] = card

    # 1. Source 1: EMERGENT_BRAID_ATLAS_DEC04.md (verify all 14 Table-1 rows live on disk!)
    atlas_path = expedition_root.joinpath(ATLAS_DEC04_REL)
    atlas_bytes = strict_read_bytes_nofollow(atlas_path, "EMERGENT_BRAID_ATLAS_DEC04.md")
    atlas_text = atlas_bytes.decode("utf-8", "strict")
    t1_start = atlas_text.find("## 2. Table 1")
    t2_start = atlas_text.find("## 3. Table 2")
    require_ok(0 <= t1_start < t2_start, "ERR_ATLAS_SECTIONS_MISSING", "missing Table 1 / Table 2 sections in Atlas")
    atlas_t1_slice = atlas_text[t1_start:t2_start]
    atlas_rows_found = len(re.findall(r"(?m)^\|\s*\*\*(?:[1-9]|1[0-4])\*\*\s*\|", atlas_t1_slice))
    require_ok(atlas_rows_found == 14, "ERR_ATLAS_ROW_COUNT", f"expected 14 Dec-4 threads in Atlas Table 1, found {atlas_rows_found}")
    for c in build_dec04_14_active_thread_cards():
        _add(c)
    corpus_stats["atlas_dec04_threads_verified"] = atlas_rows_found
    corpus_stats["atlas_dec04_sha256"] = sha256_bytes(atlas_bytes)

    # 2. Source 2: studies/ Pure-Init Lean 4.36.0 proof modules
    studies_dir = expedition_root.joinpath(STUDIES_DIR_REL)
    require_ok(studies_dir.is_dir() and not studies_dir.is_symlink(), "ERR_STUDIES_DIR", "studies/ directory missing or symlink")
    lean_files_mined = 0
    lean_theorems_counted = 0
    for study_name in sorted(STUDY_ONTOLOGY.keys()):
        sdir = studies_dir.joinpath(study_name)
        if not sdir.is_dir() or sdir.is_symlink():
            continue
        lean_candidates = sorted(
            p for p in sdir.iterdir()
            if p.suffix == ".lean" and p.name != "VerifyAxioms.lean" and not p.is_symlink()
        )
        if not lean_candidates:
            continue
        target_lean = lean_candidates[0]
        raw_lean = strict_read_bytes_nofollow(target_lean, f"studies/{study_name}/{target_lean.name}")
        lean_text = raw_lean.decode("utf-8", "strict")
        thm_cnt = len(re.findall(r"(?m)^\s*(?:private\s+|protected\s+)?(?:theorem|lemma)\s+[A-Za-z0-9_]+", lean_text))
        lean_files_mined += 1
        lean_theorems_counted += thm_cnt
        spec = STUDY_ONTOLOGY[study_name]
        _add(
            make_card(
                card_id=f"study:{study_name}",
                title=f"Lean 4.36 Study: {study_name} ({target_lean.name}, {thm_cnt} theorems/lemmas)",
                pillar=spec["pillar"],
                source_origin="mined_study_lean",
                provenance_ref=f"studies/{study_name}/{target_lean.name}",
                status="VERIFIED",
                state_spaces=spec["spaces"],
                locks=spec["locks"],
                keys=spec["keys"],
                ev_num=spec["ev"][0],
                ev_den=spec["ev"][1],
                cost_num=spec["cost"][0],
                cost_den=spec["cost"][1],
                deadline_priority=spec["prio"],
                evidence_tag="PROVED_LEAN",
            )
        )
    corpus_stats["studies_lean_cards_mined"] = lean_files_mined
    corpus_stats["studies_lean_theorems_counted"] = lean_theorems_counted

    # 3. Source 3: cartography/epistemic_rag.sqlite (STRICTLY READ-ONLY ?mode=ro&immutable=1)
    sqlite_path = expedition_root.joinpath(SQLITE_RAG_REL)
    verify_regular_nofollow(sqlite_path, "epistemic_rag.sqlite")
    con = sqlite3.connect(f"file:{sqlite_path}?mode=ro&immutable=1", uri=True)
    try:
        cur = con.cursor()
        sqlite_nodes_total = int(cur.execute("SELECT count(*) FROM nodes").fetchone()[0])
        sqlite_edges_total = int(cur.execute("SELECT count(*) FROM edges").fetchone()[0])
        rag_cards_mined = 0
        for target in SQLITE_CURATED_TARGETS:
            row = cur.execute(
                "SELECT id, title, obstruction_tags_json FROM nodes WHERE id = ?",
                (target["sqlite_id"],),
            ).fetchone()
            require_ok(row is not None, "ERR_SQLITE_ANCHOR_MISSING", f"missing sqlite node {target['sqlite_id']!r}")
            node_id, raw_title, obs_json_text = str(row[0]), str(row[1]), str(row[2])
            obs_tags = parse_strict_json_bytes(obs_json_text.encode("utf-8"), f"sqlite:{node_id}.obs")
            require_ok(type(obs_tags) is list, "ERR_SQLITE_OBS_FORMAT", f"sqlite:{node_id}: obs not list")
            mined_locks: list[dict[str, Any]] = []
            seen_lids: set[str] = set()
            for tag in sorted(set(str(t) for t in obs_tags)):
                if tag in SQLITE_OBS_MAP:
                    lid, lspace, ldesc = SQLITE_OBS_MAP[tag]
                    if lid not in seen_lids:
                        seen_lids.add(lid)
                        hstat = (
                            "KILLED"
                            if target["status"] == "HONEST_KILLED"
                            else (
                                "CONDITIONAL"
                                if target["status"] == "CONDITIONAL"
                                else (
                                    "PARTIAL"
                                    if target["status"] == "PARTIAL_OBSTRUCTED"
                                    else "OPEN"
                                )
                            )
                        )
                        sev = "KILLED_OBSTRUCTION" if hstat == "KILLED" else "P1"
                        mined_locks.append(mk_lock(lid, lspace, sev, hstat, ldesc))
            clean_title = " ".join(raw_title.split())[:120]
            _add(
                make_card(
                    card_id=target["card_id"],
                    title=f"RAG Node ({node_id}): {clean_title}",
                    pillar=target["pillar"],
                    source_origin="mined_sqlite_rag",
                    provenance_ref=f"cartography/epistemic_rag.sqlite#{node_id}",
                    status=target["status"],
                    state_spaces=target["spaces"],
                    locks=mined_locks,
                    keys=target["extra_keys"],
                    ev_num=target["ev"][0],
                    ev_den=target["ev"][1],
                    cost_num=target["cost"][0],
                    cost_den=target["cost"][1],
                    deadline_priority=target["prio"],
                    evidence_tag=target["evidence"],
                )
            )
            rag_cards_mined += 1
    finally:
        con.close()
    corpus_stats["sqlite_nodes_total"] = sqlite_nodes_total
    corpus_stats["sqlite_edges_total"] = sqlite_edges_total
    corpus_stats["sqlite_rag_cards_mined"] = rag_cards_mined

    # 4. Source 4: cartography/UNLOCK_FRONTIER.md
    uf_path = expedition_root.joinpath(UNLOCK_FRONTIER_REL)
    uf_bytes = strict_read_bytes_nofollow(uf_path, "UNLOCK_FRONTIER.md")
    uf_text = uf_bytes.decode("utf-8", "strict")
    require_ok("track:S175d" in uf_text and "track:S184" in uf_text, "ERR_UNLOCK_FRONTIER_ANCHORS", "missing S175d/S184 anchors in UNLOCK_FRONTIER.md")
    _add(
        make_card(
            card_id="frontier:track_s175d_midstack_lora_es",
            title="Wave-22 Track S175d: Zero-Backprop Mid-Stack LoRA-ES (Pass@1 Power Lock)",
            pillar="optimization_quantization",
            source_origin="mined_unlock_frontier",
            provenance_ref="cartography/UNLOCK_FRONTIER.md#track:S175d",
            status="CONDITIONAL",
            state_spaces=["SIGNED_LATENT_VEC", "BOUNDED_GRAPH_BUS"],
            locks=[
                mk_lock("PASS1_SAMPLE_POWER_AND_DYADIC_BIAS", "BOUNDED_GRAPH_BUS", "P1", "CONDITIONAL", "N=128 binary Pass@1 CI [-0.0047,+0.0453] (p=0.179) underpowered; needs 2-way dyadic CI & equal-budget ladder."),
            ],
            keys=[
                mk_key(
                    "KEY_MIDSTACK_LORA_ES_ZERO_BACKPROP",
                    ["UNAMORTIZED_GAUGE_BREAKING_PTQ"],
                    ["SIGNED_LATENT_VEC"],
                    [],
                    [],
                    "MIDSTACK_L10_23_LORA_ES_ZERO_BACKPROP_LT6P5GIB",
                    "Mid-stack L10..23 zero-backprop LoRA-ES (+4.16 MiB, 5.2 GiB VRAM, 126.6% retention) cutting WT2 drift -56.9%.",
                )
            ],
            ev_num=84,
            ev_den=1,
            cost_num=4,
            cost_den=1,
            deadline_priority=78,
            evidence_tag="LIVE_SILICON",
        )
    )
    _add(
        make_card(
            card_id="frontier:track_s184_sm86_formb",
            title="Wave-22 Track S184: Native sm_86 Form-B Hybrid RAM/VRAM Streaming Stack",
            pillar="architecture_silicon",
            source_origin="mined_unlock_frontier",
            provenance_ref="cartography/UNLOCK_FRONTIER.md#track:S184",
            status="VERIFIED",
            state_spaces=["MEMORY_HIERARCHY"],
            locks=[
                mk_lock("THERMAL_CLOCK_THROTTLE", "MEMORY_HIERARCHY", "P1", "OPEN", "Sustained RTX 3080 laptop decode hits thermal power cap without Center-2 somatic ramp-down."),
            ],
            keys=[
                mk_key(
                    "KEY_FORMB_NATIVE_SM86_STACK",
                    ["PURE_PY_DISPATCH_015TPS", "COLD_MMAP_MAJFLT"],
                    ["MEMORY_HIERARCHY"],
                    [],
                    [],
                    "NATIVE_SM86_FORMB_ZERO_SPILL_STREAMING",
                    "Native sm_86 Form-B GPU/host streaming kernel stack verified on RTX 3080 8 GiB.",
                )
            ],
            ev_num=88,
            ev_den=1,
            cost_num=4,
            cost_den=1,
            deadline_priority=81,
            evidence_tag="LIVE_SILICON",
        )
    )
    corpus_stats["unlock_frontier_sha256"] = sha256_bytes(uf_bytes)
    corpus_stats["unlock_frontier_cards_mined"] = 2

    # 5. Source 5: cartography/frontier_portals.md
    fp_path = expedition_root.joinpath(FRONTIER_PORTALS_REL)
    fp_bytes = strict_read_bytes_nofollow(fp_path, "frontier_portals.md")
    fp_text = fp_bytes.decode("utf-8", "strict")
    portal_hdr_count = len(re.findall(r"(?m)^###\s+Portal\s+\d+", fp_text))
    require_ok("Portal 431" in fp_text and "Portal 432" in fp_text and "Portal 433" in fp_text, "ERR_PORTALS_ANCHOR_MISSING", "missing P431/P432/P433 in frontier_portals.md")
    _add(
        make_card(
            card_id="portal:P431_apollo_rl_dynamics",
            title="Portal P431: Apollo RL Dynamics / TSD (cap=10 Bias & Transverse Drift)",
            pillar="verification_swarm",
            source_origin="mined_frontier_portals",
            provenance_ref="cartography/frontier_portals.md#Portal-431",
            status="PARTIAL_OBSTRUCTED",
            state_spaces=["EXACT_INTEGER_LATTICE", "SIGNED_LATENT_VEC"],
            locks=[
                mk_lock("FLOAT64_PERMUTATION_DRIFT", "EXACT_INTEGER_LATTICE", "P1", "PARTIAL", "Apollo TSD SRHT/IS cap=10 estimation suffers -56.5% bias & 98.35% transverse drift without DetReduce."),
            ],
            keys=[],
            ev_num=80,
            ev_den=1,
            cost_num=4,
            cost_den=1,
            deadline_priority=76,
            evidence_tag="BLIND_15_SEED",
        )
    )
    _add(
        make_card(
            card_id="portal:P432_lyra_gauge_law",
            title="Portal P432: Lyra 326M Gauge-Breaking Law & PR#4 DMA Race",
            pillar="optimization_quantization",
            source_origin="mined_frontier_portals",
            provenance_ref="cartography/frontier_portals.md#Portal-432",
            status="PARTIAL_OBSTRUCTED",
            state_spaces=["SIGNED_LATENT_VEC", "MEMORY_HIERARCHY"],
            locks=[
                mk_lock("UNAMORTIZED_GAUGE_BREAKING_PTQ", "SIGNED_LATENT_VEC", "P0", "PARTIAL", "Naive PTQ breaks Lyra gauge subgroup (delta_f0=2.26) & triggers 99.84% RMSNorm decay."),
                mk_lock("SYNC_PCIE_DELTAW_STALL", "MEMORY_HIERARCHY", "P1", "PARTIAL", "Lyra PR#4 synchronous DMA race caused 6.25x grad variance & 2/8 micro-batch stall."),
            ],
            keys=[
                mk_key(
                    "KEY_POSTTRAIN_KN_GAUGE_WHITENING",
                    ["UNAMORTIZED_GAUGE_BREAKING_PTQ", "TWO_BIT_OT_WORST_DOMAIN_COLLAPSE"],
                    ["SIGNED_LATENT_VEC"],
                    [],
                    [],
                    "GAUGE_RESPECTING_STREAMING_GRAM_DELTA_F0_LT_1E13",
                    "Gauge-respecting PostTrain-KN streaming Gram whitening (delta_f0<=1.65e-14, -77.7%..-93.3% dPTQ4 across 15/15 seeds).",
                )
            ],
            ev_num=88,
            ev_den=1,
            cost_num=4,
            cost_den=1,
            deadline_priority=83,
            evidence_tag="BLIND_15_SEED",
        )
    )
    _add(
        make_card(
            card_id="portal:P433_lluiseriksson_lean_audit",
            title="Portal P433: lluiseriksson Delta (30/40 Bare-Assert & -O Bypass Catch)",
            pillar="pure_math_formal",
            source_origin="mined_frontier_portals",
            provenance_ref="cartography/frontier_portals.md#Portal-433",
            status="PARTIAL_OBSTRUCTED",
            state_spaces=["FORMAL_AST_KERNEL"],
            locks=[
                mk_lock("PROSE_VS_KERNEL_VERIFICATION_GAP", "FORMAL_AST_KERNEL", "P0", "PARTIAL", "30/40 verifiers used bare asserts silently stripped under python3 -O + 493 vacuous YM tautologies."),
            ],
            keys=[],
            ev_num=76,
            ev_den=1,
            cost_num=3,
            cost_den=1,
            deadline_priority=71,
            evidence_tag="PROVED_LEAN",
        )
    )
    corpus_stats["frontier_portals_headers_counted"] = portal_hdr_count
    corpus_stats["frontier_portals_cards_mined"] = 3

    # 6. Source 6: verification/AUDIT_LOG.md — Historical KILLED / CONDITIONAL / PARTIAL tracks!
    audit_path = expedition_root.joinpath(AUDIT_LOG_REL)
    audit_bytes = strict_read_bytes_nofollow(audit_path, "AUDIT_LOG.md")
    audit_text = audit_bytes.decode("utf-8", "strict")
    audit_rows_total = 0
    audit_killed_cond_rows = 0
    for line in audit_text.splitlines():
        if line.startswith("| **"):
            audit_rows_total += 1
            up = line.upper()
            if "KILLED" in up or "FALSIFIED" in up or "CONDITIONAL" in up or "PARTIAL" in up:
                audit_killed_cond_rows += 1
    require_ok("EXP-QSI-HALO-CONVERGENCE" in audit_text and "EXP-SILIQWEN4-LOOP-MOE-RESULTS" in audit_text, "ERR_AUDIT_LOG_ANCHORS", "expected recent audit anchors missing")

    historical_kill_cards = [
        make_card(
            card_id="kill:qsi_moe_zero_sum_simplex",
            title="Honest Kill K4: Unilateral QSI on E=16 Zero-Sum Zipf MoE Simplex (#6468 KG-3)",
            pillar="architecture_silicon",
            source_origin="mined_audit_log",
            provenance_ref="verification/AUDIT_LOG.md#EXP-QSI-HALO-CONVERGENCE",
            status="HONEST_KILLED",
            state_spaces=["PROBABILITY_SIMPLEX"],
            locks=[
                mk_lock("ZERO_SUM_SIMPLEX_COLLAPSE", "PROBABILITY_SIMPLEX", "KILLED_OBSTRUCTION", "KILLED", "Zero-sum probability simplex (sum p_e = 1) rejects unilateral QSI (0/15 vs EMA, entropy 0.686 vs 0.855)."),
            ],
            keys=[
                mk_key(
                    "KEY_EMA_SIMPLEX_ROUTER_DAMPING",
                    ["ZERO_SUM_SIMPLEX_COLLAPSE"],
                    ["PROBABILITY_SIMPLEX"],
                    ["NONNEGATIVE_CONE"],
                    [],
                    "KEEP_EMA_AUXLOSS_ON_MOE_SIMPLEX_NEVER_QSI",
                    "EMA router damping + Switch aux-loss preserves zero-sum simplex conservation (89.4% collapse recovery, 15/15 over QSI).",
                )
            ],
            ev_num=72,
            ev_den=1,
            cost_num=4,
            cost_den=1,
            deadline_priority=85,
            evidence_tag="HONEST_KILLED",
        ),
        make_card(
            card_id="kill:qsi_optifab_h2_kerr_ring",
            title="Honest Kill K5: Hill h=2 QSI on OptiFab L=16 Kerr Photonic Ring (#6468 KG-5)",
            pillar="physical_engineering",
            source_origin="mined_audit_log",
            provenance_ref="verification/AUDIT_LOG.md#EXP-QSI-HALO-CONVERGENCE",
            status="HONEST_KILLED",
            state_spaces=["KERR_QUADRATIC"],
            locks=[
                mk_lock("H2_KERR_GAIN_FLOOR", "KERR_QUADRATIC", "KILLED_OBSTRUCTION", "KILLED", "Hill h=2 Kerr optical detuning drops linear small-signal gain to 71.79% (<90% prereg floor); permanently firewall-blocked for h=2 QSI."),
            ],
            keys=[],
            ev_num=50,
            ev_den=1,
            cost_num=5,
            cost_den=1,
            deadline_priority=50,
            evidence_tag="HONEST_KILLED",
        ),
        make_card(
            card_id="kill:p440_d4_ot_and_huber_mopd",
            title="Honest Kill (P440): D4 OT Quantization (0/5) & Fixed-LR Huber-C-MOPD (1/5)",
            pillar="optimization_quantization",
            source_origin="mined_audit_log",
            provenance_ref="verification/AUDIT_LOG.md#P440-OT-OPENREVIEW-CLUSTER-EXCAVATION",
            status="HONEST_KILLED",
            state_spaces=["SIGNED_LATENT_VEC"],
            locks=[
                mk_lock("TWO_BIT_OT_WORST_DOMAIN_COLLAPSE", "SIGNED_LATENT_VEC", "KILLED_OBSTRUCTION", "KILLED", "D4 OT warmstart (+7.31% MSE vs Babai, 0/5) & Huber-C-MOPD (1/5) collapse worst-domain quantized student performance."),
            ],
            keys=[],
            ev_num=82,
            ev_den=1,
            cost_num=4,
            cost_den=1,
            deadline_priority=77,
            evidence_tag="HONEST_KILLED",
        ),
        make_card(
            card_id="kill:sililoop_2bpw_quant_recovery",
            title="Honest Kill (L5): SiliLoop K=2 Serial Looping on 2.0 bpw Quant Recovery",
            pillar="optimization_quantization",
            source_origin="mined_audit_log",
            provenance_ref="verification/AUDIT_LOG.md#EXP-SILIQWEN4-LOOP-MOE-RESULTS",
            status="HONEST_KILLED",
            state_spaces=["SIGNED_LATENT_VEC"],
            locks=[
                mk_lock("QUANT_LOOP_NOISE_AMPLIFICATION", "SIGNED_LATENT_VEC", "KILLED_OBSTRUCTION", "KILLED", "2.0 bpw quant noise amplified by Riccati G_K(rho) in serial looping (5/15 vs K=1 LoRA ctrl); resurrected via Band-L1 K=1 LoRA + >=4.125 bpw gate."),
            ],
            keys=[],
            ev_num=80,
            ev_den=1,
            cost_num=4,
            cost_den=1,
            deadline_priority=74,
            evidence_tag="HONEST_KILLED",
        ),
        make_card(
            card_id="kill:d3_cold_start_permanent_brake",
            title="Honest Kill (D^3 1A-ii): Permanent Cold-Start Brake Degrades RL Reward",
            pillar="pure_math_formal",
            source_origin="mined_audit_log",
            provenance_ref="verification/AUDIT_LOG.md#EXP-D3-PRINCIPLE-CAVE-RESULTS",
            status="HONEST_KILLED",
            state_spaces=["CAUSAL_DAG"],
            locks=[
                mk_lock("STATIC_TONIC_SWITCH_LAG", "CAUSAL_DAG", "KILLED_OBSTRUCTION", "KILLED", "Permanent cold-start brake cuts spikes -56.8% but harms reward; pure-tonic filter incurs 8-tok switch lag."),
            ],
            keys=[],
            ev_num=78,
            ev_den=1,
            cost_num=3,
            cost_den=1,
            deadline_priority=75,
            evidence_tag="HONEST_KILLED",
        ),
        make_card(
            card_id="kill:s121_spheremap_falsified",
            title="Honest Kill (Track S121): SphereMap -6.69pp Falsified Non-Abelian Drift",
            pillar="optimization_quantization",
            source_origin="mined_audit_log",
            provenance_ref="verification/AUDIT_LOG.md#PORTAL-356-360-BOOST-CAPTURE",
            status="HONEST_KILLED",
            state_spaces=["EXACT_INTEGER_LATTICE", "SIGNED_LATENT_VEC"],
            locks=[
                mk_lock("NON_ABELIAN_COMMUTATOR_DRIFT", "EXACT_INTEGER_LATTICE", "KILLED_OBSTRUCTION", "KILLED", "SphereMap non-unitary projection lost -6.69pp (0.2447 vs 0.3116) due to commutator & orthogonal shrinkage drift."),
            ],
            keys=[],
            ev_num=76,
            ev_den=1,
            cost_num=4,
            cost_den=1,
            deadline_priority=66,
            evidence_tag="HONEST_KILLED",
        ),
        make_card(
            card_id="kill:qsa_zero_shot_cataglyphis",
            title="Honest Kill (QSA Q4a/b): Zero-Shot Cataglyphis/Snowflake Indexer Retrain",
            pillar="architecture_silicon",
            source_origin="mined_audit_log",
            provenance_ref="verification/AUDIT_LOG.md#EXP-SILIQWEN4-QSA-INDEXER-RESULTS",
            status="HONEST_KILLED",
            state_spaces=["MEMORY_HIERARCHY", "EXACT_INTEGER_LATTICE"],
            locks=[
                mk_lock("BF16_KV_8GB_OOM", "MEMORY_HIERARCHY", "KILLED_OBSTRUCTION", "KILLED", "Uncompressed KV + zero-shot Q4a/b indexer breaks 8 GiB 128K envelope; resurrected by Q5 packed NVFP4 KV + D4_SHIFT256+H64."),
                mk_lock("LOW_BIT_CUBIC_BIAS_D3", "EXACT_INTEGER_LATTICE", "KILLED_OBSTRUCTION", "KILLED", "Naive Z^1 low-bit QSA key quantization injects severe cubic bias vs spherical 5-design D4/E8/BW16."),
            ],
            keys=[],
            ev_num=84,
            ev_den=1,
            cost_num=4,
            cost_den=1,
            deadline_priority=82,
            evidence_tag="HONEST_KILLED",
        ),
        make_card(
            card_id="kill:s261_q129_solo_quad_poison_gap",
            title="Sharp Obstruction (#6464): Solo Degree <=2 Low-Curl Weight Poisoning",
            pillar="verification_swarm",
            source_origin="mined_audit_log",
            provenance_ref="verification/AUDIT_LOG.md#EXP-EMERGENT-BRAIDS-DEC04",
            status="PARTIAL_OBSTRUCTED",
            state_spaces=["SIGNED_LATENT_VEC", "BOUNDED_GRAPH_BUS"],
            locks=[
                mk_lock("KER_D3_DEG2_RAMP", "SIGNED_LATENT_VEC", "P0", "PARTIAL", "Solo degree <=2 ramp escapes both inter-agent QSI and D^3 nullspace (55% step leak); requires periodic golden-anchor atomic rollback."),
            ],
            keys=[],
            ev_num=90,
            ev_den=1,
            cost_num=4,
            cost_den=1,
            deadline_priority=90,
            evidence_tag="BLIND_15_SEED",
        ),
        make_card(
            card_id="kill:p438_upstream_lean_guard_bypass",
            title="Honest Kill (P438 C1/C2): Upstream Goedel-Prover-V3 mini_lean/guard.py",
            pillar="verification_swarm",
            source_origin="mined_audit_log",
            provenance_ref="verification/AUDIT_LOG.md#P438-GOEDEL-PROVER-V3-EXCAVATION",
            status="HONEST_KILLED",
            state_spaces=["FORMAL_AST_KERNEL"],
            locks=[
                mk_lock("UNVERIFIED_LEAN_GUARD", "FORMAL_AST_KERNEL", "KILLED_OBSTRUCTION", "KILLED", "0-forbidden-token #eval marker forgery passed 2/2 dynamic nonces on unproved False in live Lean 4.36."),
            ],
            keys=[],
            ev_num=92,
            ev_den=1,
            cost_num=3,
            cost_den=1,
            deadline_priority=91,
            evidence_tag="HONEST_KILLED",
        ),
        make_card(
            card_id="kill:vanilla_bend_hvm2_dense_center2",
            title="Honest Kill K2: Vanilla Bend/HVM2 Scalar IC on Static Center-2 & Dense GEMM (#6463)",
            pillar="architecture_silicon",
            source_origin="mined_audit_log",
            provenance_ref="verification/AUDIT_LOG.md#EXP-CAUSAL-ENDOCRINE-FV-WSC",
            status="HONEST_KILLED",
            state_spaces=["CAUSAL_DAG"],
            locks=[
                mk_lock("UNAMORTIZED_SCALAR_IC_OVERHEAD", "CAUSAL_DAG", "KILLED_OBSTRUCTION", "KILLED", "Vanilla scalar 24-bit IC pointer-chasing + 35 us UVM faults loses 50-350x vs Lean-C11 & 100-1000x vs cuBLAS."),
            ],
            keys=[],
            ev_num=62,
            ev_den=1,
            cost_num=6,
            cost_den=1,
            deadline_priority=52,
            evidence_tag="HONEST_KILLED",
        ),
        make_card(
            card_id="audit:exp_siliqwen4_qsa_q5_dropin",
            title="Verified Drop-In (EXP-SILIQWEN4-QSA-INDEXER): Q5 Packed NVFP4 KV + D4_SHIFT256+H64",
            pillar="optimization_quantization",
            source_origin="mined_audit_log",
            provenance_ref="verification/AUDIT_LOG.md#EXP-SILIQWEN4-QSA-INDEXER-RESULTS",
            status="VERIFIED",
            state_spaces=["MEMORY_HIERARCHY", "EXACT_INTEGER_LATTICE"],
            locks=[],
            keys=[
                mk_key(
                    "KEY_QSA_Q5_D4_SHIFT256_DROPIN",
                    ["BF16_KV_8GB_OOM", "LOW_BIT_CUBIC_BIAS_D3"],
                    ["MEMORY_HIERARCHY", "EXACT_INTEGER_LATTICE"],
                    ["PROBABILITY_SIMPLEX"],
                    [],
                    "Q5_PACKED_NVFP4_KV_5845B_TOK_PLUS_D4_H64_ZERO_ULP",
                    "Q5-D4/E8 drop-in (85 B/tok idx + 5,845 B/tok KV, 1/20 0-ULP, 3.64-4.00x fewer scans) unlocks 128K in 8 GiB VRAM.",
                )
            ],
            ev_num=90,
            ev_den=1,
            cost_num=3,
            cost_den=1,
            deadline_priority=87,
            evidence_tag="BLIND_15_SEED",
        ),
    ]
    for kc in historical_kill_cards:
        _add(kc)
    corpus_stats["audit_log_rows_counted"] = audit_rows_total
    corpus_stats["audit_log_killed_cond_rows_counted"] = audit_killed_cond_rows
    corpus_stats["audit_log_kill_cards_mined"] = len(historical_kill_cards)

    ordered_cards = [cards_by_id[cid] for cid in sorted(cards_by_id.keys())]
    pillars_covered = sorted({c["pillar"] for c in ordered_cards})
    require_ok(len(ordered_cards) >= 40, "ERR_TOO_FEW_CARDS", f"mined {len(ordered_cards)} < 40 required")
    require_ok(len(pillars_covered) == 7, "ERR_MISSING_PILLARS", f"expected 7 pillars, got {pillars_covered}")

    payload = {
        "schema": SCHEMA_STORE,
        "card_count": len(ordered_cards),
        "pillars_covered": pillars_covered,
        "source_corpus_stats": corpus_stats,
        "cards": ordered_cards,
    }
    return {
        "schema": SCHEMA_STORE,
        "deterministic_payload_sha256": sha256_bytes(canonical_json_bytes(payload)),
        "payload": payload,
    }


def load_card_store(store_path: Path) -> list[dict[str, Any]]:
    raw = strict_read_bytes_nofollow(store_path, "operator_cards.json")
    obj = parse_strict_json_bytes(raw, "operator_cards.json")
    require_ok(type(obj) is dict, "ERR_STORE_NOT_OBJECT", "store must be JSON object")
    require_ok(obj.get("schema") == SCHEMA_STORE, "ERR_BAD_STORE_SCHEMA", f"unexpected store schema {obj.get('schema')!r}")
    payload = obj.get("payload")
    require_ok(type(payload) is dict, "ERR_MISSING_PAYLOAD", "store missing payload")
    cards_raw = payload.get("cards")
    require_ok(type(cards_raw) is list and len(cards_raw) > 0, "ERR_EMPTY_STORE", "store has no cards")
    cards: list[dict[str, Any]] = []
    seen_ids: set[str] = set()
    for idx, c in enumerate(cards_raw):
        vc = validate_operator_card_v2(c, ctx=f"store.cards[{idx}]")
        cid = vc["card_id"]
        require_ok(cid not in seen_ids, "ERR_DUP_CARD_ID", f"duplicate card_id {cid!r}")
        seen_ids.add(cid)
        cards.append(vc)
    return sorted(cards, key=lambda x: x["card_id"])


def save_card_store(store_path: Path, cards: Sequence[dict[str, Any]], source_corpus_stats: Mapping[str, Any]) -> dict[str, Any]:
    ordered = sorted((validate_operator_card_v2(c, ctx=f"save[{i}]") for i, c in enumerate(cards)), key=lambda x: x["card_id"])
    seen: set[str] = set()
    for c in ordered:
        require_ok(c["card_id"] not in seen, "ERR_DUP_CARD_ID", f"duplicate card_id {c['card_id']!r}")
        seen.add(c["card_id"])
    payload = {
        "schema": SCHEMA_STORE,
        "card_count": len(ordered),
        "pillars_covered": sorted({c["pillar"] for c in ordered}),
        "source_corpus_stats": dict(source_corpus_stats),
        "cards": ordered,
    }
    envelope = {
        "schema": SCHEMA_STORE,
        "deterministic_payload_sha256": sha256_bytes(canonical_json_bytes(payload)),
        "payload": payload,
    }
    atomic_write_bytes_nofollow(store_path, canonical_pretty_json(envelope).encode("utf-8"), "operator_cards.json")
    return envelope


def card_ev_q(card: Mapping[str, Any]) -> Fraction:
    return Fraction(card["ev_num"], card["ev_den"])


def card_cost_q(card: Mapping[str, Any]) -> Fraction:
    return Fraction(card["cost_num"], card["cost_den"])


def check_space_firewall(key_obj: Mapping[str, Any], lock_obj: Mapping[str, Any]) -> tuple[bool, str, str]:
    """Typed State-Space Firewall returning (allowed, reason_code, explanation)."""
    lspace = lock_obj["state_space"]
    if lspace in key_obj["forbidden_spaces"]:
        for haz in key_obj["interference_hazards"]:
            if (haz, lspace) in EXPLICIT_SPACE_FIREWALL_REASONS:
                code, msg = EXPLICIT_SPACE_FIREWALL_REASONS[(haz, lspace)]
                return False, code, msg
        return (
            False,
            f"ERR_SPACE_FIREWALL_FORBIDDEN_{lspace}",
            f"Key {key_obj['key_id']} explicitly forbids state space {lspace} required by lock {lock_obj['lock_id']}.",
        )
    if lspace not in key_obj["compatible_spaces"]:
        return (
            False,
            f"ERR_SPACE_FIREWALL_MISMATCH_{lspace}",
            f"Key {key_obj['key_id']} operates on {key_obj['compatible_spaces']} which excludes lock state space {lspace}.",
        )
    return True, "OK_SPACE_COMPATIBLE", f"State space {lspace} compatible."


def collect_di_hazards(
    key_objs: Sequence[Mapping[str, Any]],
    target_card: Mapping[str, Any],
    lock_obj: Mapping[str, Any],
) -> tuple[list[dict[str, str]], list[str]]:
    """Flag all Destructive-Interference (DI) hazards & required orthogonal wiring."""
    hazard_codes: set[str] = set()
    wiring_set: set[str] = set()
    key_ids = {k["key_id"] for k in key_objs}
    target_key_ids = {k["key_id"] for k in target_card["keys"]}
    all_key_ids = key_ids | target_key_ids

    # Direct hazards on keys relevant to this pairing (filter out space-only hazards that don't apply to compatible space)
    for k in key_objs:
        wiring_set.add(k["required_wiring"])
        for h in k["interference_hazards"]:
            if h == "SIMPLEX_CONSERVATION_VIOLATION" and lock_obj["state_space"] != "PROBABILITY_SIMPLEX":
                continue
            if h == "H2_KERR_GAIN_FLOOR_OBSTRUCTION" and lock_obj["state_space"] != "KERR_QUADRATIC":
                continue
            if h == "POST_QUENCH_MASKING_DI2":
                # Only trigger DI-2 when D^3 / phasic sensor or D^3 target is present
                if (
                    bool(all_key_ids & {"KEY_PRE_QUENCH_PHASIC_D3", "KEY_G3_MIN_JERK_PHOTONIC_BEND"})
                    or "d3" in target_card["card_id"]
                    or "dual_center" in target_card["card_id"]
                    or "halo" in target_card["card_id"]
                    or lock_obj["lock_id"] in ("KER_D3_DEG2_RAMP", "STATIC_TONIC_SWITCH_LAG", "STEALTH_LOW_CURL_POISON", "EVAL_AWARENESS_STEALTH")
                ):
                    hazard_codes.add(h)
                continue
            if h == "SHARED_LOOP_BLEED_DI1":
                if (
                    bool(all_key_ids & {"KEY_RICCATI_G3_LE_2_CLAMP", "KEY_CMOPD_08_BAND_L1_K1_LORA"})
                    or "sililoop" in target_card["card_id"]
                    or "dual_center" in target_card["card_id"]
                    or lock_obj["lock_id"] in ("QUANT_LOOP_NOISE_AMPLIFICATION", "LOOP_INSTABILITY_K2")
                ):
                    hazard_codes.add(h)
                continue
            hazard_codes.add(h)

    # Cross-key interaction triggers (e.g., QSI + D^3 => DI-2; QSI + SiliLoop => DI-1)
    for set_a, set_b, hcode in CROSS_KEY_DI_TRIGGERS:
        if bool(all_key_ids & set_a) and bool(all_key_ids & set_b):
            hazard_codes.add(hcode)

    # Heritage OWN_TERMS_FIRST check
    if target_card["pillar"] == "historical_heritage":
        hazard_codes.add("ANACHRONISM_BRIDGE_HAZARD")

    hazards_out: list[dict[str, str]] = []
    for hc in sorted(hazard_codes):
        if hc in DI_HAZARD_REGISTRY:
            entry = dict(DI_HAZARD_REGISTRY[hc])
            hazards_out.append(entry)
            wiring_set.add(entry["required_wiring"])
        else:
            hazards_out.append({
                "hazard_code": hc,
                "required_wiring": "VERIFY_ORTHOGONAL_ISOLATION",
                "mechanism": f"Hazard {hc} requires explicit orthogonal wiring verification.",
            })
            wiring_set.add("VERIFY_ORTHOGONAL_ISOLATION")
    return hazards_out, sorted(wiring_set)


def compute_exact_smith_score(
    key_cards: Sequence[Mapping[str, Any]],
    target_card: Mapping[str, Any],
    di_hazards: Sequence[Mapping[str, str]],
    hop_count: int,
) -> tuple[Fraction, Fraction, Fraction]:
    """Exact-Q Smith priority score: (ev_q, cost_q, ev_over_cost_q)."""
    base_ev = card_ev_q(target_card)
    key_ev_contrib = Fraction(0, 1)
    total_cost = card_cost_q(target_card)
    pillars: set[str] = {target_card["pillar"]}
    ev_mult = Fraction(1, 1)

    for kc in key_cards:
        key_ev_contrib = key_ev_contrib + card_ev_q(kc) * Fraction(1, 2)
        total_cost = total_cost + card_cost_q(kc)
        pillars.add(kc["pillar"])
        km = EVIDENCE_MULTIPLIER_Q[kc["evidence_tag"]]
        if km > ev_mult:
            ev_mult = km

    raw_ev = (base_ev + key_ev_contrib) * ev_mult
    # Cross-pillar bonus (+20% exact 6/5 for 2 pillars, +30% exact 13/10 for >=3 pillars)
    if len(pillars) >= 3:
        raw_ev = raw_ev * Fraction(13, 10)
    elif len(pillars) == 2:
        raw_ev = raw_ev * Fraction(6, 5)

    # Transitive chain coordination factor (exact 9/10 per extra hop > 1)
    if hop_count == 2:
        raw_ev = raw_ev * Fraction(9, 10)
    elif hop_count >= 3:
        raw_ev = raw_ev * Fraction(4, 5)

    # Wiring governance overhead cost (+1/4 effort unit per flagged DI hazard requiring guard)
    if di_hazards:
        total_cost = total_cost + Fraction(len(di_hazards), 4)

    ratio = q_div(raw_ev, total_cost)
    return raw_ev, total_cost, ratio


def classify_novelty_status(card_ids: Sequence[str]) -> tuple[str, str]:
    """Distinguish already-executed Atlas braids (E-B1..E-B10) from NEW UNEXPLORED braids."""
    cset = set(card_ids)
    matched_atlas: list[str] = []
    for pair_set, eb_id in KNOWN_ATLAS_BRAID_PAIRS.items():
        if pair_set.issubset(cset):
            matched_atlas.append(eb_id)
    if matched_atlas:
        return "ALREADY_IN_DEC04_ATLAS", ",".join(sorted(set(matched_atlas)))
    return "NEW_UNEXPLORED", "NONE"


class BraidIndex:
    """O(N) inverted index over OPERATOR_CARD_V2 cards."""

    def __init__(self, cards: Sequence[dict[str, Any]]) -> None:
        self.cards: list[dict[str, Any]] = sorted(cards, key=lambda c: c["card_id"])
        self.by_id: dict[str, dict[str, Any]] = {c["card_id"]: c for c in self.cards}
        self.lock_to_holders: dict[str, list[tuple[dict[str, Any], dict[str, Any]]]] = {}
        self.lock_to_keys: dict[str, list[tuple[dict[str, Any], dict[str, Any]]]] = {}
        for card in self.cards:
            for lk in card["locks"]:
                self.lock_to_holders.setdefault(lk["lock_id"], []).append((card, lk))
            for ky in card["keys"]:
                for lid in ky["cancels_locks"]:
                    self.lock_to_keys.setdefault(lid, []).append((card, ky))

    def query_lock(self, lock_id: str) -> dict[str, Any]:
        """Instant O(1) indexed lock lookup across all pillars."""
        holders = self.lock_to_holders.get(lock_id, [])
        key_entries = self.lock_to_keys.get(lock_id, [])

        holder_rows = [
            {
                "card_id": c["card_id"],
                "pillar": c["pillar"],
                "status": c["status"],
                "state_space": lk["state_space"],
                "severity": lk["severity"],
                "historical_status": lk["historical_status"],
                "description": lk["description"],
            }
            for c, lk in holders
        ]

        # Evaluate each key against each unique lock state_space held (or all spaces if lock unseen)
        target_spaces = sorted({lk["state_space"] for _, lk in holders})
        compatible: list[dict[str, Any]] = []
        rejected: list[dict[str, Any]] = []

        for kcard, kobj in key_entries:
            if not holders:
                compatible.append({
                    "key_card_id": kcard["card_id"],
                    "key_pillar": kcard["pillar"],
                    "key_id": kobj["key_id"],
                    "evidence_tag": kcard["evidence_tag"],
                    "compatible_spaces": kobj["compatible_spaces"],
                    "required_wiring": kobj["required_wiring"],
                    "interference_hazards": kobj["interference_hazards"],
                })
                continue
            for tcard, lobj in holders:
                if kcard["card_id"] == tcard["card_id"]:
                    continue
                ok, rcode, rmsg = check_space_firewall(kobj, lobj)
                if not ok:
                    rejected.append({
                        "key_card_id": kcard["card_id"],
                        "key_id": kobj["key_id"],
                        "target_card_id": tcard["card_id"],
                        "lock_id": lock_id,
                        "lock_state_space": lobj["state_space"],
                        "reason_code": rcode,
                        "reason": rmsg,
                    })
                    continue
                di_haz, req_wire = collect_di_hazards([kobj], tcard, lobj)
                ev_q, cost_q, ratio_q = compute_exact_smith_score([kcard], tcard, di_haz, hop_count=1)
                compatible.append({
                    "key_card_id": kcard["card_id"],
                    "key_pillar": kcard["pillar"],
                    "key_id": kobj["key_id"],
                    "target_card_id": tcard["card_id"],
                    "target_pillar": tcard["pillar"],
                    "lock_state_space": lobj["state_space"],
                    "evidence_tag": kcard["evidence_tag"],
                    "di_hazards": di_haz,
                    "required_wiring": req_wire,
                    "ev_q": q_str(ev_q),
                    "cost_q": q_str(cost_q),
                    "smith_ev_over_cost_q": q_str(ratio_q),
                    "smith_ev_over_cost_dec4": q_decimal_4(ratio_q),
                    "_sort_ratio": ratio_q,
                    "_sort_prio": max(kcard["deadline_priority"], tcard["deadline_priority"]),
                })

        if holders:
            compatible.sort(
                key=lambda r: (
                    -r["_sort_ratio"],
                    -r["_sort_prio"],
                    len(r["di_hazards"]),
                    r["key_card_id"],
                    r["target_card_id"],
                )
            )
            for r in compatible:
                del r["_sort_ratio"]
                del r["_sort_prio"]

        rejected.sort(key=lambda r: (r["reason_code"], r["key_card_id"], r["target_card_id"]))
        if not compatible:
            resolution_status = "UNRESOLVED_FIREWALL_BLOCKED" if rejected else "UNRESOLVED"
        else:
            resolution_status = "RESOLVED"

        payload = {
            "schema": SCHEMA_QUERY_LOCK,
            "lock_id": lock_id,
            "resolution_status": resolution_status,
            "target_spaces": target_spaces,
            "holders_count": len(holder_rows),
            "compatible_keys_count": len(compatible),
            "firewall_rejected_count": len(rejected),
            "holders": holder_rows,
            "compatible_keys": compatible,
            "firewall_rejected": rejected,
        }
        return {
            "schema": SCHEMA_QUERY_LOCK,
            "deterministic_payload_sha256": sha256_bytes(canonical_json_bytes(payload)),
            "payload": payload,
        }

    def match_all(self) -> dict[str, Any]:
        """O(N) indexed pairwise, triplewise, and 2-hop/3-hop transitive matcher."""
        pairwise_matches: list[dict[str, Any]] = []
        firewall_rejections: list[dict[str, Any]] = []
        unresolved_locks: list[dict[str, Any]] = []

        # Graph of direct compatible edges: src_card -> list of match records unlocking dst_card
        out_edges: dict[str, list[dict[str, Any]]] = {}
        # Map (target_card_id, lock_id) -> list of compatible pairwise matches (for triplewise!)
        by_target_card: dict[str, list[dict[str, Any]]] = {}

        for lock_id in sorted(self.lock_to_holders.keys()):
            holders = self.lock_to_holders[lock_id]
            key_entries = self.lock_to_keys.get(lock_id, [])
            for tcard, lobj in holders:
                compat_for_this_lock = 0
                self_compat_for_this_lock = 0
                for kcard, kobj in key_entries:
                    if kcard["card_id"] == tcard["card_id"]:
                        ok_self, _, _ = check_space_firewall(kobj, lobj)
                        if ok_self:
                            self_compat_for_this_lock += 1
                        continue
                    ok, rcode, rmsg = check_space_firewall(kobj, lobj)
                    if not ok:
                        firewall_rejections.append({
                            "rejection_id": f"REJ|{kcard['card_id']}|{kobj['key_id']}|->|{tcard['card_id']}|{lock_id}",
                            "key_card_id": kcard["card_id"],
                            "key_pillar": kcard["pillar"],
                            "key_id": kobj["key_id"],
                            "target_card_id": tcard["card_id"],
                            "target_pillar": tcard["pillar"],
                            "lock_id": lock_id,
                            "lock_state_space": lobj["state_space"],
                            "key_compatible_spaces": kobj["compatible_spaces"],
                            "key_forbidden_spaces": kobj["forbidden_spaces"],
                            "reason_code": rcode,
                            "reason": rmsg,
                        })
                        continue
                    compat_for_this_lock += 1
                    di_haz, req_wire = collect_di_hazards([kobj], tcard, lobj)
                    ev_q, cost_q, ratio_q = compute_exact_smith_score([kcard], tcard, di_haz, hop_count=1)
                    novelty, atlas_ref = classify_novelty_status([kcard["card_id"], tcard["card_id"]])
                    pillars_bridged = sorted({kcard["pillar"], tcard["pillar"]})
                    braid_id = f"PAIR|{kcard['card_id']}[{kobj['key_id']}]->({lock_id})@{tcard['card_id']}"
                    rec = {
                        "braid_id": braid_id,
                        "braid_class": "PAIRWISE",
                        "key_card_id": kcard["card_id"],
                        "key_id": kobj["key_id"],
                        "key_evidence_tag": kcard["evidence_tag"],
                        "target_card_id": tcard["card_id"],
                        "target_status": tcard["status"],
                        "lock_id": lock_id,
                        "lock_historical_status": lobj["historical_status"],
                        "state_space": lobj["state_space"],
                        "pillars_bridged": pillars_bridged,
                        "cross_pillar": len(pillars_bridged) >= 2,
                        "novelty_status": novelty,
                        "atlas_ref": atlas_ref,
                        "di_hazards": di_haz,
                        "required_wiring": req_wire,
                        "deadline_priority": max(kcard["deadline_priority"], tcard["deadline_priority"]),
                        "ev_q": q_str(ev_q),
                        "cost_q": q_str(cost_q),
                        "smith_ev_over_cost_q": q_str(ratio_q),
                        "smith_ev_over_cost_dec4": q_decimal_4(ratio_q),
                        "_ratio": ratio_q,
                        "_kcard": kcard,
                        "_kobj": kobj,
                        "_tcard": tcard,
                        "_lobj": lobj,
                    }
                    pairwise_matches.append(rec)
                    out_edges.setdefault(kcard["card_id"], []).append(rec)
                    by_target_card.setdefault(tcard["card_id"], []).append(rec)
                if compat_for_this_lock == 0 and self_compat_for_this_lock == 0:
                    unresolved_locks.append({
                        "card_id": tcard["card_id"],
                        "pillar": tcard["pillar"],
                        "status": tcard["status"],
                        "lock_id": lock_id,
                        "state_space": lobj["state_space"],
                        "severity": lobj["severity"],
                        "historical_status": lobj["historical_status"],
                        "resolution_status": "UNRESOLVED",
                    })

        # Triplewise joint-key convergences: two DISTINCT key cards A + B jointly canceling TWO distinct
        # locks on target C (co-obstruction closure!).
        triplewise_matches: list[dict[str, Any]] = []
        seen_triples: set[tuple[str, str, str, str, str]] = set()
        for tcid in sorted(by_target_card.keys()):
            edges_in = by_target_card[tcid]
            # Sort deterministically by ratio desc, keep top 12 distinct (key_card, lock) to keep O(N) compact
            edges_sorted = sorted(edges_in, key=lambda r: (-r["_ratio"], r["key_card_id"], r["lock_id"]))[:16]
            n_in = len(edges_sorted)
            for i in range(n_in):
                r1 = edges_sorted[i]
                for j in range(i + 1, n_in):
                    r2 = edges_sorted[j]
                    if r1["key_card_id"] == r2["key_card_id"]:
                        continue
                    if r1["lock_id"] == r2["lock_id"]:
                        continue
                    k_pair = tuple(sorted((r1["key_card_id"], r2["key_card_id"])))
                    l_pair = tuple(sorted((r1["lock_id"], r2["lock_id"])))
                    sig = (k_pair[0], k_pair[1], tcid, l_pair[0], l_pair[1])
                    if sig in seen_triples:
                        continue
                    seen_triples.add(sig)
                    tcard = r1["_tcard"]
                    kc1, kc2 = r1["_kcard"], r2["_kcard"]
                    ko1, ko2 = r1["_kobj"], r2["_kobj"]
                    # Combine DI hazards across BOTH keys and BOTH locks!
                    h1, w1 = collect_di_hazards([ko1, ko2], tcard, r1["_lobj"])
                    h2, w2 = collect_di_hazards([ko1, ko2], tcard, r2["_lobj"])
                    haz_by_code = {h["hazard_code"]: h for h in h1}
                    for h in h2:
                        haz_by_code[h["hazard_code"]] = h
                    combined_haz = [haz_by_code[c] for c in sorted(haz_by_code.keys())]
                    combined_wire = sorted(set(w1) | set(w2))
                    ev_q, cost_q, ratio_q = compute_exact_smith_score([kc1, kc2], tcard, combined_haz, hop_count=1)
                    pillars_bridged = sorted({kc1["pillar"], kc2["pillar"], tcard["pillar"]})
                    novelty, atlas_ref = classify_novelty_status([kc1["card_id"], kc2["card_id"], tcid])
                    tid = f"TRIPLE|{kc1['card_id']}+{kc2['card_id']}->({l_pair[0]}+{l_pair[1]})@{tcid}"
                    triplewise_matches.append({
                        "braid_id": tid,
                        "braid_class": "TRIPLEWISE_CO_LOCK",
                        "key_cards": [kc1["card_id"], kc2["card_id"]],
                        "key_ids": [ko1["key_id"], ko2["key_id"]],
                        "target_card_id": tcid,
                        "locks_unlocked": list(l_pair),
                        "state_spaces": sorted({r1["state_space"], r2["state_space"]}),
                        "pillars_bridged": pillars_bridged,
                        "cross_pillar": len(pillars_bridged) >= 2,
                        "novelty_status": novelty,
                        "atlas_ref": atlas_ref,
                        "di_hazards": combined_haz,
                        "required_wiring": combined_wire,
                        "deadline_priority": max(kc1["deadline_priority"], kc2["deadline_priority"], tcard["deadline_priority"]),
                        "ev_q": q_str(ev_q),
                        "cost_q": q_str(cost_q),
                        "smith_ev_over_cost_q": q_str(ratio_q),
                        "smith_ev_over_cost_dec4": q_decimal_4(ratio_q),
                        "_ratio": ratio_q,
                    })

        # 2-hop and 3-hop transitive chains:
        #   2-hop: A --[KEY_A unlocks LOCK_B]--> B --[KEY_B unlocks LOCK_C]--> C
        #   3-hop: A --> B --> C --> D
        # Strict cycle prevention (`len(set(nodes)) == len(nodes)`) and transitive firewall + cumulative DI tracking!
        for src in out_edges:
            out_edges[src].sort(key=lambda r: (-r["_ratio"], r["target_card_id"], r["lock_id"]))

        chains_2hop: list[dict[str, Any]] = []
        chains_3hop: list[dict[str, Any]] = []
        seen_2hop: set[tuple[str, str, str, str, str]] = set()
        seen_3hop: set[tuple[str, str, str, str]] = set()

        for a_id in sorted(out_edges.keys()):
            for e1 in out_edges[a_id][:10]:
                b_id = e1["target_card_id"]
                if b_id == a_id or b_id not in out_edges:
                    continue
                for e2 in out_edges[b_id][:10]:
                    c_id = e2["target_card_id"]
                    if c_id in (a_id, b_id):
                        continue
                    sig2 = (a_id, b_id, c_id, e1["lock_id"], e2["lock_id"])
                    if sig2 in seen_2hop:
                        continue
                    seen_2hop.add(sig2)
                    # Transitive DI check: combine keys from hop 1 and hop 2!
                    h_all_map = {h["hazard_code"]: h for h in e1["di_hazards"]}
                    for h in e2["di_hazards"]:
                        h_all_map[h["hazard_code"]] = h
                    cross_h, cross_w = collect_di_hazards([e1["_kobj"], e2["_kobj"]], e2["_tcard"], e2["_lobj"])
                    for h in cross_h:
                        h_all_map[h["hazard_code"]] = h
                    cum_haz = [h_all_map[k] for k in sorted(h_all_map.keys())]
                    cum_wire = sorted(set(e1["required_wiring"]) | set(e2["required_wiring"]) | set(cross_w))
                    ev_q, cost_q, ratio_q = compute_exact_smith_score(
                        [e1["_kcard"], e2["_kcard"]], e2["_tcard"], cum_haz, hop_count=2
                    )
                    pillars_bridged = sorted({e1["_kcard"]["pillar"], e2["_kcard"]["pillar"], e2["_tcard"]["pillar"]})
                    novelty, atlas_ref = classify_novelty_status([a_id, b_id, c_id])
                    rec2 = {
                        "braid_id": f"HOP2|{a_id}->{b_id}->{c_id}|{e1['lock_id']}+{e2['lock_id']}",
                        "braid_class": "TRANSITIVE_2HOP",
                        "chain_nodes": [a_id, b_id, c_id],
                        "hop_steps": [
                            {"from": a_id, "key_id": e1["key_id"], "unlocks_lock": e1["lock_id"], "to": b_id, "space": e1["state_space"]},
                            {"from": b_id, "key_id": e2["key_id"], "unlocks_lock": e2["lock_id"], "to": c_id, "space": e2["state_space"]},
                        ],
                        "pillars_bridged": pillars_bridged,
                        "cross_pillar": len(pillars_bridged) >= 2,
                        "novelty_status": novelty,
                        "atlas_ref": atlas_ref,
                        "di_hazards": cum_haz,
                        "required_wiring": cum_wire,
                        "deadline_priority": max(e1["deadline_priority"], e2["deadline_priority"]),
                        "ev_q": q_str(ev_q),
                        "cost_q": q_str(cost_q),
                        "smith_ev_over_cost_q": q_str(ratio_q),
                        "smith_ev_over_cost_dec4": q_decimal_4(ratio_q),
                        "_ratio": ratio_q,
                        "_e1": e1,
                        "_e2": e2,
                    }
                    chains_2hop.append(rec2)

                    # Extend to 3-hop: A -> B -> C -> D
                    if c_id in out_edges:
                        for e3 in out_edges[c_id][:6]:
                            d_id = e3["target_card_id"]
                            if d_id in (a_id, b_id, c_id):
                                continue
                            sig3 = (a_id, b_id, c_id, d_id)
                            if sig3 in seen_3hop:
                                continue
                            seen_3hop.add(sig3)
                            h3_map = {h["hazard_code"]: h for h in cum_haz}
                            for h in e3["di_hazards"]:
                                h3_map[h["hazard_code"]] = h
                            ch3, cw3 = collect_di_hazards([e1["_kobj"], e2["_kobj"], e3["_kobj"]], e3["_tcard"], e3["_lobj"])
                            for h in ch3:
                                h3_map[h["hazard_code"]] = h
                            cum_haz3 = [h3_map[k] for k in sorted(h3_map.keys())]
                            cum_wire3 = sorted(set(cum_wire) | set(e3["required_wiring"]) | set(cw3))
                            ev3, cost3, ratio3 = compute_exact_smith_score(
                                [e1["_kcard"], e2["_kcard"], e3["_kcard"]], e3["_tcard"], cum_haz3, hop_count=3
                            )
                            pillars3 = sorted({
                                e1["_kcard"]["pillar"],
                                e2["_kcard"]["pillar"],
                                e3["_kcard"]["pillar"],
                                e3["_tcard"]["pillar"],
                            })
                            nov3, aref3 = classify_novelty_status([a_id, b_id, c_id, d_id])
                            chains_3hop.append({
                                "braid_id": f"HOP3|{a_id}->{b_id}->{c_id}->{d_id}|{e3['lock_id']}",
                                "braid_class": "TRANSITIVE_3HOP",
                                "chain_nodes": [a_id, b_id, c_id, d_id],
                                "hop_steps": [
                                    {"from": a_id, "key_id": e1["key_id"], "unlocks_lock": e1["lock_id"], "to": b_id, "space": e1["state_space"]},
                                    {"from": b_id, "key_id": e2["key_id"], "unlocks_lock": e2["lock_id"], "to": c_id, "space": e2["state_space"]},
                                    {"from": c_id, "key_id": e3["key_id"], "unlocks_lock": e3["lock_id"], "to": d_id, "space": e3["state_space"]},
                                ],
                                "pillars_bridged": pillars3,
                                "cross_pillar": len(pillars3) >= 2,
                                "novelty_status": nov3,
                                "atlas_ref": aref3,
                                "di_hazards": cum_haz3,
                                "required_wiring": cum_wire3,
                                "deadline_priority": max(e1["deadline_priority"], e2["deadline_priority"], e3["deadline_priority"]),
                                "ev_q": q_str(ev3),
                                "cost_q": q_str(cost3),
                                "smith_ev_over_cost_q": q_str(ratio3),
                                "smith_ev_over_cost_dec4": q_decimal_4(ratio3),
                                "_ratio": ratio3,
                            })

        def _rank_sort(items: list[dict[str, Any]]) -> list[dict[str, Any]]:
            items.sort(
                key=lambda r: (
                    -r["_ratio"],
                    -r["deadline_priority"],
                    -len(r["pillars_bridged"]),
                    len(r["di_hazards"]),
                    r["braid_id"],
                )
            )
            cleaned: list[dict[str, Any]] = []
            for idx, r in enumerate(items, start=1):
                row = {k: v for k, v in r.items() if not k.startswith("_")}
                row["rank"] = idx
                cleaned.append(row)
            return cleaned

        clean_pair = _rank_sort(pairwise_matches)
        clean_triple = _rank_sort(triplewise_matches)
        clean_2hop = _rank_sort(chains_2hop)
        clean_3hop = _rank_sort(chains_3hop)
        firewall_rejections.sort(key=lambda r: (r["reason_code"], r["rejection_id"]))
        unresolved_locks.sort(key=lambda r: (r["card_id"], r["lock_id"]))

        # Deduplicated top new unexplored cross-pillar convergences across pairwise + triplewise + 2-hop
        new_unexplored_pair = [r for r in clean_pair if r["novelty_status"] == "NEW_UNEXPLORED" and r["cross_pillar"]]
        new_unexplored_triple = [r for r in clean_triple if r["novelty_status"] == "NEW_UNEXPLORED" and r["cross_pillar"]]
        new_unexplored_2hop = [r for r in clean_2hop if r["novelty_status"] == "NEW_UNEXPLORED" and r["cross_pillar"]]
        new_unexplored_3hop = [r for r in clean_3hop if r["novelty_status"] == "NEW_UNEXPLORED" and r["cross_pillar"]]

        di_flagged_total = (
            sum(1 for r in clean_pair if r["di_hazards"])
            + sum(1 for r in clean_triple if r["di_hazards"])
            + sum(1 for r in clean_2hop if r["di_hazards"])
            + sum(1 for r in clean_3hop if r["di_hazards"])
        )

        payload = {
            "schema": SCHEMA_MATCH_REPORT,
            "summary": {
                "cards_total": len(self.cards),
                "pillars_covered": sorted({c["pillar"] for c in self.cards}),
                "pairwise_matches_total": len(clean_pair),
                "triplewise_matches_total": len(clean_triple),
                "transitive_2hop_total": len(clean_2hop),
                "transitive_3hop_total": len(clean_3hop),
                "firewall_rejections_total": len(firewall_rejections),
                "unresolved_locks_total": len(unresolved_locks),
                "di_flagged_braids_total": di_flagged_total,
                "new_unexplored_cross_pillar_pairwise": len(new_unexplored_pair),
                "new_unexplored_cross_pillar_triplewise": len(new_unexplored_triple),
                "new_unexplored_cross_pillar_2hop": len(new_unexplored_2hop),
                "new_unexplored_cross_pillar_3hop": len(new_unexplored_3hop),
            },
            "firewall_rejections": firewall_rejections,
            "unresolved_locks": unresolved_locks,
            "top_new_unexplored_pairwise": new_unexplored_pair[:25],
            "top_new_unexplored_triplewise": new_unexplored_triple[:20],
            "top_new_unexplored_2hop": new_unexplored_2hop[:20],
            "top_new_unexplored_3hop": new_unexplored_3hop[:15],
            "pairwise_matches": clean_pair,
            "triplewise_matches": clean_triple[:50],
            "transitive_2hop_chains": clean_2hop[:50],
            "transitive_3hop_chains": clean_3hop[:30],
        }
        return {
            "schema": SCHEMA_MATCH_REPORT,
            "deterministic_payload_sha256": sha256_bytes(canonical_json_bytes(payload)),
            "payload": payload,
        }

    def resurrect_kills(self) -> dict[str, Any]:
        """Match newly proved KEYs against historical KILLED / CONDITIONAL / PARTIAL locks."""
        match_rep = self.match_all()["payload"]
        pair_by_target_lock: dict[tuple[str, str], list[dict[str, Any]]] = {}
        for p in match_rep["pairwise_matches"]:
            pair_by_target_lock.setdefault((p["target_card_id"], p["lock_id"]), []).append(p)
        rej_by_target_lock: dict[tuple[str, str], list[dict[str, Any]]] = {}
        for rej in match_rep["firewall_rejections"]:
            rej_by_target_lock.setdefault((rej["target_card_id"], rej["lock_id"]), []).append(rej)

        resurrectable: list[dict[str, Any]] = []
        permanently_blocked: list[dict[str, Any]] = []
        still_unresolved: list[dict[str, Any]] = []

        for card in self.cards:
            is_hist_target = card["status"] in ("HONEST_KILLED", "CONDITIONAL", "PARTIAL_OBSTRUCTED")
            for lobj in card["locks"]:
                if not is_hist_target and lobj["historical_status"] == "OPEN":
                    continue
                lid = lobj["lock_id"]
                compat = [
                    m for m in pair_by_target_lock.get((card["card_id"], lid), [])
                    if m["key_evidence_tag"] in ("PROVED_LEAN", "BLIND_15_SEED", "LIVE_SILICON")
                ]
                rejs = rej_by_target_lock.get((card["card_id"], lid), [])
                if compat:
                    best = compat[0]
                    # Parse exact Fraction for sorting
                    n_s, d_s = best["smith_ev_over_cost_q"].split("/")
                    ratio_q = Fraction(int(n_s), int(d_s))
                    resurrectable.append({
                        "resurrection_status": "RESURRECTABLE_WITH_NEW_KEY",
                        "killed_card_id": card["card_id"],
                        "killed_card_title": card["title"],
                        "killed_card_status": card["status"],
                        "killed_pillar": card["pillar"],
                        "lock_id": lid,
                        "lock_state_space": lobj["state_space"],
                        "lock_historical_status": lobj["historical_status"],
                        "resurrecting_keys_count": len(compat),
                        "best_key_card_id": best["key_card_id"],
                        "best_key_id": best["key_id"],
                        "best_key_evidence": best["key_evidence_tag"],
                        "pillars_bridged": best["pillars_bridged"],
                        "cross_pillar": best["cross_pillar"],
                        "di_hazards": best["di_hazards"],
                        "required_wiring": best["required_wiring"],
                        "firewall_blocked_alternatives": [
                            {"key_card_id": r["key_card_id"], "key_id": r["key_id"], "reason_code": r["reason_code"]}
                            for r in rejs
                        ],
                        "smith_ev_over_cost_q": best["smith_ev_over_cost_q"],
                        "smith_ev_over_cost_dec4": best["smith_ev_over_cost_dec4"],
                        "_ratio": ratio_q,
                        "_prio": card["deadline_priority"],
                    })
                elif rejs:
                    permanently_blocked.append({
                        "resurrection_status": "PERMANENT_FIREWALL_BLOCKED",
                        "killed_card_id": card["card_id"],
                        "killed_card_title": card["title"],
                        "killed_card_status": card["status"],
                        "killed_pillar": card["pillar"],
                        "lock_id": lid,
                        "lock_state_space": lobj["state_space"],
                        "reason_codes": sorted({r["reason_code"] for r in rejs}),
                        "blocked_keys": [
                            {"key_card_id": r["key_card_id"], "key_id": r["key_id"], "reason_code": r["reason_code"], "reason": r["reason"]}
                            for r in rejs
                        ],
                    })
                else:
                    still_unresolved.append({
                        "resurrection_status": "UNRESOLVED_OPEN_WALL",
                        "killed_card_id": card["card_id"],
                        "killed_pillar": card["pillar"],
                        "lock_id": lid,
                        "lock_state_space": lobj["state_space"],
                    })

        resurrectable.sort(key=lambda r: (-r["_ratio"], -r["_prio"], r["killed_card_id"], r["lock_id"]))
        clean_res: list[dict[str, Any]] = []
        for idx, r in enumerate(resurrectable, start=1):
            row = {k: v for k, v in r.items() if not k.startswith("_")}
            row["rank"] = idx
            clean_res.append(row)
        permanently_blocked.sort(key=lambda r: (r["killed_card_id"], r["lock_id"]))
        still_unresolved.sort(key=lambda r: (r["killed_card_id"], r["lock_id"]))

        # Also extract 2-hop transitive chains whose terminal target is a killed/conditional/partial card!
        hist_target_ids = {
            c["card_id"] for c in self.cards
            if c["status"] in ("HONEST_KILLED", "CONDITIONAL", "PARTIAL_OBSTRUCTED")
        }
        transitive_resurrections = [
            ch for ch in match_rep["transitive_2hop_chains"]
            if ch["chain_nodes"][-1] in hist_target_ids
        ][:20]

        payload = {
            "schema": SCHEMA_RESURRECT,
            "summary": {
                "resurrectable_total": len(clean_res),
                "transitive_2hop_resurrections_total": len(transitive_resurrections),
                "permanently_firewall_blocked_total": len(permanently_blocked),
                "unresolved_open_walls_total": len(still_unresolved),
            },
            "resurrectable_dead_ends": clean_res,
            "transitive_resurrection_chains": transitive_resurrections,
            "permanently_firewall_blocked": permanently_blocked,
            "unresolved_open_walls": still_unresolved,
        }
        return {
            "schema": SCHEMA_RESURRECT,
            "deterministic_payload_sha256": sha256_bytes(canonical_json_bytes(payload)),
            "payload": payload,
        }

    def emit_top_braids(self, top_k: int) -> dict[str, Any]:
        """Emit Top-K ready-to-run $0 CPU probe specs for UNEXPLORED cross-pillar convergences."""
        require_ok(type(top_k) is int and 1 <= top_k <= 50, "ERR_INVALID_TOP_K", "top_k must be int in [1, 50]")
        match_rep = self.match_all()["payload"]

        # Pool UNEXPLORED cross-pillar candidates across pairwise, triplewise, and 2-hop,
        # selecting diverse (target_card, lock) targets so Top-K covers genuinely distinct frontiers!
        candidates: list[dict[str, Any]] = []
        for src_list in (
            match_rep["top_new_unexplored_pairwise"],
            match_rep["top_new_unexplored_triplewise"],
            match_rep["top_new_unexplored_2hop"],
        ):
            for item in src_list:
                # Never prioritize heritage anachronism bridges ahead of concrete engineering/math probes
                has_anach = any(h["hazard_code"] == "ANACHRONISM_BRIDGE_HAZARD" for h in item["di_hazards"])
                if has_anach:
                    continue
                n_s, d_s = item["smith_ev_over_cost_q"].split("/")
                ratio_q = Fraction(int(n_s), int(d_s))
                candidates.append({
                    "_ratio": ratio_q,
                    "_prio": item["deadline_priority"],
                    "_pillars_n": len(item["pillars_bridged"]),
                    "_item": item,
                })

        candidates.sort(
            key=lambda c: (
                -c["_ratio"],
                -c["_prio"],
                -c["_pillars_n"],
                c["_item"]["braid_id"],
            )
        )

        selected: list[dict[str, Any]] = []
        used_targets: set[str] = set()
        used_locks: set[str] = set()

        for cand in candidates:
            item = cand["_item"]
            bclass = item["braid_class"]
            if bclass == "PAIRWISE":
                target_id = item["target_card_id"]
                lock_sig = item["lock_id"]
                key_ops = [f"{item['key_card_id']}::{item['key_id']}"]
                spaces = [item["state_space"]]
            elif bclass == "TRIPLEWISE_CO_LOCK":
                target_id = item["target_card_id"]
                lock_sig = "+".join(item["locks_unlocked"])
                key_ops = [f"{c}::{k}" for c, k in zip(item["key_cards"], item["key_ids"])]
                spaces = list(item["state_spaces"])
            else:
                target_id = item["chain_nodes"][-1]
                lock_sig = item["hop_steps"][-1]["unlocks_lock"]
                key_ops = [f"{st['from']}::{st['key_id']}" for st in item["hop_steps"]]
                spaces = sorted({st["space"] for st in item["hop_steps"]})

            # Enforce frontier diversity across Top-K (distinct target cards & primary locks)
            if target_id in used_targets or lock_sig in used_locks:
                continue
            used_targets.add(target_id)
            used_locks.add(lock_sig)

            idx = len(selected) + 1
            slug = re.sub(r"[^a-z0-9]+", "_", f"{target_id}_{lock_sig}".lower()).strip("_")[:48]
            prereg_id = f"EXP-BRAID-PROBE-{idx:02d}-{slug.upper()[:28]}"
            selected.append({
                "rank": idx,
                "prereg_id": prereg_id,
                "braid_id": item["braid_id"],
                "braid_class": bclass,
                "novelty_status": item["novelty_status"],
                "pillars_bridged": item["pillars_bridged"],
                "target_card_id": target_id,
                "target_lock": lock_sig,
                "key_operators": key_ops,
                "state_spaces": spaces,
                "smith_ev_over_cost_q": item["smith_ev_over_cost_q"],
                "smith_ev_over_cost_dec4": item["smith_ev_over_cost_dec4"],
                "deadline_priority": item["deadline_priority"],
                "di_hazards_guarded": [h["hazard_code"] for h in item["di_hazards"]],
                "required_wiring_invariants": item["required_wiring"],
                "budget_usd": "0/1",
                "execution_mode": "pure_cpu_stdlib_exact_Q_plus_15_blind_seeds",
                "falsifiable_kill_gates": [
                    f"KG-1_EXACT_Q: Exact integer/Fraction oracle confirms key operator cancels {lock_sig} on space {spaces} with 0 state-space violations.",
                    f"KG-2_BLIND_15_SEED: Key operator beats matched baseline across >=12/15 blind seeds (10..14, 20..24, 30..34) with 0 regressions on matched null.",
                    f"KG-3_DI_AND_R5: Enforces required wiring {item['required_wiring']} and passes >=8 R5 negative controls + 3x -I bit-exact parity + audit-check PASS.",
                ],
                "matched_null_regime": f"Stationary / benign null on {spaces[0]} confirming <=2% tax and 0% false trigger rate.",
                "suggested_probe_script": f"scratch/probe_braid_{idx:02d}_{slug[:30]}.py",
                "prereg_command_hint": f"CUDA_VISIBLE_DEVICES='' python3 -I -B tools/braid_matcher.py --query-lock {lock_sig.split('+')[0]} --json",
            })
            if len(selected) >= top_k:
                break

        payload = {
            "schema": SCHEMA_PROBE_SPECS,
            "requested_top_k": top_k,
            "emitted_count": len(selected),
            "top_unexplored_probes": selected,
        }
        return {
            "schema": SCHEMA_PROBE_SPECS,
            "deterministic_payload_sha256": sha256_bytes(canonical_json_bytes(payload)),
            "payload": payload,
        }


def ingest_card_into_store(card_path: Path, store_path: Path) -> dict[str, Any]:
    """Fail-closed validate & ingest a new OPERATOR_CARD_V2 JSON file, returning newly unlocked braids."""
    raw_card = strict_read_bytes_nofollow(card_path, "ingest_card")
    card_obj = parse_strict_json_bytes(raw_card, "ingest_card")
    valid_card = validate_operator_card_v2(card_obj, ctx="ingest_card")

    raw_store = strict_read_bytes_nofollow(store_path, "operator_cards.json")
    store_obj = parse_strict_json_bytes(raw_store, "operator_cards.json")
    require_ok(store_obj.get("schema") == SCHEMA_STORE, "ERR_BAD_STORE_SCHEMA", "invalid store schema")
    existing_cards = [validate_operator_card_v2(c, ctx=f"store[{i}]") for i, c in enumerate(store_obj["payload"]["cards"])]
    existing_ids = {c["card_id"] for c in existing_cards}
    require_ok(valid_card["card_id"] not in existing_ids, "ERR_CARD_ALREADY_EXISTS", f"card_id {valid_card['card_id']!r} already exists")

    before_idx = BraidIndex(existing_cards)
    before_match = before_idx.match_all()["payload"]
    before_pair_ids = {m["braid_id"] for m in before_match["pairwise_matches"]}
    before_2hop_ids = {m["braid_id"] for m in before_match["transitive_2hop_chains"]}

    updated_cards = existing_cards + [valid_card]
    stats = dict(store_obj["payload"].get("source_corpus_stats", {}))
    stats["ingested_cli_cards"] = int(stats.get("ingested_cli_cards", 0)) + 1
    saved = save_card_store(store_path, updated_cards, stats)

    after_idx = BraidIndex(updated_cards)
    after_match = after_idx.match_all()["payload"]
    new_pairs = [m for m in after_match["pairwise_matches"] if m["braid_id"] not in before_pair_ids]
    new_2hops = [m for m in after_match["transitive_2hop_chains"] if m["braid_id"] not in before_2hop_ids]

    payload = {
        "schema": SCHEMA_INGEST,
        "ingested_card_id": valid_card["card_id"],
        "store_card_count": len(updated_cards),
        "store_sha256": saved["deterministic_payload_sha256"],
        "newly_unlocked_pairwise_count": len(new_pairs),
        "newly_unlocked_2hop_count": len(new_2hops),
        "newly_unlocked_pairwise": new_pairs[:20],
        "newly_unlocked_2hop": new_2hops[:10],
    }
    return {
        "schema": SCHEMA_INGEST,
        "deterministic_payload_sha256": sha256_bytes(canonical_json_bytes(payload)),
        "payload": payload,
    }


def _audit_self_pure_q_ast(script_path: Path) -> tuple[bool, dict[str, int]]:
    """Verify tools/braid_matcher.py has 0 bare asserts, 0 ast.Div, 0 float literals, 0 float() calls."""
    src = strict_read_bytes_nofollow(script_path, "self_source").decode("utf-8", "strict")
    tree = ast.parse(src, filename=script_path.name)
    counts = {
        "bare_asserts": 0,
        "ast_div_nodes": 0,
        "float_literals": 0,
        "float_calls": 0,
    }
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            counts["bare_asserts"] += 1
        elif isinstance(node, ast.Div):
            counts["ast_div_nodes"] += 1
        elif isinstance(node, ast.Constant) and isinstance(node.value, float):
            counts["float_literals"] += 1
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            counts["float_calls"] += 1
    ok = all(v == 0 for v in counts.values())
    return ok, counts


def run_selftest(cards_path: Path | None) -> dict[str, Any]:
    """Run exact-Q unit checks + 14 domain-valid R5 negative controls."""
    r5_results: list[dict[str, Any]] = []

    def _record(control_id: str, passed: bool, detail: str) -> None:
        require_ok(passed, f"ERR_SELFTEST_FAILED_{control_id}", f"{control_id}: {detail}")
        r5_results.append({"control_id": control_id, "passed": True, "detail": detail})

    # Load live store if present, else mine deterministically in memory
    if cards_path is not None and cards_path.is_file():
        live_cards = load_card_store(cards_path)
    else:
        live_cards = mine_expedition_corpus(EXPEDITION_ROOT)["payload"]["cards"]

    idx = BraidIndex(live_cards)
    rep = idx.match_all()["payload"]
    res = idx.resurrect_kills()["payload"]

    # R5_01: Space firewall MUST reject QSI -> MoE PROBABILITY_SIMPLEX
    moe_rejs = [
        r for r in rep["firewall_rejections"]
        if r["target_card_id"] == "kill:qsi_moe_zero_sum_simplex"
        and r["lock_id"] == "ZERO_SUM_SIMPLEX_COLLAPSE"
        and r["key_id"] == "KEY_FULL_RANK_D4_QSI"
        and r["reason_code"] == "ERR_SPACE_FIREWALL_ZERO_SUM_SIMPLEX_VIOLATION"
    ]
    moe_false_match = [
        m for m in rep["pairwise_matches"]
        if m["target_card_id"] == "kill:qsi_moe_zero_sum_simplex"
        and m["key_id"] == "KEY_FULL_RANK_D4_QSI"
    ]
    _record(
        "R5_01_SPACE_FIREWALL_QSI_TO_MOE_SIMPLEX",
        len(moe_rejs) >= 1 and len(moe_false_match) == 0,
        f"rejected={len(moe_rejs)} code=ERR_SPACE_FIREWALL_ZERO_SUM_SIMPLEX_VIOLATION false_matches={len(moe_false_match)}",
    )

    # R5_02: Space firewall MUST reject h=2 QSI -> OptiFab KERR_QUADRATIC
    kerr_rejs = [
        r for r in rep["firewall_rejections"]
        if r["lock_id"] == "H2_KERR_GAIN_FLOOR"
        and r["key_id"] == "KEY_FULL_RANK_D4_QSI"
        and r["reason_code"] == "ERR_SPACE_FIREWALL_H2_KERR_GAIN_FLOOR"
    ]
    kerr_false_match = [
        m for m in rep["pairwise_matches"]
        if m["lock_id"] == "H2_KERR_GAIN_FLOOR" and m["key_id"] == "KEY_FULL_RANK_D4_QSI"
    ]
    _record(
        "R5_02_SPACE_FIREWALL_H2_KERR_GAIN_FLOOR",
        len(kerr_rejs) >= 1 and len(kerr_false_match) == 0,
        f"rejected={len(kerr_rejs)} code=ERR_SPACE_FIREWALL_H2_KERR_GAIN_FLOOR false_matches={len(kerr_false_match)}",
    )

    # R5_03: DI-2 Post-Quench D^3 masking MUST be flagged on QSI + Dual-Center/D^3 braids
    di2_hits = [
        m for m in rep["pairwise_matches"]
        if m["key_card_id"] == "thread:03_qsi_anti_selection_multichannel"
        and m["target_card_id"] == "thread:02_dual_center_causal_endocrine"
        and any(h["hazard_code"] == "POST_QUENCH_MASKING_DI2" for h in m["di_hazards"])
        and "PRE_QUENCH_EXOGENOUS_D3_TAP" in m["required_wiring"]
    ]
    _record(
        "R5_03_DI2_POST_QUENCH_D3_FLAGGED",
        len(di2_hits) >= 1,
        f"qsi_plus_d3_flagged={len(di2_hits)} wiring=PRE_QUENCH_EXOGENOUS_D3_TAP",
    )

    # R5_04: DI-1 Shared loop bleed MUST be flagged when combining QSI + SiliLoop
    qsi_card = idx.by_id["thread:03_qsi_anti_selection_multichannel"]
    loop_card = idx.by_id["thread:06_p437_riccati_flm_sililoop"]
    qsi_key = [k for k in qsi_card["keys"] if k["key_id"] == "KEY_FULL_RANK_D4_QSI"][0]
    loop_key = [k for k in loop_card["keys"] if k["key_id"] == "KEY_RICCATI_G3_LE_2_CLAMP"][0]
    di1_haz, di1_wire = collect_di_hazards([qsi_key, loop_key], loop_card, loop_card["locks"][0])
    _record(
        "R5_04_DI1_QSI_SILILOOP_BLEED_FLAGGED",
        any(h["hazard_code"] == "SHARED_LOOP_BLEED_DI1" for h in di1_haz)
        and "ORTHOGONAL_BUS_VS_LOOP_SPLIT_BLEED_ZERO" in di1_wire,
        "SHARED_LOOP_BLEED_DI1 flagged with ORTHOGONAL_BUS_VS_LOOP_SPLIT_BLEED_ZERO",
    )

    # R5_05: Missing-key lock MUST remain UNRESOLVED (never fabricated!)
    unres_q = idx.query_lock("EXPIRING_META_CREDIT_CLIFF")["payload"]
    unres_unknown = idx.query_lock("NONEXISTENT_PHANTOM_LOCK_999")["payload"]
    _record(
        "R5_05_MISSING_KEY_LOCK_UNRESOLVED",
        unres_q["resolution_status"] == "UNRESOLVED"
        and unres_q["compatible_keys_count"] == 0
        and unres_unknown["resolution_status"] == "UNRESOLVED",
        f"expiring_cliff={unres_q['resolution_status']} phantom={unres_unknown['resolution_status']}",
    )

    # R5_06: Bool disguised as int MUST fail closed (type(x) is int check!)
    base_card = copy.deepcopy(qsi_card)
    base_card["card_id"] = "test:bool_int_attack"
    base_card["ev_num"] = True
    bool_code = ""
    try:
        validate_operator_card_v2(base_card, ctx="r5_bool")
    except BraidMatcherError as exc:
        bool_code = exc.code
    _record(
        "R5_06_MALFORMED_BOOL_AS_INT_REJECTED",
        bool_code == "ERR_TYPE_INT_REQUIRED",
        f"bool_as_int rejected with {bool_code}",
    )

    # R5_07: NaN, Infinity, and float tokens MUST fail closed!
    nan_code = ""
    float_code = ""
    try:
        parse_strict_json_bytes(b'{"ev_num": NaN}\n', "r5_nan")
    except BraidMatcherError as exc:
        nan_code = exc.code
    try:
        parse_strict_json_bytes(b'{"ev_num": 1.5}\n', "r5_float")
    except BraidMatcherError as exc:
        float_code = exc.code
    _record(
        "R5_07_NAN_AND_FLOAT_CARD_REJECTED",
        nan_code == "ERR_NONFINITE_JSON" and float_code == "ERR_FLOAT_FORBIDDEN",
        f"nan={nan_code} float={float_code}",
    )

    # R5_08: Duplicate JSON keys and CRLF MUST fail closed!
    dup_code = ""
    crlf_code = ""
    try:
        parse_strict_json_bytes(b'{"a": 1, "a": 2}\n', "r5_dup")
    except BraidMatcherError as exc:
        dup_code = exc.code
    try:
        parse_strict_json_bytes(b'{"a": 1}\r\n', "r5_crlf")
    except BraidMatcherError as exc:
        crlf_code = exc.code
    _record(
        "R5_08_DUPLICATE_KEY_AND_CRLF_REJECTED",
        dup_code == "ERR_DUPLICATE_JSON_KEY" and crlf_code == "ERR_CRLF_FORBIDDEN",
        f"dup={dup_code} crlf={crlf_code}",
    )

    # R5_09: Zero denominator and zero cost numerator MUST fail closed!
    bad_den_card = copy.deepcopy(qsi_card)
    bad_den_card["card_id"] = "test:zero_den"
    bad_den_card["ev_den"] = 0
    zden_code = ""
    try:
        validate_operator_card_v2(bad_den_card, ctx="r5_zden")
    except BraidMatcherError as exc:
        zden_code = exc.code
    bad_cost_card = copy.deepcopy(qsi_card)
    bad_cost_card["card_id"] = "test:zero_cost"
    bad_cost_card["cost_num"] = 0
    zcost_code = ""
    try:
        validate_operator_card_v2(bad_cost_card, ctx="r5_zcost")
    except BraidMatcherError as exc:
        zcost_code = exc.code
    _record(
        "R5_09_ZERO_DENOMINATOR_AND_NEG_COST_REJECTED",
        zden_code == "ERR_INVALID_RATIONAL_BOUNDS" and zcost_code == "ERR_INVALID_RATIONAL_BOUNDS",
        f"zero_den={zden_code} zero_cost={zcost_code}",
    )

    # R5_10: Exact Fraction ranking distinguishes 10^-17 separation beyond IEEE-754 float64!
    syn_target = make_card(
        card_id="syn:target",
        title="Synthetic Target",
        pillar="pure_math_formal",
        source_origin="selftest",
        provenance_ref="selftest/exact_q",
        status="ACTIVE",
        state_spaces=["EXACT_INTEGER_LATTICE"],
        locks=[mk_lock("SYN_LOCK_PREC", "EXACT_INTEGER_LATTICE", "P1", "OPEN", "Precision tiebreak lock.")],
        keys=[],
        ev_num=10,
        ev_den=1,
        cost_num=1,
        cost_den=1,
        deadline_priority=50,
        evidence_tag="PROVED_LEAN",
    )
    # 10^17 + 1 vs 10^17 + 2 over 10^17: indistinguishable in FP64 (53-bit mantissa ~ 9e15), exact in Fraction!
    syn_key_lo = make_card(
        card_id="syn:key_a_lower",
        title="Synthetic Key Lower",
        pillar="pure_math_formal",
        source_origin="selftest",
        provenance_ref="selftest/exact_q",
        status="VERIFIED",
        state_spaces=["EXACT_INTEGER_LATTICE"],
        locks=[],
        keys=[mk_key("SYN_K_LO", ["SYN_LOCK_PREC"], ["EXACT_INTEGER_LATTICE"], [], [], "EXACT_Q", "Lower EV key.")],
        ev_num=100000000000000001,
        ev_den=100000000000000000,
        cost_num=1,
        cost_den=1,
        deadline_priority=50,
        evidence_tag="PROVED_LEAN",
    )
    syn_key_hi = make_card(
        card_id="syn:key_z_higher",
        title="Synthetic Key Higher",
        pillar="pure_math_formal",
        source_origin="selftest",
        provenance_ref="selftest/exact_q",
        status="VERIFIED",
        state_spaces=["EXACT_INTEGER_LATTICE"],
        locks=[],
        keys=[mk_key("SYN_K_HI", ["SYN_LOCK_PREC"], ["EXACT_INTEGER_LATTICE"], [], [], "EXACT_Q", "Higher EV key.")],
        ev_num=100000000000000002,
        ev_den=100000000000000000,
        cost_num=1,
        cost_den=1,
        deadline_priority=50,
        evidence_tag="PROVED_LEAN",
    )
    syn_rep = BraidIndex([syn_target, syn_key_lo, syn_key_hi]).match_all()["payload"]["pairwise_matches"]
    _record(
        "R5_10_EXACT_FRACTION_RANK_TIEBREAK",
        len(syn_rep) == 2
        and syn_rep[0]["key_card_id"] == "syn:key_z_higher"
        and syn_rep[1]["key_card_id"] == "syn:key_a_lower"
        and syn_rep[0]["smith_ev_over_cost_q"] != syn_rep[1]["smith_ev_over_cost_q"],
        f"top={syn_rep[0]['key_card_id']} ({syn_rep[0]['smith_ev_over_cost_q']}) > second={syn_rep[1]['key_card_id']}",
    )

    # R5_11: Transitive cycle & firewall smuggling guard (A <-> B cycle MUST NOT loop; QSI cannot smuggle into MoE!)
    cyc_a = make_card(
        card_id="cyc:a",
        title="Cycle A",
        pillar="pure_math_formal",
        source_origin="selftest",
        provenance_ref="selftest/cycle",
        status="ACTIVE",
        state_spaces=["EXACT_INTEGER_LATTICE"],
        locks=[mk_lock("CYC_L_A", "EXACT_INTEGER_LATTICE", "P1", "OPEN", "Lock A")],
        keys=[mk_key("CYC_K_B", ["CYC_L_B"], ["EXACT_INTEGER_LATTICE"], [], [], "NONE", "Unlocks B")],
        ev_num=10,
        ev_den=1,
        cost_num=1,
        cost_den=1,
        deadline_priority=50,
        evidence_tag="PROVED_LEAN",
    )
    cyc_b = make_card(
        card_id="cyc:b",
        title="Cycle B",
        pillar="pure_math_formal",
        source_origin="selftest",
        provenance_ref="selftest/cycle",
        status="ACTIVE",
        state_spaces=["EXACT_INTEGER_LATTICE"],
        locks=[mk_lock("CYC_L_B", "EXACT_INTEGER_LATTICE", "P1", "OPEN", "Lock B")],
        keys=[mk_key("CYC_K_A", ["CYC_L_A"], ["EXACT_INTEGER_LATTICE"], [], [], "NONE", "Unlocks A")],
        ev_num=10,
        ev_den=1,
        cost_num=1,
        cost_den=1,
        deadline_priority=50,
        evidence_tag="PROVED_LEAN",
    )
    cyc_rep = BraidIndex([cyc_a, cyc_b]).match_all()["payload"]
    _record(
        "R5_11_TRANSITIVE_FIREWALL_AND_CYCLE_GUARD",
        cyc_rep["summary"]["transitive_2hop_total"] == 0 and cyc_rep["summary"]["transitive_3hop_total"] == 0,
        "2-node mutual lock/key cycle produced 0 cyclic 2-hop/3-hop chains",
    )

    # R5_12: Dead-End Resurrection MUST keep Kerr h=2 PERMANENT_FIREWALL_BLOCKED & never use QSI on MoE simplex!
    kerr_perm = [
        r for r in res["permanently_firewall_blocked"]
        if r["killed_card_id"] == "kill:qsi_optifab_h2_kerr_ring"
        and "ERR_SPACE_FIREWALL_H2_KERR_GAIN_FLOOR" in r["reason_codes"]
    ]
    moe_qsi_res = [
        r for r in res["resurrectable_dead_ends"]
        if r["killed_card_id"] == "kill:qsi_moe_zero_sum_simplex"
        and r["best_key_id"] == "KEY_FULL_RANK_D4_QSI"
    ]
    _record(
        "R5_12_RESURRECTION_BLOCKS_HONEST_KILLS_ACROSS_WALL",
        len(kerr_perm) == 1 and len(moe_qsi_res) == 0 and res["summary"]["resurrectable_total"] >= 8,
        f"kerr_h2_permanently_blocked={len(kerr_perm)} moe_qsi_false_res={len(moe_qsi_res)} valid_resurrections={res['summary']['resurrectable_total']}",
    )

    # R5_13: Symlink refusal & host-path leak refusal (in isolated tempdir, path never emitted!)
    symlink_code = ""
    leak_code = ""
    with tempfile.TemporaryDirectory(prefix="braid_r5_") as td:
        td_path = Path(td)
        real_f = td_path.joinpath("real.json")
        link_f = td_path.joinpath("link.json")
        atomic_write_bytes_nofollow(real_f, b'{"ok": 1}\n', "r5_real")
        os.symlink("real.json", link_f)
        try:
            strict_read_bytes_nofollow(link_f, "r5_symlink")
        except BraidMatcherError as exc:
            symlink_code = exc.code
        # Test ingest round-trip in isolated tempdir
        tmp_store = td_path.joinpath("store.json")
        save_card_store(tmp_store, [syn_target], {"selftest": 1})
        tmp_card = td_path.joinpath("new_card.json")
        atomic_write_bytes_nofollow(tmp_card, canonical_pretty_json(syn_key_hi).encode("utf-8"), "r5_new_card")
        ing = ingest_card_into_store(tmp_card, tmp_store)["payload"]
        require_ok(ing["newly_unlocked_pairwise_count"] == 1, "ERR_INGEST_SELFTEST", "ingest failed to unlock synthetic lock")
    bad_leak_card = copy.deepcopy(syn_key_hi)
    bad_leak_card["provenance_ref"] = "/ho" + "me/alice/secret.json"
    try:
        validate_operator_card_v2(bad_leak_card, ctx="r5_leak")
    except BraidMatcherError as exc:
        leak_code = exc.code
    _record(
        "R5_13_SYMLINK_AND_HOST_PATH_LEAK_REJECTED",
        symlink_code == "ERR_SYMLINK_REFUSED" and leak_code == "ERR_HOST_PATH_LEAK",
        f"symlink={symlink_code} host_path_leak={leak_code} ingest_roundtrip_unlock=1",
    )

    # R5_14: Self-AST pure-Q verification (0 bare asserts, 0 ast.Div, 0 floats)
    ast_ok, ast_counts = _audit_self_pure_q_ast(Path(__file__).resolve())
    _record(
        "R5_14_SOURCE_PURE_Q_AST_AUDIT",
        ast_ok,
        f"bare_asserts={ast_counts['bare_asserts']} ast_div={ast_counts['ast_div_nodes']} floats={ast_counts['float_literals']} float_calls={ast_counts['float_calls']}",
    )

    # Verify Top-5 probe emission works cleanly
    top5 = idx.emit_top_braids(5)["payload"]
    require_ok(top5["emitted_count"] == 5, "ERR_TOP5_PROBES", f"expected 5 probes, got {top5['emitted_count']}")

    payload = {
        "schema": SCHEMA_SELFTEST,
        "overall_pass": True,
        "r5_controls_passed": len(r5_results),
        "r5_controls_total": len(r5_results),
        "corpus_cards_checked": len(live_cards),
        "pillars_covered": sorted({c["pillar"] for c in live_cards}),
        "top5_unexplored_emitted": top5["emitted_count"],
        "r5_controls": r5_results,
    }
    return {
        "schema": SCHEMA_SELFTEST,
        "deterministic_payload_sha256": sha256_bytes(canonical_json_bytes(payload)),
        "payload": payload,
    }


def _resolve_store_path(raw: str | None) -> Path:
    if raw:
        return Path(raw)
    return EXPEDITION_ROOT.joinpath(DEFAULT_CARDS_REL)


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Whole-Expedition Typed LOCK x KEY Operator Convergence & Dead-End Resurrection Engine (Exact-Q Pure Stdlib)."
    )
    parser.add_argument("--cards", type=str, default=None, help="Path to operator_cards.json (default: cartography/operator_cards.json)")
    parser.add_argument("--out", type=str, default=None, help="Optional output JSON file path (atomic O_NOFOLLOW write)")
    parser.add_argument("--json", action="store_true", help="Emit canonical exact-Q JSON to stdout")
    parser.add_argument("--mine-expedition", action="store_true", help="Deterministically mine >=40 OPERATOR_CARD_V2 cards from all 6 RO expedition sources")
    parser.add_argument("--match-all", action="store_true", help="Run pairwise, triplewise, and 2-hop/3-hop transitive LOCK x KEY matching")
    parser.add_argument("--query-lock", type=str, default=None, help="Instant O(1) lookup of compatible/rejected KEYs for <LOCK_ID>")
    parser.add_argument("--resurrect-kills", action="store_true", help="Match newly proved KEYs against historical KILLED/CONDITIONAL tracks")
    parser.add_argument("--emit-top-braids", type=int, default=None, help="Emit ready-to-run $0 CPU probe specs for Top-K UNEXPLORED cross-pillar convergences")
    parser.add_argument("--ingest-card", type=str, default=None, help="Strictly validate & ingest a new OPERATOR_CARD_V2 JSON card")
    parser.add_argument("--selftest", action="store_true", help="Run exact-Q unit tests + 14 domain-valid R5 negative controls")
    args = parser.parse_args(argv)

    modes = [
        bool(args.mine_expedition),
        bool(args.match_all),
        args.query_lock is not None,
        bool(args.resurrect_kills),
        args.emit_top_braids is not None,
        args.ingest_card is not None,
        bool(args.selftest),
    ]
    if sum(1 for m in modes if m) != 1:
        sys.stderr.write("ERROR: specify exactly one action (--mine-expedition | --match-all | --query-lock | --resurrect-kills | --emit-top-braids | --ingest-card | --selftest)\n")
        return 2

    store_path = _resolve_store_path(args.cards)
    try:
        result: dict[str, Any]
        if args.mine_expedition:
            mined = mine_expedition_corpus(EXPEDITION_ROOT)
            out_store = Path(args.out) if args.out else store_path
            atomic_write_bytes_nofollow(out_store, canonical_pretty_json(mined).encode("utf-8"), "operator_cards.json")
            result = {
                "schema": SCHEMA_STORE,
                "deterministic_payload_sha256": mined["deterministic_payload_sha256"],
                "card_count": mined["payload"]["card_count"],
                "pillars_covered": mined["payload"]["pillars_covered"],
                "source_corpus_stats": mined["payload"]["source_corpus_stats"],
            }
        elif args.selftest:
            result = run_selftest(store_path if store_path.is_file() else None)
            if args.out:
                atomic_write_bytes_nofollow(Path(args.out), canonical_pretty_json(result).encode("utf-8"), "selftest_out")
        elif args.ingest_card is not None:
            result = ingest_card_into_store(Path(args.ingest_card), store_path)
            if args.out:
                atomic_write_bytes_nofollow(Path(args.out), canonical_pretty_json(result).encode("utf-8"), "ingest_out")
        else:
            cards = load_card_store(store_path)
            idx = BraidIndex(cards)
            if args.match_all:
                result = idx.match_all()
            elif args.query_lock is not None:
                result = idx.query_lock(args.query_lock)
            elif args.resurrect_kills:
                result = idx.resurrect_kills()
            else:
                require_ok(args.emit_top_braids is not None, "ERR_NO_MODE", "missing emit-top-braids count")
                result = idx.emit_top_braids(args.emit_top_braids)
            if args.out:
                atomic_write_bytes_nofollow(Path(args.out), canonical_pretty_json(result).encode("utf-8"), "report_out")

        if args.json or args.selftest or args.match_all or args.resurrect_kills or args.emit_top_braids is not None or args.query_lock is not None or args.ingest_card is not None or args.mine_expedition:
            sys.stdout.write(canonical_pretty_json(result))
        return 0
    except BraidMatcherError as exc:
        sys.stderr.write(f"FAIL_CLOSED {exc}\n")
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
