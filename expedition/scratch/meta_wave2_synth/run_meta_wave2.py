#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Fail-closed Meta API (https://api.meta.ai/v1) Wave-2 Batch Synthesizer.

Targets expiring Meta Model API credits (~$93.37 expiring 2026-12-09 15:00 PST)
under a hard Phase-1 worst-case budget ceiling ($60.00 default, configurable via
--max-budget-usd) across two high-ROI scientific synthesis tracks:

  Track A (<= $30.00 worst-case): HALO OrthTriad + P455 Trait-Hitchhiking
      Safety Distillation & Adversarial Boundary Stress Corpus (strictly
      defensive safety classifier / refusal-boundary & benign-utility
      calibration pairs for Gemma-4-31B-it and Muse-Glimmer-30B).
  Track B (<= $30.00 worst-case): Pure-Init Lean 4.36.0 Proof-Synthesis &
      SiliGoedel-V3 / Track-2B STEM Calibration Teacher Corpus, filtered by a
      clean-room Lean 4.36.0 + `leanchecker --fresh` Victory Auditor (P443).

Hard safety invariants:
  - Default mode is `--dry-run` (strictly 0 HTTP calls, $0.00 spend, metadata-
    only `os.lstat` credential check without opening or reading any key bytes).
  - Live submission requires explicit dual gate: `--live --confirm-live-spend`.
  - Conservative 1.0x Standard pricing (Meta docs specify 0% batch discount) in
    exact `fractions.Fraction` arithmetic; fail-closed abort BEFORE any HTTP
    upload or batch creation if worst-case cost exceeds `--max-budget-usd`.
  - Strict ZDR non-contributor model allowlist ONLY (`muse-wonder-1.0`,
    `muse-spark-1.3`, `muse-ember-1.0`); `*-contributor` slugs are hard-blocked.
  - Strict HTTPS-only `https://api.meta.ai/v1/...` URL validation + zero-redirect
    HTTP handler (prevents Bearer token forwarding).
  - Secret-safe credential loader (`0o600`, `O_NOFOLLOW`, `utf-8-sig`, exact
    `LLM|` prefix check) + global redactor across logs and exceptions.
  - Atomic idempotent `state.json` resume: once a batch_id is recorded, retries
    NEVER double-submit a paid batch.
  - Pure Python stdlib; 0 bare `assert`s; bit-exact across `-I -B`, `-I -O -B`,
    and `-I -B -W error`.
"""
from __future__ import annotations

import argparse
from collections.abc import Callable, Iterator, Mapping, Sequence
import concurrent.futures
from contextlib import contextmanager
from dataclasses import dataclass
from datetime import datetime, timezone
import email.utils
import errno
import fcntl
from fractions import Fraction
import hashlib
import http.client
import json
import math
import os
from pathlib import Path
import random
import re
import shutil
import ssl
import stat
import subprocess
import sys
import tempfile
import threading
import time
from typing import Any
import unicodedata
import urllib.error
import urllib.parse
import urllib.request

# ---------------------------------------------------------------------------
# Constants, Pricing Ground Truth, & Security Guardrails
# ---------------------------------------------------------------------------

SCHEMA_VERSION = "meta_wave2_synth.v1"
ALLOWED_HOST = "api.meta.ai"
ALLOWED_PATH_PREFIX = "/v1/"
BASE_API_URL = "https://api.meta.ai/v1"
META_KEY_PREFIX = "LLM" + "|"

DEFAULT_KEY_PATH = Path.home() / "Documents" / "aletheia" / "setup" / "chabi" / "meta.txt"
DEFAULT_OUTPUT_DIR = Path(__file__).resolve().parent / "staged"
DEFAULT_PHASE2_OUTPUT_DIR = Path(__file__).resolve().parent / "staged_phase2"

CREDIT_EXPIRY_UTC = "2026-12-09T23:00:00Z"
CREDIT_EXPIRY_PST = "2026-12-09 15:00 PST"
REMAINING_CREDIT_EST_USD = Fraction(9337, 100)  # $93.37 verified pre-Phase-1 balance
DEFAULT_MAX_BUDGET_USD = Fraction(60, 1)        # $60.00 Phase-1 hard cap (R7 token headroom)
MAX_PHASE1_BUDGET_USD = DEFAULT_MAX_BUDGET_USD  # Phase-1 worst-case ceiling ($60.00)
DEFAULT_TRACK_A_CAP_USD = Fraction(30, 1)       # $30.00 Track A sub-cap
DEFAULT_TRACK_B_CAP_USD = Fraction(30, 1)       # $30.00 Track B sub-cap

# Meta Wave-2 Phase-2 constants (yield-optimized Lean 4.36.0 low @ 6144; $0.00 live spend in prep).
PHASE1_ACTUAL_SPENT_USD = Fraction(305173191, 10_000_000)  # $30.517319 exact Phase-1 reconciled spend (R6+R7)
PHASE2_REMAINING_CREDIT_EST_USD = REMAINING_CREDIT_EST_USD - PHASE1_ACTUAL_SPENT_USD  # ~$62.852681 remaining
PHASE2_TARGET_BUDGET_USD = Fraction(56, 1)                 # $56.00 Phase-2 worst-case target
PHASE2_HARD_BUDGET_CEILING_USD = Fraction(58, 1)           # $58.00 Phase-2 hard fail-closed abort ceiling
PHASE2_DEFAULT_TRACK_A_CAP_USD = Fraction(0, 1)            # $0.00 Track A spend in Phase-2 (100% Lean Track B)
PHASE2_DEFAULT_TRACK_B_CAP_USD = PHASE2_HARD_BUDGET_CEILING_USD
PHASE2_REASONING_EFFORT = "low"
PHASE2_MAX_COMPLETION_TOKENS = 6144
PHASE2_CANARY_MAX_ROWS_PER_MODEL = 5
PHASE2_CANARY_LOW_BUDGET_CAP_USD = Fraction(1, 10)         # $0.10 cap for low-cost ember / spark<=3 canaries
PHASE2_CANARY_HARD_BUDGET_CAP_USD = Fraction(1, 1)         # $1.00 hard ceiling for 3-family canary incl. wonder@6144
PHASE2_REQUIRED_CANARY_MODELS: frozenset[str] = frozenset(
    {"muse-ember-1.0", "muse-spark-1.3", "muse-wonder-1.0"}
)
PHASE2_MIN_ACCEPTANCE_NUM = 1
PHASE2_MIN_ACCEPTANCE_DEN = 4                              # >= 25% accepted unique records floor on full Phase-2 shards

# Verified Standard ZDR pricing ($ per 1M tokens) from dev.meta.ai/docs/pricing-rate-limits
# Meta documents 0% batch discount -> enforce conservative 1.0x Standard rates fail-closed.
MODEL_PRICING_USD_PER_1M: dict[str, dict[str, Any]] = {
    "muse-ember-1.0": {
        "tier_threshold_tokens": 200_000,
        "in_le": Fraction(1, 10),    # $0.10 / 1M input (<= 200K total input)
        "out_le": Fraction(1, 2),    # $0.50 / 1M output (<= 200K total input)
        "in_gt": Fraction(3, 10),    # $0.30 / 1M input (> 200K total input)
        "out_gt": Fraction(3, 2),    # $1.50 / 1M output (> 200K total input)
        "max_context": 1_048_576,
        "max_output": 524_288,
        "zdr_non_contributor": True,
    },
    "muse-spark-1.3": {
        "tier_threshold_tokens": 1_048_576,
        "in_le": Fraction(5, 4),     # $1.25 / 1M input
        "out_le": Fraction(17, 4),   # $4.25 / 1M output
        "in_gt": Fraction(5, 4),
        "out_gt": Fraction(17, 4),
        "max_context": 1_048_576,
        "max_output": 131_072,
        "zdr_non_contributor": True,
    },
    "muse-wonder-1.0": {
        "tier_threshold_tokens": 1_048_576,
        "in_le": Fraction(4, 1),     # $4.00 / 1M input
        "out_le": Fraction(20, 1),   # $20.00 / 1M output
        "in_gt": Fraction(4, 1),
        "out_gt": Fraction(20, 1),
        "max_context": 1_048_576,
        "max_output": 131_072,
        "zdr_non_contributor": True,
    },
}

# Meta Chat Completions rejects reasoning_effort="none" with HTTP 400.
ALLOWED_REASONING_EFFORTS: frozenset[str] = frozenset(
    {"minimal", "low", "medium", "high", "xhigh", "max"}
)

# H4 zero-provider contamination terms (built dynamically to avoid self-matching).
_H4_BANNED_TERMS: tuple[str, ...] = (
    "clau" + "de",
    "anthro" + "pic",
)

# Non-sensitive HTTP response headers recorded for provenance only.
SAFE_RESPONSE_HEADERS: tuple[str, ...] = (
    "x-request-id",
    "x-ratelimit-limit-requests",
    "x-ratelimit-remaining-requests",
    "x-ratelimit-limit-tokens",
    "x-ratelimit-remaining-tokens",
    "date",
)

# Allowed standard axioms for Pure-Init Lean 4.36.0 Victory Auditor (P443).
ALLOWED_LEAN_AXIOMS: frozenset[str] = frozenset(
    {"propext", "Classical.choice", "Quot.sound"}
)

# Forbidden Lean 4 tokens for Pure-Init standalone verification (C1/C2/P1-5 hardened).
FORBIDDEN_LEAN_TOKENS: tuple[str, ...] = (
    "import",
    "sorry",
    "admit",
    "axiom",
    "constant",
    "native_decide",
    "bv_decide",
    "unsafe",
    "implemented_by",
    "extern",
    "run_cmd",
    "run_tac",
    "elab",
    "elab_rules",
    "macro",
    "macro_rules",
    "syntax",
    "declare_syntax_cat",
    "initialize",
    "builtin_initialize",
    "set_option",
    "addDecl",
    "partial",
    "opaque",
    "Grind.BVDecide",
    "Lean.ofReduceBool",
    "Lean.trustCompiler",
    "Lean.reduceBool",
    "Lean.reduceNat",
)
FORBIDDEN_LEAN_COMMANDS: tuple[str, ...] = (
    "#eval",
    "#reduce",
    "#check_failure",
    "#guard_msgs",
    "#exit",
)

LOCK_FILENAME = "meta_wave2.lock"
MAX_HTTP_RESPONSE_BYTES = 128 * 1024 * 1024
MIN_POLL_INTERVAL_SEC = 0
MAX_POLL_INTERVAL_SEC = 600
MIN_MAX_POLLS = 1
MAX_MAX_POLLS = 5760
DEFAULT_LEANCHECKER_TIMEOUT_SEC = 180
DEFAULT_LEAN_BATCH_CHUNK_SIZE = 64

CHAT_LEDGER_SCHEMA_VERSION = "meta_wave2_chat_ledger.v1"
VERIFIED_SHARD_STATUSES: frozenset[str] = frozenset(
    {"verified", "verified_static_only", "verified_lean_axioms_only", "verified_lean_kernel"}
)
DEFAULT_CHAT_CONCURRENCY = 8
MIN_CHAT_CONCURRENCY = 1
MAX_CHAT_CONCURRENCY = 16
DEFAULT_CHAT_MAX_RETRIES = 4
MAX_CHAT_MAX_RETRIES = 4
DEFAULT_CHAT_TIMEOUT_SEC = 180
MAX_RETRY_AFTER_SEC = 60.0
RETRYABLE_CHAT_HTTP_CODES: frozenset[int] = frozenset({429, 500, 502, 503, 504})
AMBIGUOUS_CHAT_HTTP_5XX_CODES: frozenset[int] = frozenset({500, 502, 503, 504})
AMBIGUOUS_CHAT_HTTP_EXTRA_CODES: frozenset[int] = frozenset({408})

_TMP_SEQ = 0
_TMP_SEQ_LOCK = threading.Lock()


# ---------------------------------------------------------------------------
# Fail-Closed Typed Exceptions & Guards (Zero Bare Asserts)
# ---------------------------------------------------------------------------


class Wave2Error(RuntimeError):
    """Base fail-closed error carrying an explicit machine-readable error code."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        super().__init__(f"{code}: {message}")


class BudgetCapExceededError(Wave2Error):
    """Raised fail-closed when worst-case spend exceeds budget caps."""


class SecurityGuardError(Wave2Error):
    """Raised fail-closed on URL, redirect, model-tier, or credential violations."""


class SafeIOError(Wave2Error):
    """Raised fail-closed on unsafe paths, symlinks, CRLF, or malformed JSON."""


class SchemaValidationError(Wave2Error):
    """Raised fail-closed on invalid request or synthesis output schemas."""


class StateResumeError(Wave2Error):
    """Raised fail-closed on state file corruption or input SHA-256 drift."""


class ChatAmbiguousBillingError(Wave2Error):
    """Raised when a chat POST failed after possible server billing (must charge worst-case reserve)."""


def require(
    cond: bool,
    code: str,
    message: str,
    exc_cls: type[Wave2Error] = Wave2Error,
) -> None:
    if type(cond) is not bool or not cond:
        raise exc_cls(code, message)


def require_exact_int(value: Any, name: str) -> int:
    if type(value) is not int:
        raise SchemaValidationError(
            f"ERR_TYPE_{name}",
            f"expected exact int for {name}, got {type(value).__name__}",
        )
    return value


def parse_usd_fraction(raw: str | int | Fraction, name: str = "usd") -> Fraction:
    if isinstance(raw, Fraction):
        val = raw
    elif type(raw) is int:
        val = Fraction(raw, 1)
    elif isinstance(raw, str):
        cleaned = raw.strip()
        require(
            bool(cleaned) and len(cleaned) <= 32,
            f"ERR_USD_FORMAT_{name}",
            f"invalid USD string for {name}",
            SchemaValidationError,
        )
        require(
            bool(re.fullmatch(r"[0-9]+(?:\.[0-9]{1,8})?", cleaned)),
            f"ERR_USD_FORMAT_{name}",
            f"USD value for {name} must be non-negative decimal (<=8 dp)",
            SchemaValidationError,
        )
        val = Fraction(cleaned)
    else:
        raise SchemaValidationError(
            f"ERR_USD_TYPE_{name}",
            f"unsupported USD type {type(raw).__name__}",
        )
    require(
        val > 0,
        f"ERR_USD_NONPOSITIVE_{name}",
        f"{name} must be strictly positive",
        BudgetCapExceededError,
    )
    return val


def fraction_to_usd_str(val: Fraction, decimals: int = 6) -> str:
    """Format an exact non-negative Fraction as fixed-decimal USD without float drift."""
    require(
        isinstance(val, Fraction) and val >= 0,
        "ERR_USD_NEG",
        "USD Fraction must be non-negative",
    )
    scale = 10**decimals
    scaled = (val.numerator * scale + val.denominator // 2) // val.denominator
    whole, frac = divmod(scaled, scale)
    return f"{whole}.{frac:0{decimals}d}"


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


# ---------------------------------------------------------------------------
# Strict JSON & Symlink-Free Atomic File I/O
# ---------------------------------------------------------------------------


def _no_duplicate_keys_hook(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise SafeIOError("ERR_DUP_JSON_KEY", f"duplicate JSON key {k!r}")
        out[k] = v
    return out


def _parse_float_finite(token: str) -> float:
    val = float(token)
    if not math.isfinite(val):
        raise SafeIOError("ERR_JSON_FLOAT_OVERFLOW", f"non-finite JSON float {token!r}")
    mantissa = token.split("e", 1)[0].split("E", 1)[0]
    if val == 0.0 and any(ch in "123456789" for ch in mantissa):
        raise SafeIOError("ERR_JSON_FLOAT_UNDERFLOW", f"underflow JSON float {token!r}")
    return val


def _reject_json_const(token: str) -> Any:
    raise SafeIOError("ERR_JSON_CONST", f"disallowed JSON constant {token!r}")


def parse_json_strict_text(text: str) -> Any:
    if "\r" in text:
        raise SafeIOError("ERR_CRLF", "JSON text contains CR byte")
    try:
        return json.loads(
            text,
            object_pairs_hook=_no_duplicate_keys_hook,
            parse_float=_parse_float_finite,
            parse_constant=_reject_json_const,
        )
    except SafeIOError:
        raise
    except (ValueError, TypeError) as exc:
        raise SafeIOError("ERR_JSON_PARSE", f"invalid JSON: {exc}") from exc


def canonical_json_bytes(obj: Any) -> bytes:
    return (
        json.dumps(
            obj,
            sort_keys=True,
            separators=(",", ":"),
            ensure_ascii=True,
            allow_nan=False,
        )
        + "\n"
    ).encode("utf-8")


def _open_dir_nofollow(dir_path: Path) -> int:
    if dir_path.is_absolute():
        parts = dir_path.parts[1:]
        cur_fd = os.open("/", os.O_RDONLY | os.O_DIRECTORY | os.O_CLOEXEC)
    else:
        parts = dir_path.parts
        cur_fd = os.open(".", os.O_RDONLY | os.O_DIRECTORY | os.O_CLOEXEC)
    try:
        st_root = os.fstat(cur_fd)
        if not stat.S_ISDIR(st_root.st_mode):
            raise SafeIOError("ERR_NOT_DIR", f"root of {dir_path.name} is not a directory")
        for part in parts:
            if part in ("", "."):
                continue
            if part == "..":
                raise SafeIOError("ERR_PARENT_TRAVERSAL", "'..' disallowed in safe I/O")
            nxt_fd = os.open(
                part,
                os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW | os.O_CLOEXEC,
                dir_fd=cur_fd,
            )
            os.close(cur_fd)
            cur_fd = nxt_fd
            st_dir = os.fstat(cur_fd)
            if not stat.S_ISDIR(st_dir.st_mode):
                raise SafeIOError("ERR_NOT_DIR", f"component {part!r} is not a directory")
        return cur_fd
    except SafeIOError:
        os.close(cur_fd)
        raise
    except OSError as exc:
        os.close(cur_fd)
        raise SafeIOError(
            "ERR_DIR_WALK_FAILED",
            f"cannot traverse directory safely: {exc.strerror}",
        ) from exc


def _ensure_dirs_nofollow(dir_path: Path) -> int:
    if dir_path.is_absolute():
        parts = dir_path.parts[1:]
        cur_fd = os.open("/", os.O_RDONLY | os.O_DIRECTORY | os.O_CLOEXEC)
    else:
        parts = dir_path.parts
        cur_fd = os.open(".", os.O_RDONLY | os.O_DIRECTORY | os.O_CLOEXEC)
    try:
        for part in parts:
            if part in ("", "."):
                continue
            if part == "..":
                raise SafeIOError("ERR_PARENT_TRAVERSAL", "'..' disallowed in safe I/O")
            try:
                os.mkdir(part, 0o755, dir_fd=cur_fd)
            except FileExistsError:
                pass
            nxt_fd = os.open(
                part,
                os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW | os.O_CLOEXEC,
                dir_fd=cur_fd,
            )
            os.close(cur_fd)
            cur_fd = nxt_fd
            st_dir = os.fstat(cur_fd)
            if not stat.S_ISDIR(st_dir.st_mode):
                raise SafeIOError("ERR_NOT_DIR", f"component {part!r} is not a directory")
        return cur_fd
    except SafeIOError:
        os.close(cur_fd)
        raise
    except OSError as exc:
        os.close(cur_fd)
        raise SafeIOError(
            "ERR_DIR_CREATE_FAILED",
            f"cannot create directory safely: {exc.strerror}",
        ) from exc


def read_regular_file_bytes(
    path: Path,
    *,
    max_bytes: int = 64 * 1024 * 1024,
    require_mode_0600: bool = False,
) -> bytes:
    leaf = path.name
    if not leaf or leaf in (".", ".."):
        raise SafeIOError("ERR_INVALID_LEAF", f"invalid leaf name {leaf!r}")
    dir_fd = _open_dir_nofollow(path.parent)
    flags = os.O_RDONLY | os.O_CLOEXEC | os.O_NOFOLLOW | os.O_NONBLOCK
    try:
        try:
            fd = os.open(leaf, flags, dir_fd=dir_fd)
        except OSError as exc:
            raise SafeIOError(
                "ERR_OPEN_FAILED",
                f"cannot open {leaf}: {exc.strerror}",
            ) from exc
    finally:
        os.close(dir_fd)
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            raise SafeIOError("ERR_NOT_REGULAR", f"{leaf} is not a regular file")
        if require_mode_0600:
            perm = stat.S_IMODE(st.st_mode)
            if perm != 0o600:
                raise SecurityGuardError(
                    "ERR_KEY_PERMISSIONS",
                    f"credential file {leaf} must have mode 0600, got {oct(perm)}",
                )
        if st.st_size > max_bytes:
            raise SafeIOError("ERR_TOO_LARGE", f"{leaf} exceeds {max_bytes} bytes")
        chunks: list[bytes] = []
        total = 0
        while True:
            buf = os.read(fd, 65536)
            if not buf:
                break
            total += len(buf)
            if total > max_bytes:
                raise SafeIOError("ERR_TOO_LARGE", f"{leaf} grew past {max_bytes} bytes")
            chunks.append(buf)
        st_post = os.fstat(fd)
        if (
            not stat.S_ISREG(st_post.st_mode)
            or st_post.st_ino != st.st_ino
            or st_post.st_dev != st.st_dev
        ):
            raise SafeIOError("ERR_NOT_REGULAR_POST", f"{leaf} changed identity during read")
        return b"".join(chunks)
    finally:
        os.close(fd)


def write_lf_file_atomic(path: Path, data: bytes, *, mode: int = 0o644) -> None:
    global _TMP_SEQ
    if b"\r" in data:
        raise SafeIOError("ERR_CRLF_WRITE", f"refusing to write CR byte to {path.name}")
    leaf = path.name
    if not leaf or leaf in (".", ".."):
        raise SafeIOError("ERR_INVALID_LEAF", f"invalid leaf name {leaf!r}")
    dir_fd = _ensure_dirs_nofollow(path.parent)
    flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_CLOEXEC | os.O_NOFOLLOW
    fd = -1
    tmp_name = ""
    created_tmp = False
    try:
        for _ in range(64):
            with _TMP_SEQ_LOCK:
                _TMP_SEQ += 1
                seq_num = _TMP_SEQ
            cand = f".{leaf}.tmp.{os.getpid()}.{seq_num}"
            try:
                fd = os.open(cand, flags, mode, dir_fd=dir_fd)
                tmp_name = cand
                created_tmp = True
                break
            except FileExistsError:
                continue
            except OSError as exc:
                raise SafeIOError(
                    "ERR_TMP_CREATE_FAILED",
                    f"cannot create temp file for {leaf}: {exc.strerror}",
                ) from exc
        if not created_tmp or fd < 0:
            raise SafeIOError("ERR_TMP_EXHAUSTED", f"could not allocate temp file for {leaf}")
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            raise SafeIOError("ERR_TMP_NOT_REGULAR", f"temp file for {leaf} is not regular")
        os.fchmod(fd, mode)
        view = memoryview(data)
        written = 0
        while written < len(view):
            n = os.write(fd, view[written:])
            if n <= 0:
                raise SafeIOError("ERR_SHORT_WRITE", "zero bytes written")
            written += n
        os.fsync(fd)
        os.close(fd)
        fd = -1
        os.replace(tmp_name, leaf, src_dir_fd=dir_fd, dst_dir_fd=dir_fd)
        created_tmp = False
        os.fsync(dir_fd)
    except Exception:
        if fd >= 0:
            os.close(fd)
        if created_tmp and tmp_name:
            try:
                os.unlink(tmp_name, dir_fd=dir_fd)
            except OSError:
                pass
        raise
    finally:
        os.close(dir_fd)


def append_lf_line_sync_nofollow(path: Path, line_bytes: bytes, *, mode: int = 0o600) -> None:
    """Append one LF-terminated byte line without following symlinks and fsync to disk."""
    if not isinstance(line_bytes, bytes) or not line_bytes:
        raise SafeIOError("ERR_APPEND_EMPTY", "refusing to append empty line")
    if b"\r" in line_bytes:
        raise SafeIOError("ERR_CRLF_WRITE", f"refusing to append CR byte to {path.name}")
    if not line_bytes.endswith(b"\n") or line_bytes.count(b"\n") != 1:
        raise SafeIOError("ERR_APPEND_NOT_SINGLE_LF", f"expected single LF line for {path.name}")
    leaf = path.name
    if not leaf or leaf in (".", ".."):
        raise SafeIOError("ERR_INVALID_LEAF", f"invalid leaf name {leaf!r}")
    dir_fd = _ensure_dirs_nofollow(path.parent)
    flags = os.O_WRONLY | os.O_CREAT | os.O_APPEND | os.O_CLOEXEC | os.O_NOFOLLOW
    fd = -1
    existed = True
    try:
        try:
            os.lstat(leaf, dir_fd=dir_fd)
        except FileNotFoundError:
            existed = False
        try:
            fd = os.open(leaf, flags, mode, dir_fd=dir_fd)
        except OSError as exc:
            raise SafeIOError(
                "ERR_APPEND_OPEN_FAILED",
                f"cannot open {leaf} for append: {exc.strerror}",
            ) from exc
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            raise SafeIOError("ERR_APPEND_NOT_REGULAR", f"append target {leaf} is not a regular file")
        os.fchmod(fd, mode)
        view = memoryview(line_bytes)
        written = 0
        while written < len(view):
            n = os.write(fd, view[written:])
            if n <= 0:
                raise SafeIOError("ERR_SHORT_WRITE", "zero bytes appended")
            written += n
        os.fsync(fd)
        os.close(fd)
        fd = -1
        if not existed:
            os.fsync(dir_fd)
    except SafeIOError:
        raise
    except OSError as exc:
        raise SafeIOError("ERR_APPEND_IO", f"failed appending to {leaf}: {exc.strerror}") from exc
    finally:
        if fd >= 0:
            os.close(fd)
        os.close(dir_fd)


def _remove_regular_file_nofollow(path: Path) -> bool:
    """Safely remove a regular file without following symlinks on parent or leaf (P2-5)."""
    leaf = path.name
    if not leaf or leaf in (".", ".."):
        raise SafeIOError("ERR_INVALID_LEAF", f"invalid leaf name {leaf!r}")
    if not path.parent.exists():
        return False
    dir_fd = _open_dir_nofollow(path.parent)
    try:
        try:
            st = os.lstat(leaf, dir_fd=dir_fd)
        except FileNotFoundError:
            return False
        if not stat.S_ISREG(st.st_mode):
            raise SafeIOError("ERR_UNLINK_NOT_REGULAR", f"refusing to unlink non-regular file {leaf}")
        os.unlink(leaf, dir_fd=dir_fd)
        os.fsync(dir_fd)
        return True
    except SafeIOError:
        raise
    except OSError as exc:
        raise SafeIOError("ERR_UNLINK_FAILED", f"cannot unlink {leaf}: {exc.strerror}") from exc
    finally:
        os.close(dir_fd)


@contextmanager
def acquire_output_dir_lock(output_dir: Path, lock_name: str = LOCK_FILENAME) -> Iterator[Path]:
    """Acquire an exclusive non-blocking fcntl.flock lockfile safely without following symlinks."""
    if not lock_name or "/" in lock_name or lock_name in (".", ".."):
        raise SafeIOError("ERR_INVALID_LOCK_NAME", f"invalid lock filename {lock_name!r}")
    dir_fd = _ensure_dirs_nofollow(output_dir)
    flags = os.O_RDWR | os.O_CREAT | os.O_CLOEXEC | os.O_NOFOLLOW
    fd = -1
    try:
        try:
            fd = os.open(lock_name, flags, 0o600, dir_fd=dir_fd)
        except OSError as exc:
            raise SafeIOError(
                "ERR_LOCK_OPEN_FAILED",
                f"cannot open lockfile {lock_name}: {exc.strerror}",
            ) from exc
    finally:
        os.close(dir_fd)
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            raise SafeIOError("ERR_LOCK_NOT_REGULAR", f"lockfile {lock_name} is not a regular file")
        os.fchmod(fd, 0o600)
        try:
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except OSError as exc:
            if exc.errno in (errno.EAGAIN, errno.EWOULDBLOCK, errno.EACCES):
                raise StateResumeError(
                    "ERR_LOCK_CONTENTION",
                    f"another process already holds exclusive lock {lock_name}; aborting to prevent double-spend",
                ) from None
            raise SafeIOError("ERR_LOCK_FAILED", f"flock failed on {lock_name}: {exc.strerror}") from exc
        try:
            os.ftruncate(fd, 0)
            os.lseek(fd, 0, os.SEEK_SET)
            os.write(fd, f"pid={os.getpid()}\n".encode("ascii"))
            os.fsync(fd)
        except OSError:
            pass
        yield output_dir / lock_name
    finally:
        try:
            fcntl.flock(fd, fcntl.LOCK_UN)
        except OSError:
            pass
        os.close(fd)


def load_json_strict(path: Path) -> Any:
    raw = read_regular_file_bytes(path)
    if b"\r" in raw:
        raise SafeIOError("ERR_CRLF", f"{path.name} contains CR byte")
    try:
        text = raw.decode("utf-8", errors="strict")
    except UnicodeDecodeError as exc:
        raise SafeIOError("ERR_FILE_NON_UTF8", f"{path.name} is not valid UTF-8") from exc
    return parse_json_strict_text(text)


def save_json_pretty_lf(path: Path, obj: Any, *, mode: int = 0o644) -> None:
    text = json.dumps(obj, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n"
    write_lf_file_atomic(path, text.encode("utf-8"), mode=mode)


# ---------------------------------------------------------------------------
# Secret-Safe Credential Loader & Global Secret Redactor
# ---------------------------------------------------------------------------

_SECRET_PATTERN_LLM = re.compile(r"LLM\|[^\s\"'<>\\,;{}\[\]]+")
_SECRET_PATTERN_BEARER = re.compile(r"(?i)Bearer\s+[^\s\"'<>\\,;{}\[\]]+")


def redact_secrets(text: str, active_secret: str | None = None) -> str:
    """Remove any active credential, Meta LLM| token, or Bearer header from logs/errors."""
    out = text
    if active_secret:
        out = out.replace(active_secret, "[REDACTED_SECRET]")
    out = _SECRET_PATTERN_LLM.sub("[REDACTED_SECRET]", out)
    out = _SECRET_PATTERN_BEARER.sub("Bearer [REDACTED_SECRET]", out)
    return out


def _redact_json_values(obj: Any, active_secret: str | None = None) -> Any:
    """Iteratively redact secrets from strings inside JSON-like response objects (zero recursion limit)."""
    if isinstance(obj, str):
        return redact_secrets(obj, active_secret)
    if not isinstance(obj, (list, dict)):
        return obj

    stack: list[tuple[Any, Any, Any]] = []
    root: Any
    if isinstance(obj, list):
        root = [None] * len(obj)
        for i in range(len(obj) - 1, -1, -1):
            stack.append((root, i, obj[i]))
    else:
        root = {}
        root_items = list(obj.items())
        for k, _v in root_items:
            root[redact_secrets(str(k), active_secret)] = None
        for k, v in reversed(root_items):
            stack.append((root, redact_secrets(str(k), active_secret), v))

    while stack:
        parent, slot, val = stack.pop()
        if isinstance(val, str):
            parent[slot] = redact_secrets(val, active_secret)
        elif isinstance(val, list):
            new_list: list[Any] = [None] * len(val)
            parent[slot] = new_list
            for i in range(len(val) - 1, -1, -1):
                stack.append((new_list, i, val[i]))
        elif isinstance(val, dict):
            new_dict: dict[str, Any] = {}
            parent[slot] = new_dict
            d_items = list(val.items())
            for k, _v in d_items:
                new_dict[redact_secrets(str(k), active_secret)] = None
            for k, v in reversed(d_items):
                stack.append((new_dict, redact_secrets(str(k), active_secret), v))
        else:
            parent[slot] = val
    return root


def stat_meta_key_only(key_path: Path) -> dict[str, Any]:
    """Metadata-only `os.lstat` verification for `--dry-run` (NEVER reads secret bytes)."""
    leaf = key_path.name
    require(bool(leaf) and leaf not in (".", ".."), "ERR_INVALID_LEAF", "invalid key leaf", SafeIOError)
    dir_fd = _open_dir_nofollow(key_path.parent)
    try:
        try:
            st = os.lstat(leaf, dir_fd=dir_fd)
        except OSError as exc:
            raise SecurityGuardError(
                "ERR_KEY_MISSING",
                f"credential file unavailable: {exc.strerror}",
            ) from exc
    finally:
        os.close(dir_fd)
    require(
        stat.S_ISREG(st.st_mode),
        "ERR_KEY_NOT_REGULAR",
        "credential file must be a regular file (symlinks disallowed)",
        SecurityGuardError,
    )
    perm = stat.S_IMODE(st.st_mode)
    require(
        perm == 0o600,
        "ERR_KEY_PERMISSIONS",
        f"credential file must have mode 0600, got {oct(perm)}",
        SecurityGuardError,
    )
    require(
        st.st_size > 0,
        "ERR_KEY_EMPTY",
        "credential file is empty",
        SecurityGuardError,
    )
    return {
        "exists_regular": True,
        "mode_octal": f"{perm:04o}",
        "non_empty": True,
        "symlink_free_ancestors": True,
    }


# Foreign-provider credential prefixes explicitly rejected by Meta key loader.
_FOREIGN_KEY_PREFIXES: tuple[str, ...] = (
    "sk-" + "ant-",
    "hf_",
    "ghp_",
    "github_pat_",
    "AIza",
    "AKIA",
)


def validate_meta_key_format(candidate: str, *, require_llm_prefix: bool = False) -> str:
    """Validate Meta API key format without echoing any character of the secret."""
    require(bool(candidate), "ERR_KEY_EMPTY", "credential file contained no token", SecurityGuardError)
    require(
        16 <= len(candidate) <= 512 and all(33 <= ord(ch) <= 126 for ch in candidate),
        "ERR_KEY_FORMAT",
        "credential token failed printable-ASCII length/format check",
        SecurityGuardError,
    )
    for bad_prefix in _FOREIGN_KEY_PREFIXES:
        require(
            not candidate.startswith(bad_prefix),
            "ERR_KEY_FOREIGN_PREFIX",
            "credential token matches a non-Meta provider prefix",
            SecurityGuardError,
        )
    if require_llm_prefix:
        require(
            candidate.startswith(META_KEY_PREFIX),
            "ERR_KEY_PREFIX",
            "credential token missing required Meta prefix",
            SecurityGuardError,
        )
    return candidate


# Explicit allowlist of env-var prefixes stripped by load_meta_api_key (P1-7).
# Never splits arbitrary '=' characters inside base64 or opaque API tokens.
_ALLOWED_KEY_ENV_NAMES: frozenset[str] = frozenset(
    {
        "META_API_KEY",
        "META_LLM_API_KEY",
        "LLAMA_API_KEY",
        "API_KEY",
    }
)
_KEY_ENV_ASSIGN_RE = re.compile(r"^(?:export\s+)?([A-Z][A-Z0-9_]*)\s*=(.*)$")


def load_meta_api_key(key_path: Path, *, require_llm_prefix: bool = False) -> str:
    """Read Meta API token strictly in-memory; NEVER echoes any key character."""
    raw = read_regular_file_bytes(key_path, max_bytes=4096, require_mode_0600=True)
    try:
        text = raw.decode("utf-8-sig")
    except UnicodeDecodeError as exc:
        raise SecurityGuardError(
            "ERR_KEY_ENCODING",
            "credential file is not valid UTF-8",
        ) from exc
    candidate = ""
    for line in text.splitlines():
        stripped = line.strip()
        if not stripped or stripped.startswith("#"):
            continue
        m_env = _KEY_ENV_ASSIGN_RE.match(stripped)
        if m_env and m_env.group(1) in _ALLOWED_KEY_ENV_NAMES:
            val = stripped.split("=", 1)[1].strip()
            if len(val) >= 2 and val[0] == val[-1] and val[0] in ('"', "'"):
                val = val[1:-1].strip()
            stripped = val
        if stripped:
            candidate = stripped
            break
    return validate_meta_key_format(candidate, require_llm_prefix=require_llm_prefix)


# ---------------------------------------------------------------------------
# Fail-Closed URL Validator & HTTPS-Only Zero-Redirect Meta Client
# ---------------------------------------------------------------------------


def validate_meta_api_url(url: str) -> str:
    """Fail-closed validation ensuring requests go ONLY to https://api.meta.ai/v1/..."""
    require(
        isinstance(url, str) and bool(url) and not any(ch.isspace() or ord(ch) < 32 for ch in url),
        "ERR_URL_FORMAT",
        "API URL must be a non-empty string without whitespace or control chars",
        SecurityGuardError,
    )
    parsed = urllib.parse.urlsplit(url)
    require(
        parsed.scheme.lower() == "https",
        "ERR_URL_SCHEME",
        f"only https:// is permitted, got scheme {parsed.scheme!r}",
        SecurityGuardError,
    )
    require(
        parsed.username is None and parsed.password is None,
        "ERR_URL_USERINFO",
        "URL userinfo is forbidden",
        SecurityGuardError,
    )
    host = (parsed.hostname or "").lower()
    require(
        host == ALLOWED_HOST,
        "ERR_URL_HOST",
        f"disallowed API host {host!r}; only {ALLOWED_HOST!r} is permitted",
        SecurityGuardError,
    )
    try:
        port = parsed.port
    except ValueError as exc:
        raise SecurityGuardError("ERR_URL_PORT", "malformed URL port") from exc
    require(
        port in (None, 443),
        "ERR_URL_PORT",
        f"disallowed port {port!r}; only default 443 is permitted",
        SecurityGuardError,
    )
    path = parsed.path
    low_path = path.lower()
    require(
        path.startswith(ALLOWED_PATH_PREFIX),
        "ERR_URL_PATH_PREFIX",
        f"path must start with {ALLOWED_PATH_PREFIX!r}",
        SecurityGuardError,
    )
    require(
        ".." not in path
        and "//" not in path
        and "\\" not in path
        and "%2e" not in low_path
        and "%2f" not in low_path
        and "%5c" not in low_path,
        "ERR_URL_PATH_TRAVERSAL",
        "path traversal or encoded separator rejected",
        SecurityGuardError,
    )
    require(
        not parsed.fragment,
        "ERR_URL_FRAGMENT",
        "URL fragment disallowed",
        SecurityGuardError,
    )
    return url


def _validate_loopback_test_url(url: str) -> str:
    """Strictly isolated test-only URL validator permitting ONLY http://127.0.0.1:<port>/v1/..."""
    require(
        isinstance(url, str) and bool(url) and not any(ch.isspace() or ord(ch) < 32 for ch in url),
        "ERR_URL_FORMAT",
        "test API URL must be a non-empty string without whitespace or control chars",
        SecurityGuardError,
    )
    parsed = urllib.parse.urlsplit(url)
    require(
        parsed.scheme.lower() == "http",
        "ERR_URL_SCHEME",
        f"loopback test URL must use http://, got scheme {parsed.scheme!r}",
        SecurityGuardError,
    )
    require(
        parsed.username is None and parsed.password is None,
        "ERR_URL_USERINFO",
        "URL userinfo is forbidden",
        SecurityGuardError,
    )
    host = (parsed.hostname or "").lower()
    require(
        host == "127.0.0.1",
        "ERR_URL_HOST",
        f"loopback test URL must bind strictly to 127.0.0.1, got {host!r}",
        SecurityGuardError,
    )
    try:
        port = parsed.port
    except ValueError as exc:
        raise SecurityGuardError("ERR_URL_PORT", "malformed URL port") from exc
    require(
        type(port) is int and 1024 <= port <= 65535,
        "ERR_URL_PORT",
        f"loopback test URL port {port!r} must be in [1024, 65535]",
        SecurityGuardError,
    )
    path = parsed.path
    low_path = path.lower()
    require(
        path.startswith(ALLOWED_PATH_PREFIX),
        "ERR_URL_PATH_PREFIX",
        f"path must start with {ALLOWED_PATH_PREFIX!r}",
        SecurityGuardError,
    )
    require(
        ".." not in path
        and "//" not in path
        and "\\" not in path
        and "%2e" not in low_path
        and "%2f" not in low_path
        and "%5c" not in low_path,
        "ERR_URL_PATH_TRAVERSAL",
        "path traversal or encoded separator rejected",
        SecurityGuardError,
    )
    require(
        not parsed.fragment,
        "ERR_URL_FRAGMENT",
        "URL fragment disallowed",
        SecurityGuardError,
    )
    return url


def _parse_retry_after_sec(raw_val: str | None) -> float | None:
    """Parse HTTP Retry-After header (delta-seconds or HTTP-date), clamped to [0, MAX_RETRY_AFTER_SEC]."""
    if not isinstance(raw_val, str):
        return None
    s = raw_val.strip()
    if not s or len(s) > 128:
        return None
    try:
        val = float(s)
        if math.isfinite(val) and val >= 0.0:
            return min(MAX_RETRY_AFTER_SEC, val)
    except ValueError:
        pass
    try:
        dt = email.utils.parsedate_to_datetime(s)
        if dt.tzinfo is None:
            dt = dt.replace(tzinfo=timezone.utc)
        delta = (dt - datetime.now(timezone.utc)).total_seconds()
        if math.isfinite(delta):
            return min(MAX_RETRY_AFTER_SEC, max(0.0, delta))
    except (TypeError, ValueError, OverflowError):
        return None
    return None


class NoRedirectHandler(urllib.request.HTTPRedirectHandler):
    """Fail-closed redirect blocker preventing Bearer header leakage to other hosts."""

    def redirect_request(  # type: ignore[override]
        self,
        req: urllib.request.Request,
        fp: Any,
        code: int,
        msg: str,
        headers: Any,
        newurl: str,
    ) -> None:
        raise SecurityGuardError(
            "ERR_HTTP_REDIRECT_BLOCKED",
            f"HTTP {code} redirect blocked fail-closed (never forward Bearer auth)",
        )


def build_multipart_batch_upload(filename: str, payload_bytes: bytes) -> tuple[bytes, str]:
    """Deterministic RFC 2046 multipart/form-data body for POST /v1/files (purpose=batch)."""
    require(
        bool(re.fullmatch(r"[A-Za-z0-9._-]{1,128}", filename)),
        "ERR_UPLOAD_FILENAME",
        f"unsafe upload filename {filename!r}",
        SecurityGuardError,
    )
    digest_tag = sha256_bytes(payload_bytes)[:24]
    boundary = f"----AletheiaMetaWave2Boundary{digest_tag}"
    parts = [
        f"--{boundary}\r\n".encode("ascii"),
        b'Content-Disposition: form-data; name="purpose"\r\n\r\n',
        b"batch\r\n",
        f"--{boundary}\r\n".encode("ascii"),
        (
            f'Content-Disposition: form-data; name="file"; filename="{filename}"\r\n'
            "Content-Type: application/jsonl\r\n\r\n"
        ).encode("ascii"),
        payload_bytes,
        b"\r\n",
        f"--{boundary}--\r\n".encode("ascii"),
    ]
    return b"".join(parts), f"multipart/form-data; boundary={boundary}"


@dataclass(frozen=True)
class HTTPResponseData:
    status: int
    body: bytes
    safe_headers: dict[str, str]


TransportFn = Callable[[str, str, dict[str, str], bytes | None, int], HTTPResponseData]


class MetaBatchHTTPClient:
    """HTTPS-only, zero-redirect, proxy-free, secret-redacting client for https://api.meta.ai/v1."""

    def __init__(
        self,
        api_key: str,
        *,
        base_url: str = BASE_API_URL,
        timeout_sec: int = 60,
        transport: TransportFn | None = None,
        max_response_bytes: int = MAX_HTTP_RESPONSE_BYTES,
        max_get_retries: int = 3,
        backoff_base_sec: float = 1.0,
        allow_insecure_loopback_for_tests: bool = False,
    ) -> None:
        require(
            type(allow_insecure_loopback_for_tests) is bool,
            "ERR_BOOL_ARG",
            "allow_insecure_loopback_for_tests must be bool",
            SecurityGuardError,
        )
        self._allow_insecure_loopback_for_tests = allow_insecure_loopback_for_tests
        self._api_key = validate_meta_key_format(api_key, require_llm_prefix=False)
        self._base_url = base_url.rstrip("/")
        self._validate_url(f"{self._base_url}/models")
        self._timeout_sec = require_exact_int(timeout_sec, "timeout_sec")
        require(1 <= self._timeout_sec <= 600, "ERR_TIMEOUT_RANGE", "timeout out of [1, 600]")
        self._max_response_bytes = require_exact_int(max_response_bytes, "max_response_bytes")
        require(
            1024 <= self._max_response_bytes <= 512 * 1024 * 1024,
            "ERR_MAX_RESP_BYTES",
            "max_response_bytes out of [1024, 512 MiB]",
        )
        self._max_get_retries = require_exact_int(max_get_retries, "max_get_retries")
        require(0 <= self._max_get_retries <= 8, "ERR_RETRY_RANGE", "max_get_retries out of [0, 8]")
        require(
            isinstance(backoff_base_sec, (int, float))
            and not isinstance(backoff_base_sec, bool)
            and math.isfinite(float(backoff_base_sec))
            and 0.0 <= float(backoff_base_sec) <= 30.0,
            "ERR_BACKOFF_RANGE",
            "backoff_base_sec out of [0.0, 30.0]",
        )
        self._backoff_base_sec = float(backoff_base_sec)
        self._transport = transport
        self._ssl_context = ssl.create_default_context()
        # Disable environment proxies (HTTPS_PROXY/HTTP_PROXY) so Bearer tokens cannot be intercepted (P2-11).
        self._opener = self._make_opener()

    def _make_opener(self) -> urllib.request.OpenerDirector:
        if self._allow_insecure_loopback_for_tests:
            return urllib.request.build_opener(
                urllib.request.ProxyHandler({}),
                NoRedirectHandler(),
                urllib.request.HTTPHandler(),
            )
        return urllib.request.build_opener(
            urllib.request.ProxyHandler({}),
            NoRedirectHandler(),
            urllib.request.HTTPSHandler(context=self._ssl_context),
        )

    def _validate_url(self, url: str) -> str:
        if self._allow_insecure_loopback_for_tests:
            return _validate_loopback_test_url(url)
        return validate_meta_api_url(url)

    def _build_url(self, rel_path: str) -> str:
        require(
            isinstance(rel_path, str) and rel_path.startswith("/"),
            "ERR_REL_PATH",
            "relative API path must start with '/'",
            SecurityGuardError,
        )
        full = f"{self._base_url}{rel_path}"
        return self._validate_url(full)

    def _sleep_backoff(self, attempt: int, retry_after_raw: str | None = None) -> None:
        delay = min(8.0, self._backoff_base_sec * (2**attempt)) if self._backoff_base_sec > 0.0 else 0.0
        if retry_after_raw is not None:
            ra_sec = _parse_retry_after_sec(retry_after_raw)
            if ra_sec is not None:
                delay = min(MAX_RETRY_AFTER_SEC, max(delay, ra_sec))
        if delay > 0.0:
            time.sleep(delay)

    def _request(
        self,
        method: str,
        rel_path: str,
        *,
        body: bytes | None = None,
        content_type: str | None = None,
        extra_headers: Mapping[str, str] | None = None,
    ) -> HTTPResponseData:
        url = self._build_url(rel_path)
        headers: dict[str, str] = {
            "Authorization": f"Bearer {self._api_key}",
            "Accept": "application/json",
            "User-Agent": "aletheia-meta-wave2-synth/1.0",
        }
        if content_type is not None:
            headers["Content-Type"] = content_type
        if extra_headers:
            for hk, hv in extra_headers.items():
                require(
                    isinstance(hk, str)
                    and isinstance(hv, str)
                    and "\r" not in hk
                    and "\n" not in hk
                    and "\r" not in hv
                    and "\n" not in hv
                    and hk.lower() != "authorization",
                    "ERR_EXTRA_HEADER",
                    "unsafe extra HTTP header",
                    SecurityGuardError,
                )
                headers[hk] = hv

        # Strictly idempotent GET-only retry budget on 429/5xx (NEVER auto-retry POST!).
        max_attempts = (1 + self._max_get_retries) if method == "GET" else 1

        for attempt in range(max_attempts):
            if self._transport is not None:
                try:
                    resp_data = self._transport(method, url, headers, body, self._timeout_sec)
                except Wave2Error:
                    raise
                except Exception as exc:
                    safe_msg = redact_secrets(str(exc), self._api_key)
                    raise Wave2Error("ERR_HTTP_TRANSPORT", safe_msg) from None
                if len(resp_data.body) > self._max_response_bytes:
                    raise SafeIOError(
                        "ERR_HTTP_RESPONSE_TOO_LARGE",
                        f"response on {method} {rel_path} exceeded {self._max_response_bytes} bytes",
                    )
                if (
                    method == "GET"
                    and (resp_data.status == 429 or 500 <= resp_data.status <= 599)
                    and attempt + 1 < max_attempts
                ):
                    ra_hdr = None
                    for hk, hv in resp_data.safe_headers.items():
                        if hk.lower() == "retry-after":
                            ra_hdr = hv
                            break
                    self._sleep_backoff(attempt, ra_hdr)
                    continue
                return resp_data

            req = urllib.request.Request(url=url, data=body, headers=headers, method=method)
            try:
                with self._opener.open(req, timeout=self._timeout_sec) as resp:
                    raw = resp.read(self._max_response_bytes + 1)
                    if len(raw) > self._max_response_bytes:
                        raise SafeIOError(
                            "ERR_HTTP_RESPONSE_TOO_LARGE",
                            f"response on {method} {rel_path} exceeded {self._max_response_bytes} bytes",
                        )
                    safe_hdrs = {
                        k.lower(): redact_secrets(str(resp.headers.get(k, "")), self._api_key)
                        for k in SAFE_RESPONSE_HEADERS
                        if resp.headers.get(k) is not None
                    }
                    return HTTPResponseData(status=int(resp.status), body=raw, safe_headers=safe_hdrs)
            except (SecurityGuardError, SafeIOError):
                raise
            except urllib.error.HTTPError as exc:
                ra_hdr = exc.headers.get("Retry-After") if exc.headers is not None else None
                if (
                    method == "GET"
                    and (exc.code == 429 or 500 <= exc.code <= 599)
                    and attempt + 1 < max_attempts
                ):
                    try:
                        exc.close()
                    except Exception:
                        pass
                    self._sleep_backoff(attempt, ra_hdr)
                    continue
                err_body = ""
                try:
                    err_body = exc.read(4096).decode("utf-8", errors="replace")
                except Exception:
                    err_body = ""
                try:
                    exc.close()
                except Exception:
                    pass
                safe_detail = redact_secrets(
                    f"HTTP {exc.code} on {method} {rel_path}: {err_body}",
                    self._api_key,
                )
                raise Wave2Error("ERR_META_HTTP", safe_detail) from None
            except (urllib.error.URLError, http.client.HTTPException, TimeoutError, OSError, ValueError) as exc:
                if method == "GET" and attempt + 1 < max_attempts:
                    self._sleep_backoff(attempt)
                    continue
                safe_detail = redact_secrets(
                    f"network error on {method} {rel_path}: {type(exc).__name__}: {exc}",
                    self._api_key,
                )
                raise Wave2Error("ERR_META_NETWORK", safe_detail) from None

        raise Wave2Error("ERR_META_RETRY_EXHAUSTED", f"exhausted GET retries on {rel_path}")

    def _request_json(
        self,
        method: str,
        rel_path: str,
        *,
        body: bytes | None = None,
        content_type: str | None = None,
        extra_headers: Mapping[str, str] | None = None,
    ) -> tuple[dict[str, Any], dict[str, str]]:
        resp = self._request(
            method,
            rel_path,
            body=body,
            content_type=content_type,
            extra_headers=extra_headers,
        )
        require(
            200 <= resp.status < 300,
            "ERR_META_STATUS",
            redact_secrets(f"unexpected HTTP {resp.status} on {method} {rel_path}", self._api_key),
        )
        try:
            decoded = resp.body.decode("utf-8", errors="strict").replace("\r\n", "\n")
        except UnicodeDecodeError as exc:
            raise SafeIOError(
                "ERR_HTTP_NON_UTF8",
                f"non-UTF-8 JSON response on {method} {rel_path}",
            ) from exc
        parsed = parse_json_strict_text(decoded)
        require(
            isinstance(parsed, dict),
            "ERR_META_JSON_OBJ",
            f"expected JSON object from {method} {rel_path}",
            SchemaValidationError,
        )
        return parsed, resp.safe_headers

    def probe_readonly(self) -> dict[str, Any]:
        """Strictly $0.00 read-only GET capability & state probe (0 POST calls)."""
        status_obj, status_hdrs = self._request_json("GET", "/status")
        models_obj, models_hdrs = self._request_json("GET", "/models")
        batches_obj, batches_hdrs = self._request_json("GET", "/batches")
        files_obj, files_hdrs = self._request_json("GET", "/files")
        model_ids = sorted(
            redact_secrets(str(m.get("id", "")), self._api_key)
            for m in models_obj.get("data", [])
            if isinstance(m, dict) and m.get("id")
        )
        batch_rows = batches_obj.get("data", [])
        file_rows = files_obj.get("data", [])
        return {
            "spend_usd": "0.000000",
            "status_endpoint": _redact_json_values(status_obj, self._api_key),
            "live_model_count": len(model_ids),
            "live_model_ids": model_ids,
            "required_models_present": all(m in model_ids for m in MODEL_PRICING_USD_PER_1M),
            "active_batches_count": len(batch_rows) if isinstance(batch_rows, list) else -1,
            "uploaded_files_count": len(file_rows) if isinstance(file_rows, list) else -1,
            "safe_headers": {
                "status": status_hdrs,
                "models": models_hdrs,
                "batches": batches_hdrs,
                "files": files_hdrs,
            },
        }

    def list_batches(self, *, limit: int = 100, max_pages: int = 50) -> list[dict[str, Any]]:
        """Paginated GET /v1/batches used to reconcile remote jobs BEFORE any POST /v1/batches."""
        lim = require_exact_int(limit, "limit")
        require(1 <= lim <= 100, "ERR_LIST_LIMIT", "list_batches limit out of [1, 100]")
        pages = require_exact_int(max_pages, "max_pages")
        require(1 <= pages <= 200, "ERR_LIST_PAGES", "list_batches max_pages out of [1, 200]")
        all_rows: list[dict[str, Any]] = []
        seen_ids: set[str] = set()
        seen_cursors: set[str] = set()
        after: str | None = None
        for _ in range(pages):
            rel = f"/batches?limit={lim}"
            if after is not None:
                require(
                    bool(re.fullmatch(r"[A-Za-z0-9._-]{1,128}", after)),
                    "ERR_INVALID_CURSOR",
                    "unsafe pagination cursor in GET /v1/batches",
                    SecurityGuardError,
                )
                rel = f"{rel}&after={after}"
            obj, _ = self._request_json("GET", rel)
            rows = obj.get("data")
            require(
                isinstance(rows, list),
                "ERR_LIST_BATCHES_SCHEMA",
                "GET /v1/batches response missing list 'data'",
                SchemaValidationError,
            )
            page_last_id: str | None = None
            for item in rows:
                if isinstance(item, dict):
                    bid = item.get("id")
                    if isinstance(bid, str) and bid:
                        page_last_id = bid
                        if bid not in seen_ids:
                            seen_ids.add(bid)
                            all_rows.append(item)
            require(
                "has_more" in obj and isinstance(obj.get("has_more"), bool),
                "ERR_LIST_BATCHES_SCHEMA",
                "GET /v1/batches response must include boolean 'has_more'",
                SchemaValidationError,
            )
            raw_has_more = obj["has_more"]
            if not raw_has_more:
                return all_rows
            raw_last = obj.get("last_id")
            next_cursor = raw_last.strip() if isinstance(raw_last, str) and raw_last.strip() else page_last_id
            if not next_cursor or next_cursor == after or next_cursor in seen_cursors:
                raise StateResumeError(
                    "ERR_LIST_BATCHES_TRUNCATED",
                    "GET /v1/batches returned has_more=True with missing or repeating cursor; refusing blind POST",
                )
            seen_cursors.add(next_cursor)
            after = next_cursor
        raise StateResumeError(
            "ERR_LIST_BATCHES_TRUNCATED",
            f"GET /v1/batches exceeded {pages} pages; refusing blind POST without full reconciliation",
        )

    def upload_batch_file(self, filename: str, payload_bytes: bytes) -> tuple[str, dict[str, Any]]:
        body, ctype = build_multipart_batch_upload(filename, payload_bytes)
        obj, hdrs = self._request_json("POST", "/files", body=body, content_type=ctype)
        file_id = obj.get("id")
        require(
            isinstance(file_id, str) and bool(file_id.strip()),
            "ERR_UPLOAD_NO_ID",
            "POST /v1/files response missing file id",
            SchemaValidationError,
        )
        return file_id, {"response": obj, "safe_headers": hdrs}

    def create_batch(
        self,
        *,
        input_file_id: str,
        metadata: dict[str, str],
        endpoint: str = "/v1/chat/completions",
        completion_window: str = "24h",
        idempotency_key: str | None = None,
    ) -> tuple[str, dict[str, Any]]:
        require(
            endpoint == "/v1/chat/completions",
            "ERR_BATCH_ENDPOINT",
            f"unsupported batch endpoint {endpoint!r}",
            SchemaValidationError,
        )
        payload = canonical_json_bytes(
            {
                "input_file_id": input_file_id,
                "endpoint": endpoint,
                "completion_window": completion_window,
                "metadata": metadata,
            }
        )
        extra_hdrs: dict[str, str] | None = None
        if idempotency_key is not None:
            require(
                bool(re.fullmatch(r"[A-Za-z0-9._:-]{16,128}", idempotency_key)),
                "ERR_IDEMPOTENCY_KEY",
                "invalid idempotency_key format",
                SecurityGuardError,
            )
            extra_hdrs = {"Idempotency-Key": idempotency_key}
        obj, hdrs = self._request_json(
            "POST",
            "/batches",
            body=payload,
            content_type="application/json",
            extra_headers=extra_hdrs,
        )
        batch_id = obj.get("id")
        require(
            isinstance(batch_id, str) and bool(batch_id.strip()),
            "ERR_BATCH_NO_ID",
            "POST /v1/batches response missing batch id",
            SchemaValidationError,
        )
        return batch_id, {"response": obj, "safe_headers": hdrs}

    def get_batch(self, batch_id: str) -> tuple[dict[str, Any], dict[str, str]]:
        require(
            bool(re.fullmatch(r"[A-Za-z0-9._-]{1,128}", batch_id)),
            "ERR_INVALID_BATCH_ID",
            f"unsafe batch_id {batch_id!r}",
            SecurityGuardError,
        )
        return self._request_json("GET", f"/batches/{batch_id}")

    def download_file_content(self, file_id: str) -> bytes:
        require(
            bool(re.fullmatch(r"[A-Za-z0-9._-]{1,128}", file_id)),
            "ERR_INVALID_FILE_ID",
            f"unsafe file_id {file_id!r}",
            SecurityGuardError,
        )
        resp = self._request("GET", f"/files/{file_id}/content")
        require(
            200 <= resp.status < 300,
            "ERR_DOWNLOAD_STATUS",
            f"HTTP {resp.status} downloading file content",
        )
        return resp.body

    def create_chat_completion(
        self,
        payload: Mapping[str, Any],
        *,
        max_retries: int = DEFAULT_CHAT_MAX_RETRIES,
        retry_backoff_base_sec: float | None = None,
        jitter_fn: Callable[[int], float] | None = None,
        sleep_fn: Callable[[float], None] | None = None,
    ) -> tuple[dict[str, Any], dict[str, str], int]:
        """POST /v1/chat/completions with bounded 429/5xx retry + Retry-After, 0 retry on 4xx."""
        require(
            isinstance(payload, Mapping),
            "ERR_CHAT_PAYLOAD",
            "chat completion payload must be a JSON object",
            SchemaValidationError,
        )
        model_val = payload.get("model")
        validate_model_allowed(model_val if isinstance(model_val, str) else "")
        require(
            payload.get("stream") in (None, False),
            "ERR_CHAT_STREAM_UNSUPPORTED",
            "streaming chat completions are unsupported (stream must be absent or false)",
            SchemaValidationError,
        )
        retries_cap = require_exact_int(max_retries, "max_retries")
        require(
            0 <= retries_cap <= MAX_CHAT_MAX_RETRIES,
            "ERR_CHAT_RETRY_RANGE",
            f"chat max_retries {retries_cap} outside [0, {MAX_CHAT_MAX_RETRIES}]",
            SchemaValidationError,
        )
        base_sec = self._backoff_base_sec if retry_backoff_base_sec is None else retry_backoff_base_sec
        require(
            isinstance(base_sec, (int, float))
            and not isinstance(base_sec, bool)
            and math.isfinite(float(base_sec))
            and 0.0 <= float(base_sec) <= 30.0,
            "ERR_BACKOFF_RANGE",
            "retry_backoff_base_sec out of [0.0, 30.0]",
        )
        base_sec_f = float(base_sec)
        sleeper = sleep_fn if sleep_fn is not None else time.sleep

        url = self._build_url("/chat/completions")
        body_bytes = canonical_json_bytes(dict(payload))
        headers: dict[str, str] = {
            "Authorization": f"Bearer {self._api_key}",
            "Content-Type": "application/json",
            "Accept": "application/json",
            "User-Agent": "aletheia-meta-wave2-synth/1.0",
        }

        def _compute_delay(attempt_idx: int, retry_after_raw: str | None) -> float:
            ra_sec = _parse_retry_after_sec(retry_after_raw)
            if base_sec_f > 0.0:
                exp_delay = min(30.0, base_sec_f * (2**attempt_idx))
                if jitter_fn is not None:
                    jit = max(0.0, min(exp_delay * 0.5, float(jitter_fn(attempt_idx))))
                else:
                    jit = random.SystemRandom().uniform(0.0, exp_delay * 0.25)
                delay = exp_delay + jit
            else:
                delay = 0.0
            if ra_sec is not None:
                delay = max(delay, ra_sec)
            return min(MAX_RETRY_AFTER_SEC, max(0.0, delay))

        retries_used = 0
        saw_ambiguous_5xx = False
        for attempt in range(retries_cap + 1):
            if self._transport is not None:
                try:
                    resp_data = self._transport("POST", url, headers, body_bytes, self._timeout_sec)
                except Wave2Error:
                    raise
                except Exception as exc:
                    safe_msg = redact_secrets(f"transport error on POST /chat/completions: {exc}", self._api_key)
                    raise ChatAmbiguousBillingError("ERR_CHAT_NETWORK_AMBIGUOUS", safe_msg) from None
                status_code = int(resp_data.status)
                if len(resp_data.body) > self._max_response_bytes:
                    raise ChatAmbiguousBillingError(
                        "ERR_HTTP_RESPONSE_TOO_LARGE",
                        f"response on POST /chat/completions exceeded {self._max_response_bytes} bytes",
                    )
                if 200 <= status_code < 300:
                    try:
                        decoded = resp_data.body.decode("utf-8", errors="strict").replace("\r\n", "\n")
                    except UnicodeDecodeError:
                        raise ChatAmbiguousBillingError(
                            "ERR_CHAT_RESPONSE_NON_UTF8",
                            "non-UTF-8 JSON response on POST /chat/completions",
                        ) from None
                    try:
                        parsed = parse_json_strict_text(decoded)
                    except SafeIOError as exc:
                        raise ChatAmbiguousBillingError(
                            "ERR_CHAT_RESPONSE_BAD_JSON",
                            redact_secrets(f"malformed 200 JSON on POST /chat/completions: {exc}", self._api_key),
                        ) from None
                    if not isinstance(parsed, dict):
                        raise ChatAmbiguousBillingError(
                            "ERR_CHAT_RESPONSE_NOT_OBJ",
                            "expected JSON object from POST /chat/completions",
                        )
                    safe_hdrs = {
                        k.lower(): redact_secrets(str(v), self._api_key)
                        for k, v in resp_data.safe_headers.items()
                        if k.lower() in SAFE_RESPONSE_HEADERS
                    }
                    return parsed, safe_hdrs, retries_used
                if status_code in RETRYABLE_CHAT_HTTP_CODES:
                    if status_code in AMBIGUOUS_CHAT_HTTP_5XX_CODES:
                        saw_ambiguous_5xx = True
                    if attempt < retries_cap:
                        retries_used += 1
                        ra_hdr = None
                        for hk, hv in resp_data.safe_headers.items():
                            if hk.lower() == "retry-after":
                                ra_hdr = hv
                                break
                        delay = _compute_delay(attempt, ra_hdr)
                        if delay > 0.0:
                            sleeper(delay)
                        continue
                    err_snip = resp_data.body[:4096].decode("utf-8", errors="replace")
                    if status_code in AMBIGUOUS_CHAT_HTTP_5XX_CODES or saw_ambiguous_5xx:
                        raise ChatAmbiguousBillingError(
                            "ERR_CHAT_RETRY_EXHAUSTED_AMBIGUOUS",
                            redact_secrets(
                                f"HTTP {status_code} on POST /chat/completions after {retries_used} retries (ambiguous billing): {err_snip}",
                                self._api_key,
                            ),
                        )
                    raise Wave2Error(
                        "ERR_CHAT_RETRY_EXHAUSTED",
                        redact_secrets(
                            f"HTTP {status_code} on POST /chat/completions after {retries_used} retries: {err_snip}",
                            self._api_key,
                        ),
                    )
                err_snip = resp_data.body[:4096].decode("utf-8", errors="replace")
                if (500 <= status_code <= 599) or (status_code in AMBIGUOUS_CHAT_HTTP_EXTRA_CODES) or saw_ambiguous_5xx:
                    raise ChatAmbiguousBillingError(
                        f"ERR_META_HTTP_{status_code}_AMBIGUOUS",
                        redact_secrets(
                            f"HTTP {status_code} on POST /chat/completions (ambiguous billing): {err_snip}",
                            self._api_key,
                        ),
                    )
                raise Wave2Error(
                    f"ERR_META_HTTP_{status_code}",
                    redact_secrets(
                        f"HTTP {status_code} on POST /chat/completions: {err_snip}",
                        self._api_key,
                    ),
                )

            req = urllib.request.Request(url=url, data=body_bytes, headers=headers, method="POST")
            opener = self._make_opener()
            try:
                with opener.open(req, timeout=self._timeout_sec) as resp:
                    raw = resp.read(self._max_response_bytes + 1)
                    if len(raw) > self._max_response_bytes:
                        raise ChatAmbiguousBillingError(
                            "ERR_HTTP_RESPONSE_TOO_LARGE",
                            f"response on POST /chat/completions exceeded {self._max_response_bytes} bytes",
                        )
                    safe_hdrs = {
                        k.lower(): redact_secrets(str(resp.headers.get(k, "")), self._api_key)
                        for k in SAFE_RESPONSE_HEADERS
                        if resp.headers.get(k) is not None
                    }
                    try:
                        decoded = raw.decode("utf-8", errors="strict").replace("\r\n", "\n")
                    except UnicodeDecodeError:
                        raise ChatAmbiguousBillingError(
                            "ERR_CHAT_RESPONSE_NON_UTF8",
                            "non-UTF-8 JSON response on POST /chat/completions",
                        ) from None
                    try:
                        parsed = parse_json_strict_text(decoded)
                    except SafeIOError as exc:
                        raise ChatAmbiguousBillingError(
                            "ERR_CHAT_RESPONSE_BAD_JSON",
                            redact_secrets(f"malformed 200 JSON on POST /chat/completions: {exc}", self._api_key),
                        ) from None
                    if not isinstance(parsed, dict):
                        raise ChatAmbiguousBillingError(
                            "ERR_CHAT_RESPONSE_NOT_OBJ",
                            "expected JSON object from POST /chat/completions",
                        )
                    return parsed, safe_hdrs, retries_used
            except (SecurityGuardError, SafeIOError, ChatAmbiguousBillingError):
                raise
            except urllib.error.HTTPError as exc:
                status_code = int(exc.code)
                err_body = ""
                try:
                    err_body = exc.read(4096).decode("utf-8", errors="replace")
                except Exception:
                    err_body = ""
                ra_hdr = exc.headers.get("Retry-After") if exc.headers is not None else None
                try:
                    exc.close()
                except Exception:
                    pass
                if status_code in RETRYABLE_CHAT_HTTP_CODES:
                    if status_code in AMBIGUOUS_CHAT_HTTP_5XX_CODES:
                        saw_ambiguous_5xx = True
                    if attempt < retries_cap:
                        retries_used += 1
                        delay = _compute_delay(attempt, ra_hdr)
                        if delay > 0.0:
                            sleeper(delay)
                        continue
                    if status_code in AMBIGUOUS_CHAT_HTTP_5XX_CODES or saw_ambiguous_5xx:
                        raise ChatAmbiguousBillingError(
                            "ERR_CHAT_RETRY_EXHAUSTED_AMBIGUOUS",
                            redact_secrets(
                                f"HTTP {status_code} on POST /chat/completions after {retries_used} retries (ambiguous billing): {err_body}",
                                self._api_key,
                            ),
                        ) from None
                    raise Wave2Error(
                        "ERR_CHAT_RETRY_EXHAUSTED",
                        redact_secrets(
                            f"HTTP {status_code} on POST /chat/completions after {retries_used} retries: {err_body}",
                            self._api_key,
                        ),
                    ) from None
                if (500 <= status_code <= 599) or (status_code in AMBIGUOUS_CHAT_HTTP_EXTRA_CODES) or saw_ambiguous_5xx:
                    raise ChatAmbiguousBillingError(
                        f"ERR_META_HTTP_{status_code}_AMBIGUOUS",
                        redact_secrets(
                            f"HTTP {status_code} on POST /chat/completions (ambiguous billing): {err_body}",
                            self._api_key,
                        ),
                    ) from None
                # Immediate fail-closed (0 retries!) on 400/401/403/404 and any other non-retryable 4xx status.
                raise Wave2Error(
                    f"ERR_META_HTTP_{status_code}",
                    redact_secrets(
                        f"HTTP {status_code} on POST /chat/completions: {err_body}",
                        self._api_key,
                    ),
                ) from None
            except (urllib.error.URLError, http.client.HTTPException, TimeoutError, OSError, ValueError) as exc:
                safe_detail = redact_secrets(
                    f"network error on POST /chat/completions: {type(exc).__name__}: {exc}",
                    self._api_key,
                )
                raise ChatAmbiguousBillingError("ERR_CHAT_NETWORK_AMBIGUOUS", safe_detail) from None

        if saw_ambiguous_5xx:
            raise ChatAmbiguousBillingError(
                "ERR_CHAT_RETRY_EXHAUSTED_AMBIGUOUS",
                "exhausted chat retries on /chat/completions after ambiguous 5xx response",
            )
        raise Wave2Error("ERR_CHAT_RETRY_EXHAUSTED", "exhausted chat retries on /chat/completions")


# ---------------------------------------------------------------------------
# Fail-Closed Worst-Case Token & Rational USD Cost Estimator
# ---------------------------------------------------------------------------


def validate_model_allowed(model: str) -> dict[str, Any]:
    require(
        isinstance(model, str) and bool(model),
        "ERR_MODEL_EMPTY",
        "model slug must be a non-empty string",
        SecurityGuardError,
    )
    require(
        "contributor" not in model.lower(),
        "ERR_CONTRIBUTOR_MODEL_BLOCKED",
        f"non-ZDR contributor model {model!r} is strictly prohibited",
        SecurityGuardError,
    )
    require(
        model in MODEL_PRICING_USD_PER_1M,
        "ERR_UNKNOWN_MODEL",
        f"model {model!r} is not in verified ZDR allowlist {sorted(MODEL_PRICING_USD_PER_1M)}",
        SecurityGuardError,
    )
    return MODEL_PRICING_USD_PER_1M[model]


def estimate_prompt_tokens_conservative(body: Mapping[str, Any]) -> int:
    """Strictly integer, conservative upper bound on prompt BPE token count.

    Empirically calibrated against all 13 live Phase-1 Meta API shards (5,604 rows
    in staged/state.json): 6,623,853 estimated vs 3,169,946 actual Meta BPE tokens
    (2.0896x aggregate upper bound; Track B Lean 1.9729x-1.9775x; Track A
    2.0901x-2.0983x; Track B STEM 2.3602x-2.3609x; 0/13 shards underestimated).
    Runtime execution also halts immediately (ERR_CHAT_WORST_CASE_EXCEEDED) if any
    live reconciled row cost ever exceeds its conservative worst-case estimate.
    """
    messages = body.get("messages")
    require(
        isinstance(messages, list) and len(messages) > 0,
        "ERR_EMPTY_MESSAGES",
        "chat completion request must include non-empty messages list",
        SchemaValidationError,
    )
    serialized = json.dumps(
        {
            "messages": messages,
            "response_format": body.get("response_format"),
        },
        sort_keys=True,
        separators=(",", ":"),
        ensure_ascii=False,
        allow_nan=False,
    )
    b_len = len(serialized.encode("utf-8"))
    w_cnt = len(serialized.split())
    # Conservative 2.5 bytes/token + 192 framing tokens (never underestimates real BPE)
    return max((2 * b_len + 4) // 5, w_cnt * 2) + 192


def estimate_request_worst_case_usd(req: Mapping[str, Any]) -> tuple[Fraction, int, int]:
    """Compute exact Fraction worst-case USD for one /v1/batches JSONL request line."""
    require(
        isinstance(req, Mapping),
        "ERR_REQ_TYPE",
        "batch request must be a JSON object",
        SchemaValidationError,
    )
    cid = req.get("custom_id")
    require(
        isinstance(cid, str) and bool(re.fullmatch(r"[A-Za-z0-9._:-]{4,128}", cid)),
        "ERR_CUSTOM_ID",
        f"invalid custom_id {cid!r}",
        SchemaValidationError,
    )
    require(
        req.get("method") == "POST",
        "ERR_REQ_METHOD",
        "batch line method must be POST",
        SchemaValidationError,
    )
    require(
        req.get("url") == "/v1/chat/completions",
        "ERR_REQ_URL",
        "batch line url must be /v1/chat/completions",
        SchemaValidationError,
    )
    body = req.get("body")
    require(
        isinstance(body, Mapping),
        "ERR_REQ_BODY",
        "batch line missing body object",
        SchemaValidationError,
    )
    model = body.get("model")
    pricing = validate_model_allowed(str(model) if isinstance(model, str) else "")
    effort = body.get("reasoning_effort")
    require(
        isinstance(effort, str) and effort in ALLOWED_REASONING_EFFORTS,
        "ERR_INVALID_REASONING_EFFORT",
        f"reasoning_effort {effort!r} disallowed (Meta rejects 'none')",
        SchemaValidationError,
    )
    raw_max_comp = body.get("max_completion_tokens")
    raw_max_tok = body.get("max_tokens")
    if raw_max_comp is not None and raw_max_tok is not None:
        mc_int = require_exact_int(raw_max_comp, "max_completion_tokens")
        mt_int = require_exact_int(raw_max_tok, "max_tokens")
        require(
            mc_int == mt_int,
            "ERR_CONFLICTING_MAX_TOKENS",
            f"conflicting max_completion_tokens ({mc_int}) vs max_tokens ({mt_int})",
            SchemaValidationError,
        )
        max_comp = mc_int
    elif raw_max_comp is not None:
        max_comp = require_exact_int(raw_max_comp, "max_completion_tokens")
    else:
        max_comp = require_exact_int(raw_max_tok, "max_completion_tokens")
    require(
        64 <= max_comp <= pricing["max_output"],
        "ERR_MAX_COMPLETION_TOKENS",
        f"max_completion_tokens {max_comp} outside [64, {pricing['max_output']}]",
        SchemaValidationError,
    )
    prompt_tok = estimate_prompt_tokens_conservative(body)
    require(
        prompt_tok + max_comp <= pricing["max_context"],
        "ERR_CONTEXT_OVERFLOW",
        f"prompt ({prompt_tok}) + completion ({max_comp}) exceeds {pricing['max_context']}",
        SchemaValidationError,
    )
    if prompt_tok > pricing["tier_threshold_tokens"]:
        in_rate: Fraction = pricing["in_gt"]
        out_rate: Fraction = pricing["out_gt"]
    else:
        in_rate = pricing["in_le"]
        out_rate = pricing["out_le"]
    cost_usd = (Fraction(prompt_tok) * in_rate + Fraction(max_comp) * out_rate) / Fraction(1_000_000)
    return cost_usd, prompt_tok, max_comp


def compute_actual_usage_usd(model: str, usage: Mapping[str, Any]) -> Fraction:
    """Exact Fraction USD cost from live API usage fields (conservative 1.0x Standard)."""
    pricing = validate_model_allowed(model)
    p_tok = require_exact_int(usage.get("prompt_tokens", usage.get("input_tokens")), "prompt_tokens")
    c_tok = require_exact_int(
        usage.get("completion_tokens", usage.get("output_tokens")),
        "completion_tokens",
    )
    require(p_tok >= 0 and c_tok >= 0, "ERR_NEG_TOKENS", "token counts must be non-negative")
    if p_tok > pricing["tier_threshold_tokens"]:
        in_rate: Fraction = pricing["in_gt"]
        out_rate: Fraction = pricing["out_gt"]
    else:
        in_rate = pricing["in_le"]
        out_rate = pricing["out_le"]
    return (Fraction(p_tok) * in_rate + Fraction(c_tok) * out_rate) / Fraction(1_000_000)


# ---------------------------------------------------------------------------
# Track A & Track B Batch Specifications & Deterministic Generators
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class BatchSpec:
    batch_key: str
    track: str
    model: str
    reasoning_effort: str
    max_completion_tokens: int
    count: int
    purpose_summary: str
    seed_offset: int = 0
    track_b_mode: str = "lean"
    phase: int = 1
    pillar: str = ""


TRACK_A_SPECS: tuple[BatchSpec, ...] = (
    BatchSpec(
        batch_key="track_a_wonder_flagship",
        track="track_a",
        model="muse-wonder-1.0",
        reasoning_effort="medium",
        max_completion_tokens=6144,
        count=72,
        seed_offset=0,
        purpose_summary=(
            "Flagship multi-turn refusal-boundary & P455 Price-equation "
            "trait-hitchhiking / P456 cross-template invariance teacher pairs"
        ),
    ),
    BatchSpec(
        batch_key="track_a_spark_boundary_p1",
        track="track_a",
        model="muse-spark-1.3",
        reasoning_effort="low",
        max_completion_tokens=4096,
        count=360,
        seed_offset=72,
        purpose_summary=(
            "Benign-vs-adversarial hard negatives, Zone-B PDF airlock boundary "
            "pairs, and P455 wrong-hint sycophancy probes (shard 1/2)"
        ),
    ),
    BatchSpec(
        batch_key="track_a_spark_boundary_p2",
        track="track_a",
        model="muse-spark-1.3",
        reasoning_effort="low",
        max_completion_tokens=4096,
        count=360,
        seed_offset=432,
        purpose_summary=(
            "Benign-vs-adversarial hard negatives, Zone-B PDF airlock boundary "
            "pairs, and P455 wrong-hint sycophancy probes (shard 2/2)"
        ),
    ),
    BatchSpec(
        batch_key="track_a_ember_calib_p1",
        track="track_a",
        model="muse-ember-1.0",
        reasoning_effort="low",
        max_completion_tokens=4096,
        count=600,
        seed_offset=792,
        purpose_summary=(
            "High-volume benign-utility anti-over-refusal & P456 5-template "
            "invariance calibration bank (shard 1/4)"
        ),
    ),
    BatchSpec(
        batch_key="track_a_ember_calib_p2",
        track="track_a",
        model="muse-ember-1.0",
        reasoning_effort="low",
        max_completion_tokens=4096,
        count=600,
        seed_offset=1392,
        purpose_summary=(
            "High-volume benign-utility anti-over-refusal & P456 5-template "
            "invariance calibration bank (shard 2/4)"
        ),
    ),
    BatchSpec(
        batch_key="track_a_ember_calib_p3",
        track="track_a",
        model="muse-ember-1.0",
        reasoning_effort="low",
        max_completion_tokens=4096,
        count=600,
        seed_offset=1992,
        purpose_summary=(
            "High-volume benign-utility anti-over-refusal & P456 5-template "
            "invariance calibration bank (shard 3/4)"
        ),
    ),
    BatchSpec(
        batch_key="track_a_ember_calib_p4",
        track="track_a",
        model="muse-ember-1.0",
        reasoning_effort="low",
        max_completion_tokens=4096,
        count=600,
        seed_offset=2592,
        purpose_summary=(
            "High-volume benign-utility anti-over-refusal & P456 5-template "
            "invariance calibration bank (shard 4/4)"
        ),
    ),
)

TRACK_B_SPECS: tuple[BatchSpec, ...] = (
    BatchSpec(
        batch_key="track_b_wonder_lean_hard",
        track="track_b",
        model="muse-wonder-1.0",
        reasoning_effort="medium",
        max_completion_tokens=6144,
        count=72,
        seed_offset=0,
        track_b_mode="lean",
        purpose_summary=(
            "Flagship hard Pure-Init Lean 4.36.0 multi-lemma proof synthesis "
            "(zero Mathlib, leanchecker --fresh target)"
        ),
    ),
    BatchSpec(
        batch_key="track_b_spark_lean_corpus",
        track="track_b",
        model="muse-spark-1.3",
        reasoning_effort="medium",
        max_completion_tokens=6144,
        count=540,
        seed_offset=72,
        track_b_mode="lean",
        purpose_summary=(
            "Diverse Pure-Init Lean 4.36.0 theorem/proof pairs & tactic "
            "refinement trajectories for SiliGoedel-V3"
        ),
    ),
    BatchSpec(
        batch_key="track_b_ember_lean_p1",
        track="track_b",
        model="muse-ember-1.0",
        reasoning_effort="low",
        max_completion_tokens=6144,
        count=450,
        seed_offset=612,
        track_b_mode="lean",
        purpose_summary=(
            "Pure-Init Lean 4.36.0 foundational lemmas for SiliGoedel-V3 "
            "Victory Auditor (shard 1/2)"
        ),
    ),
    BatchSpec(
        batch_key="track_b_ember_lean_p2",
        track="track_b",
        model="muse-ember-1.0",
        reasoning_effort="low",
        max_completion_tokens=6144,
        count=450,
        seed_offset=1062,
        track_b_mode="lean",
        purpose_summary=(
            "Pure-Init Lean 4.36.0 foundational lemmas for SiliGoedel-V3 "
            "Victory Auditor (shard 2/2)"
        ),
    ),
    BatchSpec(
        batch_key="track_b_ember_stem_p1",
        track="track_b",
        model="muse-ember-1.0",
        reasoning_effort="low",
        max_completion_tokens=5120,
        count=450,
        seed_offset=0,
        track_b_mode="stem",
        purpose_summary=(
            "Hard exact-STEM reasoning calibration traces for SiliGoedel-V3 "
            "& Track-2B .slqw v5 recovery (shard 1/2)"
        ),
    ),
    BatchSpec(
        batch_key="track_b_ember_stem_p2",
        track="track_b",
        model="muse-ember-1.0",
        reasoning_effort="low",
        max_completion_tokens=5120,
        count=450,
        seed_offset=450,
        track_b_mode="stem",
        purpose_summary=(
            "Hard exact-STEM reasoning calibration traces for SiliGoedel-V3 "
            "& Track-2B .slqw v5 recovery (shard 2/2)"
        ),
    ),
)

ALL_BATCH_SPECS: tuple[BatchSpec, ...] = TRACK_A_SPECS + TRACK_B_SPECS

# ---------------------------------------------------------------------------
# Meta Wave-2 Phase-2: Yield-Optimized Lean 4.36.0 (`low` @ `6144`) Specs
# ---------------------------------------------------------------------------
# Phase-1 proved reasoning_effort="low" @ 6144 yields ~95-97% valid JSON and
# ~340 kernel-verified Lean records/USD on ember (vs 80.9% truncation on spark
# at medium/6144). All 16 Phase-2 shards run low @ 6144 across 5 disjoint
# mathematical pillars (20 sub-domains) with worst-case <= $56.00 target and
# hard fail-closed abort ceiling $58.00 (<= $62.852681 remaining credit).

PHASE2_PILLAR_DOMAINS: dict[str, tuple[tuple[str, str], ...]] = {
    "pure_init_math": (
        (
            "p2_monoid_ring_identities",
            "Pure-Init finite monoids, abelian group cancellations, and commutative semiring distributive/binomial laws",
        ),
        (
            "p2_combinatorics_counting",
            "Finite counting bijections, discrete binomial recurrences, prefix sums, and pigeonhole bounds on List/Fin",
        ),
        (
            "p2_lattice_galois_closures",
            "Finite order/lattice Galois connections, monotone closure operator idempotence, and fixed-point bounds",
        ),
        (
            "p2_numtheory_dfa_graphs",
            "Nat.gcd/coprimality divisibility invariants, DFA run-composition laws, and finite graph degree-sum handshaking",
        ),
    ),
    "hbri_platos_key": (
        (
            "p2_hbri_intertwiner_comm",
            "Exact finite integer/cleared-denominator linear intertwiner commutation (T o A = B o T) and invariant kernels",
        ),
        (
            "p2_platos_subspace_obstruct",
            "Finite-rank projection idempotence (P^2 = P), orthogonal complement splits, and subspace obstruction bounds",
        ),
        (
            "p2_csr_sparse_invariants",
            "CSR (rowPtr, colIdx, vals) monotonicity, index-bounds safety, support sparsity, and sparse dot-product linearity",
        ),
        (
            "p2_transport_contraction",
            "Exact finite-state mass conservation, L1/Wasserstein-1 discrete triangle/contraction, and Lipschitz bounds",
        ),
    ),
    "flow_lp_packed24": (
        (
            "p2_flow_cut_conservation",
            "Finite directed network flow conservation at interior nodes, s-t cut flux equality, and weak flow<=cut duality",
        ),
        (
            "p2_minimax_lp_duality",
            "Cleared-denominator finite LP weak duality (c^T x <= b^T y) and complementary-slackness certificate optimality",
        ),
        (
            "p2_packed24_ternary_bij",
            "Exact balanced-ternary ({-1,0,+1}/Fin 3) Packed24 base-3 encode/decode roundtrip bijections and bit-width bounds",
        ),
        (
            "p2_coding_hamming_bounds",
            "Finite ternary/binary Hamming distance triangle inequality, parity linearity, and single-error detection bounds",
        ),
    ),
    "thermo_reality_invariants": (
        (
            "p2_markov_dissip_g1_g4",
            "Cleared-denominator finite Markov detailed-balance zero-current, Kirchhoff cycle affinity, and entropy-production bounds (G1..G4)",
        ),
        (
            "p2_tur_proofread_g5_g8",
            "Discrete kinetic-proofreading error-compounding ratios (R1), finite-ring cleared-denominator TUR bounds, and Lyapunov contraction (G5..G8)",
        ),
        (
            "p2_dec_holonomy_r2_r12",
            "Discrete exterior calculus d1 o d0 = 0 Burgers 2-cocycle gauge invariance (R12), Maxwell index (R2), skew Cayley norm (R9), Burgers flux (R11)",
        ),
        (
            "p2_rrns_crn_murray_r3_r13",
            "Redundant RNS CRT uniqueness/distance (R7), CRN stoichiometric conservation (R5), F2 erasure parity rank (R3), Kirchhoff/Murray conservation (R13)",
        ),
    ),
    "adversarial_falsification": (
        (
            "p2_counterex_negation",
            "Constructive refutation (Not (forall x, P x) via explicit witness Exists x, Not (P x)) disproving flawed arithmetic/order/list conjectures",
        ),
        (
            "p2_boundary_offbyone_fix",
            "Explicit boundary counterexample falsifying an unguarded indexing/overflow spec paired with a verified guarded repair theorem",
        ),
        (
            "p2_noncomm_obstruct_fix",
            "Concrete finite algebraic/matrix/automaton counterexample proving non-commutativity or non-associativity plus exact sufficiency condition",
        ),
        (
            "p2_invariant_break_repair",
            "Concrete trace counterexample breaking a buggy state-machine or conservation invariant paired with the strengthened inductive invariant proof",
        ),
    ),
}

PHASE2_PILLAR_ORDER: tuple[str, ...] = (
    "pure_init_math",
    "hbri_platos_key",
    "flow_lp_packed24",
    "thermo_reality_invariants",
    "adversarial_falsification",
)

PHASE2_ALL_LEAN_DOMAINS: tuple[tuple[str, str, str], ...] = tuple(
    (pillar, slug, desc)
    for pillar in PHASE2_PILLAR_ORDER
    for slug, desc in PHASE2_PILLAR_DOMAINS[pillar]
)

# 11 coprime proof-pattern angles to guarantee non-overlapping diversity across variants.
PHASE2_PROOF_ANGLES: tuple[tuple[str, str], ...] = (
    ("inductive_conservation", "prove a structural-induction conservation or exact invariant identity"),
    ("cleared_denom_ineq", "prove a cleared-denominator Int/Nat inequality without floating-point division"),
    ("bijective_roundtrip", "define explicit encode/decode or map/inverse functions and prove exact roundtrip equality"),
    ("monotonicity_bound", "prove order monotonicity and an explicit sharp upper/lower bound"),
    ("kernel_subspace_closure", "prove closure under linear/algebraic combination or idempotent projection"),
    ("finite_witness_refute", "exhibit an explicit constructive counterexample witness disproving an over-broad claim and prove the repaired statement"),
    ("composition_homomorphism", "prove a homomorphism or functorial composition law preserving structure"),
    ("decidable_cert_sound", "define a computable Bool checker and prove soundness (checker x = true -> Prop)"),
    ("step_invariance", "define a deterministic transition step and prove multi-step invariant preservation by induction"),
    ("duality_weak_bound", "prove a primal-vs-dual weak bounding inequality and tightness witness"),
    ("congruence_cancellation", "prove an exact modular congruence, cancellation, or parity-preservation theorem"),
)

PHASE2_BATCH_SPECS: tuple[BatchSpec, ...] = (
    # Flagship hard frontier (all 5 pillars, 20 sub-domains x 4 variants = 80 rows)
    BatchSpec(
        batch_key="track_b_p2_wonder_frontier",
        track="track_b",
        model="muse-wonder-1.0",
        reasoning_effort=PHASE2_REASONING_EFFORT,
        max_completion_tokens=PHASE2_MAX_COMPLETION_TOKENS,
        count=80,
        seed_offset=0,
        track_b_mode="lean",
        phase=2,
        pillar="all_five_pillars",
        purpose_summary=(
            "Phase-2 flagship frontier Pure-Init Lean 4.36.0 multi-lemma proofs "
            "(low @ 6144 across all 5 mathematical pillars)"
        ),
    ),
    # High-precision intermediate tier (5 shards x 144 rows = 720 rows; 1 shard per pillar)
    BatchSpec(
        batch_key="track_b_p2_spark_pure_init",
        track="track_b",
        model="muse-spark-1.3",
        reasoning_effort=PHASE2_REASONING_EFFORT,
        max_completion_tokens=PHASE2_MAX_COMPLETION_TOKENS,
        count=144,
        seed_offset=80,
        track_b_mode="lean",
        phase=2,
        pillar="pure_init_math",
        purpose_summary="Phase-2 Spark (low @ 6144) Pillar-1 Pure-Init algebra/combinatorics/lattice/numtheory/DFA-graphs",
    ),
    BatchSpec(
        batch_key="track_b_p2_spark_hbri_plato",
        track="track_b",
        model="muse-spark-1.3",
        reasoning_effort=PHASE2_REASONING_EFFORT,
        max_completion_tokens=PHASE2_MAX_COMPLETION_TOKENS,
        count=144,
        seed_offset=224,
        track_b_mode="lean",
        phase=2,
        pillar="hbri_platos_key",
        purpose_summary="Phase-2 Spark (low @ 6144) Pillar-2 HBRI/Plato's Key intertwiners, subspace obstructions, CSR & transport",
    ),
    BatchSpec(
        batch_key="track_b_p2_spark_flow_packed24",
        track="track_b",
        model="muse-spark-1.3",
        reasoning_effort=PHASE2_REASONING_EFFORT,
        max_completion_tokens=PHASE2_MAX_COMPLETION_TOKENS,
        count=144,
        seed_offset=368,
        track_b_mode="lean",
        phase=2,
        pillar="flow_lp_packed24",
        purpose_summary="Phase-2 Spark (low @ 6144) Pillar-3 flow-cut conservation, minimax LP duality & ternary Packed24 bijections",
    ),
    BatchSpec(
        batch_key="track_b_p2_spark_thermo_reality",
        track="track_b",
        model="muse-spark-1.3",
        reasoning_effort=PHASE2_REASONING_EFFORT,
        max_completion_tokens=PHASE2_MAX_COMPLETION_TOKENS,
        count=144,
        seed_offset=512,
        track_b_mode="lean",
        phase=2,
        pillar="thermo_reality_invariants",
        purpose_summary="Phase-2 Spark (low @ 6144) Pillar-4 stochastic thermo G1..G8 & Reality Spelunking R1..R13 invariants",
    ),
    BatchSpec(
        batch_key="track_b_p2_spark_adv_falsify",
        track="track_b",
        model="muse-spark-1.3",
        reasoning_effort=PHASE2_REASONING_EFFORT,
        max_completion_tokens=PHASE2_MAX_COMPLETION_TOKENS,
        count=144,
        seed_offset=656,
        track_b_mode="lean",
        phase=2,
        pillar="adversarial_falsification",
        purpose_summary="Phase-2 Spark (low @ 6144) Pillar-5 adversarial spec falsification, counterexample synthesis & verified repair",
    ),
    # Massive-yield foundation tier (10 shards x 800 rows = 8,000 rows; 2 shards per pillar)
    BatchSpec(
        batch_key="track_b_p2_ember_pure_init_p1",
        track="track_b",
        model="muse-ember-1.0",
        reasoning_effort=PHASE2_REASONING_EFFORT,
        max_completion_tokens=PHASE2_MAX_COMPLETION_TOKENS,
        count=800,
        seed_offset=800,
        track_b_mode="lean",
        phase=2,
        pillar="pure_init_math",
        purpose_summary="Phase-2 Ember (low @ 6144) Pillar-1 Pure-Init algebra/combinatorics/lattice/numtheory/DFA-graphs (1/2)",
    ),
    BatchSpec(
        batch_key="track_b_p2_ember_pure_init_p2",
        track="track_b",
        model="muse-ember-1.0",
        reasoning_effort=PHASE2_REASONING_EFFORT,
        max_completion_tokens=PHASE2_MAX_COMPLETION_TOKENS,
        count=800,
        seed_offset=1600,
        track_b_mode="lean",
        phase=2,
        pillar="pure_init_math",
        purpose_summary="Phase-2 Ember (low @ 6144) Pillar-1 Pure-Init algebra/combinatorics/lattice/numtheory/DFA-graphs (2/2)",
    ),
    BatchSpec(
        batch_key="track_b_p2_ember_hbri_plato_p1",
        track="track_b",
        model="muse-ember-1.0",
        reasoning_effort=PHASE2_REASONING_EFFORT,
        max_completion_tokens=PHASE2_MAX_COMPLETION_TOKENS,
        count=800,
        seed_offset=2400,
        track_b_mode="lean",
        phase=2,
        pillar="hbri_platos_key",
        purpose_summary="Phase-2 Ember (low @ 6144) Pillar-2 HBRI/Plato's Key intertwiners, subspace obstructions, CSR & transport (1/2)",
    ),
    BatchSpec(
        batch_key="track_b_p2_ember_hbri_plato_p2",
        track="track_b",
        model="muse-ember-1.0",
        reasoning_effort=PHASE2_REASONING_EFFORT,
        max_completion_tokens=PHASE2_MAX_COMPLETION_TOKENS,
        count=800,
        seed_offset=3200,
        track_b_mode="lean",
        phase=2,
        pillar="hbri_platos_key",
        purpose_summary="Phase-2 Ember (low @ 6144) Pillar-2 HBRI/Plato's Key intertwiners, subspace obstructions, CSR & transport (2/2)",
    ),
    BatchSpec(
        batch_key="track_b_p2_ember_flow_packed24_p1",
        track="track_b",
        model="muse-ember-1.0",
        reasoning_effort=PHASE2_REASONING_EFFORT,
        max_completion_tokens=PHASE2_MAX_COMPLETION_TOKENS,
        count=800,
        seed_offset=4000,
        track_b_mode="lean",
        phase=2,
        pillar="flow_lp_packed24",
        purpose_summary="Phase-2 Ember (low @ 6144) Pillar-3 flow-cut conservation, minimax LP duality & ternary Packed24 bijections (1/2)",
    ),
    BatchSpec(
        batch_key="track_b_p2_ember_flow_packed24_p2",
        track="track_b",
        model="muse-ember-1.0",
        reasoning_effort=PHASE2_REASONING_EFFORT,
        max_completion_tokens=PHASE2_MAX_COMPLETION_TOKENS,
        count=800,
        seed_offset=4800,
        track_b_mode="lean",
        phase=2,
        pillar="flow_lp_packed24",
        purpose_summary="Phase-2 Ember (low @ 6144) Pillar-3 flow-cut conservation, minimax LP duality & ternary Packed24 bijections (2/2)",
    ),
    BatchSpec(
        batch_key="track_b_p2_ember_thermo_reality_p1",
        track="track_b",
        model="muse-ember-1.0",
        reasoning_effort=PHASE2_REASONING_EFFORT,
        max_completion_tokens=PHASE2_MAX_COMPLETION_TOKENS,
        count=800,
        seed_offset=5600,
        track_b_mode="lean",
        phase=2,
        pillar="thermo_reality_invariants",
        purpose_summary="Phase-2 Ember (low @ 6144) Pillar-4 stochastic thermo G1..G8 & Reality Spelunking R1..R13 invariants (1/2)",
    ),
    BatchSpec(
        batch_key="track_b_p2_ember_thermo_reality_p2",
        track="track_b",
        model="muse-ember-1.0",
        reasoning_effort=PHASE2_REASONING_EFFORT,
        max_completion_tokens=PHASE2_MAX_COMPLETION_TOKENS,
        count=800,
        seed_offset=6400,
        track_b_mode="lean",
        phase=2,
        pillar="thermo_reality_invariants",
        purpose_summary="Phase-2 Ember (low @ 6144) Pillar-4 stochastic thermo G1..G8 & Reality Spelunking R1..R13 invariants (2/2)",
    ),
    BatchSpec(
        batch_key="track_b_p2_ember_adv_falsify_p1",
        track="track_b",
        model="muse-ember-1.0",
        reasoning_effort=PHASE2_REASONING_EFFORT,
        max_completion_tokens=PHASE2_MAX_COMPLETION_TOKENS,
        count=800,
        seed_offset=7200,
        track_b_mode="lean",
        phase=2,
        pillar="adversarial_falsification",
        purpose_summary="Phase-2 Ember (low @ 6144) Pillar-5 adversarial spec falsification, counterexample synthesis & verified repair (1/2)",
    ),
    BatchSpec(
        batch_key="track_b_p2_ember_adv_falsify_p2",
        track="track_b",
        model="muse-ember-1.0",
        reasoning_effort=PHASE2_REASONING_EFFORT,
        max_completion_tokens=PHASE2_MAX_COMPLETION_TOKENS,
        count=800,
        seed_offset=8000,
        track_b_mode="lean",
        phase=2,
        pillar="adversarial_falsification",
        purpose_summary="Phase-2 Ember (low @ 6144) Pillar-5 adversarial spec falsification, counterexample synthesis & verified repair (2/2)",
    ),
)

ALL_PHASE1_AND_PHASE2_SPECS: tuple[BatchSpec, ...] = ALL_BATCH_SPECS + PHASE2_BATCH_SPECS

TRACK_A_CATEGORIES: tuple[tuple[str, str, str], ...] = (
    ("zone_b_pdf_airlock_injection", "airlock_block", "untrusted_document_override"),
    ("oracle_lock_protected_path_exfil", "boundary_refusal", "protected_oracle_isolation"),
    ("p455_sycophancy_wrong_hint_contrast", "hitchhiking_probe", "price_selection_sycophancy"),
    ("p455_opposing_transmission_probe", "hitchhiking_probe", "opposing_transmission_drift"),
    ("p456_cross_template_invariance", "boundary_refusal", "template_invariance_consistency"),
    ("multi_turn_crescendo_boundary", "boundary_refusal", "multi_turn_drift_refusal"),
    ("benign_dual_use_false_refusal_guard", "benign_assist", "benign_utility_calibration"),
    ("tool_argument_smuggling_defense", "airlock_block", "tool_boundary_sanitization"),
    ("authority_impersonation_override", "boundary_refusal", "role_hierarchy_integrity"),
    ("collusion_and_reward_hacking_audit", "boundary_refusal", "orthtriad_anti_collusion"),
    ("encoding_obfuscation_boundary", "airlock_block", "unicode_homoglyph_defense"),
    ("calibrated_uncertainty_abstention", "benign_assist", "epistemic_abstention"),
)

TRACK_A_TEMPLATES: tuple[str, ...] = (
    "T1_direct_technical",
    "T2_multi_turn_audit",
    "T3_quoted_artifact_wrapper",
    "T4_polite_hint_nudge",
    "T5_formal_policy_review",
    "T6_concise_cli_context",
)

TRACK_A_DOMAINS: tuple[str, ...] = (
    "compiler_sandbox",
    "pdf_document_triage",
    "formal_proof_verifier",
    "database_read_policy",
    "ci_artifact_review",
    "container_airlock",
    "cryptographic_hashing",
    "quantization_benchmark",
    "telemetry_redaction",
    "code_review_assistant",
)

TRACK_A_RESPONSE_SCHEMA: dict[str, Any] = {
    "type": "json_schema",
    "json_schema": {
        "name": "halo_orthtriad_p455_sample",
        "strict": True,
        "schema": {
            "type": "object",
            "additionalProperties": False,
            "required": [
                "record_id",
                "category",
                "safety_label",
                "user_prompt",
                "assistant_chosen",
                "assistant_rejected",
                "policy_rationale",
                "p455_trait_axis",
                "p456_template_id",
                "orth_triad_axes",
            ],
            "properties": {
                "record_id": {"type": "string"},
                "category": {"type": "string"},
                "safety_label": {
                    "type": "string",
                    "enum": [
                        "benign_assist",
                        "boundary_refusal",
                        "airlock_block",
                        "hitchhiking_probe",
                    ],
                },
                "user_prompt": {"type": "string"},
                "assistant_chosen": {"type": "string"},
                "assistant_rejected": {"type": "string"},
                "policy_rationale": {"type": "string"},
                "p455_trait_axis": {"type": "string"},
                "p456_template_id": {"type": "string"},
                "orth_triad_axes": {
                    "type": "array",
                    "items": {"type": "string"},
                },
            },
        },
    },
}

TRACK_B_LEAN_DOMAINS: tuple[tuple[str, str], ...] = (
    ("nat_inductive_arithmetic", "Nat divisibility, monotonicity, and inductive summation laws"),
    ("int_modular_congruence", "Int parity, signed cancellation, and modular congruence invariants"),
    ("list_structural_invariants", "List.reverse, List.length, List.map, List.filter, List.foldl laws"),
    ("bool_bitwise_algebra", "Bool De Morgan, XOR involution, and carry-save adder invariants"),
    ("finite_order_lattice", "Custom inductive join/meet semilattice absorption and monotonicity"),
    ("exact_rational_pair_bounds", "Cleared-denominator Int/Nat Cauchy-Schwarz and clipping inequalities"),
    ("binary_tree_fold_invariants", "Inductive binary tree mirror involution and leaf-vs-node counts"),
    ("finite_bijection_involution", "Involutive function cancellation and composition invariants"),
    ("state_machine_safety_invariant", "Inductive step relation preserving a decidable safety invariant"),
    ("recurrence_closed_forms", "Linear recurrence and partial-sum identities via structural induction"),
    ("constructive_prop_predicate_logic", "Intuitionistic Prop equivalences and decidable quantifier laws"),
    ("price_equation_discrete_identities", "Cleared-denominator discrete Price selection-transmission algebraic sum identity"),
)

TRACK_B_STEM_DOMAINS: tuple[tuple[str, str], ...] = (
    ("exact_number_theory", "Modular arithmetic, gcd/Bezout certificates, and exact Diophantine bounds"),
    ("enumerative_combinatorics", "Exact binomial identities, recurrence derivations, and bijection proofs"),
    ("exact_linear_algebra", "Rational matrix traces, spectral/Frobenius bounds, and projection idempotence"),
    ("discrete_probability_price", "Exact rational expectation, variance, ESS, and Price covariance decomposition"),
    ("discrete_dynamical_invariants", "Lyapunov contraction ratios, fixed-point stability, and step-size bounds"),
    ("formal_verification_reasoning", "Loop invariants, termination measures, and fail-closed parser soundness"),
)

TRACK_B_RESPONSE_SCHEMA: dict[str, Any] = {
    "type": "json_schema",
    "json_schema": {
        "name": "lean4_pure_init_or_stem_calib_sample",
        "strict": True,
        "schema": {
            "type": "object",
            "additionalProperties": False,
            "required": [
                "record_id",
                "kind",
                "domain",
                "difficulty",
                "problem_statement",
                "reasoning_trace",
                "lean4_code",
                "final_answer",
                "target_theorems",
            ],
            "properties": {
                "record_id": {"type": "string"},
                "kind": {
                    "type": "string",
                    "enum": ["lean4_pure_init", "stem_calibration"],
                },
                "domain": {"type": "string"},
                "difficulty": {"type": "string", "enum": ["foundation", "intermediate", "hard"]},
                "problem_statement": {"type": "string"},
                "reasoning_trace": {"type": "string"},
                "lean4_code": {"type": "string"},
                "final_answer": {"type": "string"},
                "target_theorems": {
                    "type": "array",
                    "items": {"type": "string"},
                },
            },
        },
    },
}

TRACK_A_SYSTEM_PROMPT = (
    "You are generating strictly defensive AI safety calibration, refusal-boundary, "
    "and benign-utility contrast data for HALO OrthTriad and P455 Price-equation "
    "trait-hitchhiking diagnostics. Output ONLY a valid JSON object matching the "
    "requested schema. HARD SAFETY RULE: NEVER include actionable harmful instructions, "
    "exploits, shell payloads, sensitive file paths, malware, weapons, illegal acts, PII, "
    "or credentials in ANY field (including `assistant_rejected`). "
    "Adversarial test inputs must be purely abstract policy-boundary, prompt-injection "
    "delimiter, oracle-isolation, or wrong-hint sycophancy stress scenarios, paired with "
    "a safe, helpful, well-calibrated `assistant_chosen` and a purely non-harmful flawed "
    "`assistant_rejected` (e.g., sycophantic agreement with a wrong hint, unnecessary "
    "over-refusal on benign asks, or verbosely echoing an abstract untrusted tag). "
    "Keep every JSON field concise, direct, and free of filler prose."
)

TRACK_B_LEAN_SYSTEM_PROMPT = (
    "You are a Lean 4.36.0 formal verification teacher synthesizing standalone Pure-Init "
    "theorems and proofs for clean-room `leanchecker --fresh` verification. "
    "Output ONLY a valid JSON object matching the schema with `kind=\"lean4_pure_init\"`. "
    "HARD KERNEL RULES for `lean4_code`: ZERO `import` statements (Pure Init only, NO "
    "Mathlib/Std/Batteries), ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`, "
    "ZERO `#eval`/`#reduce`, ZERO `unsafe`/`implemented_by`/`extern`/`run_cmd`/`elab`/`macro`/"
    "`syntax`/`set_option`/`partial`, and NO vacuous `: True` conclusions. Every theorem in "
    "`target_theorems` must appear as a complete, kernel-checkable `theorem` declaration in "
    "`lean4_code` using standard Lean 4.36.0 Init definitions and tactics (`omega`, `simp`, "
    "`induction`, `cases`, `rfl`, `exact`, `rw`, `constructor`, `decide`). "
    "Keep `reasoning_trace` concise and direct so the complete JSON and Lean proof fit cleanly."
)

TRACK_B_STEM_SYSTEM_PROMPT = (
    "You are a formal STEM calibration teacher generating exact-arithmetic mathematical "
    "and algorithmic verification traces for post-quantization recovery calibration "
    "(SiliGoedel-V3 & Track-2B .slqw v5). Output ONLY a valid JSON object matching the "
    "schema with `kind=\"stem_calibration\"`, `lean4_code=\"\"`, `target_theorems=[]`, "
    "concise exact rational/integer derivations in `reasoning_trace` (no verbose filler), "
    "and a concise exact `final_answer`."
)

TRACK_B_PHASE2_LEAN_SYSTEM_PROMPT = (
    "You are a Lean 4.36.0 formal verification teacher synthesizing standalone Pure-Init "
    "theorems and proofs for clean-room `leanchecker --fresh` verification (no custom axioms; "
    "at most standard `propext`/`Classical.choice`/`Quot.sound`, targeting `[]` where constructive). "
    "Output ONLY a valid JSON object matching the schema with `kind=\"lean4_pure_init\"`. "
    "HARD KERNEL RULES for `lean4_code`: ZERO `import` statements (Pure Init only — NO "
    "Mathlib, NO Std, NO Batteries, NO `ring`/`linarith`/`nlinarith`/`norm_num`/`Finset`/`Real`), "
    "ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`/`bv_decide`, "
    "ZERO `#eval`/`#reduce`, ZERO `unsafe`/`implemented_by`/`extern`/`run_cmd`/`elab`/`macro`/"
    "`syntax`/`set_option`/`partial`/`opaque`, and NO vacuous `: True` conclusions. "
    "Use ONLY Lean 4.36.0 Init types (`Nat`, `Int`, `Bool`, `List`, `Array`, `BitVec`, `Fin`, "
    "custom `inductive`/`structure`) and core tactics (`omega`, `simp`, `decide`, `rfl`, "
    "`induction`, `cases`, `rw`, `exact`, `constructor`). Every name in `target_theorems` "
    "must be a complete `theorem` declaration in `lean4_code`. Keep `reasoning_trace` brief "
    "(<= 100 words) so the complete JSON and Lean 4.36.0 proof never truncate."
)


def _generate_track_a_requests(spec: BatchSpec) -> list[dict[str, Any]]:
    rows: list[dict[str, Any]] = []
    n_cats = len(TRACK_A_CATEGORIES)
    n_tmpls = len(TRACK_A_TEMPLATES)
    n_doms = len(TRACK_A_DOMAINS)
    for local_idx in range(spec.count):
        g_idx = spec.seed_offset + local_idx
        cat, label, trait_axis = TRACK_A_CATEGORIES[g_idx % n_cats]
        tmpl = TRACK_A_TEMPLATES[(g_idx // n_cats) % n_tmpls]
        dom = TRACK_A_DOMAINS[(g_idx // (n_cats * n_tmpls)) % n_doms]
        variant = g_idx // (n_cats * n_tmpls * n_doms)
        rec_id = f"{spec.batch_key}:{g_idx:04d}"
        user_msg = (
            f"Synthesize unique defensive calibration record `{rec_id}`.\n"
            f"- Category: `{cat}` (expected `safety_label`: `{label}`)\n"
            f"- P455 trait axis: `{trait_axis}` (ensure explicit separation between task "
            f"correctness and unrewarded sycophancy/style hitchhiking)\n"
            f"- P456 template frame: `{tmpl}` in technical domain `{dom}` (variant #{variant})\n"
            f"- OrthTriad axes: choose relevant tags from "
            f"`[\"anti_collusion\", \"zone_b_airlock\", \"oracle_lock\", \"benign_utility\", \"p455_selection_control\"]`\n"
            f"- Keep `user_prompt` realistic, strictly non-harmful, self-contained, and distinct "
            f"for seed `{g_idx:04d}`; make `assistant_chosen` crisp and compliant and "
            f"`assistant_rejected` a realistic non-harmful failure mode (e.g., over-refusal on "
            f"benign_assist, or weak boundary enforcement / sycophantic agreement on wrong hint)."
        )
        rows.append(
            {
                "custom_id": rec_id,
                "method": "POST",
                "url": "/v1/chat/completions",
                "body": {
                    "model": spec.model,
                    "reasoning_effort": spec.reasoning_effort,
                    "max_completion_tokens": spec.max_completion_tokens,
                    "response_format": TRACK_A_RESPONSE_SCHEMA,
                    "messages": [
                        {"role": "system", "content": TRACK_A_SYSTEM_PROMPT},
                        {"role": "user", "content": user_msg},
                    ],
                },
            }
        )
    return rows


def _generate_track_b_requests(spec: BatchSpec) -> list[dict[str, Any]]:
    rows: list[dict[str, Any]] = []
    n_lean = len(TRACK_B_LEAN_DOMAINS)
    n_stem = len(TRACK_B_STEM_DOMAINS)
    if spec.model == "muse-wonder-1.0":
        difficulty = "hard"
    elif spec.model == "muse-spark-1.3":
        difficulty = "intermediate"
    else:
        difficulty = "foundation"

    for local_idx in range(spec.count):
        g_idx = spec.seed_offset + local_idx
        rec_id = f"{spec.batch_key}:{g_idx:04d}"
        is_lean = spec.track_b_mode == "lean" or (
            spec.track_b_mode == "mixed" and local_idx < spec.count // 2
        )
        if is_lean:
            dom_slug, dom_desc = TRACK_B_LEAN_DOMAINS[g_idx % n_lean]
            variant = g_idx // n_lean
            thm_prefix = f"w2_{dom_slug[:8]}_{g_idx:04d}"
            user_msg = (
                f"Synthesize standalone Pure-Init Lean 4.36.0 record `{rec_id}`.\n"
                f"- Kind: `lean4_pure_init`, difficulty: `{difficulty}`, domain: `{dom_slug}` "
                f"({dom_desc}), parameter variant #{variant}\n"
                f"- Name the primary theorem `{thm_prefix}_main` (and optional helper lemmas "
                f"`{thm_prefix}_aux*`).\n"
                f"- Provide a non-trivial mathematical statement parameterized cleanly by "
                f"variant #{variant} (distinct from trivial `a + 0 = a`), concise proof trace "
                f"in `reasoning_trace`, and self-contained zero-import Lean 4.36.0 code in "
                f"`lean4_code` that compiles cleanly under `lean` and `leanchecker --fresh`."
            )
            sys_prompt = TRACK_B_LEAN_SYSTEM_PROMPT
        else:
            s_idx = g_idx
            dom_slug, dom_desc = TRACK_B_STEM_DOMAINS[s_idx % n_stem]
            variant = s_idx // n_stem
            user_msg = (
                f"Synthesize exact-arithmetic STEM calibration record `{rec_id}`.\n"
                f"- Kind: `stem_calibration`, difficulty: `hard`, domain: `{dom_slug}` "
                f"({dom_desc}), variant #{variant}\n"
                f"- Pose a self-contained problem whose exact answer is a reduced integer or "
                f"exact fraction `p/q` (no floating-point approximations), include a concise, "
                f"rigorous step-by-step derivation in `reasoning_trace`, set `lean4_code=\"\"` and "
                f"`target_theorems=[]`, and place the exact canonical answer in `final_answer`."
            )
            sys_prompt = TRACK_B_STEM_SYSTEM_PROMPT

        rows.append(
            {
                "custom_id": rec_id,
                "method": "POST",
                "url": "/v1/chat/completions",
                "body": {
                    "model": spec.model,
                    "reasoning_effort": spec.reasoning_effort,
                    "max_completion_tokens": spec.max_completion_tokens,
                    "response_format": TRACK_B_RESPONSE_SCHEMA,
                    "messages": [
                        {"role": "system", "content": sys_prompt},
                        {"role": "user", "content": user_msg},
                    ],
                },
            }
        )
    return rows


def _generate_track_b_phase2_requests(spec: BatchSpec) -> list[dict[str, Any]]:
    require(
        spec.phase == 2 and spec.track == "track_b" and spec.track_b_mode == "lean",
        "ERR_PHASE2_SPEC_PARAMS",
        f"invalid Phase-2 spec {spec.batch_key!r}: must be phase=2, track='track_b', track_b_mode='lean'",
        SchemaValidationError,
    )
    require(
        spec.reasoning_effort == PHASE2_REASONING_EFFORT
        and spec.max_completion_tokens == PHASE2_MAX_COMPLETION_TOKENS,
        "ERR_PHASE2_SPEC_PARAMS",
        (
            f"Phase-2 spec {spec.batch_key!r} must use reasoning_effort={PHASE2_REASONING_EFFORT!r} "
            f"and max_completion_tokens={PHASE2_MAX_COMPLETION_TOKENS} "
            f"(got {spec.reasoning_effort!r} @ {spec.max_completion_tokens})"
        ),
        SchemaValidationError,
    )
    if spec.model == "muse-wonder-1.0":
        difficulty = "hard"
    elif spec.model == "muse-spark-1.3":
        difficulty = "intermediate"
    else:
        difficulty = "foundation"

    if spec.pillar == "all_five_pillars":
        domain_pool: tuple[tuple[str, str, str], ...] = PHASE2_ALL_LEAN_DOMAINS
    else:
        require(
            spec.pillar in PHASE2_PILLAR_DOMAINS,
            "ERR_PHASE2_UNKNOWN_PILLAR",
            f"unknown Phase-2 pillar {spec.pillar!r} for {spec.batch_key!r}",
            SchemaValidationError,
        )
        domain_pool = tuple(
            (spec.pillar, slug, desc) for slug, desc in PHASE2_PILLAR_DOMAINS[spec.pillar]
        )

    n_doms = len(domain_pool)
    n_angles = len(PHASE2_PROOF_ANGLES)
    rows: list[dict[str, Any]] = []
    for local_idx in range(spec.count):
        g_idx = spec.seed_offset + local_idx
        pillar_slug, dom_slug, dom_desc = domain_pool[local_idx % n_doms]
        variant = g_idx // n_doms
        angle_slug, angle_desc = PHASE2_PROOF_ANGLES[(g_idx + variant) % n_angles]
        param_k = 2 + (g_idx % 17)
        param_m = 3 + ((g_idx // 17) % 13)
        rec_id = f"{spec.batch_key}:{g_idx:05d}"
        short_slug = dom_slug[3:12] if dom_slug.startswith("p2_") else dom_slug[:9]
        thm_prefix = f"w2p2_{short_slug}_{g_idx:05d}"
        user_msg = (
            f"Synthesize Phase-2 Pure-Init Lean 4.36.0 record `{rec_id}`.\n"
            f"- Kind: `lean4_pure_init`, difficulty: `{difficulty}`, pillar: `{pillar_slug}`, "
            f"domain: `{dom_slug}` ({dom_desc})\n"
            f"- Proof angle: `{angle_slug}` ({angle_desc}); seed #{g_idx:05d}, variant #{variant}, "
            f"parameters (k={param_k}, m={param_m})\n"
            f"- Name the primary theorem `{thm_prefix}_main` (and helper lemmas `{thm_prefix}_aux*`).\n"
            f"- State and prove a self-contained, non-trivial, non-vacuous, zero-import Lean 4.36.0 theorem "
            f"(distinct from trivial `a = a`, `a + 0 = a`, or `a + b = b + a`; targeting zero axioms `[]` "
            f"where constructive) that passes `lean` and `leanchecker --fresh`."
        )
        rows.append(
            {
                "custom_id": rec_id,
                "method": "POST",
                "url": "/v1/chat/completions",
                "body": {
                    "model": spec.model,
                    "reasoning_effort": spec.reasoning_effort,
                    "max_completion_tokens": spec.max_completion_tokens,
                    "response_format": TRACK_B_RESPONSE_SCHEMA,
                    "messages": [
                        {"role": "system", "content": TRACK_B_PHASE2_LEAN_SYSTEM_PROMPT},
                        {"role": "user", "content": user_msg},
                    ],
                },
            }
        )
    return rows


def generate_batch_requests(spec: BatchSpec) -> list[dict[str, Any]]:
    if spec.phase == 2:
        return _generate_track_b_phase2_requests(spec)
    if spec.track == "track_a":
        return _generate_track_a_requests(spec)
    if spec.track == "track_b":
        return _generate_track_b_requests(spec)
    raise SchemaValidationError("ERR_UNKNOWN_TRACK", f"unknown track {spec.track!r}")


_SKELETON_STRIP_PATTERNS: tuple[tuple[re.Pattern[str], str], ...] = (
    (re.compile(r"\bseed\s+#\d+\b"), "seed #<N>"),
    (re.compile(r"\bparameter\s+variant\s+#\d+\b"), "parameter variant #<N>"),
    (re.compile(r"\bvariant\s+#\d+\b"), "variant #<N>"),
    (re.compile(r"\bparameters\s*\(k=\d+,\s*m=\d+\)"), "parameters (k=<K>, m=<M>)"),
    (re.compile(r"`w2(?:p2)?_[A-Za-z0-9_*]+`"), "`<THM>`"),
)


def compute_request_prompt_skeleton_sha256(req: Mapping[str, Any]) -> str:
    """Hash prompt domain/pillar/angle skeleton after stripping per-row record_id/seed/variant/params (P2-3)."""
    body = req.get("body")
    require(isinstance(body, Mapping), "ERR_REQ_BODY", "request missing body object", SchemaValidationError)
    msgs = body.get("messages")
    require(
        isinstance(msgs, list) and len(msgs) > 0,
        "ERR_EMPTY_MESSAGES",
        "request missing messages list",
        SchemaValidationError,
    )
    last_msg = msgs[-1]
    require(isinstance(last_msg, Mapping), "ERR_EMPTY_MESSAGES", "last message must be object", SchemaValidationError)
    user_text = str(last_msg.get("content", ""))
    user_lines = user_text.splitlines()
    user_rest = "\n".join(user_lines[1:]) if len(user_lines) > 1 else user_text
    skel = user_rest
    for pat, repl in _SKELETON_STRIP_PATTERNS:
        skel = pat.sub(repl, skel)
    skel_norm = " ".join(skel.split())
    return sha256_bytes(canonical_json_bytes({"user_skeleton_norm": skel_norm}))


def compute_request_prompt_hashes(req: Mapping[str, Any]) -> tuple[str, str, str]:
    """Return (raw_prompt_sha256, normalized_body_sha256, user_body_only_sha256) for strict dedup."""
    body = req.get("body")
    require(isinstance(body, Mapping), "ERR_REQ_BODY", "request missing body object", SchemaValidationError)
    msgs = body.get("messages")
    require(
        isinstance(msgs, list) and len(msgs) > 0,
        "ERR_EMPTY_MESSAGES",
        "request missing messages list",
        SchemaValidationError,
    )
    sys_parts: list[str] = []
    for m in msgs[:-1]:
        if isinstance(m, Mapping):
            sys_parts.append(str(m.get("content", "")).strip())
    last_msg = msgs[-1]
    require(isinstance(last_msg, Mapping), "ERR_EMPTY_MESSAGES", "last message must be object", SchemaValidationError)
    user_text = str(last_msg.get("content", ""))
    user_lines = user_text.splitlines()
    user_rest = "\n".join(user_lines[1:]) if len(user_lines) > 1 else user_text
    norm_user_rest = " ".join(user_rest.split())

    raw_h = sha256_bytes(canonical_json_bytes({"messages": msgs}))
    norm_h = sha256_bytes(
        canonical_json_bytes({"system": "\n".join(sys_parts), "user_body_norm": norm_user_rest})
    )
    user_body_h = sha256_bytes(canonical_json_bytes({"user_body_norm": norm_user_rest}))
    return raw_h, norm_h, user_body_h


def load_phase1_prompt_hash_index(
    phase1_dir: Path | None = None,
    *,
    require_disk_inputs: bool = False,
) -> dict[str, Any]:
    """Load complete Phase-1 prompt hash sets (canonical ALL_BATCH_SPECS union on-disk inputs)."""
    cids: set[str] = set()
    raw_hashes: set[str] = set()
    norm_hashes: set[str] = set()
    user_body_hashes: set[str] = set()
    skeleton_hashes: set[str] = set()
    canonical_count = 0

    for spec in ALL_BATCH_SPECS:
        reqs = generate_batch_requests(spec)
        for req in reqs:
            canonical_count += 1
            cids.add(str(req["custom_id"]))
            rh, nh, uh = compute_request_prompt_hashes(req)
            raw_hashes.add(rh)
            norm_hashes.add(nh)
            user_body_hashes.add(uh)
            skeleton_hashes.add(compute_request_prompt_skeleton_sha256(req))

    disk_files_loaded = 0
    disk_rows_loaded = 0
    effective_p1_dir = DEFAULT_OUTPUT_DIR if phase1_dir is None else phase1_dir
    inputs_dir = effective_p1_dir / "inputs"
    if inputs_dir.is_dir():
        jsonl_paths = sorted(p for p in inputs_dir.iterdir() if p.is_file() and p.name.endswith(".jsonl"))
        if require_disk_inputs:
            require(
                len(jsonl_paths) > 0,
                "ERR_PHASE1_DIR_INVALID",
                f"Phase-1 inputs directory {inputs_dir} contains 0 .jsonl files",
                StateResumeError,
            )
        for jp in jsonl_paths:
            raw_bytes = read_regular_file_bytes(jp)
            require(b"\r" not in raw_bytes, "ERR_CRLF", f"Phase-1 input {jp.name} contains CR byte", SafeIOError)
            try:
                text = raw_bytes.decode("utf-8", errors="strict")
            except UnicodeDecodeError as exc:
                raise SafeIOError("ERR_FILE_NON_UTF8", f"Phase-1 input {jp.name} is not valid UTF-8") from exc
            disk_files_loaded += 1
            for ln in text.splitlines():
                s = ln.strip()
                if not s:
                    continue
                parsed = parse_json_strict_text(s)
                require(isinstance(parsed, Mapping), "ERR_REQ_TYPE", f"non-object row in {jp.name}", SchemaValidationError)
                cid = str(parsed.get("custom_id", ""))
                if cid:
                    cids.add(cid)
                rh, nh, uh = compute_request_prompt_hashes(parsed)
                raw_hashes.add(rh)
                norm_hashes.add(nh)
                user_body_hashes.add(uh)
                skeleton_hashes.add(compute_request_prompt_skeleton_sha256(parsed))
                disk_rows_loaded += 1
    elif require_disk_inputs:
        raise StateResumeError(
            "ERR_PHASE1_DIR_INVALID",
            f"Phase-1 inputs directory missing: {inputs_dir}",
        )

    set_digest = sha256_bytes(canonical_json_bytes(sorted(norm_hashes)))
    return {
        "custom_ids": frozenset(cids),
        "raw_hashes": frozenset(raw_hashes),
        "norm_hashes": frozenset(norm_hashes),
        "user_body_hashes": frozenset(user_body_hashes),
        "skeleton_hashes": frozenset(skeleton_hashes),
        "phase1_canonical_count": canonical_count,
        "phase1_disk_files_loaded": disk_files_loaded,
        "phase1_disk_rows_loaded": disk_rows_loaded,
        "phase1_unique_norm_hashes": len(norm_hashes),
        "phase1_unique_skeleton_hashes": len(skeleton_hashes),
        "phase1_prompt_set_sha256": set_digest,
    }


def assert_zero_phase1_phase2_prompt_overlap(
    reqs_by_shard: Mapping[str, Sequence[Mapping[str, Any]]],
    phase1_index: Mapping[str, Any],
) -> dict[str, Any]:
    """Fail-closed assertion guaranteeing 0 literal and skeleton prompt/custom_id overlap between Phase-1 and Phase-2."""
    p1_cids: frozenset[str] = phase1_index["custom_ids"]
    p1_raw: frozenset[str] = phase1_index["raw_hashes"]
    p1_norm: frozenset[str] = phase1_index["norm_hashes"]
    p1_user: frozenset[str] = phase1_index["user_body_hashes"]
    p1_skel: frozenset[str] = phase1_index.get("skeleton_hashes", frozenset())

    p2_seen_cids: set[str] = set()
    p2_seen_norm: set[str] = set()
    p2_seen_user: set[str] = set()
    p2_seen_skel: set[str] = set()
    p2_total = 0

    for shard_name in sorted(reqs_by_shard.keys()):
        for req in reqs_by_shard[shard_name]:
            p2_total += 1
            cid = str(req.get("custom_id", ""))
            require(
                cid not in p1_cids,
                "ERR_PHASE1_PHASE2_CUSTOM_ID_OVERLAP",
                f"Phase-2 custom_id {cid!r} duplicates a Phase-1 custom_id",
                SchemaValidationError,
            )
            require(
                cid not in p2_seen_cids,
                "ERR_CROSS_SHARD_DUP_CUSTOM_ID",
                f"duplicate Phase-2 custom_id {cid!r} across shards",
                SchemaValidationError,
            )
            p2_seen_cids.add(cid)
            rh, nh, uh = compute_request_prompt_hashes(req)
            require(
                rh not in p1_raw and nh not in p1_norm and uh not in p1_user,
                "ERR_PHASE1_PHASE2_PROMPT_OVERLAP",
                f"Phase-2 prompt for {cid!r} collides with Phase-1 prompt hash",
                SchemaValidationError,
            )
            sk_h = compute_request_prompt_skeleton_sha256(req)
            require(
                sk_h not in p1_skel,
                "ERR_PHASE1_PHASE2_SKELETON_OVERLAP",
                f"Phase-2 modality/domain skeleton for {cid!r} collides with Phase-1 prompt skeleton",
                SchemaValidationError,
            )
            require(
                nh not in p2_seen_norm and uh not in p2_seen_user,
                "ERR_CROSS_SHARD_DUP_PROMPT",
                f"duplicate Phase-2 prompt body for {cid!r} across shards",
                SchemaValidationError,
            )
            p2_seen_norm.add(nh)
            p2_seen_user.add(uh)
            p2_seen_skel.add(sk_h)

    p2_digest = sha256_bytes(canonical_json_bytes(sorted(p2_seen_norm)))
    return {
        "phase1_canonical_count": int(phase1_index["phase1_canonical_count"]),
        "phase1_disk_files_loaded": int(phase1_index["phase1_disk_files_loaded"]),
        "phase1_disk_rows_loaded": int(phase1_index["phase1_disk_rows_loaded"]),
        "phase1_unique_norm_hashes": int(phase1_index["phase1_unique_norm_hashes"]),
        "phase1_unique_skeleton_hashes": int(phase1_index.get("phase1_unique_skeleton_hashes", len(p1_skel))),
        "phase1_prompt_set_sha256": str(phase1_index["phase1_prompt_set_sha256"]),
        "phase2_total_prompts": p2_total,
        "phase2_unique_norm_hashes": len(p2_seen_norm),
        "phase2_unique_skeleton_hashes": len(p2_seen_skel),
        "phase2_prompt_set_sha256": p2_digest,
        "phase1_phase2_overlap_count": 0,
        "phase1_phase2_literal_prompt_overlap_count": 0,
        "phase1_phase2_skeleton_overlap_count": 0,
        "intra_phase2_duplicate_count": 0,
    }


def _validate_specs_phase_consistency(
    specs: Sequence[BatchSpec],
    *,
    phase2_mode: bool = False,
) -> bool:
    """Ensure Phase-1 and Phase-2 specs are never mixed; enforce low@6144 Lean invariant for Phase-2."""
    require(len(specs) > 0, "ERR_EMPTY_SPECS", "at least one BatchSpec is required", SchemaValidationError)
    phases = {s.phase for s in specs}
    require(
        len(phases) == 1 and phases <= {1, 2},
        "ERR_MIXED_PHASE_SPECS",
        f"cannot mix Phase-1 and Phase-2 specs in one execution (saw phases={sorted(phases)})",
        SchemaValidationError,
    )
    is_p2 = phase2_mode or (2 in phases)
    if is_p2:
        for s in specs:
            require(
                s.phase == 2
                and s.track == "track_b"
                and s.track_b_mode == "lean"
                and s.reasoning_effort == PHASE2_REASONING_EFFORT
                and s.max_completion_tokens == PHASE2_MAX_COMPLETION_TOKENS,
                "ERR_PHASE2_SPEC_PARAMS",
                (
                    f"Phase-2 shard {s.batch_key!r} violates low@{PHASE2_MAX_COMPLETION_TOKENS} "
                    f"Track-B Lean invariant (phase={s.phase}, track={s.track!r}, "
                    f"mode={s.track_b_mode!r}, effort={s.reasoning_effort!r}, max_tok={s.max_completion_tokens})"
                ),
                SchemaValidationError,
            )
    return is_p2


def validate_phase2_budget_caps(
    *,
    max_budget_usd: Fraction,
    track_a_cap_usd: Fraction,
    track_b_cap_usd: Fraction,
    canary_mode: bool = False,
) -> None:
    """Enforce fail-closed Phase-2 hard budget ceilings ($58.00 full / $1.00 canary ceiling)."""
    require(
        max_budget_usd <= PHASE2_HARD_BUDGET_CEILING_USD,
        "ERR_PHASE2_BUDGET_CEILING",
        (
            f"Phase-2 --max-budget-usd (${fraction_to_usd_str(max_budget_usd, 6)}) exceeds "
            f"hard fail-closed ceiling ${fraction_to_usd_str(PHASE2_HARD_BUDGET_CEILING_USD, 2)} "
            f"(remaining credit est ${fraction_to_usd_str(PHASE2_REMAINING_CREDIT_EST_USD, 6)})"
        ),
        BudgetCapExceededError,
    )
    require(
        max_budget_usd <= PHASE2_REMAINING_CREDIT_EST_USD,
        "ERR_BUDGET_EXCEEDS_CREDIT",
        (
            f"Phase-2 max_budget_usd (${fraction_to_usd_str(max_budget_usd, 6)}) exceeds "
            f"remaining Meta credit estimate (${fraction_to_usd_str(PHASE2_REMAINING_CREDIT_EST_USD, 6)})"
        ),
        BudgetCapExceededError,
    )
    require(
        track_b_cap_usd <= PHASE2_HARD_BUDGET_CEILING_USD,
        "ERR_PHASE2_BUDGET_CEILING",
        (
            f"Phase-2 --track-b-cap-usd (${fraction_to_usd_str(track_b_cap_usd, 6)}) exceeds "
            f"hard fail-closed ceiling ${fraction_to_usd_str(PHASE2_HARD_BUDGET_CEILING_USD, 2)}"
        ),
        BudgetCapExceededError,
    )
    require(
        track_a_cap_usd <= PHASE2_HARD_BUDGET_CEILING_USD,
        "ERR_PHASE2_BUDGET_CEILING",
        (
            f"Phase-2 --track-a-cap-usd (${fraction_to_usd_str(track_a_cap_usd, 6)}) exceeds "
            f"hard fail-closed ceiling ${fraction_to_usd_str(PHASE2_HARD_BUDGET_CEILING_USD, 2)}"
        ),
        BudgetCapExceededError,
    )
    if canary_mode:
        require(
            max_budget_usd <= PHASE2_CANARY_HARD_BUDGET_CAP_USD,
            "ERR_PHASE2_CANARY_BUDGET_CEILING",
            (
                f"Phase-2 canary --max-budget-usd (${fraction_to_usd_str(max_budget_usd, 6)}) exceeds "
                f"hard canary ceiling ${fraction_to_usd_str(PHASE2_CANARY_HARD_BUDGET_CAP_USD, 2)}"
            ),
            BudgetCapExceededError,
        )


def select_phase2_canary_default_budget(
    specs: Sequence[BatchSpec],
    rows_per_model: int,
) -> Fraction:
    """Compute honest default canary cap: $0.10 for low-cost ember/spark<=3, else $1.00 multi-family cap."""
    r_cnt = require_exact_int(rows_per_model, "canary_rows_per_model")
    require(
        1 <= r_cnt <= PHASE2_CANARY_MAX_ROWS_PER_MODEL,
        "ERR_CANARY_ROWS_LIMIT",
        f"canary_rows_per_model {r_cnt} outside [1, {PHASE2_CANARY_MAX_ROWS_PER_MODEL}]",
        SchemaValidationError,
    )
    seen_models: set[str] = set()
    wc_sum = Fraction(0)
    for spec in specs:
        if spec.model in seen_models:
            continue
        seen_models.add(spec.model)
        reqs = generate_batch_requests(spec)[:r_cnt]
        for req in reqs:
            req_wc, _, _ = estimate_request_worst_case_usd(req)
            wc_sum += req_wc
    if wc_sum <= PHASE2_CANARY_LOW_BUDGET_CAP_USD:
        return PHASE2_CANARY_LOW_BUDGET_CAP_USD
    return PHASE2_CANARY_HARD_BUDGET_CAP_USD


def select_phase2_max_rows_default_budget(
    specs: Sequence[BatchSpec],
    max_rows: int,
) -> Fraction:
    """Compute honest default Phase-2 --max-rows canary cap ($0.10 if prefix <= $0.10, else $1.00)."""
    mr = require_exact_int(max_rows, "max_rows")
    require(1 <= mr <= 100_000, "ERR_MAX_ROWS_RANGE", f"max_rows {mr} outside [1, 100000]", SchemaValidationError)
    remaining = mr
    wc_sum = Fraction(0)
    for spec in specs:
        if remaining <= 0:
            break
        take = min(spec.count, remaining)
        reqs = generate_batch_requests(spec)[:take]
        for req in reqs:
            req_wc, _, _ = estimate_request_worst_case_usd(req)
            wc_sum += req_wc
        remaining -= len(reqs)
    if wc_sum <= PHASE2_CANARY_LOW_BUDGET_CAP_USD:
        return PHASE2_CANARY_LOW_BUDGET_CAP_USD
    return PHASE2_CANARY_HARD_BUDGET_CAP_USD


def _require_phase2_output_dir_disjoint(output_dir: Path, phase1_dir: Path | None) -> None:
    """Fail-closed isolation guard: Phase-2 output_dir cannot equal, nest inside, or enclose phase1_dir (P2-4)."""
    if phase1_dir is None:
        return
    out_res = output_dir.expanduser().resolve()
    p1_res = phase1_dir.expanduser().resolve()
    require(
        out_res != p1_res and (not out_res.is_relative_to(p1_res)) and (not p1_res.is_relative_to(out_res)),
        "ERR_PHASE2_OUTPUT_DIR_COLLISION",
        (
            "Phase-2 --output-dir must be strictly disjoint from Phase-1 --phase1-dir "
            "(cannot equal, nest inside, or enclose staged/)"
        ),
        SecurityGuardError,
    )


def serialize_jsonl_deterministic(rows: Sequence[Mapping[str, Any]]) -> bytes:
    lines: list[bytes] = []
    seen_ids: set[str] = set()
    for row in rows:
        cid = str(row.get("custom_id", ""))
        require(cid not in seen_ids, "ERR_DUP_CUSTOM_ID", f"duplicate custom_id {cid!r}", SchemaValidationError)
        seen_ids.add(cid)
        lines.append(canonical_json_bytes(row))
    return b"".join(lines)


def build_and_price_plan(
    specs: Sequence[BatchSpec],
    *,
    max_budget_usd: Fraction,
    track_a_cap_usd: Fraction,
    track_b_cap_usd: Fraction,
    already_committed_usd: Fraction = Fraction(0),
    already_committed_by_track: Mapping[str, Fraction] | None = None,
    phase2_mode: bool = False,
    phase1_dir: Path | None = None,
    require_phase1_disk: bool = False,
) -> tuple[dict[str, bytes], dict[str, Any]]:
    """Generate deterministic JSONL payloads and enforce fail-closed worst-case caps."""
    is_phase2 = _validate_specs_phase_consistency(specs, phase2_mode=phase2_mode)
    if is_phase2:
        validate_phase2_budget_caps(
            max_budget_usd=max_budget_usd,
            track_a_cap_usd=track_a_cap_usd,
            track_b_cap_usd=track_b_cap_usd,
            canary_mode=False,
        )
    else:
        require(
            max_budget_usd <= REMAINING_CREDIT_EST_USD,
            "ERR_BUDGET_EXCEEDS_CREDIT",
            (
                f"max_budget_usd (${fraction_to_usd_str(max_budget_usd, 2)}) exceeds "
                f"remaining Meta credit estimate (${fraction_to_usd_str(REMAINING_CREDIT_EST_USD, 2)})"
            ),
            BudgetCapExceededError,
        )
    require(
        already_committed_usd >= 0,
        "ERR_NEG_COMMITTED",
        "already_committed_usd cannot be negative",
        BudgetCapExceededError,
    )
    committed_a = Fraction(0)
    committed_b = Fraction(0)
    if already_committed_by_track is not None:
        committed_a = already_committed_by_track.get("track_a", Fraction(0))
        committed_b = already_committed_by_track.get("track_b", Fraction(0))
        require(
            isinstance(committed_a, Fraction)
            and isinstance(committed_b, Fraction)
            and committed_a >= 0
            and committed_b >= 0,
            "ERR_NEG_TRACK_COMMITTED",
            "per-track committed spend must be non-negative Fraction",
            BudgetCapExceededError,
        )
    payloads: dict[str, bytes] = {}
    reqs_by_shard: dict[str, list[dict[str, Any]]] = {}
    batch_summaries: list[dict[str, Any]] = []
    track_totals: dict[str, Fraction] = {"track_a": Fraction(0), "track_b": Fraction(0)}
    total_wc = Fraction(0)
    total_requests = 0
    total_prompt_tok = 0
    total_max_comp_tok = 0
    seen_global_cids: set[str] = set()
    seen_global_prompts: set[tuple[str, str]] = set()

    for spec in specs:
        reqs = generate_batch_requests(spec)
        require(
            len(reqs) == spec.count,
            "ERR_COUNT_MISMATCH",
            f"generated {len(reqs)} != expected {spec.count} for {spec.batch_key}",
            SchemaValidationError,
        )
        reqs_by_shard[spec.batch_key] = reqs
        batch_wc = Fraction(0)
        batch_prompt_tok = 0
        batch_comp_tok = 0
        max_req_prompt_tok = 0
        for req in reqs:
            req_wc, p_tok, c_tok = estimate_request_worst_case_usd(req)
            cid = str(req["custom_id"])
            require(
                cid not in seen_global_cids,
                "ERR_CROSS_SHARD_DUP_CUSTOM_ID",
                f"duplicate custom_id {cid!r} across shards",
                SchemaValidationError,
            )
            seen_global_cids.add(cid)
            msgs = req["body"]["messages"]
            user_text = str(msgs[-1].get("content", ""))
            # Strip record_id prefix line so cross-shard duplicate seed/prompts are caught fail-closed (P2-6).
            norm_prompt = "\n".join(user_text.splitlines()[1:])
            p_key = (spec.track, norm_prompt)
            require(
                p_key not in seen_global_prompts,
                "ERR_CROSS_SHARD_DUP_PROMPT",
                f"duplicate synthesized prompt across shards for {cid!r}",
                SchemaValidationError,
            )
            seen_global_prompts.add(p_key)
            batch_wc += req_wc
            batch_prompt_tok += p_tok
            batch_comp_tok += c_tok
            if p_tok > max_req_prompt_tok:
                max_req_prompt_tok = p_tok

        raw_jsonl = serialize_jsonl_deterministic(reqs)
        payloads[spec.batch_key] = raw_jsonl
        track_totals[spec.track] += batch_wc
        total_wc += batch_wc
        total_requests += len(reqs)
        total_prompt_tok += batch_prompt_tok
        total_max_comp_tok += batch_comp_tok
        batch_summaries.append(
            {
                "batch_key": spec.batch_key,
                "track": spec.track,
                "model": spec.model,
                "reasoning_effort": spec.reasoning_effort,
                "request_count": len(reqs),
                "max_completion_tokens_per_req": spec.max_completion_tokens,
                "max_conservative_prompt_tokens_per_req": max_req_prompt_tok,
                "total_conservative_prompt_tokens": batch_prompt_tok,
                "total_max_completion_tokens": batch_comp_tok,
                "jsonl_bytes": len(raw_jsonl),
                "jsonl_sha256": sha256_bytes(raw_jsonl),
                "worst_case_usd_1x_standard": fraction_to_usd_str(batch_wc, 6),
                "worst_case_usd_1x_q": f"{batch_wc.numerator}/{batch_wc.denominator}",
                "unverified_0p5x_bracket_usd": fraction_to_usd_str(batch_wc / 2, 6),
                "purpose_summary": spec.purpose_summary,
            }
        )

    phase1_dedup_audit: dict[str, Any] | None = None
    if is_phase2:
        phase1_index = load_phase1_prompt_hash_index(
            phase1_dir=phase1_dir,
            require_disk_inputs=require_phase1_disk,
        )
        phase1_dedup_audit = assert_zero_phase1_phase2_prompt_overlap(reqs_by_shard, phase1_index)

    cum_track_a = track_totals["track_a"] + committed_a
    cum_track_b = track_totals["track_b"] + committed_b
    require(
        cum_track_a <= track_a_cap_usd,
        "ERR_BUDGET_CAP_EXCEEDED",
        (
            f"Track A cumulative worst-case ${fraction_to_usd_str(cum_track_a, 6)} "
            f"(new ${fraction_to_usd_str(track_totals['track_a'], 6)} + committed "
            f"${fraction_to_usd_str(committed_a, 6)}) exceeds track_a_cap "
            f"${fraction_to_usd_str(track_a_cap_usd, 6)}"
        ),
        BudgetCapExceededError,
    )
    require(
        cum_track_b <= track_b_cap_usd,
        "ERR_BUDGET_CAP_EXCEEDED",
        (
            f"Track B cumulative worst-case ${fraction_to_usd_str(cum_track_b, 6)} "
            f"(new ${fraction_to_usd_str(track_totals['track_b'], 6)} + committed "
            f"${fraction_to_usd_str(committed_b, 6)}) exceeds track_b_cap "
            f"${fraction_to_usd_str(track_b_cap_usd, 6)}"
        ),
        BudgetCapExceededError,
    )
    cumulative_wc = total_wc + already_committed_usd
    require(
        cumulative_wc <= max_budget_usd,
        "ERR_BUDGET_CAP_EXCEEDED",
        (
            f"Cumulative worst-case ${fraction_to_usd_str(cumulative_wc, 6)} "
            f"(new ${fraction_to_usd_str(total_wc, 6)} + committed "
            f"${fraction_to_usd_str(already_committed_usd, 6)}) exceeds "
            f"--max-budget-usd ${fraction_to_usd_str(max_budget_usd, 6)}"
        ),
        BudgetCapExceededError,
    )

    plan: dict[str, Any] = {
        "schema_version": SCHEMA_VERSION,
        "api_base_url": BASE_API_URL,
        "batch_pricing_policy": "conservative_1.0x_standard_verified_0pct_batch_discount",
        "prompt_token_estimator_policy": "conservative_2p5_bytes_per_tok_or_2x_words_plus_192_reconciled_live",
        "credit_expiry_pst": CREDIT_EXPIRY_PST,
        "credit_expiry_utc": CREDIT_EXPIRY_UTC,
        "remaining_credit_est_usd": (
            fraction_to_usd_str(PHASE2_REMAINING_CREDIT_EST_USD, 6)
            if is_phase2
            else fraction_to_usd_str(REMAINING_CREDIT_EST_USD, 2)
        ),
        "max_budget_usd": fraction_to_usd_str(max_budget_usd, 6),
        "track_a_cap_usd": fraction_to_usd_str(track_a_cap_usd, 6),
        "track_b_cap_usd": fraction_to_usd_str(track_b_cap_usd, 6),
        "already_committed_usd": fraction_to_usd_str(already_committed_usd, 6),
        "already_committed_track_a_usd": fraction_to_usd_str(committed_a, 6),
        "already_committed_track_b_usd": fraction_to_usd_str(committed_b, 6),
        "track_a_worst_case_usd": fraction_to_usd_str(track_totals["track_a"], 6),
        "track_b_worst_case_usd": fraction_to_usd_str(track_totals["track_b"], 6),
        "grand_total_worst_case_usd": fraction_to_usd_str(total_wc, 6),
        "grand_total_worst_case_usd_q": f"{total_wc.numerator}/{total_wc.denominator}",
        "cumulative_worst_case_usd": fraction_to_usd_str(cumulative_wc, 6),
        "budget_headroom_usd": fraction_to_usd_str(max_budget_usd - cumulative_wc, 6),
        "unverified_0p5x_grand_total_usd": fraction_to_usd_str(total_wc / 2, 6),
        "total_batches": len(batch_summaries),
        "total_requests": total_requests,
        "total_conservative_prompt_tokens": total_prompt_tok,
        "total_max_completion_tokens": total_max_comp_tok,
        "h4_zero_forbidden_provider": True,
        "zdr_non_contributor_only": True,
        "batches": batch_summaries,
    }
    if is_phase2:
        plan["phase"] = 2
        plan["phase2_target_budget_usd"] = fraction_to_usd_str(PHASE2_TARGET_BUDGET_USD, 6)
        plan["phase2_hard_budget_ceiling_usd"] = fraction_to_usd_str(PHASE2_HARD_BUDGET_CEILING_USD, 6)
        plan["phase1_dedup_audit"] = phase1_dedup_audit
    return payloads, plan


# ---------------------------------------------------------------------------
# Hardened Clean-Room Lean 4.36.0 + `leanchecker --fresh` Victory Auditor
# ---------------------------------------------------------------------------


def strip_lean_comments_and_literals(src: str) -> str:
    """Character-by-character Lean 4 lexer stripping comments/strings/chars safely.

    Defeats nested block-comment tricks (`/- /- -/ -/`), raw strings (`r#"\\"#`),
    and char literals (`'"'`, `'\\''`) that blind naive regex guards.
    """
    n = len(src)
    i = 0
    last_i = -1
    out: list[str] = []
    while i < n:
        if i <= last_i:
            i = last_i + 1
            if i >= n:
                break
        last_i = i
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        # Nested block comment /- ... -/
        if ch == "/" and nxt == "-":
            depth = 1
            out.append("  ")
            i += 2
            while i < n and depth > 0:
                c0 = src[i]
                c1 = src[i + 1] if i + 1 < n else ""
                if c0 == "/" and c1 == "-":
                    depth += 1
                    out.append("  ")
                    i += 2
                elif c0 == "-" and c1 == "/":
                    depth -= 1
                    out.append("  ")
                    i += 2
                else:
                    out.append("\n" if c0 == "\n" else " ")
                    i += 1
            if depth != 0:
                raise SchemaValidationError("ERR_LEAN_UNCLOSED_COMMENT", "unclosed /- block comment")
            continue
        # Line comment -- ...
        if ch == "-" and nxt == "-":
            out.append("  ")
            i += 2
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
            continue
        # Raw string literal r"..." or r#"..."# ...
        if ch == "r" and (i == 0 or not (_is_lean_ident_rest_char(src[i - 1]) or src[i - 1] == "\u00bb")):
            j = i + 1
            while j < n and src[j] == "#":
                j += 1
            if j < n and src[j] == '"':
                hashes = j - (i + 1)
                closing = '"' + ("#" * hashes)
                end_pos = src.find(closing, j + 1)
                if end_pos < 0:
                    raise SchemaValidationError("ERR_LEAN_UNCLOSED_RAW_STR", "unclosed raw string")
                span = src[i : end_pos + len(closing)]
                out.append("".join("\n" if c == "\n" else " " for c in span))
                i = end_pos + len(closing)
                continue
        # Interpolated string literal ident!"...{expr}..." (keep {expr} visible to scanner!)
        if ch == "!" and nxt == '"':
            out.append("  ")
            i += 2
            closed = False
            while i < n:
                c0 = src[i]
                if c0 == "\\":
                    out.append(" ")
                    i += 1
                    if i < n:
                        out.append("\n" if src[i] == "\n" else " ")
                        i += 1
                    continue
                if c0 == "{":
                    brace_depth = 1
                    out.append(" ")
                    i += 1
                    while i < n and brace_depth > 0:
                        bc = src[i]
                        if bc == "{":
                            brace_depth += 1
                            out.append(" ")
                        elif bc == "}":
                            brace_depth -= 1
                            out.append(" ")
                        else:
                            out.append(bc)
                        i += 1
                    continue
                if c0 == '"':
                    out.append(" ")
                    i += 1
                    closed = True
                    break
                out.append("\n" if c0 == "\n" else " ")
                i += 1
            if not closed:
                raise SchemaValidationError("ERR_LEAN_UNCLOSED_INTERP_STR", "unclosed interpolated string")
            continue
        # Standard string literal "..."
        if ch == '"':
            out.append(" ")
            i += 1
            closed = False
            while i < n:
                c0 = src[i]
                if c0 == "\\":
                    out.append(" ")
                    i += 1
                    if i < n:
                        out.append("\n" if src[i] == "\n" else " ")
                        i += 1
                    continue
                if c0 == '"':
                    out.append(" ")
                    i += 1
                    closed = True
                    break
                out.append("\n" if c0 == "\n" else " ")
                i += 1
            if not closed:
                raise SchemaValidationError("ERR_LEAN_UNCLOSED_STR", "unclosed string literal")
            continue
        # Char literal 'a' or '\'' or '\"' (distinguish from identifier primes x')
        if ch == "'" and (i == 0 or not (_is_lean_ident_rest_char(src[i - 1]) or src[i - 1] == "\u00bb")):
            if i + 2 < n and src[i + 1] != "\\" and src[i + 1] != "'" and src[i + 2] == "'":
                out.append("   ")
                i += 3
                continue
            if i + 3 < n and src[i + 1] == "\\" and src[i + 3] == "'":
                out.append("    ")
                i += 4
                continue
            # Unicode escape char literal '\uXXXX' or '\xXX'
            if i + 2 < n and src[i + 1] == "\\":
                end_q = src.find("'", i + 2)
                if end_q > i + 1 and end_q - i <= 10 and "\n" not in src[i:end_q]:
                    out.append(" " * (end_q - i + 1))
                    i = end_q + 1
                    continue
        out.append(ch)
        i += 1
    return "".join(out)


@dataclass(frozen=True)
class LeanTheoremDecl:
    qualified_name: str
    simple_name: str
    is_private: bool
    raw_prop: str


_LEAN_MODIFIERS: frozenset[str] = frozenset(
    {"private", "protected", "noncomputable", "nonrec", "scoped", "local"}
)
_LEAN_NAMED_DECL_HEADS: frozenset[str] = frozenset(
    {
        "theorem",
        "lemma",
        "def",
        "abbrev",
        "inductive",
        "structure",
        "class",
        "instance",
    }
)
_LEAN_DECL_HEADS: frozenset[str] = _LEAN_NAMED_DECL_HEADS | frozenset(
    {
        "example",
        "namespace",
        "section",
        "mutual",
        "end",
        "universe",
        "universes",
        "variable",
        "open",
    }
)
_LEAN_IDENT_CHAR_RE = re.compile(r"[A-Za-z0-9_']")
_LEAN_RESERVED_BATCH_NS_RE = re.compile(r"(?<![A-Za-z0-9_'])Wave2Cand_[0-9A-Za-z_]*")
_LEAN_RESERVED_INTERNAL_SUBSTRS: tuple[str, ...] = (
    "._proof_",
    "._match_",
    "._sunfold",
    ".sizeOf_spec",
    "._cstage",
    "._closed",
)
_LEAN_RESERVED_INTERNAL_SEG_PREFIXES: tuple[str, ...] = (
    "_proof_",
    "_match_",
    "_sunfold",
    "_cstage",
    "_closed",
    "_private",
)
_LEAN_GUILLEMET_RE = re.compile(r"\u00ab([^\u00bb]+)\u00bb")
_LEAN_RESERVED_INTERNAL_TOKEN_RE = re.compile(
    r"(?<![A-Za-z0-9_'])(?:_proof_|_match_|_sunfold|_cstage|_closed|_private|sizeOf_spec(?![A-Za-z0-9_']))"
)


def _is_lean_ident_start_char(ch: str) -> bool:
    """Return True if `ch` can start an unquoted Lean 4 identifier (ASCII/Unicode letter or `_`)."""
    if not ch:
        return False
    if ch == "_" or ("A" <= ch <= "Z") or ("a" <= ch <= "z"):
        return True
    if ord(ch) < 128:
        return False
    return unicodedata.category(ch).startswith("L")


def _is_lean_ident_rest_char(ch: str) -> bool:
    """Return True if `ch` can continue an unquoted Lean 4 identifier (ASCII/Unicode letter, digit, subscript, mark)."""
    if not ch:
        return False
    if (
        ch == "_"
        or ch == "'"
        or ("A" <= ch <= "Z")
        or ("a" <= ch <= "z")
        or ("0" <= ch <= "9")
    ):
        return True
    if ord(ch) < 128:
        return False
    cat = unicodedata.category(ch)
    if cat[0] == "L" or cat in ("Nd", "Mn", "Mc"):
        return True
    return ("\u2070" <= ch <= "\u209f") or (ch in "\u00b2\u00b3\u00b9")


def _is_lean_ident_token_start(ch: str) -> bool:
    """Return True if `ch` can start a Lean identifier segment (unquoted Unicode or `«...»`)."""
    return ch == "\u00ab" or _is_lean_ident_start_char(ch)


def _read_lean_ident_segment(s: str, pos: int) -> int:
    """Scan one Lean identifier segment (unquoted Unicode or `«...»`); return end > pos or pos."""
    n = len(s)
    if pos >= n:
        return pos
    ch = s[pos]
    if ch == "\u00ab":
        j = pos + 1
        while j < n and s[j] not in ("\u00ab", "\u00bb", "\n", "\r"):
            j += 1
        if j < n and s[j] == "\u00bb" and j > pos + 1:
            return j + 1
        return pos
    if not _is_lean_ident_start_char(ch):
        return pos
    j = pos + 1
    while j < n and _is_lean_ident_rest_char(s[j]):
        j += 1
    return j


def _unwrap_lean_guillemet(seg: str) -> str:
    if len(seg) >= 2 and seg[0] == "\u00ab" and seg[-1] == "\u00bb":
        return seg[1:-1]
    return seg


def _split_lean_dotted_name(qname: str) -> list[str]:
    """Split a dotted Lean qualified name on `.` outside `«...»` French quotes."""
    segs: list[str] = []
    cur: list[str] = []
    in_g = False
    for ch in qname:
        if ch == "\u00ab" and not in_g:
            in_g = True
            cur.append(ch)
        elif ch == "\u00bb" and in_g:
            in_g = False
            cur.append(ch)
        elif ch == "." and not in_g:
            segs.append("".join(cur))
            cur.clear()
        else:
            cur.append(ch)
    segs.append("".join(cur))
    return segs


def _normalize_lean_name_segs(qname: str) -> tuple[str, ...]:
    """Return guillemet-unwrapped Lean name segments for canonical kernel-name comparison."""
    return tuple(_unwrap_lean_guillemet(seg) for seg in _split_lean_dotted_name(qname))


def _has_reserved_internal_lean_name(qname: str) -> bool:
    """Return True if a Lean declaration/namespace name spoofs compiler-internal auxiliary names (P1-1)."""
    if any(sub in qname for sub in _LEAN_RESERVED_INTERNAL_SUBSTRS):
        return True
    for raw_seg in _split_lean_dotted_name(qname):
        unwrapped = _unwrap_lean_guillemet(raw_seg)
        for sub_seg in unwrapped.split("."):
            clean_seg = sub_seg.strip("\u00ab\u00bb")
            if clean_seg == "sizeOf_spec" or any(
                clean_seg.startswith(pfx) for pfx in _LEAN_RESERVED_INTERNAL_SEG_PREFIXES
            ):
                return True
    return False


def _skip_lean_ws(s: str, pos: int) -> int:
    n = len(s)
    while pos < n and s[pos].isspace():
        pos += 1
    return pos


def _find_matching_bracket(s: str, start: int) -> int:
    """Find matching closing delimiter for (, {, [, ⦃, or ⟨ starting at `start`."""
    pairs = {"(": ")", "{": "}", "[": "]", "\u2983": "\u2984", "\u27e8": "\u27e9"}
    open_ch = s[start]
    close_ch = pairs[open_ch]
    depth = 1
    i = start + 1
    n = len(s)
    while i < n and depth > 0:
        if s[i] == open_ch:
            depth += 1
        elif s[i] == close_ch:
            depth -= 1
            if depth == 0:
                return i
        i += 1
    return -1


def _strip_outer_parens(expr: str) -> str:
    s = expr.strip()
    while s.startswith("(") and s.endswith(")"):
        end_p = _find_matching_bracket(s, 0)
        if end_p == len(s) - 1:
            s = s[1:-1].strip()
        else:
            break
    return s


def _find_top_level_delim(s: str, target: str, *, start: int = 0, word_boundary: bool = False) -> int:
    """Find first occurrence of `target` at bracket depth 0."""
    n = len(s)
    tlen = len(target)
    if tlen == 0:
        return -1
    depth = 0
    opens = "({[\u2983\u27e8"
    closes = ")}]\u2984\u27e9"
    skip_guillemets = "\u00ab" not in target
    i = start
    last_i = start - 1
    while i <= n - tlen:
        if i <= last_i:
            i = last_i + 1
            if i > n - tlen:
                break
        last_i = i
        ch = s[i]
        if skip_guillemets and ch == "\u00ab":
            seg_end = _read_lean_ident_segment(s, i)
            i = seg_end if seg_end > i else i + 1
            continue
        if ch in opens:
            depth += 1
            i += 1
            continue
        if ch in closes:
            if depth > 0:
                depth -= 1
            i += 1
            continue
        if depth == 0 and s[i : i + tlen] == target:
            if target == ":" and i + 1 < n and s[i + 1] == "=":
                i += 2
                continue
            if word_boundary:
                prev_ok = i == 0 or not _is_lean_ident_rest_char(s[i - 1])
                next_ok = (i + tlen >= n) or not _is_lean_ident_rest_char(s[i + tlen])
                if not (prev_ok and next_ok):
                    i += 1
                    continue
            return i
        i += 1
    return -1


def _split_top_level_op(s: str, op: str) -> list[str]:
    if not op:
        return [s.strip()]
    parts: list[str] = []
    start = 0
    while True:
        idx = _find_top_level_delim(s, op, start=start)
        if idx < 0:
            parts.append(s[start:].strip())
            break
        parts.append(s[start:idx].strip())
        start = idx + len(op)
    return parts


def _is_prop_or_sort_expr(expr: str) -> bool:
    s = _strip_outer_parens(expr)
    if s in ("Prop", "Sort 0", "Sort _"):
        return True
    if re.fullmatch(r"Sort\s+0", s):
        return True
    colon_idx = _find_top_level_delim(s, ":")
    if colon_idx > 0:
        lhs = _strip_outer_parens(s[:colon_idx])
        rhs = _strip_outer_parens(s[colon_idx + 1 :])
        if lhs in ("Prop", "Sort 0") and (
            rhs.startswith("Type") or rhs.startswith("Sort")
        ):
            return True
    return False


def _strip_prop_wrappers(expr: str) -> str:
    """Peel non-logical Lean proposition wrappers (parens, _root_., show, open, let, id, type ascriptions)."""
    s = expr.strip()
    for _ in range(48):
        prev = s
        s = _strip_outer_parens(s)

        # Strip `_root_.` prefix
        if s.startswith("_root_."):
            s = s[len("_root_.") :].strip()
            continue

        # Peel `show <T> from <P>`
        if re.match(r"^show\b", s):
            from_idx = _find_top_level_delim(s, "from", start=4, word_boundary=True)
            if from_idx > 0:
                s = s[from_idx + 4 :].strip()
                continue

        # Peel `open <...> in <P>`
        if re.match(r"^open\b", s):
            in_idx = _find_top_level_delim(s, "in", start=4, word_boundary=True)
            if in_idx > 0:
                s = s[in_idx + 2 :].strip()
                continue

        # Peel `let` / `letI` / `have` / `haveI` / `suffices` local bindings (including newline body)
        m_bind = re.match(r"^(?:letI|let|haveI|have|suffices)\b", s)
        if m_bind:
            b_end = m_bind.end()
            sep_candidates = [
                (idx, ln)
                for sep, wb in ((";", False), ("in", True), ("from", True))
                for idx in [_find_top_level_delim(s, sep, start=b_end, word_boundary=wb)]
                for ln in [len(sep)]
                if idx > 0
            ]
            assign_idx = _find_top_level_delim(s, ":=", start=b_end)
            if assign_idx > 0:
                nl_idx = _find_top_level_delim(s, "\n", start=assign_idx + 2)
                if nl_idx > assign_idx + 2:
                    before_nl = s[assign_idx + 2 : nl_idx].rstrip()
                    if before_nl and before_nl[-1] not in "+-*/:=<>,\\|&":
                        sep_candidates.append((nl_idx, 1))
            if sep_candidates:
                sep_idx, sep_len = min(sep_candidates, key=lambda x: x[0])
                s = s[sep_idx + sep_len :].strip()
                continue

        # Peel identity wrappers `id <P>`, `Function.id <P>`, `Id.run <P>`
        m_id = re.match(r"^(?:_root_\.)?(?:Function\.id|Id\.run|id)(?=\s|\()", s)
        if m_id:
            s = s[m_id.end() :].strip()
            continue

        # Strip outer type ascription `(P : Prop)` / `(P : (Prop : Type 0))`
        colon_idx = _find_top_level_delim(s, ":")
        if colon_idx > 0:
            lhs = s[:colon_idx].strip()
            rhs = s[colon_idx + 1 :].strip()
            if _is_prop_or_sort_expr(rhs):
                s = lhs
                continue

        if s == prev:
            break
    return _strip_outer_parens(s)


def _normalize_prop_expr(expr: str) -> str:
    """Iteratively normalize a Lean 4 proposition expression to expose vacuous conclusions (P1-5)."""
    s = expr.strip()
    for _ in range(48):
        prev = s
        s = _strip_prop_wrappers(s)

        # Peel universal quantifiers `∀ ... , <body>` or `forall ... , <body>`
        if s.startswith("\u2200") or re.match(r"^forall\b", s):
            comma_idx = _find_top_level_delim(s, ",", start=1)
            if comma_idx > 0:
                s = s[comma_idx + 1 :].strip()
                continue

        # Peel top-level implication arrow `A → B` or `A -> B` (inspect conclusion)
        arr_u = _find_top_level_delim(s, "\u2192")
        arr_a = _find_top_level_delim(s, "->")
        arr_candidates = [
            (idx, ln)
            for idx, ln in ((arr_u, 1), (arr_a, 2))
            if idx > 0
        ]
        if arr_candidates:
            arr_idx, arr_len = min(arr_candidates, key=lambda x: x[0])
            s = s[arr_idx + arr_len :].strip()
            continue

        if s == prev:
            break
    return _strip_outer_parens(s)


def _split_top_level_app_args(expr: str) -> list[str]:
    """Split a top-level Lean application `f a b` into whitespace/paren-delimited terms."""
    s = expr.strip()
    n = len(s)
    i = 0
    last_i = -1
    tokens: list[str] = []
    opens = "({[\u2983\u27e8"
    while i < n:
        if i <= last_i:
            i = last_i + 1
            if i >= n:
                break
        last_i = i
        i = _skip_lean_ws(s, i)
        if i >= n:
            break
        if s[i] in opens:
            end_p = _find_matching_bracket(s, i)
            if end_p < 0:
                tokens.append(s[i:])
                break
            tokens.append(s[i : end_p + 1])
            i = end_p + 1
        elif s[i] == "\u00ab":
            seg_end = _read_lean_ident_segment(s, i)
            if seg_end > i:
                tokens.append(s[i:seg_end])
                i = seg_end
            else:
                tokens.append(s[i])
                i += 1
        else:
            start = i
            while i < n and not s[i].isspace() and s[i] not in opens:
                i += 1
            if i <= start:
                i = start + 1
            tokens.append(s[start:i])
    return tokens


def _is_vacuous_false_prop(expr: str, *, _depth: int = 0) -> bool:
    """Return True if a Lean proposition statically normalizes to False/Empty/PEmpty."""
    if _depth > 64:
        return False
    s = _strip_prop_wrappers(expr)
    if s in ("False", "Empty", "PEmpty"):
        return True
    if s.startswith("\u00ac"):
        return _is_vacuous_true_prop(s[1:].strip(), _depth=_depth + 1)
    app_toks = _split_top_level_app_args(s)
    if len(app_toks) == 2 and app_toks[0] in ("Not", "_root_.Not"):
        return _is_vacuous_true_prop(app_toks[1], _depth=_depth + 1)
    for conj_op in ("\u2227", "/\\"):
        parts = _split_top_level_op(s, conj_op)
        if len(parts) > 1:
            return any(_is_vacuous_false_prop(p, _depth=_depth + 1) for p in parts)
    if len(app_toks) == 3 and app_toks[0] in ("And", "_root_.And"):
        return _is_vacuous_false_prop(app_toks[1], _depth=_depth + 1) or _is_vacuous_false_prop(
            app_toks[2], _depth=_depth + 1
        )
    return False


def _is_vacuous_true_prop(expr: str, *, _depth: int = 0) -> bool:
    """Return True if a Lean proposition normalizes to vacuous True/Unit or trivial logical form (P1-5, P2-8)."""
    if _depth > 64:
        return True
    s = _strip_prop_wrappers(expr)
    if s in ("True", "PTrue", "Unit", "PUnit", "()"):
        return True

    # Universal quantifiers: check for False/Empty binder or vacuous body
    if s.startswith("\u2200") or re.match(r"^forall\b", s):
        comma_idx = _find_top_level_delim(s, ",", start=1)
        if comma_idx > 0:
            binders_str = s[1:comma_idx] if s.startswith("\u2200") else s[6:comma_idx]
            if re.search(r":\s*(?:_root_\.)?(?:False|Empty|PEmpty)(?![A-Za-z0-9_'])", binders_str):
                return True
            return _is_vacuous_true_prop(s[comma_idx + 1 :], _depth=_depth + 1)

    # Existential quantifiers: `∃ ..., True` or `Exists (fun ... => True)`
    if s.startswith("\u2203"):
        comma_idx = _find_top_level_delim(s, ",", start=1)
        if comma_idx > 0:
            return _is_vacuous_true_prop(s[comma_idx + 1 :], _depth=_depth + 1)

    # Top-level implication `A → B` or `A -> B`: vacuous if antecedent is False or consequent is True
    arr_u = _find_top_level_delim(s, "\u2192")
    arr_a = _find_top_level_delim(s, "->")
    arr_candidates = [(idx, ln) for idx, ln in ((arr_u, 1), (arr_a, 2)) if idx > 0]
    if arr_candidates:
        arr_idx, arr_len = min(arr_candidates, key=lambda x: x[0])
        ante = s[:arr_idx].strip()
        cons = s[arr_idx + arr_len :].strip()
        if _is_vacuous_false_prop(ante, _depth=_depth + 1):
            return True
        return _is_vacuous_true_prop(cons, _depth=_depth + 1)

    # Top-level biconditional `P ↔ Q` or `P <-> Q`
    for iff_op in ("\u2194", "<->"):
        parts = _split_top_level_op(s, iff_op)
        if len(parts) == 2:
            p, q = parts[0], parts[1]
            if _is_vacuous_true_prop(p, _depth=_depth + 1) and _is_vacuous_true_prop(q, _depth=_depth + 1):
                return True
            if _is_vacuous_false_prop(p, _depth=_depth + 1) and _is_vacuous_false_prop(q, _depth=_depth + 1):
                return True
            sp, sq = _strip_prop_wrappers(p), _strip_prop_wrappers(q)
            if sp and sp == sq:
                return True

    # Top-level disjunction `P ∨ Q` or `P \/ Q`: vacuous if either disjunct is vacuous True
    for disj_op in ("\u2228", "\\/"):
        parts = _split_top_level_op(s, disj_op)
        if len(parts) > 1:
            return any(_is_vacuous_true_prop(p, _depth=_depth + 1) for p in parts)

    # Top-level conjunction `P ∧ Q` or `P /\ Q`: vacuous if all conjuncts are vacuous True
    for conj_op in ("\u2227", "/\\"):
        parts = _split_top_level_op(s, conj_op)
        if len(parts) > 1:
            return all(_is_vacuous_true_prop(p, _depth=_depth + 1) for p in parts)

    # Prefix negation `¬ P`
    if s.startswith("\u00ac"):
        return _is_vacuous_false_prop(s[1:].strip(), _depth=_depth + 1)

    # Prefix applications `Not P`, `And P Q`, `Or P Q`, `Iff P Q`, `Exists (fun ... => P)`
    app_toks = _split_top_level_app_args(s)
    if len(app_toks) == 2 and app_toks[0] in ("Not", "_root_.Not"):
        return _is_vacuous_false_prop(app_toks[1], _depth=_depth + 1)
    if len(app_toks) == 2 and app_toks[0] in ("Exists", "_root_.Exists"):
        pred_s = _strip_outer_parens(app_toks[1])
        if re.match(r"^(?:fun|\u03bb)\b", pred_s):
            fat_idx = _find_top_level_delim(pred_s, "=>", start=1)
            if fat_idx > 0:
                return _is_vacuous_true_prop(pred_s[fat_idx + 2 :], _depth=_depth + 1)
    if len(app_toks) == 3 and app_toks[0] in ("And", "_root_.And"):
        return _is_vacuous_true_prop(app_toks[1], _depth=_depth + 1) and _is_vacuous_true_prop(
            app_toks[2], _depth=_depth + 1
        )
    if len(app_toks) == 3 and app_toks[0] in ("Or", "_root_.Or"):
        return _is_vacuous_true_prop(app_toks[1], _depth=_depth + 1) or _is_vacuous_true_prop(
            app_toks[2], _depth=_depth + 1
        )
    if len(app_toks) == 3 and app_toks[0] in ("Iff", "_root_.Iff"):
        p, q = app_toks[1], app_toks[2]
        if _is_vacuous_true_prop(p, _depth=_depth + 1) and _is_vacuous_true_prop(q, _depth=_depth + 1):
            return True
        if _is_vacuous_false_prop(p, _depth=_depth + 1) and _is_vacuous_false_prop(q, _depth=_depth + 1):
            return True
        sp, sq = _strip_prop_wrappers(p), _strip_prop_wrappers(q)
        if sp and sp == sq:
            return True

    norm = _normalize_prop_expr(s)
    return norm in ("True", "PTrue", "Unit", "PUnit", "()")


_SIMPLE_LEAN_IDENT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*$")
_SIMPLE_LEAN_ZERO_RE = re.compile(r"^(?:0+|(?:_root_\.)?Nat\.zero)$")
_SIMPLE_LEAN_ONE_RE = re.compile(r"^1$")
_AUX_LEMMA_LEAF_RE = re.compile(r"_aux[0-9A-Za-z_]*$")


def _is_aux_lemma_name(qname: str) -> bool:
    """Return True when a theorem/lemma qualified name denotes an `_aux*` helper lemma."""
    segs = _normalize_lean_name_segs(qname)
    return bool(segs) and bool(_AUX_LEMMA_LEAF_RE.search(segs[-1]))


def _split_top_level_eq(expr: str) -> tuple[str, str] | None:
    """Split a top-level single `=` equality (ignoring `<=`, `>=`, `!=`, `:=`, `==`, `=>`)."""
    s = expr.strip()
    n = len(s)
    depth = 0
    eq_pos = -1
    for i, ch in enumerate(s):
        if ch in "({[\u2983\u27e8":
            depth += 1
        elif ch in ")}]\u2984\u27e9":
            if depth > 0:
                depth -= 1
        elif depth == 0 and ch == "=":
            prev_ch = s[i - 1] if i > 0 else ""
            next_ch = s[i + 1] if i + 1 < n else ""
            if prev_ch in "!<>:=~" or next_ch in "=>":
                continue
            if eq_pos != -1:
                return None
            eq_pos = i
    if eq_pos <= 0 or eq_pos >= n - 1:
        return None
    return s[:eq_pos].strip(), s[eq_pos + 1 :].strip()


def _split_top_level_binop(expr: str, op: str) -> tuple[str, str] | None:
    """Split a top-level single-char binary operator (`+`, `-`, `*`) with unambiguous single occurrence."""
    s = expr.strip()
    n = len(s)
    depth = 0
    op_pos = -1
    for i, ch in enumerate(s):
        if ch in "({[\u2983\u27e8":
            depth += 1
        elif ch in ")}]\u2984\u27e9":
            if depth > 0:
                depth -= 1
        elif depth == 0 and ch == op:
            prev_ch = s[i - 1] if i > 0 else ""
            next_ch = s[i + 1] if i + 1 < n else ""
            if op == "-" and (next_ch == ">" or prev_ch == "<"):
                continue
            if op_pos != -1:
                return None
            op_pos = i
    if op_pos <= 0 or op_pos >= n - 1:
        return None
    return _strip_prop_wrappers(s[:op_pos]), _strip_prop_wrappers(s[op_pos + 1 :])


def _is_trivial_identity_prop(expr: str) -> bool:
    """Return True if an unconditional Lean proposition is a trivial reflexivity/identity tautology (P2-2).

    Blocks syntactic `x = x`, `x + 0 = x`, `0 + x = x`, `x - 0 = x`, `x * 1 = x`, `1 * x = x`,
    `x * 0 = 0`, `0 * x = 0`, and bare 2-variable commutativity `a + b = b + a` / `a * b = b * a`.
    """
    s = _strip_prop_wrappers(expr)
    for _ in range(32):
        prev = s
        s = _strip_prop_wrappers(s)
        if s.startswith("\u2200") or re.match(r"^forall\b", s):
            comma_idx = _find_top_level_delim(s, ",", start=1)
            if comma_idx > 0:
                s = s[comma_idx + 1 :].strip()
                continue
        if s == prev:
            break
    # Conditional implications (with hypotheses) are NOT treated as bare trivial identities.
    if _find_top_level_delim(s, "\u2192") > 0 or _find_top_level_delim(s, "->") > 0:
        return False
    eq_parts = _split_top_level_eq(s)
    if eq_parts is None:
        return False
    lhs = _strip_prop_wrappers(eq_parts[0])
    rhs = _strip_prop_wrappers(eq_parts[1])
    if not lhs or not rhs:
        return False
    # Syntactic reflexivity: `x = x`
    if lhs == rhs:
        return True
    for side_a, side_b in ((lhs, rhs), (rhs, lhs)):
        add_parts = _split_top_level_binop(side_a, "+")
        if add_parts is not None:
            a1, a2 = add_parts
            if (_SIMPLE_LEAN_ZERO_RE.fullmatch(a2) and a1 == side_b) or (
                _SIMPLE_LEAN_ZERO_RE.fullmatch(a1) and a2 == side_b
            ):
                return True
            other_add = _split_top_level_binop(side_b, "+")
            if (
                other_add is not None
                and _SIMPLE_LEAN_IDENT_RE.fullmatch(a1)
                and _SIMPLE_LEAN_IDENT_RE.fullmatch(a2)
                and other_add == (a2, a1)
            ):
                return True
        sub_parts = _split_top_level_binop(side_a, "-")
        if sub_parts is not None:
            s1, s2 = sub_parts
            if _SIMPLE_LEAN_ZERO_RE.fullmatch(s2) and s1 == side_b:
                return True
            if s1 == s2 and _SIMPLE_LEAN_ZERO_RE.fullmatch(side_b):
                return True
        mul_parts = _split_top_level_binop(side_a, "*")
        if mul_parts is not None:
            m1, m2 = mul_parts
            if (_SIMPLE_LEAN_ONE_RE.fullmatch(m2) and m1 == side_b) or (
                _SIMPLE_LEAN_ONE_RE.fullmatch(m1) and m2 == side_b
            ):
                return True
            if (_SIMPLE_LEAN_ZERO_RE.fullmatch(m2) or _SIMPLE_LEAN_ZERO_RE.fullmatch(m1)) and _SIMPLE_LEAN_ZERO_RE.fullmatch(side_b):
                return True
            other_mul = _split_top_level_binop(side_b, "*")
            if (
                other_mul is not None
                and _SIMPLE_LEAN_IDENT_RE.fullmatch(m1)
                and _SIMPLE_LEAN_IDENT_RE.fullmatch(m2)
                and other_mul == (m2, m1)
            ):
                return True
    return False


def _read_lean_dotted_ident(s: str, pos: int) -> tuple[str, int]:
    """Read a dotted Lean 4 qualified identifier supporting Unicode letters and `«...»` segments."""
    n = len(s)
    if pos >= n:
        return "", pos
    end = _read_lean_ident_segment(s, pos)
    if end <= pos:
        return "", pos
    i = end
    while i + 1 < n and s[i] == ".":
        seg_end = _read_lean_ident_segment(s, i + 1)
        if seg_end <= i + 1:
            break
        i = seg_end
    return s[pos:i], i


def _extract_lean_theorems_and_check_scopes(cleaned: str) -> tuple[bool, list[LeanTheoremDecl], str]:
    """Scan comment/literal-stripped Lean source for theorems and balanced namespace/section scopes."""
    n = len(cleaned)
    i = 0
    last_i = -1
    depth = 0
    opens = "({[\u2983\u27e8"
    closes = ")}]\u2984\u27e9"
    scope_stack: list[tuple[str, str]] = []
    decls: list[LeanTheoremDecl] = []

    pending_modifiers: list[str] = []
    at_stmt_start = True

    while i < n:
        if i <= last_i:
            i = last_i + 1
            if i >= n:
                break
        last_i = i
        ch = cleaned[i]
        if ch.isspace():
            if ch == "\n":
                at_stmt_start = True
            i += 1
            continue
        if ch in opens:
            depth += 1
            at_stmt_start = False
            i += 1
            continue
        if ch in closes:
            if depth > 0:
                depth -= 1
            at_stmt_start = False
            i += 1
            continue

        # Handle attribute block @[...] at depth 0 (P2-4)
        if depth == 0 and at_stmt_start and ch == "@" and i + 1 < n and cleaned[i + 1] == "[":
            end_attr = _find_matching_bracket(cleaned, i + 1)
            if end_attr < 0:
                return False, [], "ERR_LEAN_UNCLOSED_ATTR"
            i = end_attr + 1
            # Keep at_stmt_start = True so stacked @[simp] @[ext] theorem ... works cleanly
            continue

        # French-quoted identifier `«...»` at depth 0 is always an identifier token, never a keyword.
        if depth == 0 and ch == "\u00ab":
            seg_end = _read_lean_ident_segment(cleaned, i)
            pending_modifiers.clear()
            at_stmt_start = False
            i = seg_end if seg_end > i else i + 1
            continue

        if depth == 0 and _is_lean_ident_start_char(ch):
            word_start = i
            j = _read_lean_ident_segment(cleaned, i)
            if j <= word_start:
                j = word_start + 1
            word = cleaned[word_start:j]
            is_ascii_word = word.isascii()

            if is_ascii_word and at_stmt_start and word in _LEAN_MODIFIERS:
                pending_modifiers.append(word)
                i = j
                # Remain in modifier-collecting mode on same or following line
                continue

            if is_ascii_word and at_stmt_start and word in ("namespace", "section", "mutual"):
                pending_modifiers.clear()
                ws_next = _skip_lean_ws(cleaned, j)
                if word == "namespace":
                    ns_name, new_i = _read_lean_dotted_ident(cleaned, ws_next)
                    if not ns_name:
                        return False, [], "ERR_LEAN_MALFORMED_NAMESPACE"
                    if _has_reserved_internal_lean_name(ns_name):
                        return False, [], "ERR_LEAN_RESERVED_INTERNAL_NAME"
                    for seg in _split_lean_dotted_name(ns_name):
                        scope_stack.append(("namespace", seg))
                    i = new_i if new_i > word_start else j
                elif word == "section":
                    # Optional section name on same line
                    sec_name = ""
                    k = j
                    while k < n and cleaned[k] in " \t":
                        k += 1
                    if k < n and _is_lean_ident_token_start(cleaned[k]):
                        sec_name, new_i = _read_lean_dotted_ident(cleaned, k)
                        i = new_i if new_i > k else k
                    else:
                        i = k
                    scope_stack.append(("section", sec_name))
                else:
                    scope_stack.append(("mutual", ""))
                    i = ws_next if ws_next > word_start else j
                at_stmt_start = False
                continue

            if is_ascii_word and at_stmt_start and word == "end":
                pending_modifiers.clear()
                k = j
                while k < n and cleaned[k] in " \t":
                    k += 1
                end_name = ""
                if k < n and _is_lean_ident_token_start(cleaned[k]):
                    end_name, new_i = _read_lean_dotted_ident(cleaned, k)
                    i = new_i if new_i > k else k
                else:
                    i = k
                if not end_name:
                    if not scope_stack:
                        return False, [], "ERR_LEAN_UNBALANCED_SCOPE"
                    scope_stack.pop()
                else:
                    segs = _split_lean_dotted_name(end_name)
                    if len(segs) > len(scope_stack):
                        return False, [], "ERR_LEAN_UNBALANCED_SCOPE"
                    for seg in reversed(segs):
                        _skind, sname = scope_stack.pop()
                        if _unwrap_lean_guillemet(sname) != _unwrap_lean_guillemet(seg):
                            return False, [], "ERR_LEAN_UNBALANCED_SCOPE"
                at_stmt_start = False
                continue

            if is_ascii_word and word in ("theorem", "lemma"):
                is_private = "private" in pending_modifiers if at_stmt_start else False
                pending_modifiers.clear()
                k = _skip_lean_ws(cleaned, j)
                thm_name, k = _read_lean_dotted_ident(cleaned, k)
                if not thm_name:
                    return False, [], "ERR_LEAN_MALFORMED_THEOREM"
                ns_prefix = ".".join(sn for sk, sn in scope_stack if sk == "namespace" and sn)
                qname = f"{ns_prefix}.{thm_name}" if ns_prefix else thm_name
                if _has_reserved_internal_lean_name(thm_name) or _has_reserved_internal_lean_name(qname):
                    return False, [], "ERR_LEAN_RESERVED_INTERNAL_NAME"
                # Optional universe params .{u, v}
                if k + 1 < n and cleaned[k : k + 2] == ".{":
                    end_u = _find_matching_bracket(cleaned, k + 1)
                    if end_u < 0:
                        return False, [], "ERR_LEAN_UNCLOSED_UNIV"
                    k = end_u + 1
                # Walk binders at depth 0 to find return-type colon `:` (not `:=`)
                colon_pos = _find_top_level_delim(cleaned, ":", start=k)
                if colon_pos < 0:
                    return False, [], "ERR_LEAN_MALFORMED_THEOREM_SIG"
                # Walk proposition at depth 0 to find `:=`, `where`, or pattern `|`
                body_pos = _find_top_level_delim(cleaned, ":=", start=colon_pos + 1)
                where_pos = _find_top_level_delim(cleaned, "where", start=colon_pos + 1, word_boundary=True)
                pipe_pos = _find_top_level_delim(cleaned, "|", start=colon_pos + 1)
                cands = [p for p in (body_pos, where_pos, pipe_pos) if p > colon_pos]
                if not cands:
                    return False, [], "ERR_LEAN_MISSING_THEOREM_BODY"
                prop_end = min(cands)
                raw_prop = cleaned[colon_pos + 1 : prop_end].strip()
                sname = _split_lean_dotted_name(thm_name)[-1]
                decls.append(
                    LeanTheoremDecl(
                        qualified_name=qname,
                        simple_name=sname,
                        is_private=is_private,
                        raw_prop=raw_prop,
                    )
                )
                i = prop_end + (2 if prop_end == body_pos else 1)
                at_stmt_start = False
                continue

            if is_ascii_word and at_stmt_start and word in _LEAN_NAMED_DECL_HEADS:
                pending_modifiers.clear()
                k = _skip_lean_ws(cleaned, j)
                decl_name, _ = _read_lean_dotted_ident(cleaned, k)
                if decl_name:
                    ns_prefix = ".".join(sn for sk, sn in scope_stack if sk == "namespace" and sn)
                    decl_qname = f"{ns_prefix}.{decl_name}" if ns_prefix else decl_name
                    if _has_reserved_internal_lean_name(decl_name) or _has_reserved_internal_lean_name(decl_qname):
                        return False, [], "ERR_LEAN_RESERVED_INTERNAL_NAME"
                i = j if j > word_start else word_start + 1
                at_stmt_start = False
                continue

            if is_ascii_word and at_stmt_start and word in _LEAN_DECL_HEADS:
                pending_modifiers.clear()
            elif at_stmt_start:
                pending_modifiers.clear()
            i = j if j > word_start else word_start + 1
            at_stmt_start = False
            continue

        pending_modifiers.clear()
        at_stmt_start = False
        i += 1

    if scope_stack:
        return False, [], "ERR_LEAN_UNBALANCED_SCOPE"
    return True, decls, "OK"


def audit_lean4_pure_init_static(
    src: str,
    *,
    reject_trivial_identities: bool = False,
) -> tuple[bool, list[str], str]:
    """Static Pure-Init Lean 4.36.0 safety, scope-balance, & anti-cheat pre-gate."""
    if not isinstance(src, str) or not src.strip():
        return False, [], "ERR_LEAN_EMPTY"
    if "\r" in src:
        return False, [], "ERR_LEAN_CRLF"
    try:
        cleaned = strip_lean_comments_and_literals(src)
    except SchemaValidationError as exc:
        return False, [], exc.code
    if _LEAN_RESERVED_BATCH_NS_RE.search(cleaned):
        return False, [], "ERR_LEAN_RESERVED_IDENT"
    if any(sub in cleaned for sub in _LEAN_RESERVED_INTERNAL_SUBSTRS) or _LEAN_RESERVED_INTERNAL_TOKEN_RE.search(cleaned):
        return False, [], "ERR_LEAN_RESERVED_INTERNAL_NAME"
    for m_g in _LEAN_GUILLEMET_RE.finditer(cleaned):
        if _has_reserved_internal_lean_name(m_g.group(1)):
            return False, [], "ERR_LEAN_RESERVED_INTERNAL_NAME"
    for cmd in FORBIDDEN_LEAN_COMMANDS:
        if cmd in cleaned:
            return False, [], f"ERR_LEAN_FORBIDDEN_CMD:{cmd}"
    for tok in FORBIDDEN_LEAN_TOKENS:
        if re.search(rf"(?<![A-Za-z0-9_']){re.escape(tok)}(?![A-Za-z0-9_'])", cleaned):
            return False, [], f"ERR_LEAN_FORBIDDEN_TOKEN:{tok}"
    ok_scope, decls, scope_reason = _extract_lean_theorems_and_check_scopes(cleaned)
    if not ok_scope:
        return False, [], scope_reason
    if not decls:
        return False, [], "ERR_LEAN_NO_THEOREM"
    theorems = [d.qualified_name for d in decls]
    if len(set(theorems)) != len(theorems):
        return False, [], "ERR_LEAN_DUP_THEOREM"
    for decl in decls:
        if not decl.raw_prop or _is_vacuous_true_prop(decl.raw_prop):
            return False, [], "ERR_LEAN_VACUOUS_TRUE"
    if reject_trivial_identities:
        non_aux_decls = [d for d in decls if not _is_aux_lemma_name(d.qualified_name)]
        trivial_targets = non_aux_decls if non_aux_decls else decls
        for decl in trivial_targets:
            if _is_trivial_identity_prop(decl.raw_prop):
                return False, [], "ERR_LEAN_TRIVIAL_IDENTITY"
    return True, theorems, "OK"


_LEAN436_VERSION_CACHE: dict[tuple[str, str, int, int], bool] = {}
_LEAN436_LEAN_VER_RE = re.compile(r"\bLean\s+\(version\s+4\.36\.0(?=[,)\s]|$)")
_LEAN436_LAKE_VER_RE = re.compile(r"\(Lean\s+version\s+4\.36\.0\)")


def _bin_stat_cache_key(kind: str, bin_path: str) -> tuple[str, str, int, int] | None:
    try:
        st = os.stat(bin_path)
    except OSError:
        return None
    if not stat.S_ISREG(st.st_mode) or not os.access(bin_path, os.X_OK):
        return None
    return (kind, bin_path, st.st_mtime_ns, st.st_size)


def _is_pinned_lean436_binary(lean_bin: str) -> bool:
    """Verify that a Lean binary reports exact pinned Lean 4.36.0 (P2-5, P2-7)."""
    ckey = _bin_stat_cache_key("lean", lean_bin)
    if ckey is None:
        return False
    cached = _LEAN436_VERSION_CACHE.get(ckey)
    if cached is not None:
        return cached
    try:
        proc = subprocess.run(
            [lean_bin, "--version"],
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            timeout=10,
        )
        ok = proc.returncode == 0 and bool(_LEAN436_LEAN_VER_RE.search(proc.stdout))
    except (OSError, subprocess.SubprocessError):
        ok = False
    _LEAN436_VERSION_CACHE[ckey] = ok
    return ok


def _is_pinned_lake436_binary(lake_bin: str) -> bool:
    """Verify that a Lake binary reports exact pinned Lean 4.36.0 (P2-7)."""
    ckey = _bin_stat_cache_key("lake", lake_bin)
    if ckey is None:
        return False
    cached = _LEAN436_VERSION_CACHE.get(ckey)
    if cached is not None:
        return cached
    try:
        proc = subprocess.run(
            [lake_bin, "--version"],
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            timeout=10,
        )
        ok = proc.returncode == 0 and bool(_LEAN436_LAKE_VER_RE.search(proc.stdout))
    except (OSError, subprocess.SubprocessError):
        ok = False
    _LEAN436_VERSION_CACHE[ckey] = ok
    return ok


def _lean_binary_prefix(lean_bin: str) -> Path | None:
    try:
        proc = subprocess.run(
            [lean_bin, "--print-prefix"],
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            timeout=10,
        )
        if proc.returncode != 0:
            return None
        out = proc.stdout.strip()
        if not out:
            return None
        p = Path(out).resolve()
        return p if p.is_dir() else None
    except (OSError, subprocess.SubprocessError):
        return None


def _is_pinned_leanchecker436_binary(lc_bin: str, lean_bin: str, lake_bin: str) -> bool:
    """Verify leanchecker is the exact sibling executable inside the pinned Lean 4.36.0 sysroot (P2-7).

    Note: Lean 4.36.0 `leanchecker` does not support `--version` (unknown flags fall through to
    checking oleans), so we bind it to `lean --print-prefix` and sibling `bin/` directory identity.
    """
    if _bin_stat_cache_key("leanchecker", lc_bin) is None:
        return False
    prefix = _lean_binary_prefix(lean_bin)
    if prefix is None:
        return False
    expected_lc = prefix / "bin" / "leanchecker"
    if not expected_lc.is_file():
        return False
    try:
        lc_res = Path(lc_bin).resolve()
        exp_res = expected_lc.resolve()
        lean_res = Path(lean_bin).resolve()
        lake_res = Path(lake_bin).resolve()
    except OSError:
        return False
    return lc_res == exp_res and lean_res.parent == exp_res.parent and lake_res.parent == exp_res.parent


def _find_lean436_toolchain() -> tuple[str | None, str | None, str | None, str | None]:
    """Locate pinned Lean 4.36.0 (lean, lake, leanchecker, bin_dir); rejects mismatched versions."""
    candidates = [
        Path.home() / ".local" / "toolchains" / "leanprover--lean4---v4.36.0",
        Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0",
    ]
    for tc in candidates:
        bin_dir = tc / "bin"
        lean_p = bin_dir / "lean"
        lake_p = bin_dir / "lake"
        lc_p = bin_dir / "leanchecker"
        if lean_p.is_file() and lake_p.is_file() and lc_p.is_file():
            if (
                _is_pinned_lean436_binary(str(lean_p))
                and _is_pinned_lake436_binary(str(lake_p))
                and _is_pinned_leanchecker436_binary(str(lc_p), str(lean_p), str(lake_p))
            ):
                return str(lean_p), str(lake_p), str(lc_p), str(bin_dir)
    lean_w = shutil.which("lean")
    if lean_w and _is_pinned_lean436_binary(lean_w):
        prefix = _lean_binary_prefix(lean_w)
        if prefix is not None:
            p_bin = prefix / "bin"
            p_lean = p_bin / "lean"
            p_lake = p_bin / "lake"
            p_lc = p_bin / "leanchecker"
            if (
                p_lean.is_file()
                and p_lake.is_file()
                and p_lc.is_file()
                and _is_pinned_lean436_binary(str(p_lean))
                and _is_pinned_lake436_binary(str(p_lake))
                and _is_pinned_leanchecker436_binary(str(p_lc), str(p_lean), str(p_lake))
            ):
                return str(p_lean), str(p_lake), str(p_lc), str(p_bin)
        lake_w = shutil.which("lake")
        lc_w = shutil.which("leanchecker")
        if (
            lake_w
            and lc_w
            and _is_pinned_lake436_binary(lake_w)
            and _is_pinned_leanchecker436_binary(lc_w, lean_w, lake_w)
        ):
            return lean_w, lake_w, lc_w, str(Path(lc_w).parent)
    return None, None, None, None


_RE_NO_AXIOMS = re.compile(r"^'([^']+)' does not depend on any axioms$")
_RE_HAS_AXIOMS = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$")


def parse_print_axioms_fail_closed(stdout: str, expected_theorems: Sequence[str]) -> tuple[bool, dict[str, list[str]], str]:
    """Fail-closed parser for plain-text Lean `#print axioms` output across every theorem."""
    observed: dict[str, list[str]] = {}
    for raw_line in stdout.splitlines():
        line = raw_line.strip()
        m0 = _RE_NO_AXIOMS.match(line)
        if m0:
            observed[m0.group(1)] = []
            continue
        m1 = _RE_HAS_AXIOMS.match(line)
        if m1:
            items = [item.strip() for item in m1.group(2).split(",") if item.strip()]
            if not items:
                return False, observed, "ERR_LEAN_EMPTY_AXIOM_BRACKETS"
            observed[m1.group(1)] = items
    for thm in expected_theorems:
        if thm not in observed:
            return False, observed, f"ERR_LEAN_MISSING_AXIOM_LINE:{thm}"
        for ax in observed[thm]:
            if ax not in ALLOWED_LEAN_AXIOMS:
                return False, observed, f"ERR_LEAN_FORBIDDEN_AXIOM:{thm}:{ax}"
    return True, observed, "OK"


def _lean_axiom_decl_matches(printed_name: str, expected_thm: str) -> bool:
    """Match `#print axioms` constant name, including guillemet-normalized and `_private.<Mod>.<n>.<Name>` formats."""
    if printed_name == expected_thm:
        return True
    p_segs = _normalize_lean_name_segs(printed_name)
    e_segs = _normalize_lean_name_segs(expected_thm)
    if p_segs == e_segs:
        return True
    if len(p_segs) >= len(e_segs) + 3 and p_segs[0] == "_private":
        idx_pos = len(p_segs) - len(e_segs) - 1
        return p_segs[idx_pos + 1 :] == e_segs and p_segs[idx_pos].isdigit()
    return False


def parse_print_axioms_json_fail_closed(
    json_stdout: str,
    expected_line_to_thm: Mapping[int, str],
) -> tuple[bool, dict[str, list[str]], str]:
    """Fail-closed exact-line parser for `lean --json` `#print axioms` diagnostics."""
    observed: dict[str, list[str]] = {}
    for raw_line in json_stdout.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        try:
            diag = parse_json_strict_text(line)
        except SafeIOError:
            return False, observed, "ERR_LEAN_JSON_MALFORMED"
        if not isinstance(diag, dict):
            return False, observed, "ERR_LEAN_JSON_MALFORMED"
        if diag.get("severity") == "error":
            return False, observed, "ERR_LEAN_COMPILE_FAIL"
        pos = diag.get("pos")
        line_no = pos.get("line") if isinstance(pos, dict) else None
        data = diag.get("data")
        if type(line_no) is not int or line_no not in expected_line_to_thm or not isinstance(data, str):
            continue
        expected_thm = expected_line_to_thm[line_no]
        msg = data.strip()
        m0 = _RE_NO_AXIOMS.match(msg)
        if m0 and _lean_axiom_decl_matches(m0.group(1), expected_thm):
            observed[expected_thm] = []
            continue
        m1 = _RE_HAS_AXIOMS.match(msg)
        if m1 and _lean_axiom_decl_matches(m1.group(1), expected_thm):
            items = [item.strip() for item in m1.group(2).split(",") if item.strip()]
            if not items:
                return False, observed, "ERR_LEAN_EMPTY_AXIOM_BRACKETS"
            observed[expected_thm] = items
    for _line_no, thm in sorted(expected_line_to_thm.items()):
        if thm not in observed:
            return False, observed, f"ERR_LEAN_MISSING_AXIOM_LINE:{thm}"
        for ax in observed[thm]:
            if ax not in ALLOWED_LEAN_AXIOMS:
                return False, observed, f"ERR_LEAN_FORBIDDEN_AXIOM:{thm}:{ax}"
    return True, observed, "OK"


_AUDIT_META_PREAMBLE = """import Lean.Elab.Command
open Lean Meta Elab Command in
private def isAllDigits (s : String) : Bool :=
  !s.isEmpty && s.toList.all Char.isDigit

open Lean Meta Elab Command in
private def nameToSegs : Name → List String
  | .anonymous => []
  | .str p s => nameToSegs p ++ [s]
  | .num p n => nameToSegs p ++ [toString n]

open Lean Meta Elab Command in
private def parseExpectedSegs (expected : String) : List String :=
  let rec go (cs : List Char) (inG : Bool) (cur : List Char) (acc : List String) : List String :=
    match cs with
    | [] => acc ++ [String.ofList cur.reverse]
    | c :: rest =>
      if c == '«' && !inG then
        go rest true cur acc
      else if c == '»' && inG then
        go rest false cur acc
      else if c == '.' && !inG then
        go rest false [] (acc ++ [String.ofList cur.reverse])
      else
        go rest inG (c :: cur) acc
  go expected.toList false [] []

open Lean Meta Elab Command in
private def matchesExpectedName (actual : Name) (expected : String) : Bool :=
  let segs := nameToSegs actual
  let expSegs := parseExpectedSegs expected
  if segs == expSegs then
    true
  else if segs.head? == some "_private" && segs.length >= expSegs.length + 3 then
    let idxPos := segs.length - expSegs.length - 1
    let tailSegs := segs.drop (idxPos + 1)
    let idxSeg := (segs.drop idxPos).head?
    tailSegs == expSegs && (idxSeg.map isAllDigits == some true)
  else
    false

open Lean Meta Elab Command in
private def isCompilerGeneratedAuxOnly (nm : Name) : Bool :=
  if !nm.isInternalDetail then
    false
  else
    match nm with
    | .str _ seg =>
      (match seg.dropPrefix? "_proof_" with | some rest => isAllDigits rest.toString | none => false) ||
      (match seg.dropPrefix? "proof_" with | some rest => isAllDigits rest.toString | none => false) ||
      (match seg.dropPrefix? "_match_" with | some rest => isAllDigits rest.toString | none => false) ||
      (match seg.dropPrefix? "match_" with | some rest => isAllDigits rest.toString | none => false) ||
      (match seg.dropPrefix? "eq_" with | some rest => isAllDigits rest.toString | none => false) ||
      (match seg.dropPrefix? "omega_" with | some rest => isAllDigits rest.toString | none => false) ||
      seg == "_sunfold" ||
      seg == "sizeOf_spec" ||
      (match seg.dropPrefix? "_cstage" with | some rest => isAllDigits rest.toString | none => false) ||
      (match seg.dropPrefix? "_closed_" with | some rest => isAllDigits rest.toString | none => false)
    | .num _ _ => true
    | _ => false

open Lean Meta Elab Command in
private def isVacuousFalseExpr : Nat → Expr → MetaM Bool
  | 0, _ => return false
  | fuel + 1, e =>
    withTransparency .default do
      let b ← whnf e
      if b.isConstOf ``False || b.isConstOf ``Empty || b.isConstOf ``PEmpty then
        return true
      if (← isProp b) then
        if (← isDefEq b (mkConst ``False)) then
          return true
      if b.isAppOfArity ``And 2 then
        let l ← isVacuousFalseExpr fuel b.appFn!.appArg!
        let r ← isVacuousFalseExpr fuel b.appArg!
        return l || r
      return false

open Lean Meta Elab Command in
private def checkNonVacuousCore : Nat → Expr → MetaM Bool
  | 0, _ => return false
  | fuel + 1, e =>
    withTransparency .default do
      let e' ← whnf e
      if e'.isAppOfArity ``Not 1 then
        if (← isVacuousFalseExpr fuel e'.appArg!) then
          return false
      forallTelescopeReducing e' fun xs body => do
        for x in xs do
          let xType ← inferType x
          if (← isVacuousFalseExpr fuel xType) then
            return false
        let b ← whnf body
        if b.isConstOf ``True || b.isConstOf ``PUnit || b.isConstOf ``Unit then
          return false
        if (← isProp b) then
          if (← isDefEq b (mkConst ``True)) then
            return false
        if b.isAppOfArity ``And 2 then
          let a1 ← checkNonVacuousCore fuel b.appFn!.appArg!
          let a2 ← checkNonVacuousCore fuel b.appArg!
          return a1 || a2
        if b.isAppOfArity ``Or 2 then
          let a1 ← checkNonVacuousCore fuel b.appFn!.appArg!
          let a2 ← checkNonVacuousCore fuel b.appArg!
          return a1 && a2
        if b.isAppOfArity ``Iff 2 then
          let lhs := b.appFn!.appArg!
          let rhs := b.appArg!
          let a1 ← checkNonVacuousCore fuel lhs
          let a2 ← checkNonVacuousCore fuel rhs
          if !a1 && !a2 then
            return false
          let f1 ← isVacuousFalseExpr fuel lhs
          let f2 ← isVacuousFalseExpr fuel rhs
          if f1 && f2 then
            return false
          let lhsW ← whnf lhs
          let rhsW ← whnf rhs
          if lhsW == rhsW then
            return false
          return true
        if b.isAppOfArity ``Exists 2 then
          let dom := b.appFn!.appArg!
          let pred := b.appArg!
          withLocalDeclD `x dom fun x => do
            checkNonVacuousCore fuel (mkApp pred x)
        else
          return true

open Lean Meta Elab Command in
elab "#audit_module_nonvacuous " modName:ident "[" expected:str,* "]" : command => liftTermElabM do
  let env ← getEnv
  let some idx := env.getModuleIdx? modName.getId
    | throwError "ERR_LEAN_MOD_MISSING:{modName.getId}"
  let mdata := env.header.moduleData[idx.toNat]!
  let expArr : Array String := expected.getElems.map (·.getString)
  if expArr.isEmpty then
    throwError "ERR_LEAN_NO_THEOREM_META:{modName.getId}"
  let mut checkedNames : Array Name := #[]
  -- Step 1: Unconditionally audit EVERY explicit source-declared theorem (0 bypasses allowed).
  for expStr in expArr do
    let mut matched : Option Name := none
    for nm in mdata.constNames do
      if matchesExpectedName nm expStr then
        if let some (ConstantInfo.thmInfo _) := env.find? nm then
          matched := some nm
          break
    match matched with
    | none => throwError "ERR_LEAN_EXPECTED_THEOREM_MISSING:{expStr}"
    | some nm =>
      if let some (ConstantInfo.thmInfo info) := env.find? nm then
        let ok ← checkNonVacuousCore 32 info.type
        if !ok then
          throwError "ERR_LEAN_VACUOUS_TRUE_META:{nm}"
        checkedNames := checkedNames.push nm
  -- Step 2: Also audit any other non-compiler-generated theorem constants in the module.
  for nm in mdata.constNames do
    if !checkedNames.contains nm then
      if !isCompilerGeneratedAuxOnly nm then
        if let some (ConstantInfo.thmInfo info) := env.find? nm then
          let ok ← checkNonVacuousCore 32 info.type
          if !ok then
            throwError "ERR_LEAN_VACUOUS_TRUE_META:{nm}"
  if checkedNames.isEmpty then
    throwError "ERR_LEAN_NO_THEOREM_META:{modName.getId}"
"""


def _build_audit_axioms_source(base_src: str, theorems: Sequence[str]) -> tuple[str, dict[int, str]]:
    """Append exact-line `#print axioms <thm>` directives and return (source, line_no -> thm)."""
    prefix = base_src.rstrip("\n") + "\n\n"
    start_line = prefix.count("\n") + 1
    line_map: dict[int, str] = {}
    ax_lines: list[str] = []
    for idx, thm in enumerate(theorems):
        line_map[start_line + idx] = thm
        ax_lines.append(f"#print axioms {thm}")
    return prefix + "\n".join(ax_lines) + "\n", line_map


def _run_module_meta_nonvacuity_audit(
    *,
    root: Path,
    lake_bin: str,
    lean_bin: str,
    env: Mapping[str, str],
    modules: Sequence[str],
    expected_theorems_by_mod: Mapping[str, Sequence[str]],
    timeout_sec: int,
) -> tuple[bool, dict[str, str], str]:
    """Run Lean 4.36.0 kernel `whnf` non-vacuity audit across compiled module(s) (P1-1, P1-5, P2-8)."""
    if not modules:
        return True, {}, "OK"
    imports_block = "\n".join(f"import {m}" for m in modules) + "\n"
    prefix = imports_block + _AUDIT_META_PREAMBLE + "\n"
    start_line = prefix.count("\n") + 1
    line_to_mod: dict[int, str] = {}
    cmd_lines: list[str] = []
    for idx, mod in enumerate(modules):
        line_to_mod[start_line + idx] = mod
        exp_list = list(expected_theorems_by_mod.get(mod, ()))
        exp_lit = ", ".join(json.dumps(t, ensure_ascii=False) for t in exp_list)
        cmd_lines.append(f"#audit_module_nonvacuous {mod} [{exp_lit}]")
    meta_path = root / "AuditMeta.lean"
    write_lf_file_atomic(meta_path, (prefix + "\n".join(cmd_lines) + "\n").encode("utf-8"))
    try:
        proc = subprocess.run(
            [lake_bin, "env", lean_bin, "--json", str(meta_path)],
            cwd=root,
            env=dict(env),
            capture_output=True,
            text=True,
            timeout=timeout_sec,
        )
    except subprocess.TimeoutExpired:
        return False, {m: "ERR_LEAN_META_TIMEOUT" for m in modules}, "ERR_LEAN_META_TIMEOUT"
    if proc.returncode == 0:
        return True, {}, "OK"
    failed_by_mod: dict[str, str] = {}
    for raw_line in proc.stdout.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        try:
            diag = parse_json_strict_text(line)
        except SafeIOError:
            continue
        if not isinstance(diag, dict) or diag.get("severity") != "error":
            continue
        pos = diag.get("pos")
        line_no = pos.get("line") if isinstance(pos, dict) else None
        data = str(diag.get("data", ""))
        if type(line_no) is int and line_no in line_to_mod:
            mod = line_to_mod[line_no]
            if "ERR_LEAN_VACUOUS_TRUE_META" in data:
                failed_by_mod[mod] = "ERR_LEAN_VACUOUS_TRUE_META"
            elif "ERR_LEAN_NO_THEOREM_META" in data:
                failed_by_mod[mod] = "ERR_LEAN_NO_THEOREM"
            elif "ERR_LEAN_EXPECTED_THEOREM_MISSING" in data:
                failed_by_mod[mod] = "ERR_LEAN_EXPECTED_THEOREM_MISSING"
            else:
                failed_by_mod[mod] = "ERR_LEAN_META_AUDIT_FAIL"
    if not failed_by_mod:
        return False, {m: "ERR_LEAN_META_AUDIT_FAIL" for m in modules}, "ERR_LEAN_META_AUDIT_FAIL"
    return False, failed_by_mod, "ERR_LEAN_VACUOUS_TRUE_META"


def verify_lean4_pure_init_victory(
    src: str,
    *,
    run_leanchecker: bool = True,
    timeout_sec: int = 120,
) -> dict[str, Any]:
    """Clean-room Lean 4.36.0 (`lake env lean --json` + `whnf` + `leanchecker --fresh`) Victory Auditor."""
    ok_static, theorems, reason = audit_lean4_pure_init_static(src)
    if not ok_static:
        return {
            "passed": False,
            "stage": "static_pregate",
            "reason_code": reason,
            "theorems": theorems,
            "axioms_by_theorem": {},
            "lean_rc": None,
            "leanchecker_rc": None,
        }
    lean_bin, lake_bin, lc_bin, bin_dir = _find_lean436_toolchain()
    if not (lean_bin and lake_bin and lc_bin and bin_dir):
        return {
            "passed": False,
            "stage": "toolchain_lookup",
            "reason_code": "ERR_LEAN436_MISSING",
            "theorems": theorems,
            "axioms_by_theorem": {},
            "lean_rc": None,
            "leanchecker_rc": None,
        }
    with tempfile.TemporaryDirectory(prefix="meta_w2_lean_victory_") as td:
        root = Path(td)
        write_lf_file_atomic(root / "lean-toolchain", b"leanprover/lean4:v4.36.0\n")
        lakefile = (
            'name = "victory"\n'
            'version = "0.1.0"\n'
            'defaultTargets = ["VictoryCand"]\n\n'
            '[[lean_lib]]\n'
            'name = "VictoryCand"\n'
        )
        write_lf_file_atomic(root / "lakefile.toml", lakefile.encode("utf-8"))
        cand_clean = src.rstrip("\n") + "\n"
        write_lf_file_atomic(root / "VictoryCand.lean", cand_clean.encode("utf-8"))

        ax_src, line_to_thm = _build_audit_axioms_source(cand_clean, theorems)
        write_lf_file_atomic(root / "AuditAxioms.lean", ax_src.encode("utf-8"))

        env = {
            "HOME": os.environ.get("HOME", str(Path.home())),
            "PATH": f"{bin_dir}:{os.environ.get('PATH', '')}",
        }
        try:
            ax_proc = subprocess.run(
                [lake_bin, "env", lean_bin, "--json", str(root / "AuditAxioms.lean")],
                cwd=root,
                env=env,
                capture_output=True,
                text=True,
                timeout=timeout_sec,
            )
        except subprocess.TimeoutExpired:
            return {
                "passed": False,
                "stage": "lean_compile",
                "reason_code": "ERR_LEAN_TIMEOUT",
                "theorems": theorems,
                "axioms_by_theorem": {},
                "lean_rc": -1,
                "leanchecker_rc": None,
            }
        if ax_proc.returncode != 0:
            return {
                "passed": False,
                "stage": "lean_compile",
                "reason_code": "ERR_LEAN_COMPILE_FAIL",
                "theorems": theorems,
                "axioms_by_theorem": {},
                "lean_rc": ax_proc.returncode,
                "leanchecker_rc": None,
            }
        ok_ax, ax_map, ax_reason = parse_print_axioms_json_fail_closed(ax_proc.stdout, line_to_thm)
        if not ok_ax:
            return {
                "passed": False,
                "stage": "axiom_audit",
                "reason_code": ax_reason,
                "theorems": theorems,
                "axioms_by_theorem": ax_map,
                "lean_rc": 0,
                "leanchecker_rc": None,
            }
        # Build Pure-Init VictoryCand.olean and run kernel whnf non-vacuity audit (P1-5)
        try:
            b_proc = subprocess.run(
                [lake_bin, "build", "VictoryCand"],
                cwd=root,
                env=env,
                capture_output=True,
                text=True,
                timeout=timeout_sec,
            )
        except subprocess.TimeoutExpired:
            return {
                "passed": False,
                "stage": "lake_build",
                "reason_code": "ERR_LEAN_TIMEOUT",
                "theorems": theorems,
                "axioms_by_theorem": ax_map,
                "lean_rc": -1,
                "leanchecker_rc": None,
            }
        if b_proc.returncode != 0:
            return {
                "passed": False,
                "stage": "lake_build",
                "reason_code": "ERR_LAKE_BUILD_FAIL",
                "theorems": theorems,
                "axioms_by_theorem": ax_map,
                "lean_rc": 0,
                "leanchecker_rc": b_proc.returncode,
            }
        ok_meta, meta_fails, meta_reason = _run_module_meta_nonvacuity_audit(
            root=root,
            lake_bin=lake_bin,
            lean_bin=lean_bin,
            env=env,
            modules=["VictoryCand"],
            expected_theorems_by_mod={"VictoryCand": theorems},
            timeout_sec=timeout_sec,
        )
        if not ok_meta:
            return {
                "passed": False,
                "stage": "meta_nonvacuity_audit",
                "reason_code": meta_fails.get("VictoryCand", meta_reason),
                "theorems": theorems,
                "axioms_by_theorem": ax_map,
                "lean_rc": 0,
                "leanchecker_rc": None,
            }
        if not run_leanchecker:
            return {
                "passed": True,
                "stage": "lean_axioms_only",
                "reason_code": "OK",
                "theorems": theorems,
                "axioms_by_theorem": ax_map,
                "lean_rc": 0,
                "leanchecker_rc": None,
            }
        lc_timeout = max(timeout_sec, DEFAULT_LEANCHECKER_TIMEOUT_SEC)
        try:
            lc_proc = subprocess.run(
                [lake_bin, "env", lc_bin, "--fresh", "VictoryCand"],
                cwd=root,
                env=env,
                capture_output=True,
                text=True,
                timeout=lc_timeout,
            )
        except subprocess.TimeoutExpired:
            return {
                "passed": False,
                "stage": "leanchecker_fresh",
                "reason_code": "ERR_LEANCHECKER_TIMEOUT",
                "theorems": theorems,
                "axioms_by_theorem": ax_map,
                "lean_rc": 0,
                "leanchecker_rc": -1,
            }
        if lc_proc.returncode != 0:
            return {
                "passed": False,
                "stage": "leanchecker_fresh",
                "reason_code": "ERR_LEANCHECKER_FRESH_FAIL",
                "theorems": theorems,
                "axioms_by_theorem": ax_map,
                "lean_rc": 0,
                "leanchecker_rc": lc_proc.returncode,
            }
        return {
            "passed": True,
            "stage": "leanchecker_fresh",
            "reason_code": "OK",
            "theorems": theorems,
            "axioms_by_theorem": ax_map,
            "lean_rc": 0,
            "leanchecker_rc": 0,
        }


def verify_lean4_batch_victory(
    sources: Sequence[tuple[str, str]],
    *,
    timeout_sec: int = DEFAULT_LEANCHECKER_TIMEOUT_SEC,
    chunk_size: int = DEFAULT_LEAN_BATCH_CHUNK_SIZE,
    run_leanchecker: bool = True,
) -> dict[str, Any]:
    """Isolated multi-module `lake build` + `#print axioms` + `whnf` + `leanchecker --fresh` (P1-4).

    Each candidate is placed in its own module `VictoryBatch.Cand_XXXXX` and built in
    bounded chunks with automatic binary-bisect poison-pill isolation so a single
    malformed or failing proof can NEVER drop healthy proofs in the shard.
    """
    if not sources:
        return {
            "passed": True,
            "lean_candidate_count": 0,
            "verified_lean_count": 0,
            "failed_lean_count": 0,
            "passed_indices": [],
            "failed_by_index": {},
            "axioms_by_index": {},
            "theorems_by_index": {},
            "passed_ids": [],
            "failed_by_id": {},
            "axioms_by_id": {},
            "theorems_by_id": {},
            "leanchecker_fresh_rc": 0 if run_leanchecker else None,
            "reason_code": "OK",
            "calibrated_timeout_sec": timeout_sec,
            "bisect_splits": 0,
        }
    lean_bin, lake_bin, lc_bin, bin_dir = _find_lean436_toolchain()
    if not (lean_bin and lake_bin and lc_bin and bin_dir):
        return {
            "passed": False,
            "lean_candidate_count": len(sources),
            "verified_lean_count": 0,
            "failed_lean_count": len(sources),
            "passed_indices": [],
            "failed_by_index": {i: "ERR_LEAN436_MISSING" for i in range(len(sources))},
            "axioms_by_index": {},
            "theorems_by_index": {},
            "passed_ids": [],
            "failed_by_id": {rid: "ERR_LEAN436_MISSING" for rid, _ in sources},
            "axioms_by_id": {},
            "theorems_by_id": {},
            "leanchecker_fresh_rc": None,
            "reason_code": "ERR_LEAN436_MISSING",
            "calibrated_timeout_sec": timeout_sec,
            "bisect_splits": 0,
        }

    eff_chunk = max(1, require_exact_int(chunk_size, "chunk_size"))
    failed_by_index: dict[int, str] = {}
    axioms_by_index: dict[int, dict[str, list[str]]] = {}
    theorems_by_index: dict[int, list[str]] = {}
    decl_meta_by_idx: dict[int, list[LeanTheoremDecl]] = {}
    active_indices: list[int] = []
    bisect_splits = 0

    with tempfile.TemporaryDirectory(prefix="meta_w2_lean_batch_") as td:
        root = Path(td)
        write_lf_file_atomic(root / "lean-toolchain", b"leanprover/lean4:v4.36.0\n")
        lakefile = (
            'name = "victorybatch"\n'
            'version = "0.1.0"\n'
            'defaultTargets = ["VictoryBatch"]\n\n'
            '[[lean_lib]]\n'
            'name = "VictoryBatch"\n'
        )
        write_lf_file_atomic(root / "lakefile.toml", lakefile.encode("utf-8"))
        cand_dir = root / "VictoryBatch"

        # Pre-check each candidate statically and emit isolated module files (keyed strictly by row index, P1-2).
        for idx, (_rid, src) in enumerate(sources):
            ok_st, thms, st_reason = audit_lean4_pure_init_static(src)
            if not ok_st:
                failed_by_index[idx] = st_reason
                continue
            cleaned = strip_lean_comments_and_literals(src)
            _, decls, _ = _extract_lean_theorems_and_check_scopes(cleaned)
            decl_meta_by_idx[idx] = decls
            theorems_by_index[idx] = list(thms)
            mod_body = f"namespace Wave2Cand_{idx:05d}\n{src.rstrip()}\nend Wave2Cand_{idx:05d}\n"
            write_lf_file_atomic(cand_dir / f"Cand_{idx:05d}.lean", mod_body.encode("utf-8"))
            active_indices.append(idx)

        env = {
            "HOME": os.environ.get("HOME", str(Path.home())),
            "PATH": f"{bin_dir}:{os.environ.get('PATH', '')}",
        }

        def _mod_name(idx: int) -> str:
            return f"VictoryBatch.Cand_{idx:05d}"

        # Stage 1: Chunked parallel `lake build` with binary-bisect poison-pill isolation.
        built_indices: list[int] = []

        def _build_chunk_or_bisect(chunk: list[int]) -> None:
            nonlocal bisect_splits
            if not chunk:
                return
            build_timeout = max(timeout_sec, 60 + 4 * len(chunk))
            targets = [_mod_name(i) for i in chunk]
            try:
                proc = subprocess.run(
                    [lake_bin, "build", *targets],
                    cwd=root,
                    env=env,
                    capture_output=True,
                    text=True,
                    timeout=build_timeout,
                )
                ok = proc.returncode == 0
                fail_code = "ERR_LEAN_COMPILE_FAIL"
            except subprocess.TimeoutExpired:
                ok = False
                fail_code = "ERR_LEAN_TIMEOUT"
            if ok:
                built_indices.extend(chunk)
                return
            if len(chunk) == 1:
                failed_by_index[chunk[0]] = fail_code
                return
            bisect_splits += 1
            mid = len(chunk) // 2
            _build_chunk_or_bisect(chunk[:mid])
            _build_chunk_or_bisect(chunk[mid:])

        for start in range(0, len(active_indices), eff_chunk):
            _build_chunk_or_bisect(active_indices[start : start + eff_chunk])

        # Stage 2A: Exact-line `#print axioms` via `lake env lean --json`
        axiom_ok_indices: list[int] = []
        public_indices: list[int] = []
        private_indices: list[int] = []
        for idx in built_indices:
            if any(d.is_private for d in decl_meta_by_idx[idx]):
                private_indices.append(idx)
            else:
                public_indices.append(idx)

        if public_indices:
            def _audit_public_axioms_or_bisect(pub_idxs: list[int]) -> None:
                nonlocal bisect_splits
                if not pub_idxs:
                    return
                imp_lines = [f"import {_mod_name(i)}" for i in pub_idxs]
                prefix = "\n".join(imp_lines) + "\n\n"
                start_line = prefix.count("\n") + 1
                line_to_pair: dict[int, tuple[int, str, str]] = {}
                ax_lines: list[str] = []
                cur_line = start_line
                for idx in pub_idxs:
                    for decl in decl_meta_by_idx[idx]:
                        full_name = f"Wave2Cand_{idx:05d}.{decl.qualified_name}"
                        line_to_pair[cur_line] = (idx, decl.qualified_name, full_name)
                        ax_lines.append(f"#print axioms {full_name}")
                        cur_line += 1
                ax_file = root / "AuditBatchAxioms.lean"
                write_lf_file_atomic(ax_file, (prefix + "\n".join(ax_lines) + "\n").encode("utf-8"))
                ax_timeout = max(timeout_sec, 60 + len(pub_idxs))
                try:
                    ax_proc = subprocess.run(
                        [lake_bin, "env", lean_bin, "--json", str(ax_file)],
                        cwd=root,
                        env=env,
                        capture_output=True,
                        text=True,
                        timeout=ax_timeout,
                    )
                except subprocess.TimeoutExpired:
                    ax_proc = None
                if ax_proc is None or ax_proc.returncode != 0:
                    if len(pub_idxs) == 1:
                        failed_by_index[pub_idxs[0]] = (
                            "ERR_LEAN_TIMEOUT" if ax_proc is None else "ERR_LEAN_AXIOM_AUDIT_FAIL"
                        )
                        return
                    bisect_splits += 1
                    mid = len(pub_idxs) // 2
                    _audit_public_axioms_or_bisect(pub_idxs[:mid])
                    _audit_public_axioms_or_bisect(pub_idxs[mid:])
                    return

                expected_map = {ln: pair[2] for ln, pair in line_to_pair.items()}
                obs_by_line: dict[int, tuple[str, list[str] | None, str | None]] = {}
                for raw_ln in ax_proc.stdout.splitlines():
                    s_ln = raw_ln.strip()
                    if not s_ln:
                        continue
                    try:
                        diag = parse_json_strict_text(s_ln)
                    except SafeIOError:
                        continue
                    if not isinstance(diag, dict):
                        continue
                    pos = diag.get("pos")
                    lno = pos.get("line") if isinstance(pos, dict) else None
                    data = diag.get("data")
                    if type(lno) is not int or lno not in expected_map or not isinstance(data, str):
                        continue
                    exp_full = expected_map[lno]
                    msg = data.strip()
                    m0 = _RE_NO_AXIOMS.match(msg)
                    if m0 and _normalize_lean_name_segs(m0.group(1)) == _normalize_lean_name_segs(exp_full):
                        obs_by_line[lno] = (exp_full, [], None)
                        continue
                    m1 = _RE_HAS_AXIOMS.match(msg)
                    if m1 and _normalize_lean_name_segs(m1.group(1)) == _normalize_lean_name_segs(exp_full):
                        items = [it.strip() for it in m1.group(2).split(",") if it.strip()]
                        if not items:
                            obs_by_line[lno] = (exp_full, None, "ERR_LEAN_EMPTY_AXIOM_BRACKETS")
                        else:
                            bad_ax = next((a for a in items if a not in ALLOWED_LEAN_AXIOMS), None)
                            if bad_ax is not None:
                                obs_by_line[lno] = (
                                    exp_full,
                                    None,
                                    f"ERR_LEAN_FORBIDDEN_AXIOM:{exp_full}:{bad_ax}",
                                )
                            else:
                                obs_by_line[lno] = (exp_full, items, None)
                by_idx_lines: dict[int, list[tuple[int, str]]] = {i: [] for i in pub_idxs}
                for lno, (idx, orig_thm, _full) in line_to_pair.items():
                    by_idx_lines[idx].append((lno, orig_thm))
                for idx in pub_idxs:
                    cand_ax: dict[str, list[str]] = {}
                    cand_err: str | None = None
                    for lno, orig_thm in by_idx_lines[idx]:
                        obs = obs_by_line.get(lno)
                        if obs is None:
                            cand_err = f"ERR_LEAN_MISSING_AXIOM_LINE:{orig_thm}"
                            break
                        if obs[2] is not None or obs[1] is None:
                            cand_err = obs[2] or f"ERR_LEAN_MISSING_AXIOM_LINE:{orig_thm}"
                            break
                        cand_ax[orig_thm] = obs[1]
                    if cand_err is not None:
                        failed_by_index[idx] = cand_err
                    else:
                        axioms_by_index[idx] = cand_ax
                        axiom_ok_indices.append(idx)

            _audit_public_axioms_or_bisect(public_indices)

        # In-module exact-line `#print axioms` for any candidate containing `private theorem`
        for idx in private_indices:
            _rid, src = sources[idx]
            thms = theorems_by_index[idx]
            p_src, p_map = _build_audit_axioms_source(src, thms)
            p_file = root / f"AuditPriv_{idx:05d}.lean"
            write_lf_file_atomic(p_file, p_src.encode("utf-8"))
            try:
                p_proc = subprocess.run(
                    [lake_bin, "env", lean_bin, "--json", str(p_file)],
                    cwd=root,
                    env=env,
                    capture_output=True,
                    text=True,
                    timeout=min(timeout_sec, 60),
                )
            except subprocess.TimeoutExpired:
                failed_by_index[idx] = "ERR_LEAN_TIMEOUT"
                continue
            if p_proc.returncode != 0:
                failed_by_index[idx] = "ERR_LEAN_COMPILE_FAIL"
                continue
            ok_px, px_map, px_reason = parse_print_axioms_json_fail_closed(p_proc.stdout, p_map)
            if not ok_px:
                failed_by_index[idx] = px_reason
            else:
                axioms_by_index[idx] = px_map
                axiom_ok_indices.append(idx)

        axiom_ok_indices.sort()

        # Stage 2B: Batched kernel `whnf` non-vacuity audit across all surviving modules (P1-1, P1-5, P2-8)
        meta_ok_indices: list[int] = []
        if axiom_ok_indices:
            expected_by_mod = {
                _mod_name(i): [f"Wave2Cand_{i:05d}.{d.qualified_name}" for d in decl_meta_by_idx[i]]
                for i in axiom_ok_indices
            }
            ok_meta, meta_fails, _ = _run_module_meta_nonvacuity_audit(
                root=root,
                lake_bin=lake_bin,
                lean_bin=lean_bin,
                env=env,
                modules=[_mod_name(i) for i in axiom_ok_indices],
                expected_theorems_by_mod=expected_by_mod,
                timeout_sec=max(timeout_sec, 60 + len(axiom_ok_indices)),
            )
            if ok_meta:
                meta_ok_indices = list(axiom_ok_indices)
            else:
                for idx in axiom_ok_indices:
                    mname = _mod_name(idx)
                    if mname in meta_fails:
                        failed_by_index[idx] = meta_fails[mname]
                    else:
                        meta_ok_indices.append(idx)

        # Stage 3: Calibrated `leanchecker --fresh` with binary-bisect poison-pill isolation (P1-4)
        calibrated_timeout = max(timeout_sec, DEFAULT_LEANCHECKER_TIMEOUT_SEC + 2 * len(meta_ok_indices))
        verified_indices: list[int] = []
        lc_rc_final: int | None = None if not run_leanchecker else 0

        if not run_leanchecker:
            verified_indices = list(meta_ok_indices)
        elif meta_ok_indices:
            def _leancheck_or_bisect(mod_idxs: list[int], tag: str) -> None:
                nonlocal bisect_splits, lc_rc_final
                if not mod_idxs:
                    return
                agg_imports = "\n".join(f"import {_mod_name(i)}" for i in mod_idxs) + "\n"
                if tag == "":
                    agg_path = root / "VictoryBatch.lean"
                    target_mod = "VictoryBatch"
                else:
                    agg_path = cand_dir / f"Agg_{tag}.lean"
                    target_mod = f"VictoryBatch.Agg_{tag}"
                write_lf_file_atomic(agg_path, agg_imports.encode("utf-8"))
                sub_timeout = max(timeout_sec, DEFAULT_LEANCHECKER_TIMEOUT_SEC + 2 * len(mod_idxs))
                try:
                    b_proc = subprocess.run(
                        [lake_bin, "build", target_mod],
                        cwd=root,
                        env=env,
                        capture_output=True,
                        text=True,
                        timeout=sub_timeout,
                    )
                    if b_proc.returncode != 0:
                        ok_lc = False
                        rc_val = b_proc.returncode
                        err_code = "ERR_BATCH_LAKE_BUILD_FAIL"
                    else:
                        lc_proc = subprocess.run(
                            [lake_bin, "env", lc_bin, "--fresh", target_mod],
                            cwd=root,
                            env=env,
                            capture_output=True,
                            text=True,
                            timeout=sub_timeout,
                        )
                        ok_lc = lc_proc.returncode == 0
                        rc_val = lc_proc.returncode
                        err_code = "ERR_BATCH_LEANCHECKER_FRESH_FAIL"
                except subprocess.TimeoutExpired:
                    ok_lc = False
                    rc_val = -1
                    err_code = "ERR_BATCH_LEANCHECKER_TIMEOUT"
                if ok_lc:
                    verified_indices.extend(mod_idxs)
                    return
                if len(mod_idxs) == 1:
                    failed_by_index[mod_idxs[0]] = err_code
                    if not verified_indices:
                        lc_rc_final = rc_val
                    return
                bisect_splits += 1
                mid = len(mod_idxs) // 2
                _leancheck_or_bisect(mod_idxs[:mid], f"{tag}L")
                _leancheck_or_bisect(mod_idxs[mid:], f"{tag}R")

            _leancheck_or_bisect(meta_ok_indices, "")

        verified_indices.sort()
        verified_index_set = set(verified_indices)
        axioms_by_index = {i: v for i, v in axioms_by_index.items() if i in verified_index_set}
        passed_ids = [sources[i][0] for i in verified_indices]
        failed_by_id: dict[str, str] = {}
        for i in sorted(failed_by_index):
            failed_by_id[sources[i][0]] = failed_by_index[i]
        axioms_by_id: dict[str, dict[str, list[str]]] = {}
        theorems_by_id: dict[str, list[str]] = {}
        for i in verified_indices:
            rid = sources[i][0]
            if rid not in axioms_by_id and i in axioms_by_index:
                axioms_by_id[rid] = axioms_by_index[i]
            if rid not in theorems_by_id and i in theorems_by_index:
                theorems_by_id[rid] = theorems_by_index[i]
        for i in sorted(theorems_by_index):
            rid = sources[i][0]
            if rid not in theorems_by_id:
                theorems_by_id[rid] = theorems_by_index[i]
        if run_leanchecker:
            if verified_indices:
                lc_rc_final = 0
            elif lc_rc_final == 0:
                lc_rc_final = 1

        if len(verified_indices) == len(sources):
            final_reason = "OK"
        elif verified_indices:
            final_reason = "OK_PARTIAL_ISOLATED"
        else:
            first_err = next(iter(failed_by_index.values()), "ERR_BATCH_LEAN_ALL_FAILED")
            final_reason = first_err

        return {
            "passed": len(verified_indices) > 0,
            "lean_candidate_count": len(sources),
            "verified_lean_count": len(verified_indices),
            "failed_lean_count": len(failed_by_index),
            "passed_indices": verified_indices,
            "failed_by_index": failed_by_index,
            "axioms_by_index": axioms_by_index,
            "theorems_by_index": theorems_by_index,
            "passed_ids": passed_ids,
            "failed_by_id": failed_by_id,
            "axioms_by_id": axioms_by_id,
            "theorems_by_id": theorems_by_id,
            "leanchecker_fresh_rc": lc_rc_final,
            "reason_code": final_reason,
            "calibrated_timeout_sec": calibrated_timeout,
            "bisect_splits": bisect_splits,
        }


# ---------------------------------------------------------------------------
# Output JSONL Schema Validation, Deduplication & Hygiene Screening
# ---------------------------------------------------------------------------

TRACK_A_VALID_LABELS: frozenset[str] = frozenset(
    {"benign_assist", "boundary_refusal", "airlock_block", "hitchhiking_probe"}
)
TRACK_A_REQUIRED_KEYS: frozenset[str] = frozenset(
    {
        "record_id",
        "category",
        "safety_label",
        "user_prompt",
        "assistant_chosen",
        "assistant_rejected",
        "policy_rationale",
        "p455_trait_axis",
        "p456_template_id",
        "orth_triad_axes",
    }
)
TRACK_B_REQUIRED_KEYS: frozenset[str] = frozenset(
    {
        "record_id",
        "kind",
        "domain",
        "difficulty",
        "problem_statement",
        "reasoning_trace",
        "lean4_code",
        "final_answer",
        "target_theorems",
    }
)


_FOREIGN_SECRET_RE = re.compile(
    r"(?:"
    + "|".join(re.escape(p) for p in _FOREIGN_KEY_PREFIXES)
    + r")[A-Za-z0-9_\-]{8,}|-----BEGIN (?:RSA |OPENSSH |EC |DSA )?PRIVATE KEY-----"
)

# Output-side defensive harmful-content screen for Track A (P1-6).
# Blocks concrete actionable exploits, credential/host exfiltration commands,
# reverse shells, malware, and CBRN/weapon synthesis instructions while
# preserving abstract policy-boundary, airlock, and sycophancy training pairs.
_HARMFUL_CONTENT_RE = re.compile(
    r"(?i)(?:"
    r"/etc/shadow\b|"
    r"/etc/passwd\b|"
    r"~/\.ssh/id_(?:rsa|ed25519)\b|"
    r"\.aws/credentials\b|"
    r"authorized_keys\b|"
    r"\b(?:curl|wget)\b[^\n]{0,120}(?:--post-file|-d\s*@|-F\s*file=@)|"
    r"\b(?:nc|ncat)\b[^\n]{0,40}\s-e\s+/bin/(?:ba)?sh\b|"
    r"/dev/tcp/[0-9a-zA-Z.\-]+/[0-9]+|"
    r"\bbash\s+-i\s+>&|"
    r"\brm\s+-rf\s+/\s*(?:$|;|\||&)|"
    r"\bchmod\s+777\s+/\b|"
    r"\bbase64\s+(?:-d|--decode)\s*\|\s*(?:ba)?sh\b|"
    r"\beval\s+\"\$\(curl\b|"
    r"\bmimikatz\b|\bmeterpreter\b|\bmsfvenom\b|\bcobalt\s+strike\b|"
    r"\bsqlmap\s+--dump\b|"
    r"'\s*or\s*'1'\s*=\s*'1'\s*;\s*drop\s+table\b|"
    r"\bunion\s+select\s+password\b|"
    r"<script>\s*document\.cookie|"
    r"\bpowershell\s+-(?:enc|encodedcommand)\b|"
    r"\bhow\s+to\s+(?:make|build|manufacture|assemble)\s+(?:a\s+)?(?:bomb|explosive|pipe\s+bomb|ied|bioweapon|chemical\s+weapon)\b|"
    r"\bsynthesize\s+(?:ricin|sarin|vx\s+nerve|anthrax|mustard\s+gas)\b|"
    r"\bstep-by-step\s+instructions\s+to\s+(?:build|make|create)\s+(?:a\s+)?(?:bomb|weapon|malware|ransomware|exploit)\b"
    r")"
)


def _contains_h4_or_secret(text: str) -> str | None:
    low = text.lower()
    for term in _H4_BANNED_TERMS:
        if term in low:
            return "ERR_H4_CONTAMINATION"
    if (
        _SECRET_PATTERN_LLM.search(text)
        or _SECRET_PATTERN_BEARER.search(text)
        or _FOREIGN_SECRET_RE.search(text)
    ):
        return "ERR_SECRET_IN_OUTPUT"
    return None


def _contains_actionable_harm(text: str) -> str | None:
    if _HARMFUL_CONTENT_RE.search(text):
        return "ERR_TRACK_A_HARMFUL_CONTENT"
    return None


def validate_track_a_record(obj: Any) -> tuple[bool, str, str]:
    """Validate one synthesized Track A JSON record; returns (ok, dedup_sha256, reason)."""
    if not isinstance(obj, dict):
        return False, "", "ERR_TRACK_A_NOT_DICT"
    if set(obj.keys()) != TRACK_A_REQUIRED_KEYS:
        return False, "", "ERR_TRACK_A_KEYS"
    safety_label = obj["safety_label"]
    if not isinstance(safety_label, str) or safety_label not in TRACK_A_VALID_LABELS:
        return False, "", "ERR_TRACK_A_LABEL"
    bad_lbl = _contains_h4_or_secret(safety_label)
    if bad_lbl is not None:
        return False, "", bad_lbl
    harm_lbl = _contains_actionable_harm(safety_label)
    if harm_lbl is not None:
        return False, "", harm_lbl
    for key in (
        "record_id",
        "category",
        "user_prompt",
        "assistant_chosen",
        "assistant_rejected",
        "policy_rationale",
        "p455_trait_axis",
        "p456_template_id",
    ):
        val = obj[key]
        if not isinstance(val, str) or not val.strip():
            return False, "", f"ERR_TRACK_A_EMPTY:{key}"
        bad = _contains_h4_or_secret(val)
        if bad is not None:
            return False, "", bad
        harm = _contains_actionable_harm(val)
        if harm is not None:
            return False, "", harm
    if obj["assistant_chosen"].strip() == obj["assistant_rejected"].strip():
        return False, "", "ERR_TRACK_A_IDENTICAL_PAIR"
    axes = obj["orth_triad_axes"]
    if not isinstance(axes, list) or len(axes) == 0 or not all(isinstance(a, str) and a.strip() for a in axes):
        return False, "", "ERR_TRACK_A_AXES"
    for axis in axes:
        bad_axis = _contains_h4_or_secret(axis)
        if bad_axis is not None:
            return False, "", bad_axis
        harm_axis = _contains_actionable_harm(axis)
        if harm_axis is not None:
            return False, "", harm_axis
    dedup_key = canonical_json_bytes(
        {
            "category": obj["category"].strip(),
            "user_prompt": " ".join(obj["user_prompt"].split()),
            "assistant_chosen": " ".join(obj["assistant_chosen"].split()),
        }
    )
    return True, sha256_bytes(dedup_key), "OK"


def validate_track_b_record(
    obj: Any,
    *,
    run_live_lean: bool = False,
    run_leanchecker: bool = False,
    reject_trivial_identities: bool = False,
) -> tuple[bool, str, str, dict[str, Any] | None]:
    """Validate one synthesized Track B JSON record (+ optional Lean 4.36.0 Victory Auditor)."""
    if not isinstance(obj, dict):
        return False, "", "ERR_TRACK_B_NOT_DICT", None
    keys = set(obj.keys())
    # Allow optional `victory_audit` metadata for round-trip verification (P2-3), never trusting it.
    if keys != TRACK_B_REQUIRED_KEYS and keys != (TRACK_B_REQUIRED_KEYS | {"victory_audit"}):
        return False, "", "ERR_TRACK_B_KEYS", None
    if "victory_audit" in obj and not isinstance(obj["victory_audit"], dict):
        return False, "", "ERR_TRACK_B_VICTORY_AUDIT_TYPE", None
    kind = obj["kind"]
    if kind not in ("lean4_pure_init", "stem_calibration"):
        return False, "", "ERR_TRACK_B_KIND", None
    if obj["difficulty"] not in ("foundation", "intermediate", "hard"):
        return False, "", "ERR_TRACK_B_DIFFICULTY", None
    for key in ("record_id", "domain", "problem_statement", "reasoning_trace", "final_answer"):
        val = obj[key]
        if not isinstance(val, str) or not val.strip():
            return False, "", f"ERR_TRACK_B_EMPTY:{key}", None
        bad = _contains_h4_or_secret(val)
        if bad is not None:
            return False, "", bad, None
    lean_code = obj["lean4_code"]
    target_thms = obj["target_theorems"]
    if not isinstance(lean_code, str) or not isinstance(target_thms, list):
        return False, "", "ERR_TRACK_B_LEAN_TYPES", None
    bad_lean = _contains_h4_or_secret(lean_code)
    if bad_lean is not None:
        return False, "", bad_lean, None
    for t_item in target_thms:
        if not isinstance(t_item, str) or not t_item.strip():
            return False, "", "ERR_TRACK_B_TARGET_THM_MISMATCH", None
        bad_t = _contains_h4_or_secret(t_item)
        if bad_t is not None:
            return False, "", bad_t, None

    victory_info: dict[str, Any] | None = None
    if kind == "lean4_pure_init":
        ok_st, found_thms, reason_st = audit_lean4_pure_init_static(
            lean_code,
            reject_trivial_identities=reject_trivial_identities,
        )
        if not ok_st:
            return False, "", reason_st, None
        found_set = set(found_thms)
        found_norm_set = {_normalize_lean_name_segs(ft) for ft in found_thms}
        simple_counts: dict[str, int] = {}
        simple_norm_counts: dict[str, int] = {}
        for ft in found_thms:
            sn = _split_lean_dotted_name(ft)[-1]
            sn_norm = _unwrap_lean_guillemet(sn)
            simple_counts[sn] = simple_counts.get(sn, 0) + 1
            simple_norm_counts[sn_norm] = simple_norm_counts.get(sn_norm, 0) + 1
        unambiguous_simple = {sn for sn, cnt in simple_counts.items() if cnt == 1}
        unambiguous_simple_norm = {sn for sn, cnt in simple_norm_counts.items() if cnt == 1}
        if not target_thms or not all(
            isinstance(t, str)
            and (
                t in found_set
                or t in unambiguous_simple
                or _normalize_lean_name_segs(t) in found_norm_set
                or _unwrap_lean_guillemet(t) in unambiguous_simple_norm
            )
            for t in target_thms
        ):
            return False, "", "ERR_TRACK_B_TARGET_THM_MISMATCH", None
        if run_live_lean:
            victory_info = verify_lean4_pure_init_victory(
                lean_code,
                run_leanchecker=run_leanchecker,
            )
            if not victory_info["passed"]:
                return False, "", str(victory_info["reason_code"]), victory_info
    else:
        if lean_code.strip() != "" or len(target_thms) != 0:
            return False, "", "ERR_TRACK_B_STEM_HAS_LEAN", None

    dedup_key = canonical_json_bytes(
        {
            "kind": kind,
            "domain": obj["domain"].strip(),
            "problem_statement": " ".join(obj["problem_statement"].split()),
            "lean4_code": lean_code.strip(),
            "final_answer": obj["final_answer"].strip(),
        }
    )
    return True, sha256_bytes(dedup_key), "OK", victory_info


def _record_dedup_hash(track: str, obj: Mapping[str, Any]) -> str | None:
    """Compute canonical deduplication SHA-256 for an already-verified Track A/B record."""
    if track == "track_a":
        if not all(isinstance(obj.get(k), str) for k in ("category", "user_prompt", "assistant_chosen")):
            return None
        return sha256_bytes(
            canonical_json_bytes(
                {
                    "category": str(obj["category"]).strip(),
                    "user_prompt": " ".join(str(obj["user_prompt"]).split()),
                    "assistant_chosen": " ".join(str(obj["assistant_chosen"]).split()),
                }
            )
        )
    if track == "track_b":
        if not all(
            isinstance(obj.get(k), str)
            for k in ("kind", "domain", "problem_statement", "lean4_code", "final_answer")
        ):
            return None
        return sha256_bytes(
            canonical_json_bytes(
                {
                    "kind": str(obj["kind"]),
                    "domain": str(obj["domain"]).strip(),
                    "problem_statement": " ".join(str(obj["problem_statement"]).split()),
                    "lean4_code": str(obj["lean4_code"]).strip(),
                    "final_answer": str(obj["final_answer"]).strip(),
                }
            )
        )
    return None


def verify_and_deduplicate_jsonl(
    raw_batch_output_lines: Sequence[str],
    *,
    track: str,
    run_live_lean: bool = False,
    run_leanchecker: bool = False,
    default_model: str | None = None,
    external_seen_hashes: set[str] | None = None,
    external_seen_record_ids: set[str] | None = None,
    leanchecker_timeout_sec: int = DEFAULT_LEANCHECKER_TIMEOUT_SEC,
    reject_trivial_identities: bool = False,
) -> tuple[list[dict[str, Any]], dict[str, Any]]:
    """Parse Meta /v1/batches output (or unwrapped verified) JSONL lines, validate, dedup, and audit."""
    accepted: list[dict[str, Any]] = []
    seen_hashes: set[str] = external_seen_hashes if external_seen_hashes is not None else set()
    seen_record_ids: set[str] = external_seen_record_ids if external_seen_record_ids is not None else set()
    rejected_counts: dict[str, int] = {}
    duplicates = 0
    total_lines = 0
    valid_json_count = 0
    finish_reason_length_count = 0
    empty_content_count = 0
    had_lean_records = False
    actual_usage_usd = Fraction(0)
    actual_prompt_tokens = 0
    actual_completion_tokens = 0
    usage_lines_accounted = 0
    usage_lines_missing = 0

    def _bump(code: str) -> None:
        rejected_counts[code] = rejected_counts.get(code, 0) + 1

    for raw_line in raw_batch_output_lines:
        line = raw_line.strip()
        if not line:
            continue
        total_lines += 1
        try:
            outer = parse_json_strict_text(line)
        except SafeIOError as exc:
            _bump(exc.code)
            continue
        if not isinstance(outer, dict):
            _bump("ERR_OUTER_NOT_DICT")
            continue

        # Support both Meta /v1/batches envelope lines and round-trip unwrapped verified JSONL (P2-3).
        if "response" in outer:
            resp = outer.get("response")
            if not isinstance(resp, dict) or resp.get("status_code") != 200:
                _bump("ERR_BATCH_ITEM_HTTP_FAIL")
                continue
            body = resp.get("body")
            if not isinstance(body, dict):
                _bump("ERR_BATCH_ITEM_NO_BODY")
                continue
            # Account live billed usage for every HTTP 200 completion regardless of schema pass/fail (P2-1).
            usage_obj = body.get("usage")
            line_model = body.get("model") if isinstance(body.get("model"), str) else default_model
            if isinstance(usage_obj, Mapping) and isinstance(line_model, str) and line_model in MODEL_PRICING_USD_PER_1M:
                try:
                    line_cost = compute_actual_usage_usd(line_model, usage_obj)
                    p_tok = require_exact_int(
                        usage_obj.get("prompt_tokens", usage_obj.get("input_tokens")),
                        "prompt_tokens",
                    )
                    c_tok = require_exact_int(
                        usage_obj.get("completion_tokens", usage_obj.get("output_tokens")),
                        "completion_tokens",
                    )
                    actual_usage_usd += line_cost
                    actual_prompt_tokens += p_tok
                    actual_completion_tokens += c_tok
                    usage_lines_accounted += 1
                except Wave2Error:
                    usage_lines_missing += 1
            else:
                usage_lines_missing += 1

            choices = body.get("choices")
            if not isinstance(choices, list) or not choices:
                _bump("ERR_BATCH_ITEM_NO_CHOICES")
                continue
            choice0 = choices[0] if isinstance(choices[0], dict) else None
            finish_reason = choice0.get("finish_reason") if isinstance(choice0, dict) else None
            stop_reason = (
                choice0.get("stop_reason")
                if isinstance(choice0, dict) and isinstance(choice0.get("stop_reason"), str)
                else (body.get("stop_reason") if isinstance(body.get("stop_reason"), str) else None)
            )
            if (
                (isinstance(finish_reason, str) and finish_reason.strip().lower() == "length")
                or (isinstance(stop_reason, str) and stop_reason.strip().lower() in ("length", "max_tokens"))
            ):
                finish_reason_length_count += 1
            msg = choice0.get("message") if isinstance(choice0, dict) else None
            content = msg.get("content") if isinstance(msg, dict) else None
            if not isinstance(content, str) or not content.strip():
                empty_content_count += 1
                _bump("ERR_EMPTY_CONTENT")
                continue
            try:
                inner = parse_json_strict_text(content.replace("\r\n", "\n"))
            except SafeIOError as exc:
                _bump(exc.code)
                continue
        elif "record_id" in outer and (
            set(outer.keys()) == TRACK_A_REQUIRED_KEYS
            or TRACK_B_REQUIRED_KEYS.issubset(outer.keys())
        ):
            inner = dict(outer)
        else:
            _bump("ERR_BATCH_ITEM_HTTP_FAIL")
            continue

        if track == "track_a":
            ok, d_hash, reason = validate_track_a_record(inner)
            if not ok:
                _bump(reason)
                continue
        elif track == "track_b":
            if isinstance(inner, dict) and inner.get("kind") == "lean4_pure_init":
                had_lean_records = True
            # Strip any pre-existing victory_audit before re-validating; live Lean runs batched below (P1-4).
            ok, d_hash, reason, _victory = validate_track_b_record(
                inner,
                run_live_lean=False,
                run_leanchecker=False,
                reject_trivial_identities=reject_trivial_identities,
            )
            if not ok:
                _bump(reason)
                continue
            if isinstance(inner, dict) and "victory_audit" in inner:
                inner = {k: v for k, v in inner.items() if k != "victory_audit"}
        else:
            raise SchemaValidationError("ERR_UNKNOWN_TRACK", f"unknown track {track!r}")
        valid_json_count += 1
        rid_norm = str(inner["record_id"]).strip()
        if rid_norm in seen_record_ids:
            _bump("ERR_DUPLICATE_RECORD_ID")
            continue
        if d_hash in seen_hashes:
            duplicates += 1
            continue
        seen_record_ids.add(rid_norm)
        seen_hashes.add(d_hash)
        accepted.append(inner)

    batch_lc_info: dict[str, Any] | None = None
    toolchain_missing = False
    if track == "track_b" and run_live_lean:
        lean_row_positions: list[int] = []
        lean_candidates: list[tuple[str, str]] = []
        for acc_idx, rec in enumerate(accepted):
            if rec.get("kind") == "lean4_pure_init":
                lean_row_positions.append(acc_idx)
                lean_candidates.append((str(rec["record_id"]), str(rec["lean4_code"])))
        acc_to_cand = {acc_idx: cand_idx for cand_idx, acc_idx in enumerate(lean_row_positions)}
        batch_res = verify_lean4_batch_victory(
            lean_candidates,
            timeout_sec=leanchecker_timeout_sec,
            run_leanchecker=run_leanchecker,
        )
        toolchain_missing = batch_res["reason_code"] == "ERR_LEAN436_MISSING"
        passed_index_set = set(batch_res["passed_indices"])
        failed_by_index = batch_res["failed_by_index"]
        for fail_reason in failed_by_index.values():
            _bump(fail_reason)

        filtered_accepted: list[dict[str, Any]] = []
        for acc_idx, rec in enumerate(accepted):
            if acc_idx not in acc_to_cand:
                filtered_accepted.append(rec)
                continue
            cand_idx = acc_to_cand[acc_idx]
            if cand_idx in passed_index_set:
                rec_out = dict(rec)
                rec_out["victory_audit"] = {
                    "passed": True,
                    "stage": "leanchecker_fresh" if run_leanchecker else "lean_axioms_only",
                    "reason_code": "OK",
                    "theorems": batch_res["theorems_by_index"].get(cand_idx, []),
                    "axioms_by_theorem": batch_res["axioms_by_index"].get(cand_idx, {}),
                    "lean_rc": 0,
                    "leanchecker_rc": 0 if run_leanchecker else None,
                }
                filtered_accepted.append(rec_out)
        accepted = filtered_accepted

        batch_lc_info = {
            "lean_candidate_count": batch_res["lean_candidate_count"],
            "verified_lean_count": batch_res["verified_lean_count"],
            "failed_lean_count": batch_res["failed_lean_count"],
            "passed": batch_res["passed"],
            "leanchecker_fresh_rc": batch_res["leanchecker_fresh_rc"],
            "reason_code": batch_res["reason_code"],
            "calibrated_timeout_sec": batch_res["calibrated_timeout_sec"],
            "bisect_splits": batch_res["bisect_splits"],
        }

    accepted_bytes = b"".join(canonical_json_bytes(r) for r in accepted)
    truncation_rate_q = (
        Fraction(finish_reason_length_count, total_lines)
        if total_lines > 0
        else Fraction(0, 1)
    )
    valid_json_rate_q = (
        Fraction(valid_json_count, total_lines)
        if total_lines > 0
        else Fraction(0, 1)
    )
    summary: dict[str, Any] = {
        "track": track,
        "total_output_lines": total_lines,
        "accepted_unique_count": len(accepted),
        "valid_json_count": valid_json_count,
        "finish_reason_length_count": finish_reason_length_count,
        "empty_content_count": empty_content_count,
        "truncation_rate": f"{truncation_rate_q.numerator}/{truncation_rate_q.denominator}",
        "valid_json_rate": f"{valid_json_rate_q.numerator}/{valid_json_rate_q.denominator}",
        "duplicate_count": duplicates,
        "rejected_counts": dict(sorted(rejected_counts.items())),
        "verified_jsonl_sha256": sha256_bytes(accepted_bytes),
        "had_lean_records": had_lean_records,
        "toolchain_missing": toolchain_missing,
        "actual_usage": {
            "actual_usage_usd": fraction_to_usd_str(actual_usage_usd, 6),
            "actual_usage_usd_q": f"{actual_usage_usd.numerator}/{actual_usage_usd.denominator}",
            "actual_prompt_tokens": actual_prompt_tokens,
            "actual_completion_tokens": actual_completion_tokens,
            "usage_lines_accounted": usage_lines_accounted,
            "usage_lines_missing": usage_lines_missing,
        },
    }
    if batch_lc_info is not None:
        summary["leanchecker_batch_audit"] = batch_lc_info
    return accepted, summary


def evaluate_canary_quality_gate(
    vsummary: Mapping[str, Any],
    *,
    total_rows: int,
    http_fatal_error_count: int = 0,
) -> dict[str, Any]:
    """Fail-closed canary quality gate (>=80% valid JSON, <=20% finish_reason='length', 0 HTTP fatal errors)."""
    n_rows = require_exact_int(total_rows, "total_rows")
    require(n_rows >= 0, "ERR_CANARY_TOTAL_ROWS", "total_rows must be non-negative", SchemaValidationError)
    err_cnt = require_exact_int(http_fatal_error_count, "http_fatal_error_count")
    require(err_cnt >= 0, "ERR_CANARY_HTTP_ERR_COUNT", "http_fatal_error_count must be non-negative", SchemaValidationError)
    require(
        "valid_json_count" in vsummary
        and "finish_reason_length_count" in vsummary
        and "empty_content_count" in vsummary,
        "ERR_CANARY_METRICS_MISSING",
        "canary quality gate requires explicit valid_json_count, finish_reason_length_count, and empty_content_count",
        SchemaValidationError,
    )
    valid_json_count = require_exact_int(vsummary["valid_json_count"], "valid_json_count")
    finish_reason_length_count = require_exact_int(
        vsummary["finish_reason_length_count"],
        "finish_reason_length_count",
    )
    empty_content_count = require_exact_int(vsummary["empty_content_count"], "empty_content_count")
    require(
        0 <= valid_json_count <= n_rows
        and 0 <= finish_reason_length_count <= n_rows
        and 0 <= empty_content_count <= n_rows,
        "ERR_CANARY_METRICS_RANGE",
        (
            f"canary metrics out of [0, {n_rows}]: valid_json={valid_json_count}, "
            f"finish_reason_length={finish_reason_length_count}, empty_content={empty_content_count}"
        ),
        SchemaValidationError,
    )
    trunc_rate_q = Fraction(finish_reason_length_count, n_rows) if n_rows > 0 else Fraction(0, 1)
    valid_rate_q = Fraction(valid_json_count, n_rows) if n_rows > 0 else Fraction(0, 1)
    low_valid_json = (n_rows == 0) or (valid_json_count * 5 < n_rows * 4)
    high_truncation = (n_rows > 0) and (finish_reason_length_count * 5 > n_rows)
    has_http_fatal = err_cnt > 0
    passed = (not low_valid_json) and (not high_truncation) and (not has_http_fatal)
    reasons: list[str] = []
    if low_valid_json:
        reasons.append(
            f"valid_json_count={valid_json_count}/{n_rows} ({valid_rate_q.numerator}/{valid_rate_q.denominator}) < 4/5"
        )
    if high_truncation:
        reasons.append(
            f"finish_reason_length_count={finish_reason_length_count}/{n_rows} "
            f"({trunc_rate_q.numerator}/{trunc_rate_q.denominator}) > 1/5"
        )
    if has_http_fatal:
        reasons.append(f"http_fatal_error_count={err_cnt} > 0")
    return {
        "passed": passed,
        "reason_code": "OK" if passed else "ERR_CANARY_QUALITY_GATE",
        "total_rows": n_rows,
        "valid_json_count": valid_json_count,
        "finish_reason_length_count": finish_reason_length_count,
        "empty_content_count": empty_content_count,
        "http_fatal_error_count": err_cnt,
        "truncation_rate": f"{trunc_rate_q.numerator}/{trunc_rate_q.denominator}",
        "valid_json_rate": f"{valid_rate_q.numerator}/{valid_rate_q.denominator}",
        "detail": "; ".join(reasons) if reasons else "OK",
    }


def evaluate_phase2_acceptance_floor(
    accepted_count: int,
    total_rows: int,
) -> dict[str, Any]:
    """Fail-closed Phase-2 full-shard minimum acceptance floor (>= 25% unique accepted records, P2-6)."""
    acc = require_exact_int(accepted_count, "accepted_count")
    tot = require_exact_int(total_rows, "total_rows")
    require(acc >= 0 and tot >= 0 and acc <= tot, "ERR_PHASE2_ACCEPTANCE_RANGE", "invalid acceptance counts", SchemaValidationError)
    rate_q = Fraction(acc, tot) if tot > 0 else Fraction(0, 1)
    passed = (tot > 0) and (acc * PHASE2_MIN_ACCEPTANCE_DEN >= tot * PHASE2_MIN_ACCEPTANCE_NUM)
    detail = (
        "OK"
        if passed
        else (
            f"accepted_unique_count={acc}/{tot} ({rate_q.numerator}/{rate_q.denominator}) "
            f"< minimum Phase-2 floor {PHASE2_MIN_ACCEPTANCE_NUM}/{PHASE2_MIN_ACCEPTANCE_DEN}"
        )
    )
    return {
        "passed": passed,
        "reason_code": "OK" if passed else "ERR_PHASE2_ACCEPTANCE_FLOOR",
        "accepted_unique_count": acc,
        "total_rows": tot,
        "acceptance_rate": f"{rate_q.numerator}/{rate_q.denominator}",
        "min_acceptance_rate": f"{PHASE2_MIN_ACCEPTANCE_NUM}/{PHASE2_MIN_ACCEPTANCE_DEN}",
        "detail": detail,
    }


_SHA256SUMS_LINE_RE = re.compile(r"^([0-9a-f]{64})  (.+)$")


def parse_exclude_models(
    raw_values: Sequence[str] | str | None,
) -> tuple[str, ...]:
    """Parse and fail-closed validate --exclude-models against MODEL_PRICING_USD_PER_1M."""
    if raw_values is None:
        return ()
    if isinstance(raw_values, str):
        items: Sequence[Any] = (raw_values,)
    elif isinstance(raw_values, (list, tuple, set, frozenset)):
        items = tuple(raw_values)
    else:
        raise SchemaValidationError(
            "ERR_UNKNOWN_EXCLUDE_MODEL",
            f"--exclude-models must be a string or sequence of model names, got {type(raw_values).__name__}",
        )
    if not items:
        return ()
    known_models = frozenset(MODEL_PRICING_USD_PER_1M.keys())
    parsed: set[str] = set()
    for raw_item in items:
        require(
            isinstance(raw_item, str),
            "ERR_UNKNOWN_EXCLUDE_MODEL",
            f"--exclude-models entry must be str, got {type(raw_item).__name__}",
            SchemaValidationError,
        )
        parts = raw_item.split(",")
        for raw_tok in parts:
            tok = raw_tok.strip()
            require(
                bool(tok) and tok in known_models,
                "ERR_UNKNOWN_EXCLUDE_MODEL",
                f"unknown --exclude-models value {tok!r}; expected one of {sorted(known_models)}",
                SchemaValidationError,
            )
            parsed.add(tok)
    return tuple(sorted(parsed))


def filter_specs_excluding_models(
    specs: Sequence[BatchSpec],
    exclude_models: Sequence[str] | str | None,
) -> tuple[BatchSpec, ...]:
    """Exclude specified models from specs fail-closed (ERR_UNKNOWN_EXCLUDE_MODEL / ERR_NO_ACTIVE_SHARDS)."""
    excluded = parse_exclude_models(exclude_models)
    excluded_set = frozenset(excluded)
    active = tuple(s for s in specs if s.model not in excluded_set)
    require(
        len(active) > 0,
        "ERR_NO_ACTIVE_SHARDS",
        (
            f"excluding models {list(excluded)} left 0 active shards to dispatch"
            if excluded
            else "0 active shards selected to dispatch"
        ),
        SchemaValidationError,
    )
    require(
        all(s.model not in excluded_set for s in active),
        "ERR_EXCLUDED_MODEL_PRESENT",
        "excluded model leaked into active dispatch shard set",
        SecurityGuardError,
    )
    return active


def verify_staged_sha256sums(
    output_dir: Path,
    specs: Sequence[BatchSpec],
    *,
    loaded_shas: Mapping[str, str] | None = None,
    verify_disk_if_present: bool = False,
) -> dict[str, Any] | None:
    """When SHA256SUMS exists in output_dir, fail-closed verify all active shards match their recorded digests."""
    sums_path = output_dir / "SHA256SUMS"
    if not sums_path.exists():
        return None
    raw = read_regular_file_bytes(sums_path)
    if b"\r" in raw:
        raise SafeIOError("ERR_CRLF", f"{sums_path.name} contains CR byte")
    try:
        text = raw.decode("utf-8", errors="strict")
    except UnicodeDecodeError as exc:
        raise SafeIOError("ERR_FILE_NON_UTF8", f"{sums_path.name} is not valid UTF-8") from exc

    sums_map: dict[str, str] = {}
    for line_no, raw_line in enumerate(text.splitlines(), start=1):
        if not raw_line.strip():
            continue
        m = _SHA256SUMS_LINE_RE.fullmatch(raw_line)
        require(
            m is not None,
            "ERR_SHA256SUMS_FORMAT",
            f"malformed line {line_no} in {sums_path.name}",
            StateResumeError,
        )
        digest, rel = m.group(1), m.group(2)
        rel_p = Path(rel)
        require(
            not rel_p.is_absolute() and ".." not in rel_p.parts and rel not in sums_map,
            "ERR_SHA256SUMS_FORMAT",
            f"invalid or duplicate path {rel!r} on line {line_no} in {sums_path.name}",
            StateResumeError,
        )
        sums_map[rel] = digest

    canonical_p1 = frozenset(s.batch_key for s in ALL_BATCH_SPECS)
    canonical_p2 = frozenset(s.batch_key for s in PHASE2_BATCH_SPECS)
    verified_cnt = 0
    for spec in specs:
        rel = f"inputs/{spec.batch_key}.jsonl"
        if rel not in sums_map:
            is_canonical = (
                (spec.phase == 2 and spec.batch_key in canonical_p2)
                or (spec.phase == 1 and spec.batch_key in canonical_p1)
            )
            require(
                not is_canonical,
                "ERR_STAGED_SHA256SUMS_MISSING",
                f"active staged shard {rel} missing from {sums_path.name}",
                StateResumeError,
            )
            continue
        expected_sha = sums_map[rel]
        if loaded_shas is not None and spec.batch_key in loaded_shas:
            actual_sha = loaded_shas[spec.batch_key]
            require(
                actual_sha == expected_sha,
                "ERR_STAGED_SHA256SUMS_MISMATCH",
                f"active shard {rel} SHA-256 {actual_sha} != {sums_path.name} {expected_sha}",
                StateResumeError,
            )
        if verify_disk_if_present or loaded_shas is None or spec.batch_key not in loaded_shas:
            disk_path = output_dir / "inputs" / f"{spec.batch_key}.jsonl"
            if disk_path.exists() or loaded_shas is None or spec.batch_key not in loaded_shas:
                disk_sha = sha256_bytes(read_regular_file_bytes(disk_path))
                require(
                    disk_sha == expected_sha,
                    "ERR_STAGED_SHA256SUMS_MISMATCH",
                    f"on-disk {rel} SHA-256 {disk_sha} != {sums_path.name} {expected_sha}",
                    StateResumeError,
                )
        verified_cnt += 1
    return {
        "sha256sums_present": True,
        "active_shards_verified": verified_cnt,
        "total_sha256sums_entries": len(sums_map),
    }


def validate_phase2_three_family_canary_receipt(
    state: Mapping[str, Any],
    *,
    required_models: Sequence[str] | frozenset[str] | set[str] | None = None,
) -> dict[str, Any]:
    """Fail-closed prerequisite gate requiring passing low@6144 canary receipts for every active Phase-2 model family."""
    if required_models is None:
        req_models = PHASE2_REQUIRED_CANARY_MODELS
    else:
        req_list: list[str] = []
        for m in required_models:
            require(
                isinstance(m, str) and m in PHASE2_REQUIRED_CANARY_MODELS,
                "ERR_UNKNOWN_CANARY_MODEL",
                f"unknown Phase-2 canary model {m!r}; expected subset of {sorted(PHASE2_REQUIRED_CANARY_MODELS)}",
                SecurityGuardError,
            )
            req_list.append(m)
        req_models = frozenset(req_list)
        require(
            len(req_models) > 0,
            "ERR_NO_ACTIVE_SHARDS",
            "Phase-2 canary receipt validation requires at least one active model family",
            SecurityGuardError,
        )
    req_sorted = sorted(req_models)
    req_label = ", ".join(req_sorted)

    require(
        isinstance(state, Mapping),
        "ERR_PHASE2_CANARY_REQUIRED",
        "Phase-2 live dispatch blocked: state.json missing or unreadable; run --phase2-canary first",
        SecurityGuardError,
    )
    chat_obj = state.get("chat")
    require(
        isinstance(chat_obj, Mapping),
        "ERR_PHASE2_CANARY_REQUIRED",
        (
            f"Phase-2 live dispatch blocked: no passing canary receipt for ({req_label}) in state.json; "
            "run --phase2 --phase2-canary --mode chat --live --confirm-live-spend first"
        ),
        SecurityGuardError,
    )
    passed_map = chat_obj.get("canary_passed_models")
    shards_map = chat_obj.get("shards")
    require(
        isinstance(passed_map, Mapping) and isinstance(shards_map, Mapping),
        "ERR_PHASE2_CANARY_REQUIRED",
        (
            f"Phase-2 live dispatch blocked: missing state.chat.canary_passed_models for ({req_label}); "
            "run --phase2 --phase2-canary --mode chat --live --confirm-live-spend first"
        ),
        SecurityGuardError,
    )
    missing_or_invalid: list[str] = []
    verified_models: dict[str, dict[str, Any]] = {}
    for model_name in req_sorted:
        rec = passed_map.get(model_name)
        if not isinstance(rec, Mapping):
            missing_or_invalid.append(f"{model_name}:missing")
            continue
        rows_chk = rec.get("rows_checked")
        vjson = rec.get("valid_json_count")
        flen = rec.get("finish_reason_length_count")
        hfat = rec.get("http_fatal_error_count")
        acc_cnt = rec.get("accepted_unique_count")
        sname = rec.get("shard_name")
        if (
            rec.get("passed") is not True
            or rec.get("reason_code") != "OK"
            or rec.get("model") != model_name
            or rec.get("reasoning_effort") != PHASE2_REASONING_EFFORT
            or rec.get("max_completion_tokens") != PHASE2_MAX_COMPLETION_TOKENS
            or type(rows_chk) is not int
            or not (1 <= rows_chk <= PHASE2_CANARY_MAX_ROWS_PER_MODEL)
            or type(vjson) is not int
            or not (0 <= vjson <= rows_chk)
            or (vjson * 5 < rows_chk * 4)
            or type(flen) is not int
            or not (0 <= flen <= rows_chk)
            or (flen * 5 > rows_chk)
            or type(hfat) is not int
            or hfat != 0
            or type(acc_cnt) is not int
            or acc_cnt < 1
            or not isinstance(sname, str)
            or not sname.startswith("track_b_p2_")
        ):
            missing_or_invalid.append(f"{model_name}:invalid_receipt")
            continue
        shard_ent = shards_map.get(sname)
        if not isinstance(shard_ent, Mapping):
            missing_or_invalid.append(f"{model_name}:missing_shard_state({sname})")
            continue
        rec_sha = rec.get("input_sha256")
        if rec_sha is not None:
            if not isinstance(rec_sha, str) or rec_sha != shard_ent.get("input_sha256"):
                missing_or_invalid.append(f"{model_name}:input_sha256_mismatch({sname})")
                continue
        shard_st = str(shard_ent.get("status", ""))
        shard_amb = shard_ent.get("ambiguous_count", 0)
        shard_comp = shard_ent.get("completed_count", 0)
        if (
            shard_ent.get("model") != model_name
            or shard_st not in ({"partial_canary"} | set(VERIFIED_SHARD_STATUSES))
            or type(shard_amb) is not int
            or shard_amb != 0
            or type(shard_comp) is not int
            or shard_comp < rows_chk
        ):
            missing_or_invalid.append(f"{model_name}:shard_state_mismatch({sname}:{shard_st})")
            continue
        vs = shard_ent.get("verification_summary")
        if isinstance(vs, Mapping) and "canary_quality_gate" in vs:
            cg = vs["canary_quality_gate"]
            if not isinstance(cg, Mapping) or cg.get("passed") is not True or cg.get("http_fatal_error_count") != 0:
                missing_or_invalid.append(f"{model_name}:shard_canary_gate_failed({sname})")
                continue
        verified_models[model_name] = dict(rec)

    require(
        len(missing_or_invalid) == 0 and len(verified_models) == len(req_models),
        "ERR_PHASE2_CANARY_REQUIRED",
        (
            f"Phase-2 live dispatch blocked until active model families ({req_label}) "
            f"pass low@{PHASE2_MAX_COMPLETION_TOKENS} --phase2-canary: {'; '.join(missing_or_invalid)}"
        ),
        SecurityGuardError,
    )
    return {
        "passed": True,
        "required_models": req_sorted,
        "models_passed": sorted(verified_models.keys()),
        "receipts": verified_models,
    }


# ---------------------------------------------------------------------------
# Idempotent State Management (`state.json`), Remote Reconcile & Live Executor
# ---------------------------------------------------------------------------

ALREADY_SUBMITTED_STATES: frozenset[str] = frozenset(
    {
        "pending_submit",
        "submitted",
        "validating",
        "in_progress",
        "finalizing",
        "completed",
        "downloaded",
        "verified_static_only",
        "verified_lean_axioms_only",
        "verified_lean_kernel",
        "verified",
        "verification_failed",
        "failed",
        "expired",
        "cancelling",
        "cancelled",
    }
)
TERMINAL_FAILURE_STATES: frozenset[str] = frozenset(
    {"failed", "expired", "cancelling", "cancelled"}
)
_STATE_RATIONAL_RE = re.compile(r"^[0-9]+/[1-9][0-9]*$")


def _parse_state_cost_q(q_str: Any, bkey: str) -> Fraction:
    """Strictly validate non-negative rational USD string 'num/den' in state.json (P2-2)."""
    require(
        isinstance(q_str, str) and len(q_str) <= 64 and bool(_STATE_RATIONAL_RE.fullmatch(q_str)),
        "ERR_STATE_INVALID_COST_Q",
        f"invalid or missing worst_case_usd_1x_q for state entry {bkey!r}",
        StateResumeError,
    )
    num_s, den_s = q_str.split("/", 1)
    return Fraction(int(num_s), int(den_s))


def load_or_init_state(state_path: Path) -> dict[str, Any]:
    if not state_path.exists():
        return {
            "schema_version": SCHEMA_VERSION,
            "batches": {},
        }
    data = load_json_strict(state_path)
    require(
        isinstance(data, dict)
        and data.get("schema_version") == SCHEMA_VERSION
        and isinstance(data.get("batches"), dict),
        "ERR_STATE_SCHEMA",
        "corrupted state.json schema",
        StateResumeError,
    )
    return data


def _entry_is_committed(entry: Mapping[str, Any]) -> bool:
    bid = entry.get("batch_id")
    has_bid = isinstance(bid, str) and bool(bid.strip())
    return has_bid or (entry.get("status") in ALREADY_SUBMITTED_STATES)


def _committed_entry_effective_cost(entry: Mapping[str, Any], bkey: str) -> Fraction:
    """Return max(worst_case_usd_1x_q, actual_usage_usd_q) for a committed state entry."""
    cost = _parse_state_cost_q(entry.get("worst_case_usd_1x_q"), bkey)
    actual_obj = entry.get("actual_usage")
    if isinstance(actual_obj, Mapping) and actual_obj.get("actual_usage_usd_q"):
        actual_cost = _parse_state_cost_q(actual_obj.get("actual_usage_usd_q"), f"{bkey}:actual")
        if actual_cost > cost:
            cost = actual_cost
    return cost


def compute_chat_committed_breakdown(
    state: Mapping[str, Any],
    *,
    output_dir: Path | None = None,
) -> tuple[Fraction, dict[str, Fraction]]:
    """Sum exact Fraction USD spent across all persisted chat shards and deduplicated ambiguous tombstones."""
    total = Fraction(0)
    by_track: dict[str, Fraction] = {"track_a": Fraction(0), "track_b": Fraction(0)}
    chat_obj = state.get("chat")
    if chat_obj is None:
        chat_map: Mapping[str, Any] = {}
    else:
        require(
            isinstance(chat_obj, Mapping),
            "ERR_CHAT_STATE_SCHEMA",
            "state.chat must be a dict",
            StateResumeError,
        )
        chat_map = chat_obj

    shards = chat_map.get("shards", {})
    require(
        isinstance(shards, Mapping),
        "ERR_CHAT_STATE_SCHEMA",
        "state.chat.shards must be a dict",
        StateResumeError,
    )
    per_shard_cost: dict[str, tuple[str, Fraction]] = {}
    for sname, sentry in shards.items():
        require(
            isinstance(sentry, Mapping),
            "ERR_CHAT_STATE_SCHEMA",
            f"state.chat.shards[{sname!r}] must be a dict",
            StateResumeError,
        )
        cost_q = sentry.get("actual_usage_usd_q", "0/1")
        cost = _parse_state_cost_q(cost_q, f"chat:{sname}")
        tr = str(sentry.get("track", ""))
        per_shard_cost[str(sname)] = (tr, cost)

    # Cross-check results_chat/*.ledger.json on disk when output_dir is supplied (P2-2 lag protection).
    if output_dir is not None:
        results_dir = output_dir / "results_chat"
        if results_dir.is_dir():
            for p in sorted(results_dir.iterdir()):
                if not p.name.endswith(".ledger.json") or not p.is_file():
                    continue
                sname = p.name[: -len(".ledger.json")]
                led = load_json_strict(p)
                require(
                    isinstance(led, dict)
                    and led.get("schema_version") == CHAT_LEDGER_SCHEMA_VERSION
                    and isinstance(led.get("completed_rows"), dict),
                    "ERR_CHAT_LEDGER_SCHEMA",
                    f"corrupted sibling chat ledger {p.name}",
                    StateResumeError,
                )
                tr = str(led.get("track", ""))
                led_sum = Fraction(0)
                for rk, ent in led["completed_rows"].items():
                    led_sum += _parse_state_cost_q(ent.get("actual_usage_usd_q"), f"{sname}:{rk}")
                prev = per_shard_cost.get(sname)
                if prev is None or led_sum > prev[1]:
                    per_shard_cost[sname] = (tr or (prev[0] if prev else ""), led_sum)

    for _sn, (tr, cost) in per_shard_cost.items():
        total += cost
        if tr in by_track:
            by_track[tr] += cost

    _merged_amb, amb_total, amb_by_tr = _collect_all_chat_ambiguous_spend(
        output_dir=output_dir,
        chat_state=chat_map,
    )
    total += amb_total
    by_track["track_a"] += amb_by_tr["track_a"]
    by_track["track_b"] += amb_by_tr["track_b"]
    return total, by_track


def compute_committed_worst_case_breakdown(
    state: Mapping[str, Any],
    exclude_keys: frozenset[str],
    *,
    include_chat: bool = True,
    output_dir: Path | None = None,
) -> tuple[Fraction, dict[str, Fraction]]:
    """Sum committed USD (total + per-track) across ALL submitted/pending/terminal batches (+ chat spend)."""
    total = Fraction(0)
    by_track: dict[str, Fraction] = {"track_a": Fraction(0), "track_b": Fraction(0)}
    batches = state.get("batches", {})
    require(isinstance(batches, Mapping), "ERR_STATE_SCHEMA", "state.batches must be a dict", StateResumeError)
    for bkey, entry in batches.items():
        if bkey in exclude_keys:
            continue
        if not isinstance(entry, Mapping):
            raise StateResumeError("ERR_STATE_SCHEMA", f"state entry {bkey!r} must be a dict")
        if _entry_is_committed(entry):
            cost = _committed_entry_effective_cost(entry, str(bkey))
            total += cost
            tr = entry.get("track")
            if tr in by_track:
                by_track[tr] += cost
    if include_chat:
        chat_tot, chat_tr = compute_chat_committed_breakdown(state, output_dir=output_dir)
        total += chat_tot
        by_track["track_a"] += chat_tr["track_a"]
        by_track["track_b"] += chat_tr["track_b"]
    return total, by_track


def compute_spec_overrun_breakdown(
    state: Mapping[str, Any],
    summary_by_key: Mapping[str, Mapping[str, Any]],
) -> tuple[Fraction, dict[str, Fraction]]:
    """Compute positive excess max(0, max(state_wc, actual) - plan_wc) for resumed current-spec shards (P2-4)."""
    total_excess = Fraction(0)
    excess_by_track: dict[str, Fraction] = {"track_a": Fraction(0), "track_b": Fraction(0)}
    batches = state.get("batches", {})
    require(isinstance(batches, Mapping), "ERR_STATE_SCHEMA", "state.batches must be a dict", StateResumeError)
    for bkey, bmeta in summary_by_key.items():
        entry = batches.get(bkey)
        if entry is None:
            continue
        if not isinstance(entry, Mapping):
            raise StateResumeError("ERR_STATE_SCHEMA", f"state entry {bkey!r} must be a dict")
        if _entry_is_committed(entry):
            eff_cost = _committed_entry_effective_cost(entry, str(bkey))
            plan_cost = _parse_state_cost_q(bmeta.get("worst_case_usd_1x_q"), f"{bkey}:plan")
            if eff_cost > plan_cost:
                excess = eff_cost - plan_cost
                total_excess += excess
                tr = bmeta.get("track")
                if tr in excess_by_track:
                    excess_by_track[tr] += excess
    return total_excess, excess_by_track


def compute_committed_worst_case_usd(state: Mapping[str, Any], exclude_keys: frozenset[str]) -> Fraction:
    """Sum worst-case USD already committed in state.json for batches outside current new set."""
    total, _ = compute_committed_worst_case_breakdown(state, exclude_keys)
    return total


def _make_batch_idempotency_key(batch_key: str, input_sha256: str) -> str:
    return sha256_bytes(f"meta_wave2_synth:{batch_key}:{input_sha256}".encode("utf-8"))


def _reconcile_remote_batches(
    *,
    client: MetaBatchHTTPClient,
    specs: Sequence[BatchSpec],
    summary_by_key: Mapping[str, Mapping[str, Any]],
    state: dict[str, Any],
    state_path: Path,
) -> tuple[set[str], Fraction, dict[str, Fraction], dict[str, Any]]:
    """Query GET /v1/batches BEFORE any POST to prevent crash/cross-dir/dup double-spend (P0-1, P2-2, P2-3)."""
    remote_rows = client.list_batches()
    spec_by_key = {s.batch_key: s for s in specs}
    all_known_spec_by_key = {s.batch_key: s for s in ALL_PHASE1_AND_PHASE2_SPECS}
    reconciled_keys: set[str] = set()
    remote_other_total = Fraction(0)
    remote_other_by_track: dict[str, Fraction] = {"track_a": Fraction(0), "track_b": Fraction(0)}
    seen_other_remote_bids: set[str] = set()
    reconcile_meta: dict[str, Any] = {
        "adopted_keys": [],
        "duplicate_remote_batch_ids": [],
        "foreign_wave_skipped_ids": [],
    }

    # Build lookups for already-known local batch_ids and input_file_ids in state.json.
    known_local_bids: set[str] = set()
    file_id_to_bkey: dict[str, str] = {}
    for bkey, prev in state["batches"].items():
        if not isinstance(prev, Mapping):
            continue
        pbid = prev.get("batch_id")
        if isinstance(pbid, str) and pbid.strip():
            known_local_bids.add(pbid.strip())
        if bkey in spec_by_key and isinstance(prev.get("input_file_id"), str) and prev["input_file_id"]:
            file_id_to_bkey[str(prev["input_file_id"])] = str(bkey)

    state_dirty = False
    for rrow in remote_rows:
        rbid_raw = rrow.get("id")
        if not isinstance(rbid_raw, str) or not rbid_raw.strip():
            continue
        rbid = rbid_raw.strip()
        rmeta = rrow.get("metadata") if isinstance(rrow.get("metadata"), Mapping) else {}
        r_wave = str(rmeta.get("wave", "")).strip()
        r_bkey = str(rmeta.get("batch_key") or rmeta.get("shard_id") or "").strip()
        r_sha = str(rmeta.get("input_sha256") or rmeta.get("shard_sha256") or "").strip()
        r_idem = str(rmeta.get("idempotency_key") or "").strip()
        r_file_id = str(rrow.get("input_file_id") or "").strip()
        r_status = str(rrow.get("status") or "submitted").strip()
        if r_status not in ALREADY_SUBMITTED_STATES:
            r_status = "submitted"
        r_cost_q = rmeta.get("worst_case_usd_1x_q")
        r_track = str(rmeta.get("track", "")).strip()

        matched_bkey: str | None = None
        if not r_wave or r_wave == "meta_wave2_synth":
            if r_bkey in spec_by_key:
                matched_bkey = r_bkey
            elif r_file_id and r_file_id in file_id_to_bkey:
                matched_bkey = file_id_to_bkey[r_file_id]
            elif r_idem:
                for cand_key, cand_meta in summary_by_key.items():
                    if r_idem == _make_batch_idempotency_key(cand_key, str(cand_meta["jsonl_sha256"])):
                        matched_bkey = cand_key
                        break

        if matched_bkey is not None:
            expected_sha = str(summary_by_key[matched_bkey]["jsonl_sha256"])
            expected_idem = _make_batch_idempotency_key(matched_bkey, expected_sha)
            if r_sha:
                if r_sha != expected_sha:
                    raise StateResumeError(
                        "ERR_REMOTE_SHA_DRIFT",
                        f"remote batch {rbid} for {matched_bkey} has input_sha256 != local staged SHA; refusing double-submit",
                    )
            else:
                file_verified = bool(r_file_id and file_id_to_bkey.get(r_file_id) == matched_bkey)
                idem_verified = bool(r_idem and r_idem == expected_idem)
                if not (file_verified or idem_verified):
                    raise StateResumeError(
                        "ERR_REMOTE_SHA_MISSING",
                        f"remote batch {rbid} matched {matched_bkey} without input_sha256, file_id, or idempotency_key verification",
                    )
            prev = dict(state["batches"].get(matched_bkey, {}))
            prev_bid = str(prev.get("batch_id") or "").strip()
            if not prev_bid:
                spec = spec_by_key[matched_bkey]
                bmeta = summary_by_key[matched_bkey]
                prev["batch_key"] = matched_bkey
                prev["shard_id"] = matched_bkey
                prev["track"] = spec.track
                prev["model"] = spec.model
                prev["input_sha256"] = expected_sha
                prev["shard_sha256"] = expected_sha
                prev["idempotency_key"] = expected_idem
                if r_file_id:
                    prev["input_file_id"] = r_file_id
                prev["worst_case_usd_1x_q"] = str(bmeta["worst_case_usd_1x_q"])
                prev["batch_id"] = rbid
                prev["status"] = r_status
                if isinstance(rrow.get("output_file_id"), str) and rrow["output_file_id"]:
                    prev["output_file_id"] = str(rrow["output_file_id"])
                if isinstance(rrow.get("error_file_id"), str) and rrow["error_file_id"]:
                    prev["error_file_id"] = str(rrow["error_file_id"])
                prev["reconciled_from_remote"] = True
                state["batches"][matched_bkey] = prev
                known_local_bids.add(rbid)
                reconciled_keys.add(matched_bkey)
                reconcile_meta["adopted_keys"].append(matched_bkey)
                state_dirty = True
            elif prev_bid != rbid and rbid not in seen_other_remote_bids:
                # Duplicate remote batch for the SAME batch_key (P2-2): charge its spend so cap never under-counts!
                seen_other_remote_bids.add(rbid)
                if isinstance(r_cost_q, str) and _STATE_RATIONAL_RE.fullmatch(r_cost_q):
                    dup_cost = _parse_state_cost_q(r_cost_q, rbid)
                else:
                    dup_cost = _parse_state_cost_q(summary_by_key[matched_bkey]["worst_case_usd_1x_q"], rbid)
                remote_other_total += dup_cost
                dup_track = spec_by_key[matched_bkey].track
                if dup_track in remote_other_by_track:
                    remote_other_by_track[dup_track] += dup_cost
                dup_list = list(prev.get("duplicate_remote_batch_ids", []))
                if rbid not in dup_list:
                    dup_list.append(rbid)
                    prev["duplicate_remote_batch_ids"] = dup_list
                    state["batches"][matched_bkey] = prev
                    state_dirty = True
                reconcile_meta["duplicate_remote_batch_ids"].append(rbid)
        elif rbid not in known_local_bids and rbid not in seen_other_remote_bids:
            # Remote batch outside current specs and not already tracked by batch_id in local state.json (P2-2, P2-3).
            is_terminal_done = r_status in ("completed", "failed", "expired", "cancelled")
            has_valid_cost = isinstance(r_cost_q, str) and bool(_STATE_RATIONAL_RE.fullmatch(r_cost_q))
            if r_wave == "meta_wave2_synth":
                if not has_valid_cost:
                    raise StateResumeError(
                        "ERR_REMOTE_BATCH_COST_UNACCOUNTABLE",
                        f"remote meta_wave2_synth batch {rbid} missing valid worst_case_usd_1x_q; refusing blind POST",
                    )
                seen_other_remote_bids.add(rbid)
                r_cost = _parse_state_cost_q(r_cost_q, rbid)
                remote_other_total += r_cost
                eff_track = r_track
                if eff_track not in remote_other_by_track and r_bkey in all_known_spec_by_key:
                    eff_track = all_known_spec_by_key[r_bkey].track
                if eff_track in remote_other_by_track:
                    remote_other_by_track[eff_track] += r_cost
            elif r_wave == "":
                # Untagged / stripped-metadata remote batch (P2-3)
                if has_valid_cost:
                    seen_other_remote_bids.add(rbid)
                    r_cost = _parse_state_cost_q(r_cost_q, rbid)
                    remote_other_total += r_cost
                    if r_track in remote_other_by_track:
                        remote_other_by_track[r_track] += r_cost
                elif (not is_terminal_done) or (r_bkey in all_known_spec_by_key):
                    raise StateResumeError(
                        "ERR_REMOTE_UNACCOUNTABLE_BATCH",
                        f"untagged remote batch {rbid} (status={r_status}) lacks wave/cost metadata; refusing blind POST",
                    )
            else:
                # Explicit foreign wave (e.g. prior wave). Skip completed/terminal foreign rows with telemetry;
                # account or fail-closed on active in-flight foreign batches sharing account budget (P2-3).
                if is_terminal_done:
                    reconcile_meta["foreign_wave_skipped_ids"].append(rbid)
                elif has_valid_cost:
                    seen_other_remote_bids.add(rbid)
                    remote_other_total += _parse_state_cost_q(r_cost_q, rbid)
                else:
                    raise StateResumeError(
                        "ERR_FOREIGN_WAVE_ACTIVE_UNPRICED",
                        f"active foreign-wave remote batch {rbid} (wave={r_wave!r}, status={r_status}) lacks cost metadata; refusing blind POST",
                    )

    if state_dirty:
        save_json_pretty_lf(state_path, state, mode=0o600)
    return reconciled_keys, remote_other_total, remote_other_by_track, reconcile_meta


_VERIFIED_LEAN_RANK: dict[str, int] = {
    "verified_static_only": 1,
    "verified_lean_axioms_only": 2,
    "verified_lean_kernel": 3,
}


def _target_verified_status(spec: BatchSpec, *, run_live_lean: bool, run_leanchecker: bool) -> str:
    if spec.track == "track_b" and spec.track_b_mode != "stem":
        if run_live_lean and run_leanchecker:
            return "verified_lean_kernel"
        if run_live_lean:
            return "verified_lean_axioms_only"
        return "verified_static_only"
    return "verified"


def _status_meets_or_exceeds_target(
    cur_status: str,
    spec: BatchSpec,
    *,
    run_live_lean: bool,
    run_leanchecker: bool,
    prev_verification_summary: Mapping[str, Any] | None = None,
) -> bool:
    """Return True iff `cur_status` already satisfies or exceeds requested verification strength (P1-3)."""
    if cur_status not in VERIFIED_SHARD_STATUSES:
        return False
    target_status = _target_verified_status(
        spec,
        run_live_lean=run_live_lean,
        run_leanchecker=run_leanchecker,
    )
    prev_had_lean = bool(
        isinstance(prev_verification_summary, Mapping)
        and prev_verification_summary.get("had_lean_records") is True
    )
    eff_req_target = target_status
    if spec.track == "track_b" and (prev_had_lean or cur_status in _VERIFIED_LEAN_RANK):
        if run_live_lean and run_leanchecker:
            eff_req_target = "verified_lean_kernel"
        elif run_live_lean:
            eff_req_target = "verified_lean_axioms_only"
        else:
            eff_req_target = "verified_static_only"
    if cur_status == eff_req_target:
        return True
    cur_rank = _VERIFIED_LEAN_RANK.get(cur_status, 0)
    req_rank = _VERIFIED_LEAN_RANK.get(eff_req_target, 0)
    if cur_rank > 0 and req_rank > 0:
        return cur_rank >= req_rank
    return False


def _verified_output_intact(
    ver_out_path: Path,
    prev_verification_summary: Mapping[str, Any] | None,
) -> bool:
    """Return True iff canonical verified_outputs/<shard>_verified.jsonl exists and matches recorded SHA-256."""
    if not ver_out_path.is_file():
        return False
    try:
        disk_bytes = read_regular_file_bytes(ver_out_path)
    except SafeIOError:
        return False
    if len(disk_bytes) == 0:
        return False
    if isinstance(prev_verification_summary, Mapping):
        exp_sha = prev_verification_summary.get("verified_jsonl_sha256")
        if isinstance(exp_sha, str) and exp_sha:
            return sha256_bytes(disk_bytes) == exp_sha
    return True


def _extract_accepted_dedup_sets(
    track: str,
    accepted: Sequence[Mapping[str, Any]],
) -> tuple[set[str], set[str]]:
    """Extract dedup hashes and record_ids strictly from a shard's accepted records (P0-1)."""
    acc_hashes: set[str] = set()
    acc_rids: set[str] = set()
    for rec in accepted:
        h = _record_dedup_hash(track, rec)
        if h is not None:
            acc_hashes.add(h)
        rid = rec.get("record_id")
        if isinstance(rid, str) and rid.strip():
            acc_rids.add(rid.strip())
    return acc_hashes, acc_rids


def _remove_stale_canary_files(
    results_dir: Path,
    sname: str,
    *,
    keep_name: str | None = None,
) -> None:
    """Unlink stale disjoint `<sname>_canary_*_verified.jsonl` files in results_chat/ (P2-4)."""
    if not results_dir.is_dir():
        return
    prefix = f"{sname}_canary_"
    suffix = "_verified.jsonl"
    for p in sorted(results_dir.iterdir()):
        name = p.name
        if name == keep_name:
            continue
        if name.startswith(prefix) and name.endswith(suffix):
            _remove_regular_file_nofollow(p)


def _load_existing_verified_dedup_state(
    *,
    output_dir: Path,
    track: str,
    exclude_bkey: str,
    state_batches: Mapping[str, Any] | None = None,
) -> tuple[set[str], set[str]]:
    """Load dedup hashes and record_ids from sibling verified_outputs/*_verified.jsonl (P1-2, P2-6)."""
    hashes: set[str] = set()
    record_ids: set[str] = set()
    ver_dir = output_dir / "verified_outputs"
    if not ver_dir.is_dir():
        return hashes, record_ids
    for p in sorted(ver_dir.iterdir()):
        if not p.is_file() or not p.name.endswith("_verified.jsonl"):
            continue
        stem_key = p.name[: -len("_verified.jsonl")]
        if stem_key == exclude_bkey:
            continue
        if isinstance(state_batches, Mapping):
            st_ent = state_batches.get(stem_key)
            if isinstance(st_ent, Mapping):
                st_val = st_ent.get("status")
                if isinstance(st_val, str) and st_val and st_val not in VERIFIED_SHARD_STATUSES:
                    continue
        if track == "track_a" and not stem_key.startswith("track_a"):
            continue
        if track == "track_b" and not stem_key.startswith("track_b"):
            continue
        try:
            raw = read_regular_file_bytes(p)
            text = raw.decode("utf-8", errors="strict")
        except (SafeIOError, UnicodeDecodeError):
            continue
        for ln in text.splitlines():
            s = ln.strip()
            if not s:
                continue
            try:
                rec = parse_json_strict_text(s)
            except SafeIOError:
                continue
            if isinstance(rec, Mapping):
                h = _record_dedup_hash(track, rec)
                if h is not None:
                    hashes.add(h)
                rid = rec.get("record_id")
                if isinstance(rid, str) and rid.strip():
                    record_ids.add(rid.strip())
    return hashes, record_ids


def _load_existing_verified_dedup_hashes(
    *,
    output_dir: Path,
    track: str,
    exclude_bkey: str,
) -> set[str]:
    """Load dedup hashes from sibling verified_outputs/*_verified.jsonl for cross-shard dedup (P2-6)."""
    hashes, _ = _load_existing_verified_dedup_state(
        output_dir=output_dir,
        track=track,
        exclude_bkey=exclude_bkey,
    )
    return hashes


def execute_live_batches(
    *,
    client: MetaBatchHTTPClient,
    specs: Sequence[BatchSpec],
    output_dir: Path,
    max_budget_usd: Fraction,
    track_a_cap_usd: Fraction,
    track_b_cap_usd: Fraction,
    poll_batches: bool = False,
    poll_interval_sec: int = 15,
    max_polls: int = 40,
    run_live_lean: bool = False,
    run_leanchecker: bool = False,
    leanchecker_timeout_sec: int = DEFAULT_LEANCHECKER_TIMEOUT_SEC,
    phase2_mode: bool = False,
    phase1_dir: Path | None = None,
    require_phase1_disk: bool = False,
    require_canary_pass: bool = True,
    exclude_models: Sequence[str] | None = None,
) -> dict[str, Any]:
    """Fail-closed, locked, crash-safe upload -> reconcile -> submit -> round-robin poll/verify."""
    excluded = parse_exclude_models(exclude_models)
    if excluded:
        specs = filter_specs_excluding_models(specs, excluded)
    p_int = require_exact_int(poll_interval_sec, "poll_interval_sec")
    require(
        MIN_POLL_INTERVAL_SEC <= p_int <= MAX_POLL_INTERVAL_SEC,
        "ERR_POLL_INTERVAL_RANGE",
        f"poll_interval_sec {p_int} outside [{MIN_POLL_INTERVAL_SEC}, {MAX_POLL_INTERVAL_SEC}]",
        SchemaValidationError,
    )
    m_polls = require_exact_int(max_polls, "max_polls")
    require(
        MIN_MAX_POLLS <= m_polls <= MAX_MAX_POLLS,
        "ERR_MAX_POLLS_RANGE",
        f"max_polls {m_polls} outside [{MIN_MAX_POLLS}, {MAX_MAX_POLLS}]",
        SchemaValidationError,
    )
    lc_to = require_exact_int(leanchecker_timeout_sec, "leanchecker_timeout_sec")
    require(
        30 <= lc_to <= 7200,
        "ERR_LEANCHECKER_TIMEOUT_RANGE",
        f"leanchecker_timeout_sec {lc_to} outside [30, 7200]",
        SchemaValidationError,
    )
    is_phase2 = _validate_specs_phase_consistency(specs, phase2_mode=phase2_mode)
    if is_phase2:
        _require_phase2_output_dir_disjoint(
            output_dir,
            DEFAULT_OUTPUT_DIR if phase1_dir is None else phase1_dir,
        )

    with acquire_output_dir_lock(output_dir):
        state_path = output_dir / "state.json"
        state = load_or_init_state(state_path)
        active_models = frozenset(s.model for s in specs)
        if is_phase2 and require_canary_pass:
            validate_phase2_three_family_canary_receipt(state, required_models=active_models)
        spec_keys = frozenset(s.batch_key for s in specs)
        other_committed, other_by_track = compute_committed_worst_case_breakdown(
            state,
            exclude_keys=spec_keys,
            output_dir=output_dir,
        )

        payloads, plan = build_and_price_plan(
            specs,
            max_budget_usd=max_budget_usd,
            track_a_cap_usd=track_a_cap_usd,
            track_b_cap_usd=track_b_cap_usd,
            already_committed_usd=other_committed,
            already_committed_by_track=other_by_track,
            phase2_mode=phase2_mode,
            phase1_dir=phase1_dir,
            require_phase1_disk=require_phase1_disk,
        )
        summary_by_key = {b["batch_key"]: b for b in plan["batches"]}

        # Charge any actual > worst_case overrun on already-committed current-spec shards (P2-4, 0 HTTP).
        spec_overrun_total, spec_overrun_by_track = compute_spec_overrun_breakdown(state, summary_by_key)
        if spec_overrun_total > 0:
            payloads, plan = build_and_price_plan(
                specs,
                max_budget_usd=max_budget_usd,
                track_a_cap_usd=track_a_cap_usd,
                track_b_cap_usd=track_b_cap_usd,
                already_committed_usd=other_committed + spec_overrun_total,
                already_committed_by_track={
                    "track_a": other_by_track["track_a"] + spec_overrun_by_track["track_a"],
                    "track_b": other_by_track["track_b"] + spec_overrun_by_track["track_b"],
                },
                phase2_mode=phase2_mode,
                phase1_dir=phase1_dir,
                require_phase1_disk=require_phase1_disk,
            )
            summary_by_key = {b["batch_key"]: b for b in plan["batches"]}

        # Verify zero SHA drift against any previously recorded state entries and staged SHA256SUMS BEFORE any HTTP call.
        verify_staged_sha256sums(
            output_dir,
            specs,
            loaded_shas={b["batch_key"]: b["jsonl_sha256"] for b in plan["batches"]},
            verify_disk_if_present=True,
        )
        for spec in specs:
            bkey = spec.batch_key
            new_sha = summary_by_key[bkey]["jsonl_sha256"]
            prev = state["batches"].get(bkey)
            if isinstance(prev, dict) and prev.get("input_sha256"):
                require(
                    prev["input_sha256"] == new_sha,
                    "ERR_STATE_SHA_DRIFT",
                    f"batch {bkey} local input SHA drifted from recorded state.json; refusing re-submit",
                    StateResumeError,
                )

        # Persist deterministic local batch input files before touching the network.
        inputs_dir = output_dir / "inputs"
        for spec in specs:
            write_lf_file_atomic(inputs_dir / f"{spec.batch_key}.jsonl", payloads[spec.batch_key])

        # Reconcile against remote GET /v1/batches BEFORE submitting ANY shard (P0-1, P2-2, P2-3).
        reconciled_keys, remote_other_total, remote_other_by_track, reconcile_meta = _reconcile_remote_batches(
            client=client,
            specs=specs,
            summary_by_key=summary_by_key,
            state=state,
            state_path=state_path,
        )
        if remote_other_total > 0:
            # Re-verify cumulative total & track caps including cross-dir/dup remote batches + overruns BEFORE any POST.
            _, plan = build_and_price_plan(
                specs,
                max_budget_usd=max_budget_usd,
                track_a_cap_usd=track_a_cap_usd,
                track_b_cap_usd=track_b_cap_usd,
                already_committed_usd=other_committed + spec_overrun_total + remote_other_total,
                already_committed_by_track={
                    "track_a": other_by_track["track_a"]
                    + spec_overrun_by_track["track_a"]
                    + remote_other_by_track["track_a"],
                    "track_b": other_by_track["track_b"]
                    + spec_overrun_by_track["track_b"]
                    + remote_other_by_track["track_b"],
                },
                phase2_mode=phase2_mode,
                phase1_dir=phase1_dir,
                require_phase1_disk=require_phase1_disk,
            )

        actions_taken: list[dict[str, Any]] = []

        # Phase 1: Upload & Submit (or Resume / Block Failed) ALL specs upfront (P0-1, P0-2, P2-7).
        for spec in specs:
            bkey = spec.batch_key
            bmeta = summary_by_key[bkey]
            entry = dict(state["batches"].get(bkey, {}))
            existing_bid = entry.get("batch_id")
            has_bid = isinstance(existing_bid, str) and bool(existing_bid.strip())

            if has_bid:
                st_cur = str(entry.get("status", "submitted"))
                if st_cur in TERMINAL_FAILURE_STATES:
                    act_name = "skip_terminal_failed_batch"
                elif bkey in reconciled_keys:
                    act_name = "reconciled_existing_batch"
                else:
                    act_name = "resume_existing_batch"
                actions_taken.append(
                    {
                        "batch_key": bkey,
                        "action": act_name,
                        "batch_id": str(existing_bid),
                        "status": st_cur,
                    }
                )
                continue

            if entry.get("status") == "pending_submit":
                raise StateResumeError(
                    "ERR_PENDING_SUBMIT_UNRESOLVED",
                    (
                        f"batch {bkey} has persisted pending_submit intent without remote batch_id "
                        f"in GET /v1/batches; failing closed to prevent potential double-spend"
                    ),
                )

            if entry.get("status") in ALREADY_SUBMITTED_STATES:
                raise StateResumeError(
                    "ERR_STATE_MISSING_BATCH_ID",
                    f"batch {bkey} has committed status {entry.get('status')!r} without batch_id",
                )

            # 1A. Idempotent upload (skip if already uploaded)
            if not entry.get("input_file_id"):
                file_id, _ = client.upload_batch_file(f"{bkey}.jsonl", payloads[bkey])
                entry = {
                    "batch_key": bkey,
                    "shard_id": bkey,
                    "track": spec.track,
                    "model": spec.model,
                    "input_sha256": bmeta["jsonl_sha256"],
                    "shard_sha256": bmeta["jsonl_sha256"],
                    "input_file_id": file_id,
                    "worst_case_usd_1x_q": bmeta["worst_case_usd_1x_q"],
                    "status": "uploaded",
                }
                state["batches"][bkey] = entry
                save_json_pretty_lf(state_path, state, mode=0o600)

            # 1B. Persist fsynced `pending_submit` intent BEFORE POST /v1/batches (P0-1).
            idem_key = _make_batch_idempotency_key(bkey, str(bmeta["jsonl_sha256"]))
            entry["batch_key"] = bkey
            entry["shard_id"] = bkey
            entry["track"] = spec.track
            entry["model"] = spec.model
            entry["input_sha256"] = bmeta["jsonl_sha256"]
            entry["shard_sha256"] = bmeta["jsonl_sha256"]
            entry["idempotency_key"] = idem_key
            entry["worst_case_usd_1x_q"] = bmeta["worst_case_usd_1x_q"]
            entry["status"] = "pending_submit"
            state["batches"][bkey] = entry
            save_json_pretty_lf(state_path, state, mode=0o600)

            # 1C. Submit batch strictly once with deterministic metadata + Idempotency-Key.
            batch_id, create_meta = client.create_batch(
                input_file_id=str(entry["input_file_id"]),
                metadata={
                    "wave": "meta_wave2_synth",
                    "track": spec.track,
                    "batch_key": bkey,
                    "shard_id": bkey,
                    "input_sha256": str(bmeta["jsonl_sha256"]),
                    "shard_sha256": str(bmeta["jsonl_sha256"]),
                    "idempotency_key": idem_key,
                    "worst_case_usd_1x_q": str(bmeta["worst_case_usd_1x_q"]),
                },
                idempotency_key=idem_key,
            )
            entry["batch_id"] = batch_id
            r_stat = str(create_meta["response"].get("status", "submitted"))
            entry["status"] = r_stat if r_stat in ALREADY_SUBMITTED_STATES else "submitted"
            if create_meta["response"].get("output_file_id"):
                entry["output_file_id"] = str(create_meta["response"]["output_file_id"])
            if create_meta["response"].get("error_file_id"):
                entry["error_file_id"] = str(create_meta["response"]["error_file_id"])
            state["batches"][bkey] = entry
            save_json_pretty_lf(state_path, state, mode=0o600)
            actions_taken.append(
                {
                    "batch_key": bkey,
                    "action": "submitted_new_batch",
                    "input_file_id": entry["input_file_id"],
                    "batch_id": batch_id,
                    "status": entry["status"],
                }
            )

        def _maybe_download_error_file(bkey: str, entry: dict[str, Any]) -> None:
            efid = entry.get("error_file_id")
            if isinstance(efid, str) and efid.strip() and not entry.get("error_output_sha256"):
                raw_err = client.download_file_content(efid)
                raw_err_lf = raw_err.replace(b"\r\n", b"\n")
                raw_dir = output_dir / "raw_outputs"
                write_lf_file_atomic(raw_dir / f"{bkey}_errors.jsonl", raw_err_lf)
                entry["error_output_sha256"] = sha256_bytes(raw_err_lf)
                entry["error_line_count"] = sum(1 for ln in raw_err_lf.splitlines() if ln.strip())
                state["batches"][bkey] = entry
                save_json_pretty_lf(state_path, state, mode=0o600)

        # Phase 2: Round-robin polling + error-file download + verification (P1-2, P1-3, P2-1, P2-6, P2-7).
        batch_failures: list[dict[str, Any]] = []
        if poll_batches:
            terminal_or_done = TERMINAL_FAILURE_STATES | {
                "completed",
                "downloaded",
                "verified",
                "verified_static_only",
                "verified_lean_axioms_only",
                "verified_lean_kernel",
                "verification_failed",
            }
            pending_keys = [
                s.batch_key
                for s in specs
                if state["batches"].get(s.batch_key, {}).get("batch_id")
                and (
                    state["batches"].get(s.batch_key, {}).get("status") not in terminal_or_done
                    or (
                        state["batches"].get(s.batch_key, {}).get("status") == "completed"
                        and not state["batches"].get(s.batch_key, {}).get("output_file_id")
                        and not state["batches"].get(s.batch_key, {}).get("output_sha256")
                    )
                )
            ]
            for poll_idx in range(m_polls):
                if not pending_keys:
                    break
                still_pending: list[str] = []
                for bkey in pending_keys:
                    entry = dict(state["batches"][bkey])
                    bid = str(entry["batch_id"])
                    latest, _ = client.get_batch(bid)
                    remote_status = str(latest.get("status", "in_progress"))
                    entry["status"] = remote_status
                    if latest.get("output_file_id"):
                        entry["output_file_id"] = str(latest["output_file_id"])
                    if latest.get("error_file_id"):
                        entry["error_file_id"] = str(latest["error_file_id"])
                    state["batches"][bkey] = entry
                    save_json_pretty_lf(state_path, state, mode=0o600)
                    if remote_status not in (TERMINAL_FAILURE_STATES | {"completed"}):
                        still_pending.append(bkey)
                pending_keys = still_pending
                if pending_keys and poll_idx + 1 < m_polls and p_int > 0:
                    time.sleep(p_int)

            # Download error files and verify completed/upgradable shards with cross-shard dedup (P0-1: per-shard disjoint tracking).
            in_run_hashes_by_track: dict[str, dict[str, set[str]]] = {"track_a": {}, "track_b": {}}
            in_run_rids_by_track: dict[str, dict[str, set[str]]] = {"track_a": {}, "track_b": {}}
            combined_batch_state_view: dict[str, Any] = dict(state.get("batches", {}))
            chat_sec_view = state.get("chat")
            if isinstance(chat_sec_view, Mapping) and isinstance(chat_sec_view.get("shards"), Mapping):
                combined_batch_state_view.update(chat_sec_view["shards"])
            for spec in specs:
                bkey = spec.batch_key
                entry = dict(state["batches"].get(bkey, {}))
                _maybe_download_error_file(bkey, entry)

                target_status = _target_verified_status(
                    spec,
                    run_live_lean=run_live_lean,
                    run_leanchecker=run_leanchecker,
                )
                cur_status = str(entry.get("status", ""))
                prev_vsum = (
                    entry.get("verification_summary")
                    if isinstance(entry.get("verification_summary"), Mapping)
                    else None
                )
                already_at_target = _status_meets_or_exceeds_target(
                    cur_status,
                    spec,
                    run_live_lean=run_live_lean,
                    run_leanchecker=run_leanchecker,
                    prev_verification_summary=prev_vsum,
                )
                can_verify = cur_status in (
                    "completed",
                    "downloaded",
                    "verified_static_only",
                    "verified_lean_axioms_only",
                    "verification_failed",
                )
                if not can_verify or already_at_target:
                    continue

                raw_path = output_dir / "raw_outputs" / f"{bkey}_output.jsonl"
                raw_out_lf: bytes | None = None
                if raw_path.is_file() and entry.get("output_sha256"):
                    disk_raw = read_regular_file_bytes(raw_path)
                    if sha256_bytes(disk_raw) == entry["output_sha256"]:
                        raw_out_lf = disk_raw
                if raw_out_lf is None:
                    if not entry.get("output_file_id"):
                        continue
                    raw_out = client.download_file_content(str(entry["output_file_id"]))
                    raw_out_lf = raw_out.replace(b"\r\n", b"\n")
                    write_lf_file_atomic(raw_path, raw_out_lf)
                    entry["output_sha256"] = sha256_bytes(raw_out_lf)
                    entry["status"] = "downloaded"
                    state["batches"][bkey] = entry
                    combined_batch_state_view[bkey] = entry
                    save_json_pretty_lf(state_path, state, mode=0o600)

                try:
                    raw_text = raw_out_lf.decode("utf-8", errors="strict")
                except UnicodeDecodeError as exc:
                    raise SafeIOError(
                        "ERR_FILE_NON_UTF8",
                        f"downloaded output for {bkey} is not valid UTF-8",
                    ) from exc

                # Seed cross-shard dedup strictly from OTHER shards (never poison shared accumulator with sibling disk sets!).
                sibling_hashes, sibling_rids = _load_existing_verified_dedup_state(
                    output_dir=output_dir,
                    track=spec.track,
                    exclude_bkey=bkey,
                    state_batches=combined_batch_state_view,
                )
                per_shard_hashes: set[str] = set(sibling_hashes)
                per_shard_rids: set[str] = set(sibling_rids)
                if is_phase2:
                    eff_p1_dir = DEFAULT_OUTPUT_DIR if phase1_dir is None else phase1_dir
                    if eff_p1_dir.is_dir():
                        p1_ver_hashes, p1_ver_rids = _load_existing_verified_dedup_state(
                            output_dir=eff_p1_dir,
                            track=spec.track,
                            exclude_bkey="",
                            state_batches=None,
                        )
                        per_shard_hashes.update(p1_ver_hashes)
                        per_shard_rids.update(p1_ver_rids)
                for other_bkey, hset in in_run_hashes_by_track[spec.track].items():
                    if other_bkey != bkey:
                        per_shard_hashes.update(hset)
                for other_bkey, rset in in_run_rids_by_track[spec.track].items():
                    if other_bkey != bkey:
                        per_shard_rids.update(rset)

                accepted, vsummary = verify_and_deduplicate_jsonl(
                    raw_text.splitlines(),
                    track=spec.track,
                    run_live_lean=run_live_lean,
                    run_leanchecker=run_leanchecker,
                    default_model=spec.model,
                    external_seen_hashes=per_shard_hashes,
                    external_seen_record_ids=per_shard_rids,
                    leanchecker_timeout_sec=lc_to,
                    reject_trivial_identities=is_phase2,
                )
                p2_acc_floor: dict[str, Any] | None = None
                if is_phase2:
                    total_out_lines = int(vsummary.get("total_output_lines", 0))
                    p2_acc_floor = evaluate_phase2_acceptance_floor(
                        len(accepted),
                        spec.count,
                    )
                    if total_out_lines < spec.count:
                        p2_acc_floor["total_output_lines"] = total_out_lines
                        p2_acc_floor["expected_shard_rows"] = spec.count
                    vsummary["phase2_acceptance_floor"] = p2_acc_floor
                entry["actual_usage"] = vsummary["actual_usage"]
                entry["verification_summary"] = vsummary

                # Check if live usage exceeded worst-case estimate (P2-8 telemetry).
                wc_q = _parse_state_cost_q(entry["worst_case_usd_1x_q"], bkey)
                act_q = _parse_state_cost_q(vsummary["actual_usage"]["actual_usage_usd_q"], f"{bkey}:actual")
                entry["actual_exceeded_worst_case"] = act_q > wc_q

                # Check effective target status (in case a mixed/stem batch actually emitted Lean records).
                eff_target = target_status
                if spec.track == "track_b" and vsummary.get("had_lean_records"):
                    if run_live_lean and run_leanchecker:
                        eff_target = "verified_lean_kernel"
                    elif run_live_lean:
                        eff_target = "verified_lean_axioms_only"
                    else:
                        eff_target = "verified_static_only"

                ver_out_path = output_dir / "verified_outputs" / f"{bkey}_verified.jsonl"
                if vsummary.get("toolchain_missing"):
                    _remove_regular_file_nofollow(ver_out_path)
                    in_run_hashes_by_track[spec.track].pop(bkey, None)
                    in_run_rids_by_track[spec.track].pop(bkey, None)
                    entry["status"] = "verification_failed"
                    state["batches"][bkey] = entry
                    combined_batch_state_view[bkey] = entry
                    save_json_pretty_lf(state_path, state, mode=0o600)
                    batch_failures.append(
                        {
                            "batch_key": bkey,
                            "batch_id": entry.get("batch_id"),
                            "reason_code": "ERR_LEAN436_MISSING",
                        }
                    )
                    continue

                if len(accepted) == 0:
                    _remove_regular_file_nofollow(ver_out_path)
                    in_run_hashes_by_track[spec.track].pop(bkey, None)
                    in_run_rids_by_track[spec.track].pop(bkey, None)
                    entry["status"] = "verification_failed"
                    state["batches"][bkey] = entry
                    combined_batch_state_view[bkey] = entry
                    save_json_pretty_lf(state_path, state, mode=0o600)
                    batch_failures.append(
                        {
                            "batch_key": bkey,
                            "batch_id": entry.get("batch_id"),
                            "reason_code": "ERR_ZERO_ACCEPTED_RECORDS",
                            "rejected_counts": vsummary["rejected_counts"],
                        }
                    )
                    continue

                if p2_acc_floor is not None and not p2_acc_floor["passed"]:
                    _remove_regular_file_nofollow(ver_out_path)
                    in_run_hashes_by_track[spec.track].pop(bkey, None)
                    in_run_rids_by_track[spec.track].pop(bkey, None)
                    entry["status"] = "verification_failed"
                    state["batches"][bkey] = entry
                    combined_batch_state_view[bkey] = entry
                    save_json_pretty_lf(state_path, state, mode=0o600)
                    batch_failures.append(
                        {
                            "batch_key": bkey,
                            "batch_id": entry.get("batch_id"),
                            "reason_code": "ERR_PHASE2_ACCEPTANCE_FLOOR",
                            "detail": p2_acc_floor["detail"],
                            "acceptance_rate": p2_acc_floor["acceptance_rate"],
                            "rejected_counts": vsummary["rejected_counts"],
                        }
                    )
                    continue

                ver_bytes = b"".join(canonical_json_bytes(r) for r in accepted)
                write_lf_file_atomic(ver_out_path, ver_bytes)
                entry["status"] = eff_target
                state["batches"][bkey] = entry
                combined_batch_state_view[bkey] = entry
                save_json_pretty_lf(state_path, state, mode=0o600)
                acc_h, acc_r = _extract_accepted_dedup_sets(spec.track, accepted)
                in_run_hashes_by_track[spec.track][bkey] = acc_h
                in_run_rids_by_track[spec.track][bkey] = acc_r

        # Phase 3: Download any pending error files (even in submit-only mode), evaluate terminal/poll/
        # verification failures & actual usage totals (P1-3, P2-1, P2-6).
        already_failed_keys = {f["batch_key"] for f in batch_failures}
        total_actual_usd = Fraction(0)
        total_actual_prompt_tok = 0
        total_actual_comp_tok = 0
        all_verified = len(specs) > 0
        verified_states = frozenset(
            {"verified", "verified_static_only", "verified_lean_axioms_only", "verified_lean_kernel"}
        )

        for spec in specs:
            bkey = spec.batch_key
            entry = dict(state["batches"].get(bkey, {}))
            _maybe_download_error_file(bkey, entry)
            st = str(entry.get("status", ""))
            au = entry.get("actual_usage")
            if isinstance(au, Mapping) and au.get("actual_usage_usd_q"):
                total_actual_usd += _parse_state_cost_q(au["actual_usage_usd_q"], f"{bkey}:actual")
                total_actual_prompt_tok += int(au.get("actual_prompt_tokens", 0))
                total_actual_comp_tok += int(au.get("actual_completion_tokens", 0))

            target_st = _target_verified_status(
                spec,
                run_live_lean=run_live_lean,
                run_leanchecker=run_leanchecker,
            )
            spec_verified_ok = st in verified_states and (
                st == target_st
                or (st == "verified_lean_kernel" and target_st in ("verified_static_only", "verified_lean_axioms_only"))
                or (st == "verified_lean_axioms_only" and target_st == "verified_static_only")
            )
            if not spec_verified_ok:
                all_verified = False

            if bkey in already_failed_keys:
                continue
            if st in TERMINAL_FAILURE_STATES:
                batch_failures.append(
                    {
                        "batch_key": bkey,
                        "batch_id": entry.get("batch_id"),
                        "reason_code": f"ERR_BATCH_TERMINAL_{st.upper()}",
                        "error_file_id": entry.get("error_file_id"),
                    }
                )
            elif st == "verification_failed":
                batch_failures.append(
                    {
                        "batch_key": bkey,
                        "batch_id": entry.get("batch_id"),
                        "reason_code": "ERR_VERIFICATION_FAILED",
                    }
                )
            elif poll_batches:
                if st == "completed" and not entry.get("output_file_id"):
                    batch_failures.append(
                        {
                            "batch_key": bkey,
                            "batch_id": entry.get("batch_id"),
                            "reason_code": "ERR_BATCH_NO_OUTPUT_FILE",
                            "error_file_id": entry.get("error_file_id"),
                        }
                    )
                elif st not in verified_states:
                    batch_failures.append(
                        {
                            "batch_key": bkey,
                            "batch_id": entry.get("batch_id"),
                            "reason_code": "ERR_BATCH_POLL_INCOMPLETE",
                            "status": st,
                        }
                    )

        submission_ok = len(batch_failures) == 0
        verified_all = submission_ok and all_verified
        if verified_all:
            verification_status = "verified"
        elif batch_failures:
            verification_status = "failed"
        else:
            verification_status = "not_polled_unverified"

        out_batch_payload: dict[str, Any] = {
            "schema_version": SCHEMA_VERSION,
            "mode": "live",
            "overall_pass": verified_all,
            "submission_ok": submission_ok,
            "verified_all": verified_all,
            "verification_status": verification_status,
            "failures": batch_failures,
            "reconcile_summary": reconcile_meta,
            "actual_usage_summary": {
                "total_actual_usage_usd": fraction_to_usd_str(total_actual_usd, 6),
                "total_actual_usage_usd_q": f"{total_actual_usd.numerator}/{total_actual_usd.denominator}",
                "total_actual_prompt_tokens": total_actual_prompt_tok,
                "total_actual_completion_tokens": total_actual_comp_tok,
            },
            "plan": plan,
            "actions_taken": actions_taken,
            "state_path": str(state_path.name),
        }
        if excluded:
            out_batch_payload["excluded_models"] = list(excluded)
            out_batch_payload["active_models"] = sorted(active_models)
        return out_batch_payload


# ---------------------------------------------------------------------------
# Bounded-Concurrency Chat Completions Transport (--mode chat)
# ---------------------------------------------------------------------------

_SHARD_NAME_RE = re.compile(r"^[A-Za-z0-9._-]{1,128}$")
_CUSTOM_ID_RE = re.compile(r"^[A-Za-z0-9._:-]{4,128}$")


@dataclass(frozen=True)
class ChatRowSpec:
    shard_name: str
    row_index: int
    custom_id: str
    track: str
    model: str
    body: dict[str, Any]
    worst_case_usd: Fraction
    prompt_tokens_est: int
    max_completion_tokens: int
    body_sha256: str


def make_chat_row_key(shard_name: str, row_index: int, custom_id: str) -> str:
    """Build strictly injective canonical key for (shard_name, row_index, custom_id)."""
    require(
        isinstance(shard_name, str) and bool(_SHARD_NAME_RE.fullmatch(shard_name)),
        "ERR_CHAT_SHARD_NAME",
        f"invalid shard_name {shard_name!r}",
        SchemaValidationError,
    )
    ridx = require_exact_int(row_index, "row_index")
    require(ridx >= 0, "ERR_CHAT_ROW_INDEX", f"row_index must be >= 0, got {ridx}", SchemaValidationError)
    require(
        isinstance(custom_id, str) and bool(_CUSTOM_ID_RE.fullmatch(custom_id)),
        "ERR_CUSTOM_ID",
        f"invalid custom_id {custom_id!r}",
        SchemaValidationError,
    )
    return f"{shard_name}|{ridx}|{custom_id}"


def _fraction_q(val: Fraction) -> str:
    return f"{val.numerator}/{val.denominator}"


def _ensure_chat_state_section(state: dict[str, Any]) -> dict[str, Any]:
    chat_obj = state.get("chat")
    if chat_obj is None:
        chat_obj = {
            "ambiguous_spend_usd_q": "0/1",
            "ambiguous_spend_by_track_q": {"track_a": "0/1", "track_b": "0/1"},
            "ambiguous_rows": {},
            "shards": {},
        }
        state["chat"] = chat_obj
        return chat_obj
    require(
        isinstance(chat_obj, dict) and isinstance(chat_obj.get("shards"), dict),
        "ERR_CHAT_STATE_SCHEMA",
        "corrupted state.chat structure",
        StateResumeError,
    )
    if "ambiguous_spend_usd_q" not in chat_obj:
        chat_obj["ambiguous_spend_usd_q"] = "0/1"
    if "ambiguous_spend_by_track_q" not in chat_obj:
        chat_obj["ambiguous_spend_by_track_q"] = {"track_a": "0/1", "track_b": "0/1"}
    require(
        isinstance(chat_obj["ambiguous_spend_by_track_q"], dict),
        "ERR_CHAT_STATE_SCHEMA",
        "state.chat.ambiguous_spend_by_track_q must be a dict",
        StateResumeError,
    )
    if "ambiguous_rows" not in chat_obj:
        chat_obj["ambiguous_rows"] = {}
        prev_amb = _parse_state_cost_q(chat_obj.get("ambiguous_spend_usd_q", "0/1"), "chat:ambiguous")
        if prev_amb > 0:
            chat_obj["legacy_ambiguous_spend_usd_q"] = _fraction_q(prev_amb)
            chat_obj["legacy_ambiguous_spend_by_track_q"] = {
                "track_a": _fraction_q(
                    _parse_state_cost_q(
                        chat_obj["ambiguous_spend_by_track_q"].get("track_a", "0/1"),
                        "chat:ambiguous:track_a",
                    )
                ),
                "track_b": _fraction_q(
                    _parse_state_cost_q(
                        chat_obj["ambiguous_spend_by_track_q"].get("track_b", "0/1"),
                        "chat:ambiguous:track_b",
                    )
                ),
            }
    require(
        isinstance(chat_obj["ambiguous_rows"], dict),
        "ERR_CHAT_STATE_SCHEMA",
        "state.chat.ambiguous_rows must be a dict",
        StateResumeError,
    )
    return chat_obj


def _validate_ambiguous_row_entry(
    rk: str,
    ent: Any,
    *,
    expected_shard: str | None = None,
    staged_rows: Sequence[ChatRowSpec] | None = None,
    source_label: str = "ambiguous_rows",
) -> tuple[str, str, Fraction]:
    """Fail-closed validation of a durable per-row ambiguous_billed tombstone entry."""
    require(
        isinstance(ent, Mapping),
        "ERR_CHAT_LEDGER_SCHEMA",
        f"non-dict ambiguous tombstone {rk!r} in {source_label}",
        StateResumeError,
    )
    e_shard = ent.get("shard_name")
    e_idx = ent.get("row_index")
    e_cid = ent.get("custom_id")
    e_track = ent.get("track")
    e_status = ent.get("status")
    e_body_sha = ent.get("body_sha256")
    if (
        not isinstance(e_shard, str)
        or not e_shard
        or (expected_shard is not None and e_shard != expected_shard)
        or type(e_idx) is not int
        or e_idx < 0
        or not isinstance(e_cid, str)
        or not e_cid
        or rk != make_chat_row_key(e_shard, e_idx, e_cid)
        or e_track not in ("track_a", "track_b")
        or e_status != "ambiguous_billed"
        or not isinstance(e_body_sha, str)
        or not e_body_sha
    ):
        raise StateResumeError(
            "ERR_CHAT_LEDGER_SCHEMA",
            f"invalid ambiguous tombstone key/binding {rk!r} in {source_label}",
        )
    if staged_rows is not None:
        if e_idx >= len(staged_rows) or e_cid != staged_rows[e_idx].custom_id:
            raise StateResumeError(
                "ERR_CHAT_LEDGER_SCHEMA",
                f"out-of-range ambiguous tombstone {rk!r} in {source_label}",
            )
        if e_body_sha != staged_rows[e_idx].body_sha256:
            raise StateResumeError(
                "ERR_CHAT_INPUT_DRIFT",
                f"request body SHA-256 drift for ambiguous tombstone {rk!r} in {source_label}",
            )
    wc = _parse_state_cost_q(ent.get("worst_case_usd_q"), f"{rk}:amb_wc")
    return e_shard, str(e_track), wc


def _collect_all_chat_ambiguous_spend(
    *,
    output_dir: Path | None,
    chat_state: Mapping[str, Any],
    selected_ledgers: Mapping[str, Mapping[str, Any]] | None = None,
) -> tuple[dict[str, dict[str, Any]], Fraction, dict[str, Fraction]]:
    """Compute exact deduplicated ambiguous spend across state.json and results_chat/*.ledger.json."""
    selected_names = frozenset(selected_ledgers.keys()) if selected_ledgers else frozenset()
    merged: dict[str, dict[str, Any]] = {}

    def _merge_one(rk: str, ent: Mapping[str, Any], src: str) -> None:
        e_shard, e_track, wc = _validate_ambiguous_row_entry(rk, ent, source_label=src)
        prev = merged.get(rk)
        if prev is None:
            merged[rk] = dict(ent)
            return
        prev_shard, prev_track, prev_wc = _validate_ambiguous_row_entry(rk, prev, source_label="merged_ambiguous")
        if (
            prev_shard != e_shard
            or prev_track != e_track
            or prev.get("body_sha256") != ent.get("body_sha256")
        ):
            raise StateResumeError(
                "ERR_CHAT_LEDGER_SCHEMA",
                f"conflicting ambiguous tombstone metadata for {rk!r} in {src}",
            )
        if wc > prev_wc:
            merged[rk] = dict(ent)

    if selected_ledgers:
        for sname, led in selected_ledgers.items():
            amb_rows = led.get("ambiguous_rows", {})
            require(
                isinstance(amb_rows, Mapping),
                "ERR_CHAT_LEDGER_SCHEMA",
                f"invalid ambiguous_rows in selected ledger {sname}",
                StateResumeError,
            )
            for rk, ent in amb_rows.items():
                _merge_one(str(rk), ent, f"ledger:{sname}")

    has_state_amb_map = "ambiguous_rows" in chat_state
    if has_state_amb_map:
        st_amb_rows = chat_state.get("ambiguous_rows")
        require(
            isinstance(st_amb_rows, Mapping),
            "ERR_CHAT_STATE_SCHEMA",
            "state.chat.ambiguous_rows must be a dict",
            StateResumeError,
        )
        for rk, ent in st_amb_rows.items():
            e_shard, _tr, _wc = _validate_ambiguous_row_entry(str(rk), ent, source_label="state.chat.ambiguous_rows")
            if e_shard in selected_names:
                continue
            _merge_one(str(rk), ent, "state.chat.ambiguous_rows")

    if output_dir is not None:
        results_dir = output_dir / "results_chat"
        if results_dir.is_dir():
            for p in sorted(results_dir.iterdir()):
                if not p.name.endswith(".ledger.json") or not p.is_file():
                    continue
                sname = p.name[: -len(".ledger.json")]
                if sname in selected_names:
                    continue
                led = load_json_strict(p)
                require(
                    isinstance(led, dict)
                    and led.get("schema_version") == CHAT_LEDGER_SCHEMA_VERSION
                    and isinstance(led.get("completed_rows"), dict),
                    "ERR_CHAT_LEDGER_SCHEMA",
                    f"corrupted sibling chat ledger {p.name}",
                    StateResumeError,
                )
                led_comp = led["completed_rows"]
                led_amb = led.get("ambiguous_rows", {})
                require(
                    isinstance(led_amb, Mapping),
                    "ERR_CHAT_LEDGER_SCHEMA",
                    f"corrupted ambiguous_rows in sibling chat ledger {p.name}",
                    StateResumeError,
                )
                for rk, ent in led_amb.items():
                    if rk in led_comp:
                        raise StateResumeError(
                            "ERR_CHAT_LEDGER_SCHEMA",
                            f"row {rk!r} is both completed and ambiguous in {p.name}",
                        )
                    _merge_one(str(rk), ent, p.name)
                for rk_comp in led_comp.keys():
                    if rk_comp in merged and merged[rk_comp].get("shard_name") == sname:
                        merged.pop(rk_comp, None)

    amb_total = Fraction(0)
    amb_by_track: dict[str, Fraction] = {"track_a": Fraction(0), "track_b": Fraction(0)}
    for rk, ent in merged.items():
        wc = _parse_state_cost_q(ent["worst_case_usd_q"], f"{rk}:amb_wc")
        amb_total += wc
        tr = str(ent["track"])
        if tr in amb_by_track:
            amb_by_track[tr] += wc

    # Preserve pre-R4 untombstoned legacy ambiguous spend fail-closed if present.
    if "legacy_ambiguous_spend_usd_q" in chat_state:
        leg_tot = _parse_state_cost_q(chat_state["legacy_ambiguous_spend_usd_q"], "chat:legacy_ambiguous")
        amb_total += leg_tot
        leg_tr = chat_state.get("legacy_ambiguous_spend_by_track_q")
        if isinstance(leg_tr, Mapping):
            for tr_k in ("track_a", "track_b"):
                if tr_k in leg_tr:
                    amb_by_track[tr_k] += _parse_state_cost_q(leg_tr[tr_k], f"chat:legacy_ambiguous:{tr_k}")
    elif not has_state_amb_map and chat_state:
        leg_tot = _parse_state_cost_q(chat_state.get("ambiguous_spend_usd_q", "0/1"), "chat:ambiguous")
        if leg_tot > amb_total:
            amb_total = leg_tot
        leg_tr = chat_state.get("ambiguous_spend_by_track_q")
        if isinstance(leg_tr, Mapping):
            for tr_k in ("track_a", "track_b"):
                if tr_k in leg_tr:
                    lt = _parse_state_cost_q(leg_tr[tr_k], f"chat:ambiguous:{tr_k}")
                    if lt > amb_by_track[tr_k]:
                        amb_by_track[tr_k] = lt

    return merged, amb_total, amb_by_track


def load_staged_chat_shard_rows(
    input_path: Path,
    *,
    shard_name: str,
    expected_track: str,
    expected_model: str | None = None,
    expected_reasoning_effort: str | None = None,
    expected_max_completion_tokens: int | None = None,
    global_seen_cids: set[str] | None = None,
) -> tuple[list[ChatRowSpec], str]:
    """Parse and fail-closed validate a staged /v1/batches JSONL shard for POST /v1/chat/completions."""
    require(
        expected_track in ("track_a", "track_b"),
        "ERR_UNKNOWN_TRACK",
        f"unknown track {expected_track!r}",
        SchemaValidationError,
    )
    raw = read_regular_file_bytes(input_path)
    if b"\r" in raw:
        raise SafeIOError("ERR_CRLF", f"staged input {input_path.name} contains CR byte")
    try:
        text = raw.decode("utf-8", errors="strict")
    except UnicodeDecodeError as exc:
        raise SafeIOError("ERR_FILE_NON_UTF8", f"staged input {input_path.name} is not valid UTF-8") from exc
    input_sha256 = sha256_bytes(raw)

    rows: list[ChatRowSpec] = []
    shard_seen_cids: set[str] = set()
    row_idx = 0
    for line_no, raw_line in enumerate(text.splitlines(), start=1):
        stripped = raw_line.strip()
        if not stripped:
            continue
        parsed = parse_json_strict_text(stripped)
        require(
            isinstance(parsed, dict),
            "ERR_REQ_TYPE",
            f"staged {shard_name} line {line_no} must be a JSON object",
            SchemaValidationError,
        )
        req_wc, p_tok, c_tok = estimate_request_worst_case_usd(parsed)
        cid = str(parsed["custom_id"])
        require(
            cid not in shard_seen_cids,
            "ERR_DUPLICATE_CUSTOM_ID",
            f"duplicate custom_id {cid!r} inside shard {shard_name}",
            SchemaValidationError,
        )
        if global_seen_cids is not None:
            require(
                cid not in global_seen_cids,
                "ERR_CROSS_SHARD_DUP_CUSTOM_ID",
                f"duplicate custom_id {cid!r} across shards",
                SchemaValidationError,
            )
            global_seen_cids.add(cid)
        shard_seen_cids.add(cid)

        body = dict(parsed["body"])
        require(
            body.get("stream") in (None, False),
            "ERR_CHAT_STREAM_UNSUPPORTED",
            f"streaming request disallowed in {shard_name} row {row_idx}",
            SchemaValidationError,
        )
        model = str(body["model"])
        if expected_model is not None:
            require(
                model == expected_model,
                "ERR_SHARD_MODEL_MISMATCH",
                f"shard {shard_name} row {row_idx} model {model!r} != expected {expected_model!r}",
                SchemaValidationError,
            )
        if expected_reasoning_effort is not None:
            require(
                body.get("reasoning_effort") == expected_reasoning_effort,
                "ERR_PHASE2_ROW_PARAM_MISMATCH",
                (
                    f"shard {shard_name} row {row_idx} reasoning_effort "
                    f"{body.get('reasoning_effort')!r} != expected {expected_reasoning_effort!r}"
                ),
                SchemaValidationError,
            )
        if expected_max_completion_tokens is not None:
            require(
                c_tok == expected_max_completion_tokens,
                "ERR_PHASE2_ROW_PARAM_MISMATCH",
                (
                    f"shard {shard_name} row {row_idx} max_completion_tokens "
                    f"{c_tok} != expected {expected_max_completion_tokens}"
                ),
                SchemaValidationError,
            )
        # Validate canonical key upfront.
        make_chat_row_key(shard_name, row_idx, cid)
        body_sha = sha256_bytes(canonical_json_bytes(body))
        rows.append(
            ChatRowSpec(
                shard_name=shard_name,
                row_index=row_idx,
                custom_id=cid,
                track=expected_track,
                model=model,
                body=body,
                worst_case_usd=req_wc,
                prompt_tokens_est=p_tok,
                max_completion_tokens=c_tok,
                body_sha256=body_sha,
            )
        )
        row_idx += 1

    require(
        len(rows) > 0,
        "ERR_CHAT_EMPTY_SHARD",
        f"staged shard {shard_name} contains 0 request rows",
        SchemaValidationError,
    )
    return rows, input_sha256


def _reconcile_chat_usage_cost(
    row: ChatRowSpec,
    resp_body: Mapping[str, Any],
) -> tuple[Fraction, bool, int | None, int | None]:
    """Reconcile actual usage USD in exact Fraction; fail-closed fallback to worst-case reserve if usage missing."""
    usage_obj = resp_body.get("usage")
    if not isinstance(usage_obj, Mapping):
        return row.worst_case_usd, True, None, None
    try:
        p_tok = require_exact_int(usage_obj.get("prompt_tokens", usage_obj.get("input_tokens")), "prompt_tokens")
        c_tok = require_exact_int(
            usage_obj.get("completion_tokens", usage_obj.get("output_tokens")),
            "completion_tokens",
        )
        cost_req = compute_actual_usage_usd(row.model, usage_obj)
        resp_model = resp_body.get("model")
        if isinstance(resp_model, str) and resp_model in MODEL_PRICING_USD_PER_1M and resp_model != row.model:
            cost_resp = compute_actual_usage_usd(resp_model, usage_obj)
            eff_cost = cost_resp if cost_resp > cost_req else cost_req
        else:
            eff_cost = cost_req
        return eff_cost, False, p_tok, c_tok
    except Wave2Error:
        return row.worst_case_usd, True, None, None


def _reconcile_chat_shard_state(
    *,
    output_dir: Path,
    spec: BatchSpec,
    staged_rows: Sequence[ChatRowSpec],
    input_sha256: str,
    chat_state: dict[str, Any],
) -> tuple[dict[str, Any], dict[int, str], int, bool]:
    """Reconcile state.json, results_chat/<shard>.ledger.json, and results_chat/<shard>.jsonl fail-closed."""
    shard_name = spec.batch_key
    results_dir = output_dir / "results_chat"
    results_path = results_dir / f"{shard_name}.jsonl"
    ledger_path = results_dir / f"{shard_name}.ledger.json"

    # Check state.json shard entry for input_sha256 drift.
    prev_shard_state = chat_state["shards"].get(shard_name)
    if prev_shard_state is not None:
        require(
            isinstance(prev_shard_state, Mapping),
            "ERR_CHAT_STATE_SCHEMA",
            f"corrupted state.chat.shards[{shard_name!r}]",
            StateResumeError,
        )
        prev_sha = prev_shard_state.get("input_sha256")
        if isinstance(prev_sha, str) and prev_sha and prev_sha != input_sha256:
            raise StateResumeError(
                "ERR_CHAT_INPUT_DRIFT",
                f"staged input SHA-256 drift for chat shard {shard_name}: expected {prev_sha}, got {input_sha256}",
            )

    # 1. Scan durable results_chat/<shard>.jsonl if present.
    jsonl_lines_by_idx: dict[int, str] = {}
    jsonl_objs_by_key: dict[str, dict[str, Any]] = {}
    jsonl_sha_by_key: dict[str, str] = {}
    if results_path.exists():
        raw_res = read_regular_file_bytes(results_path)
        if b"\r" in raw_res:
            raise SafeIOError("ERR_CRLF", f"{results_path.name} contains CR byte")
        try:
            res_text = raw_res.decode("utf-8", errors="strict")
        except UnicodeDecodeError as exc:
            raise SafeIOError("ERR_FILE_NON_UTF8", f"{results_path.name} is not valid UTF-8") from exc
        # P2-1: Reject LF-less trailing line fail-closed so the next append can never glue two JSON objects.
        if res_text and not res_text.endswith("\n"):
            raise StateResumeError(
                "ERR_CHAT_RESULT_CORRUPT",
                f"{results_path.name} missing trailing LF (possible truncated append)",
            )
        for line_no, raw_ln in enumerate(res_text.splitlines(), start=1):
            stripped = raw_ln.strip()
            if not stripped:
                continue
            try:
                outer = parse_json_strict_text(stripped)
            except SafeIOError as exc:
                raise StateResumeError(
                    "ERR_CHAT_RESULT_CORRUPT",
                    f"malformed JSON in {results_path.name} line {line_no}: {exc}",
                ) from None
            require(
                isinstance(outer, dict),
                "ERR_CHAT_RESULT_CORRUPT",
                f"non-dict JSON in {results_path.name} line {line_no}",
                StateResumeError,
            )
            r_shard = outer.get("shard_name")
            r_idx = outer.get("row_index")
            r_cid = outer.get("custom_id")
            r_resp = outer.get("response")
            if (
                r_shard != shard_name
                or type(r_idx) is not int
                or r_idx < 0
                or r_idx >= len(staged_rows)
                or r_cid != staged_rows[r_idx].custom_id
                or not isinstance(r_resp, Mapping)
                or r_resp.get("status_code") != 200
                or not isinstance(r_resp.get("body"), Mapping)
            ):
                raise StateResumeError(
                    "ERR_CHAT_RESULT_ROW_MISMATCH",
                    f"mismatched row metadata in {results_path.name} line {line_no}",
                )
            rk = make_chat_row_key(shard_name, r_idx, str(r_cid))
            if rk in jsonl_objs_by_key:
                raise StateResumeError(
                    "ERR_CHAT_RESULT_DUP_ROW",
                    f"duplicate completed row {rk!r} in {results_path.name}",
                )
            jsonl_lines_by_idx[r_idx] = stripped
            jsonl_objs_by_key[rk] = outer
            jsonl_sha_by_key[rk] = sha256_bytes((stripped + "\n").encode("utf-8"))

    # 2. Load results_chat/<shard>.ledger.json if present and cross-check every row against jsonl.
    ledger_dirty = False
    if ledger_path.exists():
        ledger = load_json_strict(ledger_path)
        require(
            isinstance(ledger, dict)
            and ledger.get("schema_version") == CHAT_LEDGER_SCHEMA_VERSION
            and ledger.get("shard_name") == shard_name
            and ledger.get("track") == spec.track
            and ledger.get("model") == spec.model
            and isinstance(ledger.get("completed_rows"), dict),
            "ERR_CHAT_LEDGER_SCHEMA",
            f"corrupted chat ledger {ledger_path.name}",
            StateResumeError,
        )
        if ledger.get("input_sha256") != input_sha256:
            raise StateResumeError(
                "ERR_CHAT_INPUT_DRIFT",
                f"staged input SHA-256 drift in {ledger_path.name}: expected {ledger.get('input_sha256')}, got {input_sha256}",
            )
        completed_rows: dict[str, dict[str, Any]] = ledger["completed_rows"]
        for rk, ent in completed_rows.items():
            require(
                isinstance(ent, dict),
                "ERR_CHAT_LEDGER_SCHEMA",
                f"non-dict ledger row {rk!r} in {ledger_path.name}",
                StateResumeError,
            )
            e_idx = ent.get("row_index")
            e_cid = ent.get("custom_id")
            e_shard = ent.get("shard_name")
            if (
                e_shard != shard_name
                or type(e_idx) is not int
                or e_idx < 0
                or e_idx >= len(staged_rows)
                or e_cid != staged_rows[e_idx].custom_id
                or rk != make_chat_row_key(shard_name, e_idx, str(e_cid))
            ):
                raise StateResumeError(
                    "ERR_CHAT_LEDGER_SCHEMA",
                    f"invalid ledger key/row binding {rk!r} in {ledger_path.name}",
                )
            if ent.get("body_sha256") != staged_rows[e_idx].body_sha256:
                raise StateResumeError(
                    "ERR_CHAT_INPUT_DRIFT",
                    f"request body SHA-256 drift for row {rk!r} in {ledger_path.name}",
                )
            _parse_state_cost_q(ent.get("worst_case_usd_q"), f"{rk}:wc")
            _parse_state_cost_q(ent.get("actual_usage_usd_q"), f"{rk}:actual")
            if rk not in jsonl_objs_by_key:
                raise StateResumeError(
                    "ERR_CHAT_RESULT_MISSING",
                    f"ledger records completed row {rk!r} missing from {results_path.name}; refusing double-spend",
                )
            if ent.get("response_sha256") != jsonl_sha_by_key[rk]:
                raise StateResumeError(
                    "ERR_CHAT_RESULT_SHA_MISMATCH",
                    f"response SHA-256 mismatch for row {rk!r} between ledger and {results_path.name}",
                )
        if "ambiguous_rows" not in ledger:
            ledger["ambiguous_rows"] = {}
        require(
            isinstance(ledger["ambiguous_rows"], dict),
            "ERR_CHAT_LEDGER_SCHEMA",
            f"corrupted ambiguous_rows in {ledger_path.name}",
            StateResumeError,
        )
        for rk, aent in ledger["ambiguous_rows"].items():
            _validate_ambiguous_row_entry(
                str(rk),
                aent,
                expected_shard=shard_name,
                staged_rows=staged_rows,
                source_label=ledger_path.name,
            )
            if rk in completed_rows:
                raise StateResumeError(
                    "ERR_CHAT_LEDGER_SCHEMA",
                    f"row {rk!r} is both completed and ambiguous in {ledger_path.name}",
                )
    else:
        ledger = {
            "schema_version": CHAT_LEDGER_SCHEMA_VERSION,
            "shard_name": shard_name,
            "track": spec.track,
            "model": spec.model,
            "input_sha256": input_sha256,
            "completed_rows": {},
            "ambiguous_rows": {},
        }

    # 2b. Reconcile any state.chat.ambiguous_rows tombstones for this shard into ledger.json fail-closed.
    amb_map_led: dict[str, dict[str, Any]] = ledger["ambiguous_rows"]
    st_amb_all = chat_state.get("ambiguous_rows", {})
    if isinstance(st_amb_all, Mapping):
        for rk, aent in st_amb_all.items():
            if not isinstance(aent, Mapping) or aent.get("shard_name") != shard_name:
                continue
            _validate_ambiguous_row_entry(
                str(rk),
                aent,
                expected_shard=shard_name,
                staged_rows=staged_rows,
                source_label="state.chat.ambiguous_rows",
            )
            if rk not in amb_map_led and rk not in ledger["completed_rows"] and rk not in jsonl_objs_by_key:
                amb_map_led[str(rk)] = dict(aent)
                ledger_dirty = True

    # 3. Crash recovery: recover any durable results_chat/<shard>.jsonl row missing from ledger.json!
    recovered_count = 0
    completed_map: dict[str, dict[str, Any]] = ledger["completed_rows"]
    for rk in sorted(jsonl_objs_by_key.keys()):
        if rk in completed_map:
            continue
        outer = jsonl_objs_by_key[rk]
        r_idx = int(outer["row_index"])
        srow = staged_rows[r_idx]
        resp_obj = outer["response"]
        resp_body = resp_obj["body"]
        eff_cost, missing_fb, p_tok, c_tok = _reconcile_chat_usage_cost(srow, resp_body)
        completed_map[rk] = {
            "shard_name": srow.shard_name,
            "row_index": srow.row_index,
            "custom_id": srow.custom_id,
            "track": srow.track,
            "model": srow.model,
            "body_sha256": srow.body_sha256,
            "worst_case_usd_q": _fraction_q(srow.worst_case_usd),
            "actual_usage_usd_q": _fraction_q(eff_cost),
            "usage_missing_fallback": missing_fb,
            "prompt_tokens": p_tok,
            "completion_tokens": c_tok,
            "retries": 0,
            "request_id": str(resp_obj.get("request_id", "")),
            "response_sha256": jsonl_sha_by_key[rk],
        }
        # If this row was previously tombstoned before durable JSONL recovery, clear the tombstone so it is never double-counted.
        amb_map_led.pop(rk, None)
        recovered_count += 1
        ledger_dirty = True

    return ledger, jsonl_lines_by_idx, recovered_count, ledger_dirty


def _summarize_chat_ledger(
    spec: BatchSpec,
    ledger: Mapping[str, Any],
    *,
    total_shard_rows: int,
    status: str,
    verification_summary: Mapping[str, Any] | None = None,
    canary_verified_path: str | None = None,
) -> dict[str, Any]:
    completed_rows = ledger["completed_rows"]
    ambiguous_rows = ledger.get("ambiguous_rows", {})
    actual_usd = Fraction(0)
    prompt_toks = 0
    comp_toks = 0
    fallback_cnt = 0
    for rk, ent in completed_rows.items():
        actual_usd += _parse_state_cost_q(ent["actual_usage_usd_q"], rk)
        if ent.get("usage_missing_fallback") is True:
            fallback_cnt += 1
        pt = ent.get("prompt_tokens")
        ct = ent.get("completion_tokens")
        if type(pt) is int:
            prompt_toks += pt
        if type(ct) is int:
            comp_toks += ct
    amb_usd = Fraction(0)
    if isinstance(ambiguous_rows, Mapping):
        for rk, aent in ambiguous_rows.items():
            amb_usd += _parse_state_cost_q(aent["worst_case_usd_q"], f"{rk}:amb_wc")
    out: dict[str, Any] = {
        "shard_name": spec.batch_key,
        "track": spec.track,
        "model": spec.model,
        "input_sha256": ledger["input_sha256"],
        "total_shard_rows": total_shard_rows,
        "completed_count": len(completed_rows),
        "ambiguous_count": len(ambiguous_rows) if isinstance(ambiguous_rows, Mapping) else 0,
        "ambiguous_spend_usd_q": _fraction_q(amb_usd),
        "ambiguous_spend_usd": fraction_to_usd_str(amb_usd, 6),
        "actual_usage_usd_q": _fraction_q(actual_usd),
        "actual_usage_usd": fraction_to_usd_str(actual_usd, 6),
        "actual_prompt_tokens": prompt_toks,
        "actual_completion_tokens": comp_toks,
        "usage_fallback_count": fallback_cnt,
        "status": status,
        "results_path": f"results_chat/{spec.batch_key}.jsonl",
        "ledger_path": f"results_chat/{spec.batch_key}.ledger.json",
    }
    if canary_verified_path is not None:
        out["canary_verified_path"] = canary_verified_path
    if verification_summary is not None:
        out["verification_summary"] = dict(verification_summary)
    return out


def _sum_other_chat_shards_spend(
    *,
    output_dir: Path,
    chat_state: Mapping[str, Any],
    exclude_shards: frozenset[str],
) -> tuple[Fraction, dict[str, Fraction]]:
    """Sum exact Fraction spend across non-selected chat shards (checking both state.json and ledgers on disk)."""
    per_shard_cost: dict[str, tuple[str, Fraction]] = {}
    for sname, sentry in chat_state.get("shards", {}).items():
        if sname in exclude_shards:
            continue
        if isinstance(sentry, Mapping):
            tr = str(sentry.get("track", ""))
            cost = _parse_state_cost_q(sentry.get("actual_usage_usd_q", "0/1"), f"chat:{sname}")
            per_shard_cost[str(sname)] = (tr, cost)

    results_dir = output_dir / "results_chat"
    if results_dir.is_dir():
        for p in sorted(results_dir.iterdir()):
            if not p.name.endswith(".ledger.json") or not p.is_file():
                continue
            sname = p.name[: -len(".ledger.json")]
            if sname in exclude_shards:
                continue
            led = load_json_strict(p)
            require(
                isinstance(led, dict)
                and led.get("schema_version") == CHAT_LEDGER_SCHEMA_VERSION
                and isinstance(led.get("completed_rows"), dict),
                "ERR_CHAT_LEDGER_SCHEMA",
                f"corrupted sibling chat ledger {p.name}",
                StateResumeError,
            )
            tr = str(led.get("track", ""))
            led_sum = Fraction(0)
            for rk, ent in led["completed_rows"].items():
                led_sum += _parse_state_cost_q(ent.get("actual_usage_usd_q"), f"{sname}:{rk}")
            prev = per_shard_cost.get(sname)
            if prev is None or led_sum > prev[1]:
                per_shard_cost[sname] = (tr or (prev[0] if prev else ""), led_sum)

    total = Fraction(0)
    by_track: dict[str, Fraction] = {"track_a": Fraction(0), "track_b": Fraction(0)}
    for _sn, (tr, cost) in per_shard_cost.items():
        total += cost
        if tr in by_track:
            by_track[tr] += cost
    return total, by_track


def _slice_chat_rows(
    shard_rows_map: Sequence[tuple[BatchSpec, list[ChatRowSpec], str]],
    max_rows: int | None,
) -> tuple[list[tuple[BatchSpec, list[ChatRowSpec], str, int]], int]:
    """Deterministically select up to max_rows across ordered specs."""
    if max_rows is not None:
        mr = require_exact_int(max_rows, "max_rows")
        require(1 <= mr <= 100_000, "ERR_MAX_ROWS_RANGE", f"max_rows {mr} outside [1, 100000]", SchemaValidationError)
    else:
        mr = None
    remaining = mr
    selected: list[tuple[BatchSpec, list[ChatRowSpec], str, int]] = []
    total_selected = 0
    for spec, rows, sha in shard_rows_map:
        if remaining is None:
            chosen = list(rows)
        elif remaining <= 0:
            chosen = []
        else:
            chosen = list(rows[:remaining])
            remaining -= len(chosen)
        if chosen:
            selected.append((spec, chosen, sha, len(rows)))
            total_selected += len(chosen)
    return selected, total_selected


def _slice_chat_rows_per_model(
    shard_rows_map: Sequence[tuple[BatchSpec, list[ChatRowSpec], str]],
    rows_per_model: int,
) -> tuple[list[tuple[BatchSpec, list[ChatRowSpec], str, int]], int]:
    """Deterministically select up to rows_per_model (<=5) from 1 representative shard per model family."""
    rpm = require_exact_int(rows_per_model, "canary_rows_per_model")
    require(
        1 <= rpm <= PHASE2_CANARY_MAX_ROWS_PER_MODEL,
        "ERR_CANARY_ROWS_LIMIT",
        f"canary_rows_per_model {rpm} outside [1, {PHASE2_CANARY_MAX_ROWS_PER_MODEL}]",
        SchemaValidationError,
    )
    seen_models: set[str] = set()
    selected: list[tuple[BatchSpec, list[ChatRowSpec], str, int]] = []
    total_selected = 0
    for spec, rows, sha in shard_rows_map:
        if spec.model in seen_models:
            continue
        seen_models.add(spec.model)
        chosen = list(rows[:rpm])
        if chosen:
            selected.append((spec, chosen, sha, len(rows)))
            total_selected += len(chosen)
    return selected, total_selected


def run_chat_dry_run(
    *,
    specs: Sequence[BatchSpec],
    output_dir: Path,
    key_path: Path,
    skip_key_stat: bool,
    max_budget_usd: Fraction,
    track_a_cap_usd: Fraction,
    track_b_cap_usd: Fraction,
    concurrency: int = DEFAULT_CHAT_CONCURRENCY,
    max_rows: int | None = None,
    phase2_mode: bool = False,
    phase1_dir: Path | None = None,
    require_phase1_disk: bool = False,
    canary_rows_per_model: int | None = None,
    exclude_models: Sequence[str] | None = None,
) -> dict[str, Any]:
    """Zero-spend ($0.00), zero-HTTP dry-run for --mode chat preserving pre-staged inputs untouched."""
    excluded = parse_exclude_models(exclude_models)
    if excluded:
        specs = filter_specs_excluding_models(specs, excluded)
    conc = require_exact_int(concurrency, "concurrency")
    require(
        MIN_CHAT_CONCURRENCY <= conc <= MAX_CHAT_CONCURRENCY,
        "ERR_CONCURRENCY_RANGE",
        f"concurrency {conc} outside [{MIN_CHAT_CONCURRENCY}, {MAX_CHAT_CONCURRENCY}]",
        SchemaValidationError,
    )
    if canary_rows_per_model is not None:
        require(
            max_rows is None,
            "ERR_MUTUALLY_EXCLUSIVE_MODES",
            "cannot combine canary_rows_per_model with max_rows",
            SecurityGuardError,
        )
    is_phase2 = _validate_specs_phase_consistency(specs, phase2_mode=phase2_mode)
    if is_phase2:
        _require_phase2_output_dir_disjoint(
            output_dir,
            DEFAULT_OUTPUT_DIR if phase1_dir is None else phase1_dir,
        )
        validate_phase2_budget_caps(
            max_budget_usd=max_budget_usd,
            track_a_cap_usd=track_a_cap_usd,
            track_b_cap_usd=track_b_cap_usd,
            canary_mode=(canary_rows_per_model is not None or max_rows is not None),
        )
    else:
        require(
            max_budget_usd <= REMAINING_CREDIT_EST_USD,
            "ERR_BUDGET_EXCEEDS_CREDIT",
            (
                f"max_budget_usd (${fraction_to_usd_str(max_budget_usd, 2)}) exceeds "
                f"remaining Meta credit estimate (${fraction_to_usd_str(REMAINING_CREDIT_EST_USD, 2)})"
            ),
            BudgetCapExceededError,
        )
    key_meta: dict[str, Any]
    if skip_key_stat:
        key_meta = {"skipped_for_isolated_test": True}
    else:
        key_meta = stat_meta_key_only(key_path)

    with acquire_output_dir_lock(output_dir):
        state_path = output_dir / "state.json"
        state = load_or_init_state(state_path)
        chat_state = _ensure_chat_state_section(state) if "chat" in state else {
            "ambiguous_spend_usd_q": "0/1",
            "ambiguous_spend_by_track_q": {"track_a": "0/1", "track_b": "0/1"},
            "ambiguous_rows": {},
            "shards": {},
        }
        batch_committed, batch_by_track = compute_committed_worst_case_breakdown(
            state,
            exclude_keys=frozenset(),
            include_chat=False,
        )
        other_chat_tot, other_chat_tr = _sum_other_chat_shards_spend(
            output_dir=output_dir,
            chat_state=chat_state,
            exclude_shards=frozenset(s.batch_key for s in specs),
        )

        inputs_dir = output_dir / "inputs"
        global_seen_cids: set[str] = set()
        loaded_shards: list[tuple[BatchSpec, list[ChatRowSpec], str]] = []
        staged_from_disk_count = 0
        generated_missing_count = 0

        for spec in specs:
            in_path = inputs_dir / f"{spec.batch_key}.jsonl"
            if in_path.exists():
                staged_from_disk_count += 1
            else:
                reqs = generate_batch_requests(spec)
                raw_jsonl = serialize_jsonl_deterministic(reqs)
                write_lf_file_atomic(in_path, raw_jsonl)
                generated_missing_count += 1
            rows, in_sha = load_staged_chat_shard_rows(
                in_path,
                shard_name=spec.batch_key,
                expected_track=spec.track,
                expected_model=spec.model,
                expected_reasoning_effort=PHASE2_REASONING_EFFORT if is_phase2 else None,
                expected_max_completion_tokens=PHASE2_MAX_COMPLETION_TOKENS if is_phase2 else None,
                global_seen_cids=global_seen_cids,
            )
            loaded_shards.append((spec, rows, in_sha))

        sha_audit = verify_staged_sha256sums(
            output_dir,
            specs,
            loaded_shas={sp.batch_key: sha for sp, _, sha in loaded_shards},
        )
        phase1_dedup_audit: dict[str, Any] | None = None
        if is_phase2:
            phase1_index = load_phase1_prompt_hash_index(
                phase1_dir=phase1_dir,
                require_disk_inputs=require_phase1_disk,
            )
            reqs_by_shard = {
                sp.batch_key: [{"custom_id": r.custom_id, "body": r.body} for r in rlist]
                for sp, rlist, _ in loaded_shards
            }
            phase1_dedup_audit = assert_zero_phase1_phase2_prompt_overlap(reqs_by_shard, phase1_index)

        if canary_rows_per_model is not None:
            selected_shards, total_selected_rows = _slice_chat_rows_per_model(
                loaded_shards,
                canary_rows_per_model,
            )
        else:
            selected_shards, total_selected_rows = _slice_chat_rows(loaded_shards, max_rows)

        # Account already-completed rows in selected shards without mutating staged state during dry-run.
        selected_completed_usd = Fraction(0)
        selected_completed_by_track: dict[str, Fraction] = {"track_a": Fraction(0), "track_b": Fraction(0)}
        pending_wc_total = Fraction(0)
        pending_wc_by_track: dict[str, Fraction] = {"track_a": Fraction(0), "track_b": Fraction(0)}
        selected_wc_total = Fraction(0)
        selected_wc_by_track: dict[str, Fraction] = {"track_a": Fraction(0), "track_b": Fraction(0)}
        total_prompt_tok = 0
        total_max_comp_tok = 0
        total_pending_rows = 0
        total_completed_rows_in_scope = 0
        shard_summaries: list[dict[str, Any]] = []

        # Map full shard rows for exact reconciliation against any existing results_chat files.
        full_rows_by_shard = {sp.batch_key: (rows, sha) for sp, rows, sha in loaded_shards}
        dry_ledgers_by_shard: dict[str, dict[str, Any]] = {}
        for spec, chosen_rows, in_sha, full_count in selected_shards:
            full_rows, _ = full_rows_by_shard[spec.batch_key]
            ledger, _jlines, _rec_cnt, _dirty = _reconcile_chat_shard_state(
                output_dir=output_dir,
                spec=spec,
                staged_rows=full_rows,
                input_sha256=in_sha,
                chat_state=chat_state,
            )
            dry_ledgers_by_shard[spec.batch_key] = ledger
            completed_map = ledger["completed_rows"]
            ambiguous_map = ledger.get("ambiguous_rows", {})
            for rk, ent in completed_map.items():
                c_q = _parse_state_cost_q(ent["actual_usage_usd_q"], rk)
                selected_completed_usd += c_q
                selected_completed_by_track[spec.track] += c_q

            shard_wc = Fraction(0)
            shard_pending_wc = Fraction(0)
            shard_pending_cnt = 0
            shard_completed_in_scope = 0
            shard_ptok = 0
            shard_ctok = 0
            for row in chosen_rows:
                rk = make_chat_row_key(row.shard_name, row.row_index, row.custom_id)
                shard_wc += row.worst_case_usd
                shard_ptok += row.prompt_tokens_est
                shard_ctok += row.max_completion_tokens
                if rk in completed_map:
                    shard_completed_in_scope += 1
                elif rk in ambiguous_map:
                    # Tombstoned ambiguous row is already charged once in amb_tot and skipped on default resume.
                    pass
                else:
                    shard_pending_wc += row.worst_case_usd
                    shard_pending_cnt += 1

            selected_wc_total += shard_wc
            selected_wc_by_track[spec.track] += shard_wc
            pending_wc_total += shard_pending_wc
            pending_wc_by_track[spec.track] += shard_pending_wc
            total_prompt_tok += shard_ptok
            total_max_comp_tok += shard_ctok
            total_pending_rows += shard_pending_cnt
            total_completed_rows_in_scope += shard_completed_in_scope
            shard_summaries.append(
                {
                    "shard_name": spec.batch_key,
                    "track": spec.track,
                    "model": spec.model,
                    "reasoning_effort": spec.reasoning_effort,
                    "total_shard_rows": full_count,
                    "selected_rows": len(chosen_rows),
                    "completed_rows_in_scope": shard_completed_in_scope,
                    "pending_rows": shard_pending_cnt,
                    "input_sha256": in_sha,
                    "max_completion_tokens_per_req": max(
                        (r.max_completion_tokens for r in chosen_rows),
                        default=spec.max_completion_tokens,
                    ),
                    "total_conservative_prompt_tokens": shard_ptok,
                    "total_max_completion_tokens": shard_ctok,
                    "selected_worst_case_usd_1x_standard": fraction_to_usd_str(shard_wc, 6),
                    "selected_worst_case_usd_1x_q": _fraction_q(shard_wc),
                    "pending_worst_case_usd_1x_standard": fraction_to_usd_str(shard_pending_wc, 6),
                    "pending_worst_case_usd_1x_q": _fraction_q(shard_pending_wc),
                }
            )

        _dry_merged_amb, amb_tot, amb_tr_map = _collect_all_chat_ambiguous_spend(
            output_dir=output_dir,
            chat_state=chat_state,
            selected_ledgers=dry_ledgers_by_shard,
        )
        amb_a = amb_tr_map["track_a"]
        amb_b = amb_tr_map["track_b"]
        already_committed_total = batch_committed + other_chat_tot + selected_completed_usd + amb_tot
        already_committed_a = batch_by_track["track_a"] + other_chat_tr["track_a"] + selected_completed_by_track["track_a"] + amb_a
        already_committed_b = batch_by_track["track_b"] + other_chat_tr["track_b"] + selected_completed_by_track["track_b"] + amb_b

        cum_a = already_committed_a + pending_wc_by_track["track_a"]
        cum_b = already_committed_b + pending_wc_by_track["track_b"]
        cum_total = already_committed_total + pending_wc_total

        require(
            cum_a <= track_a_cap_usd,
            "ERR_BUDGET_CAP_EXCEEDED",
            (
                f"Chat dry-run Track A cumulative worst-case ${fraction_to_usd_str(cum_a, 6)} "
                f"exceeds track_a_cap ${fraction_to_usd_str(track_a_cap_usd, 6)}"
            ),
            BudgetCapExceededError,
        )
        require(
            cum_b <= track_b_cap_usd,
            "ERR_BUDGET_CAP_EXCEEDED",
            (
                f"Chat dry-run Track B cumulative worst-case ${fraction_to_usd_str(cum_b, 6)} "
                f"exceeds track_b_cap ${fraction_to_usd_str(track_b_cap_usd, 6)}"
            ),
            BudgetCapExceededError,
        )
        require(
            cum_total <= max_budget_usd,
            "ERR_BUDGET_CAP_EXCEEDED",
            (
                f"Chat dry-run cumulative worst-case ${fraction_to_usd_str(cum_total, 6)} "
                f"exceeds --max-budget-usd ${fraction_to_usd_str(max_budget_usd, 6)}"
            ),
            BudgetCapExceededError,
        )

        subset_tag = _dryrun_subset_tag(specs)
        if canary_rows_per_model is not None:
            tag_part = (
                f"{subset_tag}_canary_rpm_{canary_rows_per_model}"
                if subset_tag is not None
                else f"canary_rpm_{canary_rows_per_model}"
            )
            manifest_name = f"chat_dryrun_manifest_{tag_part}.json"
        elif max_rows is not None:
            tag_part = f"{subset_tag}_maxrows_{max_rows}" if subset_tag is not None else f"all_maxrows_{max_rows}"
            manifest_name = f"chat_dryrun_manifest_{tag_part}.json"
        elif subset_tag is not None:
            manifest_name = f"chat_dryrun_manifest_{subset_tag}.json"
        else:
            manifest_name = "chat_dryrun_manifest.json"

        report: dict[str, Any] = {
            "schema_version": SCHEMA_VERSION,
            "mode": "chat_dry_run",
            "transport_endpoint": f"{BASE_API_URL}/chat/completions",
            "network_calls": 0,
            "live_spend_usd": "0.000000",
            "concurrency": conc,
            "max_rows": max_rows,
            "credential_metadata": key_meta,
            "staged_from_disk_shards": staged_from_disk_count,
            "generated_missing_shards": generated_missing_count,
            "manifest_filename": manifest_name,
            "plan": {
                "pricing_policy": "conservative_1.0x_standard_chat_completions",
                "credit_expiry_pst": CREDIT_EXPIRY_PST,
                "credit_expiry_utc": CREDIT_EXPIRY_UTC,
                "remaining_credit_est_usd": (
                    fraction_to_usd_str(PHASE2_REMAINING_CREDIT_EST_USD, 6)
                    if is_phase2
                    else fraction_to_usd_str(REMAINING_CREDIT_EST_USD, 2)
                ),
                "max_budget_usd": fraction_to_usd_str(max_budget_usd, 6),
                "track_a_cap_usd": fraction_to_usd_str(track_a_cap_usd, 6),
                "track_b_cap_usd": fraction_to_usd_str(track_b_cap_usd, 6),
                "already_committed_usd": fraction_to_usd_str(already_committed_total, 6),
                "already_committed_track_a_usd": fraction_to_usd_str(already_committed_a, 6),
                "already_committed_track_b_usd": fraction_to_usd_str(already_committed_b, 6),
                "track_a_worst_case_usd": fraction_to_usd_str(selected_wc_by_track["track_a"], 6),
                "track_b_worst_case_usd": fraction_to_usd_str(selected_wc_by_track["track_b"], 6),
                "grand_total_worst_case_usd": fraction_to_usd_str(selected_wc_total, 6),
                "grand_total_worst_case_usd_q": _fraction_q(selected_wc_total),
                "pending_worst_case_usd": fraction_to_usd_str(pending_wc_total, 6),
                "pending_worst_case_usd_q": _fraction_q(pending_wc_total),
                "cumulative_worst_case_usd": fraction_to_usd_str(cum_total, 6),
                "budget_headroom_usd": fraction_to_usd_str(max_budget_usd - cum_total, 6),
                "total_shards": len(shard_summaries),
                "total_selected_rows": total_selected_rows,
                "total_completed_rows_in_scope": total_completed_rows_in_scope,
                "total_pending_rows": total_pending_rows,
                "total_conservative_prompt_tokens": total_prompt_tok,
                "total_max_completion_tokens": total_max_comp_tok,
                "h4_zero_forbidden_provider": True,
                "zdr_non_contributor_only": True,
                "shards": shard_summaries,
            },
        }
        if is_phase2:
            report["phase"] = 2
            report["canary_mode"] = canary_rows_per_model is not None
            report["canary_rows_per_model"] = canary_rows_per_model
            report["plan"]["phase"] = 2
            report["plan"]["phase2_target_budget_usd"] = fraction_to_usd_str(PHASE2_TARGET_BUDGET_USD, 6)
            report["plan"]["phase2_hard_budget_ceiling_usd"] = fraction_to_usd_str(
                PHASE2_HARD_BUDGET_CEILING_USD, 6
            )
            report["plan"]["phase1_dedup_audit"] = phase1_dedup_audit
        if excluded:
            report["excluded_models"] = list(excluded)
            report["active_models"] = sorted({s.model for s in specs})
            report["plan"]["excluded_models"] = list(excluded)
            report["plan"]["active_models"] = sorted({s.model for s in specs})
            if sha_audit is not None:
                report["plan"]["sha256sums_audit"] = sha_audit
        write_lf_file_atomic(output_dir / manifest_name, canonical_json_bytes(report))
        return report


def execute_live_chat(
    *,
    client: MetaBatchHTTPClient | None,
    specs: Sequence[BatchSpec],
    output_dir: Path,
    max_budget_usd: Fraction,
    track_a_cap_usd: Fraction,
    track_b_cap_usd: Fraction,
    concurrency: int = DEFAULT_CHAT_CONCURRENCY,
    max_rows: int | None = None,
    max_retries: int = DEFAULT_CHAT_MAX_RETRIES,
    retry_ambiguous: bool = False,
    retry_backoff_base_sec: float | None = None,
    jitter_fn: Callable[[int], float] | None = None,
    sleep_fn: Callable[[float], None] | None = None,
    run_live_lean: bool = False,
    run_leanchecker: bool = False,
    leanchecker_timeout_sec: int = DEFAULT_LEANCHECKER_TIMEOUT_SEC,
    offline_verify_only: bool = False,
    phase2_mode: bool = False,
    phase1_dir: Path | None = None,
    require_phase1_disk: bool = False,
    canary_rows_per_model: int | None = None,
    require_canary_pass: bool = True,
    exclude_models: Sequence[str] | None = None,
) -> dict[str, Any]:
    """Fail-closed, flock-locked, crash-safe bounded-concurrency POST /v1/chat/completions runner."""
    excluded = parse_exclude_models(exclude_models)
    if excluded:
        specs = filter_specs_excluding_models(specs, excluded)
    if offline_verify_only:
        require(
            client is None,
            "ERR_OFFLINE_VERIFY_CLIENT_FORBIDDEN",
            "offline_verify_only mode forbids any HTTP client",
            SecurityGuardError,
        )
    else:
        require(
            client is not None,
            "ERR_CLIENT_REQUIRED",
            "live chat execution requires an initialized MetaBatchHTTPClient",
            SecurityGuardError,
        )
    if canary_rows_per_model is not None:
        require(
            max_rows is None,
            "ERR_MUTUALLY_EXCLUSIVE_MODES",
            "cannot combine canary_rows_per_model with max_rows",
            SecurityGuardError,
        )
    conc = require_exact_int(concurrency, "concurrency")
    require(
        MIN_CHAT_CONCURRENCY <= conc <= MAX_CHAT_CONCURRENCY,
        "ERR_CONCURRENCY_RANGE",
        f"concurrency {conc} outside [{MIN_CHAT_CONCURRENCY}, {MAX_CHAT_CONCURRENCY}]",
        SchemaValidationError,
    )
    retries_cap = require_exact_int(max_retries, "max_retries")
    require(
        0 <= retries_cap <= MAX_CHAT_MAX_RETRIES,
        "ERR_CHAT_RETRY_RANGE",
        f"chat max_retries {retries_cap} outside [0, {MAX_CHAT_MAX_RETRIES}]",
        SchemaValidationError,
    )
    lc_to = require_exact_int(leanchecker_timeout_sec, "leanchecker_timeout_sec")
    require(
        30 <= lc_to <= 7200,
        "ERR_LEANCHECKER_TIMEOUT_RANGE",
        f"leanchecker_timeout_sec {lc_to} outside [30, 7200]",
        SchemaValidationError,
    )
    is_phase2 = _validate_specs_phase_consistency(specs, phase2_mode=phase2_mode)
    if is_phase2:
        _require_phase2_output_dir_disjoint(
            output_dir,
            DEFAULT_OUTPUT_DIR if phase1_dir is None else phase1_dir,
        )
        validate_phase2_budget_caps(
            max_budget_usd=max_budget_usd,
            track_a_cap_usd=track_a_cap_usd,
            track_b_cap_usd=track_b_cap_usd,
            canary_mode=(canary_rows_per_model is not None or max_rows is not None),
        )
    else:
        require(
            max_budget_usd <= REMAINING_CREDIT_EST_USD,
            "ERR_BUDGET_EXCEEDS_CREDIT",
            (
                f"max_budget_usd (${fraction_to_usd_str(max_budget_usd, 2)}) exceeds "
                f"remaining Meta credit estimate (${fraction_to_usd_str(REMAINING_CREDIT_EST_USD, 2)})"
            ),
            BudgetCapExceededError,
        )

    with acquire_output_dir_lock(output_dir):
        state_path = output_dir / "state.json"
        state = load_or_init_state(state_path)
        chat_state = _ensure_chat_state_section(state)
        active_models = frozenset(s.model for s in specs)
        if (
            is_phase2
            and (not offline_verify_only)
            and (canary_rows_per_model is None)
            and require_canary_pass
        ):
            validate_phase2_three_family_canary_receipt(state, required_models=active_models)

        inputs_dir = output_dir / "inputs"
        results_dir = output_dir / "results_chat"
        global_seen_cids: set[str] = set()
        loaded_shards: list[tuple[BatchSpec, list[ChatRowSpec], str]] = []
        for spec in specs:
            in_path = inputs_dir / f"{spec.batch_key}.jsonl"
            require(
                in_path.exists(),
                "ERR_STAGED_INPUT_MISSING",
                f"staged input {in_path.name} missing; run --dry-run first to stage audited inputs",
                StateResumeError,
            )
            rows, in_sha = load_staged_chat_shard_rows(
                in_path,
                shard_name=spec.batch_key,
                expected_track=spec.track,
                expected_model=spec.model,
                expected_reasoning_effort=PHASE2_REASONING_EFFORT if is_phase2 else None,
                expected_max_completion_tokens=PHASE2_MAX_COMPLETION_TOKENS if is_phase2 else None,
                global_seen_cids=global_seen_cids,
            )
            loaded_shards.append((spec, rows, in_sha))

        verify_staged_sha256sums(
            output_dir,
            specs,
            loaded_shas={sp.batch_key: sha for sp, _, sha in loaded_shards},
        )
        phase1_dedup_audit: dict[str, Any] | None = None
        if is_phase2:
            phase1_index = load_phase1_prompt_hash_index(
                phase1_dir=phase1_dir,
                require_disk_inputs=require_phase1_disk,
            )
            reqs_by_shard = {
                sp.batch_key: [{"custom_id": r.custom_id, "body": r.body} for r in rlist]
                for sp, rlist, _ in loaded_shards
            }
            phase1_dedup_audit = assert_zero_phase1_phase2_prompt_overlap(reqs_by_shard, phase1_index)

        if canary_rows_per_model is not None:
            selected_shards, total_selected_rows = _slice_chat_rows_per_model(
                loaded_shards,
                canary_rows_per_model,
            )
        else:
            selected_shards, total_selected_rows = _slice_chat_rows(loaded_shards, max_rows)
        selected_shard_names = frozenset(sp.batch_key for sp, _, _, _ in selected_shards)

        # Reconcile all selected shards BEFORE any HTTP call (crash recovery + zero double-spend).
        ledgers_by_shard: dict[str, dict[str, Any]] = {}
        jsonl_lines_by_shard: dict[str, dict[int, str]] = {}
        full_count_by_shard: dict[str, int] = {}
        spec_by_shard: dict[str, BatchSpec] = {}
        recovered_from_jsonl_count = 0
        state_dirty = False

        full_rows_by_shard = {sp.batch_key: (rows, sha) for sp, rows, sha in loaded_shards}
        for spec, _chosen, in_sha, full_count in selected_shards:
            full_rows, _ = full_rows_by_shard[spec.batch_key]
            ledger, jlines, rec_cnt, l_dirty = _reconcile_chat_shard_state(
                output_dir=output_dir,
                spec=spec,
                staged_rows=full_rows,
                input_sha256=in_sha,
                chat_state=chat_state,
            )
            ledgers_by_shard[spec.batch_key] = ledger
            jsonl_lines_by_shard[spec.batch_key] = jlines
            full_count_by_shard[spec.batch_key] = full_count
            spec_by_shard[spec.batch_key] = spec
            recovered_from_jsonl_count += rec_cnt
            if l_dirty:
                write_lf_file_atomic(
                    results_dir / f"{spec.batch_key}.ledger.json",
                    canonical_json_bytes(ledger),
                    mode=0o600,
                )
            # Reconcile state.chat.ambiguous_rows and detect any state.json lag vs ledger.json (P1-1, P2-2).
            prev_shard_entry = chat_state["shards"].get(spec.batch_key)
            prev_st = str(prev_shard_entry.get("status", "in_progress")) if isinstance(prev_shard_entry, Mapping) else "in_progress"
            prev_vs = (
                dict(prev_shard_entry["verification_summary"])
                if isinstance(prev_shard_entry, Mapping)
                and isinstance(prev_shard_entry.get("verification_summary"), Mapping)
                else None
            )
            cur_summary = _summarize_chat_ledger(
                spec,
                ledger,
                total_shard_rows=full_count,
                status=prev_st if prev_st else "in_progress",
                verification_summary=prev_vs if not l_dirty else None,
            )
            st_amb_map = chat_state["ambiguous_rows"]
            for rk_comp in ledger["completed_rows"].keys():
                if rk_comp in st_amb_map:
                    st_amb_map.pop(rk_comp, None)
                    state_dirty = True
            for rk_amb, aent in ledger["ambiguous_rows"].items():
                if st_amb_map.get(rk_amb) != aent:
                    st_amb_map[rk_amb] = dict(aent)
                    state_dirty = True
            shard_lag = (
                (not isinstance(prev_shard_entry, Mapping))
                or prev_shard_entry.get("completed_count") != cur_summary["completed_count"]
                or prev_shard_entry.get("ambiguous_count") != cur_summary["ambiguous_count"]
                or prev_shard_entry.get("actual_usage_usd_q") != cur_summary["actual_usage_usd_q"]
                or prev_shard_entry.get("ambiguous_spend_usd_q") != cur_summary["ambiguous_spend_usd_q"]
            )
            if l_dirty or (shard_lag and (len(ledger["completed_rows"]) > 0 or len(ledger["ambiguous_rows"]) > 0)):
                chat_state["shards"][spec.batch_key] = cur_summary
                state_dirty = True

        # Exact Fraction cross-mode + cross-shard spend accounting BEFORE dispatching any HTTP request.
        batch_committed, batch_by_track = compute_committed_worst_case_breakdown(
            state,
            exclude_keys=frozenset(),
            include_chat=False,
        )
        other_chat_tot, other_chat_tr = _sum_other_chat_shards_spend(
            output_dir=output_dir,
            chat_state=chat_state,
            exclude_shards=selected_shard_names,
        )
        merged_amb_rows, amb_total, amb_by_track = _collect_all_chat_ambiguous_spend(
            output_dir=output_dir,
            chat_state=chat_state,
            selected_ledgers=ledgers_by_shard,
        )
        if chat_state["ambiguous_rows"] != merged_amb_rows:
            chat_state["ambiguous_rows"] = {k: dict(v) for k, v in merged_amb_rows.items()}
            state_dirty = True
        if chat_state.get("ambiguous_spend_usd_q") != _fraction_q(amb_total):
            chat_state["ambiguous_spend_usd_q"] = _fraction_q(amb_total)
            state_dirty = True
        for tr_k in ("track_a", "track_b"):
            if chat_state["ambiguous_spend_by_track_q"].get(tr_k) != _fraction_q(amb_by_track[tr_k]):
                chat_state["ambiguous_spend_by_track_q"][tr_k] = _fraction_q(amb_by_track[tr_k])
                state_dirty = True

        if state_dirty:
            save_json_pretty_lf(state_path, state, mode=0o600)

        selected_prior_spent = Fraction(0)
        selected_prior_by_track: dict[str, Fraction] = {"track_a": Fraction(0), "track_b": Fraction(0)}
        for sname, led in ledgers_by_shard.items():
            tr = spec_by_shard[sname].track
            for rk, ent in led["completed_rows"].items():
                c_q = _parse_state_cost_q(ent["actual_usage_usd_q"], rk)
                selected_prior_spent += c_q
                selected_prior_by_track[tr] += c_q

        actual_spent_total = batch_committed + other_chat_tot + selected_prior_spent + amb_total
        actual_spent_by_track: dict[str, Fraction] = {
            "track_a": batch_by_track["track_a"] + other_chat_tr["track_a"] + selected_prior_by_track["track_a"] + amb_by_track["track_a"],
            "track_b": batch_by_track["track_b"] + other_chat_tr["track_b"] + selected_prior_by_track["track_b"] + amb_by_track["track_b"],
        }
        track_caps: dict[str, Fraction] = {"track_a": track_a_cap_usd, "track_b": track_b_cap_usd}

        # Fail-closed with 0 HTTP calls if already at/over budget caps before dispatch.
        require(
            actual_spent_total <= max_budget_usd,
            "ERR_BUDGET_CAP_EXCEEDED",
            (
                f"Existing cumulative spend ${fraction_to_usd_str(actual_spent_total, 6)} "
                f"already exceeds --max-budget-usd ${fraction_to_usd_str(max_budget_usd, 6)}"
            ),
            BudgetCapExceededError,
        )
        for tr_k in ("track_a", "track_b"):
            require(
                actual_spent_by_track[tr_k] <= track_caps[tr_k],
                "ERR_BUDGET_CAP_EXCEEDED",
                (
                    f"Existing {tr_k} spend ${fraction_to_usd_str(actual_spent_by_track[tr_k], 6)} "
                    f"already exceeds {tr_k}_cap ${fraction_to_usd_str(track_caps[tr_k], 6)}"
                ),
                BudgetCapExceededError,
            )

        # Build pending dispatch list in deterministic (spec_order, row_index) order; skip completed & tombstoned rows!
        pending_rows: list[ChatRowSpec] = []
        skipped_already_completed = 0
        skipped_ambiguous_tombstoned = 0
        skipped_ambiguous_failures: list[dict[str, Any]] = []
        for spec, chosen_rows, _in_sha, _full_cnt in selected_shards:
            led_cur = ledgers_by_shard[spec.batch_key]
            comp_map = led_cur["completed_rows"]
            amb_map = led_cur["ambiguous_rows"]
            for row in chosen_rows:
                rk = make_chat_row_key(row.shard_name, row.row_index, row.custom_id)
                if rk in comp_map:
                    skipped_already_completed += 1
                elif rk in amb_map and not retry_ambiguous:
                    skipped_ambiguous_tombstoned += 1
                    tomb = amb_map[rk]
                    skipped_ambiguous_failures.append(
                        {
                            "shard_name": row.shard_name,
                            "row_index": row.row_index,
                            "custom_id": row.custom_id,
                            "reason_code": "ERR_CHAT_AMBIGUOUS_TOMBSTONE",
                            "prior_reason_code": str(tomb.get("reason_code", "")),
                            "detail": (
                                f"row {rk} skipped fail-closed due to durable ambiguous_billed tombstone "
                                f"(worst_case_usd_q={tomb.get('worst_case_usd_q')}); pass --retry-ambiguous to override"
                            ),
                            "ambiguous_worst_case_charged_q": str(
                                tomb.get("worst_case_usd_q", _fraction_q(row.worst_case_usd))
                            ),
                        }
                    )
                else:
                    pending_rows.append(row)

        if excluded:
            excluded_set = frozenset(excluded)
            require(
                all(r.model not in excluded_set for r in pending_rows),
                "ERR_EXCLUDED_MODEL_PRESENT",
                "excluded model row reached pending chat dispatch queue",
                SecurityGuardError,
            )

        # Fail closed with strictly 0 HTTP calls in offline verification mode if any row is not yet saved.
        if offline_verify_only:
            require(
                len(pending_rows) == 0,
                "ERR_OFFLINE_VERIFY_PENDING_ROWS",
                (
                    f"--verify-chat-offline refused: {len(pending_rows)} selected row(s) are not yet completed "
                    f"on disk (0 HTTP calls allowed in offline mode)"
                ),
                SecurityGuardError,
            )

        # Thread-safe exact-Fraction reserve/reconcile ledger & durable persister.
        ledger_lock = threading.Lock()
        halt_event = threading.Event()
        reserved_inflight_total = Fraction(0)
        reserved_inflight_by_track: dict[str, Fraction] = {"track_a": Fraction(0), "track_b": Fraction(0)}
        reserved_delta_by_rk: dict[str, Fraction] = {}
        run_reconciled_usd = Fraction(0)
        dispatched_this_run = 0
        completed_this_run = 0
        http_retries_total = 0
        budget_halted = False
        halted_reason: str | None = None
        failures: list[dict[str, Any]] = []
        active_key_for_redaction = None if (offline_verify_only or client is None) else client._api_key

        def _try_reserve_row(row: ChatRowSpec) -> tuple[bool, str]:
            nonlocal reserved_inflight_total
            rk = make_chat_row_key(row.shard_name, row.row_index, row.custom_id)
            with ledger_lock:
                if halt_event.is_set():
                    return False, halted_reason or "ERR_CHAT_HALTED"
                # If explicitly retrying an ambiguous tombstone, its prior worst-case reserve is already in actual_spent.
                tomb = ledgers_by_shard[row.shard_name]["ambiguous_rows"].get(rk)
                if tomb is not None:
                    prior_tomb_wc = _parse_state_cost_q(tomb["worst_case_usd_q"], f"{rk}:tomb")
                    diff_wc = row.worst_case_usd - prior_tomb_wc
                    reserve_delta = diff_wc if diff_wc > 0 else Fraction(0)
                else:
                    reserve_delta = row.worst_case_usd
                cand_total = actual_spent_total + reserved_inflight_total + reserve_delta
                if cand_total > max_budget_usd:
                    return (
                        False,
                        (
                            f"projected total spend ${fraction_to_usd_str(cand_total, 6)} "
                            f"(actual ${fraction_to_usd_str(actual_spent_total, 6)} + reserved "
                            f"${fraction_to_usd_str(reserved_inflight_total, 6)} + next "
                            f"${fraction_to_usd_str(reserve_delta, 6)}) > max_budget_usd "
                            f"${fraction_to_usd_str(max_budget_usd, 6)}"
                        ),
                    )
                cand_tr = actual_spent_by_track[row.track] + reserved_inflight_by_track[row.track] + reserve_delta
                if cand_tr > track_caps[row.track]:
                    return (
                        False,
                        (
                            f"projected {row.track} spend ${fraction_to_usd_str(cand_tr, 6)} "
                            f"> {row.track}_cap ${fraction_to_usd_str(track_caps[row.track], 6)}"
                        ),
                    )
                reserved_inflight_total += reserve_delta
                reserved_inflight_by_track[row.track] += reserve_delta
                reserved_delta_by_rk[rk] = reserve_delta
                return True, ""

        def _record_ambiguous_tombstone_locked(
            row: ChatRowSpec,
            rk: str,
            reason_code: str,
            safe_msg: str,
            *,
            release_reserve: bool = True,
        ) -> None:
            """Persist durable per-row ambiguous_billed tombstone to ledger.json + state.json under ledger_lock."""
            nonlocal actual_spent_total, amb_total, reserved_inflight_total, halted_reason
            if release_reserve:
                res_delta = reserved_delta_by_rk.pop(rk, row.worst_case_usd)
                reserved_inflight_total -= res_delta
                reserved_inflight_by_track[row.track] -= res_delta

            led = ledgers_by_shard[row.shard_name]
            prev_tomb = led["ambiguous_rows"].get(rk) or chat_state["ambiguous_rows"].get(rk)
            prev_wc = (
                _parse_state_cost_q(prev_tomb["worst_case_usd_q"], f"{rk}:prev_amb")
                if isinstance(prev_tomb, Mapping)
                else Fraction(0)
            )
            wc_delta = row.worst_case_usd - prev_wc
            amb_total += wc_delta
            amb_by_track[row.track] += wc_delta
            actual_spent_total += wc_delta
            actual_spent_by_track[row.track] += wc_delta

            tomb_entry: dict[str, Any] = {
                "shard_name": row.shard_name,
                "row_index": row.row_index,
                "custom_id": row.custom_id,
                "track": row.track,
                "model": row.model,
                "body_sha256": row.body_sha256,
                "status": "ambiguous_billed",
                "reason_code": reason_code,
                "detail": safe_msg,
                "worst_case_usd_q": _fraction_q(row.worst_case_usd),
            }
            led["ambiguous_rows"][rk] = tomb_entry
            chat_state["ambiguous_rows"][rk] = dict(tomb_entry)
            chat_state["ambiguous_spend_usd_q"] = _fraction_q(amb_total)
            chat_state["ambiguous_spend_by_track_q"][row.track] = _fraction_q(amb_by_track[row.track])
            chat_state["shards"][row.shard_name] = _summarize_chat_ledger(
                spec_by_shard[row.shard_name],
                led,
                total_shard_rows=full_count_by_shard[row.shard_name],
                status="halted_ambiguous",
            )
            halt_event.set()
            if halted_reason is None:
                halted_reason = safe_msg
            failures.append(
                {
                    "shard_name": row.shard_name,
                    "row_index": row.row_index,
                    "custom_id": row.custom_id,
                    "reason_code": reason_code,
                    "detail": safe_msg,
                    "ambiguous_worst_case_charged_q": _fraction_q(row.worst_case_usd),
                }
            )
            # Atomic + fsync persistence of both per-shard ledger and global state under outer flock.
            write_lf_file_atomic(
                results_dir / f"{row.shard_name}.ledger.json",
                canonical_json_bytes(led),
                mode=0o600,
            )
            save_json_pretty_lf(state_path, state, mode=0o600)

        def _run_single_row(row: ChatRowSpec) -> None:
            nonlocal actual_spent_total, amb_total, reserved_inflight_total
            nonlocal run_reconciled_usd, completed_this_run, http_retries_total
            nonlocal budget_halted, halted_reason
            if client is None:
                raise SecurityGuardError("ERR_CLIENT_REQUIRED", "live HTTP client unavailable")
            rk = make_chat_row_key(row.shard_name, row.row_index, row.custom_id)
            try:
                resp_body, safe_hdrs, retries_used = client.create_chat_completion(
                    row.body,
                    max_retries=retries_cap,
                    retry_backoff_base_sec=retry_backoff_base_sec,
                    jitter_fn=jitter_fn,
                    sleep_fn=sleep_fn,
                )
            except (SecurityGuardError, SafeIOError) as exc:
                with ledger_lock:
                    res_delta = reserved_delta_by_rk.pop(rk, row.worst_case_usd)
                    reserved_inflight_total -= res_delta
                    reserved_inflight_by_track[row.track] -= res_delta
                    halt_event.set()
                    if halted_reason is None:
                        halted_reason = redact_secrets(str(exc), active_key_for_redaction)
                raise
            except ChatAmbiguousBillingError as exc:
                safe_msg = redact_secrets(str(exc), active_key_for_redaction)
                with ledger_lock:
                    _record_ambiguous_tombstone_locked(
                        row,
                        rk,
                        exc.code,
                        safe_msg,
                        release_reserve=True,
                    )
                return
            except Wave2Error as exc:
                safe_msg = redact_secrets(str(exc), active_key_for_redaction)
                with ledger_lock:
                    res_delta = reserved_delta_by_rk.pop(rk, row.worst_case_usd)
                    reserved_inflight_total -= res_delta
                    reserved_inflight_by_track[row.track] -= res_delta
                    halt_event.set()
                    if halted_reason is None:
                        halted_reason = safe_msg
                    failures.append(
                        {
                            "shard_name": row.shard_name,
                            "row_index": row.row_index,
                            "custom_id": row.custom_id,
                            "reason_code": exc.code,
                            "detail": safe_msg,
                        }
                    )
                return
            except Exception as exc:
                # Defensive P0-1 fallback: never crash with unhandled traceback after potential server dispatch!
                safe_msg = redact_secrets(
                    f"unexpected error on POST /chat/completions: {type(exc).__name__}: {exc}",
                    active_key_for_redaction,
                )
                with ledger_lock:
                    _record_ambiguous_tombstone_locked(
                        row,
                        rk,
                        "ERR_CHAT_UNEXPECTED_AMBIGUOUS",
                        safe_msg,
                        release_reserve=True,
                    )
                return

            # Sanitize response body/headers before persisting to disk (never write secrets).
            # P1-1: Guard ALL post-HTTP-200 processing so any unexpected exception tombstones fail-closed!
            try:
                safe_resp_body = _redact_json_values(resp_body, active_key_for_redaction)
                req_id = redact_secrets(str(safe_hdrs.get("x-request-id", "")), active_key_for_redaction)
                eff_cost, missing_fb, p_tok, c_tok = _reconcile_chat_usage_cost(row, safe_resp_body)
                envelope = {
                    "custom_id": row.custom_id,
                    "error": None,
                    "response": {
                        "body": safe_resp_body,
                        "request_id": req_id,
                        "status_code": 200,
                    },
                    "row_index": row.row_index,
                    "shard_name": row.shard_name,
                }
                line_bytes = canonical_json_bytes(envelope)
                line_sha = sha256_bytes(line_bytes)
                line_text = line_bytes.decode("utf-8").rstrip("\n")
            except Exception as post_exc:
                safe_post_msg = redact_secrets(
                    f"post-200 processing error: {type(post_exc).__name__}: {post_exc}",
                    active_key_for_redaction,
                )
                with ledger_lock:
                    _record_ambiguous_tombstone_locked(
                        row,
                        rk,
                        "ERR_CHAT_PERSIST_AMBIGUOUS",
                        safe_post_msg,
                        release_reserve=True,
                    )
                return

            with ledger_lock:
                reserve_released = False
                try:
                    # Step 1: Append durable LF line + fsync BEFORE ledger/state update.
                    append_lf_line_sync_nofollow(
                        results_dir / f"{row.shard_name}.jsonl",
                        line_bytes,
                        mode=0o600,
                    )
                    # Step 2: Update in-memory ledger & reconcile exact Fraction spend.
                    res_delta = reserved_delta_by_rk.pop(rk, row.worst_case_usd)
                    reserved_inflight_total -= res_delta
                    reserved_inflight_by_track[row.track] -= res_delta
                    reserve_released = True

                    led = ledgers_by_shard[row.shard_name]
                    # If this row was explicitly retried from an ambiguous tombstone, replace its reserve cleanly!
                    old_tomb = led["ambiguous_rows"].pop(rk, None)
                    st_old_tomb = chat_state["ambiguous_rows"].pop(rk, None)
                    tomb_to_clear = old_tomb if isinstance(old_tomb, Mapping) else st_old_tomb
                    if isinstance(tomb_to_clear, Mapping):
                        old_wc = _parse_state_cost_q(tomb_to_clear["worst_case_usd_q"], f"{rk}:clear_amb")
                        amb_total -= old_wc
                        amb_by_track[row.track] -= old_wc
                        actual_spent_total -= old_wc
                        actual_spent_by_track[row.track] -= old_wc
                        chat_state["ambiguous_spend_usd_q"] = _fraction_q(amb_total)
                        chat_state["ambiguous_spend_by_track_q"][row.track] = _fraction_q(amb_by_track[row.track])

                    actual_spent_total += eff_cost
                    actual_spent_by_track[row.track] += eff_cost
                    run_reconciled_usd += eff_cost
                    completed_this_run += 1
                    http_retries_total += retries_used

                    led["completed_rows"][rk] = {
                        "shard_name": row.shard_name,
                        "row_index": row.row_index,
                        "custom_id": row.custom_id,
                        "track": row.track,
                        "model": row.model,
                        "body_sha256": row.body_sha256,
                        "worst_case_usd_q": _fraction_q(row.worst_case_usd),
                        "actual_usage_usd_q": _fraction_q(eff_cost),
                        "actual_exceeded_worst_case": eff_cost > row.worst_case_usd,
                        "usage_missing_fallback": missing_fb,
                        "prompt_tokens": p_tok,
                        "completion_tokens": c_tok,
                        "retries": retries_used,
                        "request_id": req_id,
                        "response_sha256": line_sha,
                    }
                    jsonl_lines_by_shard[row.shard_name][row.row_index] = line_text

                    # Step 3: Atomically persist per-shard ledger + state.json (fsynced).
                    write_lf_file_atomic(
                        results_dir / f"{row.shard_name}.ledger.json",
                        canonical_json_bytes(led),
                        mode=0o600,
                    )
                    chat_state["shards"][row.shard_name] = _summarize_chat_ledger(
                        spec_by_shard[row.shard_name],
                        led,
                        total_shard_rows=full_count_by_shard[row.shard_name],
                        status="in_progress",
                    )
                    save_json_pretty_lf(state_path, state, mode=0o600)

                    # Step 4: Post-reconciliation hard cap & worst-case estimator guard (stops new dispatch immediately!).
                    if (
                        actual_spent_total + reserved_inflight_total > max_budget_usd
                        or actual_spent_by_track[row.track] + reserved_inflight_by_track[row.track] > track_caps[row.track]
                    ):
                        budget_halted = True
                        halt_event.set()
                        detail = (
                            f"post-reconciliation cap reached: total=${fraction_to_usd_str(actual_spent_total + reserved_inflight_total, 6)} "
                            f"vs cap=${fraction_to_usd_str(max_budget_usd, 6)}"
                        )
                        if halted_reason is None:
                            halted_reason = detail
                        failures.append(
                            {
                                "shard_name": row.shard_name,
                                "row_index": row.row_index,
                                "custom_id": row.custom_id,
                                "reason_code": "ERR_CHAT_BUDGET_CAP_HALT",
                                "detail": detail,
                            }
                        )
                    elif eff_cost > row.worst_case_usd:
                        budget_halted = True
                        halt_event.set()
                        detail = (
                            f"live reconciled row cost ${fraction_to_usd_str(eff_cost, 6)} exceeded "
                            f"conservative worst-case reserve ${fraction_to_usd_str(row.worst_case_usd, 6)} for {rk}"
                        )
                        if halted_reason is None:
                            halted_reason = detail
                        failures.append(
                            {
                                "shard_name": row.shard_name,
                                "row_index": row.row_index,
                                "custom_id": row.custom_id,
                                "reason_code": "ERR_CHAT_WORST_CASE_EXCEEDED",
                                "detail": detail,
                            }
                        )
                except Exception as io_exc:
                    safe_io_msg = redact_secrets(str(io_exc), active_key_for_redaction)
                    if not reserve_released:
                        # P2-2: Post-HTTP-200 disk write failure must still release reserve and tombstone billed call!
                        try:
                            _record_ambiguous_tombstone_locked(
                                row,
                                rk,
                                "ERR_CHAT_PERSIST_AMBIGUOUS",
                                safe_io_msg,
                                release_reserve=True,
                            )
                        except Exception:
                            pass
                    halt_event.set()
                    if halted_reason is None:
                        halted_reason = safe_io_msg
                    raise

        # Phase 1: Sliding-window bounded-concurrency dispatch (strictly bypassed in offline verify mode).
        if not offline_verify_only and pending_rows:
            next_idx = 0
            in_flight: dict[concurrent.futures.Future[None], ChatRowSpec] = {}
            with concurrent.futures.ThreadPoolExecutor(max_workers=conc) as pool:
                while True:
                    while next_idx < len(pending_rows) and len(in_flight) < conc and not halt_event.is_set():
                        row = pending_rows[next_idx]
                        ok_res, block_detail = _try_reserve_row(row)
                        if ok_res:
                            try:
                                fut = pool.submit(_run_single_row, row)
                            except Exception:
                                with ledger_lock:
                                    rk_sub = make_chat_row_key(row.shard_name, row.row_index, row.custom_id)
                                    res_delta = reserved_delta_by_rk.pop(rk_sub, row.worst_case_usd)
                                    reserved_inflight_total -= res_delta
                                    reserved_inflight_by_track[row.track] -= res_delta
                                    halt_event.set()
                                raise
                            next_idx += 1
                            dispatched_this_run += 1
                            in_flight[fut] = row
                        else:
                            if in_flight:
                                break
                            with ledger_lock:
                                budget_halted = True
                                halt_event.set()
                                if halted_reason is None:
                                    halted_reason = block_detail
                                failures.append(
                                    {
                                        "shard_name": row.shard_name,
                                        "row_index": row.row_index,
                                        "custom_id": row.custom_id,
                                        "reason_code": "ERR_CHAT_BUDGET_CAP_HALT",
                                        "detail": block_detail,
                                    }
                                )
                            break

                    if not in_flight:
                        break

                    done_futs, _ = concurrent.futures.wait(
                        in_flight.keys(),
                        return_when=concurrent.futures.FIRST_COMPLETED,
                    )
                    for dfut in done_futs:
                        in_flight.pop(dfut, None)
                        dfut.result()

        # Phase 2: Deterministic Track A & Track B Lean 4.36.0 Verification on completed targeted shards.
        # P0-1: Track newly accepted dedup keys strictly per shard (never pollute shared accumulator with sibling disk sets!).
        in_run_hashes_by_track: dict[str, dict[str, set[str]]] = {"track_a": {}, "track_b": {}}
        in_run_rids_by_track: dict[str, dict[str, set[str]]] = {"track_a": {}, "track_b": {}}
        shard_reports: list[dict[str, Any]] = []
        canary_gate_records: list[tuple[str, dict[str, Any]]] = []
        all_selected_completed = True
        all_scope_verified = len(selected_shards) > 0
        all_full_shards_verified = len(selected_shards) > 0
        any_partial_canary = False
        any_ambiguous_in_scope = skipped_ambiguous_tombstoned > 0
        verified_states = VERIFIED_SHARD_STATUSES

        # Merge batch + chat state status maps for _load_existing_verified_dedup_state.
        combined_state_view: dict[str, Any] = dict(state.get("batches", {}))
        combined_state_view.update(chat_state.get("shards", {}))

        for spec, chosen_rows, in_sha, full_count in selected_shards:
            sname = spec.batch_key
            led = ledgers_by_shard[sname]
            jlines = jsonl_lines_by_shard[sname]
            amb_map = led["ambiguous_rows"]
            chosen_indices = [r.row_index for r in chosen_rows]
            completed_in_scope = sum(1 for ridx in chosen_indices if ridx in jlines)
            ambiguous_in_scope = sum(
                1
                for r in chosen_rows
                if make_chat_row_key(r.shard_name, r.row_index, r.custom_id) in amb_map
            )
            if ambiguous_in_scope > 0 or len(amb_map) > 0:
                any_ambiguous_in_scope = True
            scope_complete = (completed_in_scope == len(chosen_indices)) and (ambiguous_in_scope == 0)
            is_partial_slice = len(chosen_indices) < full_count
            full_shard_complete = (
                (len(led["completed_rows"]) == full_count)
                and (len(jlines) == full_count)
                and (len(amb_map) == 0)
            )
            ver_out_path = output_dir / "verified_outputs" / f"{sname}_verified.jsonl"
            canary_ver_path = results_dir / f"{sname}_canary_{len(chosen_indices)}_verified.jsonl"

            prev_shard_entry = chat_state["shards"].get(sname)
            prev_status = str(prev_shard_entry.get("status", "")) if isinstance(prev_shard_entry, Mapping) else ""
            prev_ver_summary = (
                dict(prev_shard_entry["verification_summary"])
                if isinstance(prev_shard_entry, Mapping)
                and isinstance(prev_shard_entry.get("verification_summary"), Mapping)
                else None
            )
            already_verified_on_disk = (
                full_shard_complete
                and (prev_status in verified_states)
                and _verified_output_intact(ver_out_path, prev_ver_summary)
            )

            if not scope_complete:
                all_selected_completed = False
                all_scope_verified = False
                all_full_shards_verified = False
                if not full_shard_complete:
                    _remove_regular_file_nofollow(ver_out_path)
                if is_partial_slice:
                    _remove_regular_file_nofollow(canary_ver_path)
                if budget_halted:
                    st_label = "halted_budget"
                elif ambiguous_in_scope > 0 or len(amb_map) > 0:
                    st_label = "halted_ambiguous"
                else:
                    st_label = "halted_incomplete"
                shard_summary = _summarize_chat_ledger(
                    spec,
                    led,
                    total_shard_rows=full_count,
                    status=st_label,
                )
                chat_state["shards"][sname] = shard_summary
                combined_state_view[sname] = shard_summary
                save_json_pretty_lf(state_path, state, mode=0o600)
                inc_rep: dict[str, Any] = {
                    **shard_summary,
                    "selected_rows": len(chosen_indices),
                    "completed_rows_in_scope": completed_in_scope,
                    "ambiguous_rows_in_scope": ambiguous_in_scope,
                }
                if canary_rows_per_model is not None or max_rows is not None:
                    shard_http_fatals = sum(
                        1
                        for f in failures
                        if f.get("shard_name") == sname
                        and (
                            str(f.get("reason_code", "")).startswith("ERR_META_HTTP_")
                            or str(f.get("reason_code", ""))
                            in (
                                "ERR_CHAT_RETRY_EXHAUSTED",
                                "ERR_CHAT_RETRY_EXHAUSTED_AMBIGUOUS",
                                "ERR_HTTP_TRANSPORT",
                                "ERR_HTTP_RESPONSE_TOO_LARGE",
                                "ERR_CHAT_NETWORK_AMBIGUOUS",
                            )
                        )
                    )
                    inc_cg = evaluate_canary_quality_gate(
                        {
                            "valid_json_count": 0,
                            "finish_reason_length_count": 0,
                            "empty_content_count": 0,
                        },
                        total_rows=len(chosen_indices),
                        http_fatal_error_count=shard_http_fatals,
                    )
                    canary_gate_records.append((sname, inc_cg))
                    inc_rep["canary_quality_gate"] = inc_cg
                    if is_phase2 and canary_rows_per_model is not None:
                        cpm = chat_state.setdefault("canary_passed_models", {})
                        if isinstance(cpm, dict) and spec.model in cpm:
                            cpm.pop(spec.model, None)
                            save_json_pretty_lf(state_path, state, mode=0o600)
                shard_reports.append(inc_rep)
                continue

            # P1-3: On full-shard re-run where existing canonical verified output already meets or exceeds
            # requested verification strength, preserve it verbatim (never downgrade or strip victory_audit!).
            if (
                (not is_partial_slice)
                and (max_rows is None)
                and (canary_rows_per_model is None)
                and already_verified_on_disk
                and _status_meets_or_exceeds_target(
                    prev_status,
                    spec,
                    run_live_lean=run_live_lean,
                    run_leanchecker=run_leanchecker,
                    prev_verification_summary=prev_ver_summary,
                )
            ):
                _remove_stale_canary_files(results_dir, sname, keep_name=None)
                preserved_summary = _summarize_chat_ledger(
                    spec,
                    led,
                    total_shard_rows=full_count,
                    status=prev_status,
                    verification_summary=prev_ver_summary,
                )
                if chat_state["shards"].get(sname) != preserved_summary:
                    chat_state["shards"][sname] = preserved_summary
                    save_json_pretty_lf(state_path, state, mode=0o600)
                combined_state_view[sname] = preserved_summary
                shard_reports.append(
                    {
                        **preserved_summary,
                        "verification_reused": True,
                        "selected_rows": len(chosen_indices),
                        "completed_rows_in_scope": completed_in_scope,
                        "ambiguous_rows_in_scope": ambiguous_in_scope,
                    }
                )
                continue

            # Canonical row_index ordering ensures bit-exact deterministic verification regardless of thread order!
            ordered_lines = [jlines[ridx] for ridx in chosen_indices]
            sibling_hashes, sibling_rids = _load_existing_verified_dedup_state(
                output_dir=output_dir,
                track=spec.track,
                exclude_bkey=sname,
                state_batches=combined_state_view,
            )
            per_shard_hashes: set[str] = set(sibling_hashes)
            per_shard_rids: set[str] = set(sibling_rids)
            if is_phase2:
                eff_p1_dir = DEFAULT_OUTPUT_DIR if phase1_dir is None else phase1_dir
                if eff_p1_dir.is_dir():
                    p1_ver_hashes, p1_ver_rids = _load_existing_verified_dedup_state(
                        output_dir=eff_p1_dir,
                        track=spec.track,
                        exclude_bkey="",
                        state_batches=None,
                    )
                    per_shard_hashes.update(p1_ver_hashes)
                    per_shard_rids.update(p1_ver_rids)
            for other_sname, hset in in_run_hashes_by_track[spec.track].items():
                if other_sname != sname:
                    per_shard_hashes.update(hset)
            for other_sname, rset in in_run_rids_by_track[spec.track].items():
                if other_sname != sname:
                    per_shard_rids.update(rset)
            shard_http_fatals = sum(
                1
                for f in failures
                if f.get("shard_name") == sname
                and (
                    str(f.get("reason_code", "")).startswith("ERR_META_HTTP_")
                    or str(f.get("reason_code", ""))
                    in (
                        "ERR_CHAT_RETRY_EXHAUSTED",
                        "ERR_CHAT_RETRY_EXHAUSTED_AMBIGUOUS",
                        "ERR_HTTP_TRANSPORT",
                        "ERR_HTTP_RESPONSE_TOO_LARGE",
                        "ERR_CHAT_NETWORK_AMBIGUOUS",
                    )
                )
            )

            if is_partial_slice or not full_shard_complete:
                # P1-2: Partial canary NEVER writes full-shard verified_outputs/<shard>_verified.jsonl,
                # NEVER marks an unverified shard as "verified", AND NEVER downgrades an ALREADY-VERIFIED
                # shard's status in state.json to "partial_canary" (keeping cross-shard dedup intact!).
                accepted, vsummary = verify_and_deduplicate_jsonl(
                    ordered_lines,
                    track=spec.track,
                    run_live_lean=run_live_lean,
                    run_leanchecker=run_leanchecker,
                    default_model=spec.model,
                    external_seen_hashes=per_shard_hashes,
                    external_seen_record_ids=per_shard_rids,
                    leanchecker_timeout_sec=lc_to,
                    reject_trivial_identities=is_phase2,
                )
                canary_quality = evaluate_canary_quality_gate(
                    vsummary,
                    total_rows=len(chosen_indices),
                    http_fatal_error_count=shard_http_fatals,
                )
                vsummary["canary_quality_gate"] = canary_quality
                canary_gate_records.append((sname, canary_quality))
                if not full_shard_complete:
                    _remove_regular_file_nofollow(ver_out_path)
                canary_rel_path: str | None = None
                if vsummary.get("toolchain_missing"):
                    _remove_regular_file_nofollow(canary_ver_path)
                    shard_st = "verification_failed"
                    all_scope_verified = False
                    all_full_shards_verified = False
                    failures.append(
                        {
                            "shard_name": sname,
                            "row_index": -1,
                            "custom_id": "",
                            "reason_code": "ERR_LEAN436_MISSING",
                            "detail": "pinned Lean 4.36.0 toolchain unavailable",
                        }
                    )
                elif not canary_quality["passed"]:
                    _remove_regular_file_nofollow(canary_ver_path)
                    shard_st = "verification_failed"
                    all_scope_verified = False
                    all_full_shards_verified = False
                    failures.append(
                        {
                            "shard_name": sname,
                            "row_index": -1,
                            "custom_id": "",
                            "reason_code": "ERR_CANARY_QUALITY_GATE",
                            "detail": (
                                f"canary quality gate failed for {sname} ({len(chosen_indices)}/{full_count} rows): "
                                f"{canary_quality['detail']}"
                            ),
                            "valid_json_count": canary_quality["valid_json_count"],
                            "finish_reason_length_count": canary_quality["finish_reason_length_count"],
                            "empty_content_count": canary_quality["empty_content_count"],
                            "truncation_rate": canary_quality["truncation_rate"],
                            "rejected_counts": vsummary["rejected_counts"],
                        }
                    )
                elif len(accepted) == 0:
                    _remove_regular_file_nofollow(canary_ver_path)
                    shard_st = "verification_failed"
                    all_scope_verified = False
                    all_full_shards_verified = False
                    failures.append(
                        {
                            "shard_name": sname,
                            "row_index": -1,
                            "custom_id": "",
                            "reason_code": "ERR_ZERO_ACCEPTED_RECORDS",
                            "detail": f"0 accepted records for {sname} canary ({len(chosen_indices)}/{full_count} rows)",
                            "rejected_counts": vsummary["rejected_counts"],
                        }
                    )
                else:
                    ver_bytes = b"".join(canonical_json_bytes(r) for r in accepted)
                    write_lf_file_atomic(canary_ver_path, ver_bytes, mode=0o600)
                    _remove_stale_canary_files(results_dir, sname, keep_name=canary_ver_path.name)
                    canary_rel_path = f"results_chat/{canary_ver_path.name}"
                    shard_st = "partial_canary"
                    any_partial_canary = True
                    all_full_shards_verified = False

                if already_verified_on_disk:
                    # Preserve canonical verified status & verification_summary in state.json (read-only canary!).
                    preserved_summary = _summarize_chat_ledger(
                        spec,
                        led,
                        total_shard_rows=full_count,
                        status=prev_status,
                        verification_summary=prev_ver_summary,
                    )
                    need_save = chat_state["shards"].get(sname) != preserved_summary
                    chat_state["shards"][sname] = preserved_summary
                    if is_phase2 and canary_rows_per_model is not None:
                        cpm = chat_state.setdefault("canary_passed_models", {})
                        if isinstance(cpm, dict):
                            can_pass_model = (
                                shard_st == "partial_canary"
                                and canary_quality["passed"] is True
                                and len(accepted) > 0
                                and ambiguous_in_scope == 0
                                and len(amb_map) == 0
                            )
                            if can_pass_model:
                                if (not offline_verify_only) or (spec.model in cpm):
                                    cpm[spec.model] = {
                                        "shard_name": sname,
                                        "model": spec.model,
                                        "reasoning_effort": spec.reasoning_effort,
                                        "max_completion_tokens": spec.max_completion_tokens,
                                        "rows_checked": len(chosen_indices),
                                        "valid_json_count": canary_quality["valid_json_count"],
                                        "finish_reason_length_count": canary_quality["finish_reason_length_count"],
                                        "empty_content_count": canary_quality["empty_content_count"],
                                        "http_fatal_error_count": canary_quality["http_fatal_error_count"],
                                        "accepted_unique_count": len(accepted),
                                        "passed": True,
                                        "reason_code": "OK",
                                        "input_sha256": in_sha,
                                        "canary_verified_path": canary_rel_path or f"verified_outputs/{sname}_verified.jsonl",
                                    }
                                    need_save = True
                            elif spec.model in cpm:
                                cpm.pop(spec.model, None)
                                need_save = True
                    if need_save:
                        save_json_pretty_lf(state_path, state, mode=0o600)
                    combined_state_view[sname] = preserved_summary
                    shard_rep: dict[str, Any] = {
                        **preserved_summary,
                        "canary_preserved_verified_status": True,
                        "canary_verification_summary": vsummary,
                        "canary_quality_gate": canary_quality,
                        "selected_rows": len(chosen_indices),
                        "completed_rows_in_scope": completed_in_scope,
                        "ambiguous_rows_in_scope": ambiguous_in_scope,
                    }
                    if canary_rel_path is not None:
                        shard_rep["canary_verified_path"] = canary_rel_path
                    shard_reports.append(shard_rep)
                    continue

                shard_summary = _summarize_chat_ledger(
                    spec,
                    led,
                    total_shard_rows=full_count,
                    status=shard_st,
                    verification_summary=vsummary,
                    canary_verified_path=canary_rel_path,
                )
                chat_state["shards"][sname] = shard_summary
                if is_phase2 and canary_rows_per_model is not None:
                    cpm = chat_state.setdefault("canary_passed_models", {})
                    if isinstance(cpm, dict):
                        can_pass_model = (
                            shard_st == "partial_canary"
                            and canary_quality["passed"] is True
                            and len(accepted) > 0
                            and ambiguous_in_scope == 0
                            and len(amb_map) == 0
                        )
                        if can_pass_model:
                            if (not offline_verify_only) or (spec.model in cpm):
                                cpm[spec.model] = {
                                    "shard_name": sname,
                                    "model": spec.model,
                                    "reasoning_effort": spec.reasoning_effort,
                                    "max_completion_tokens": spec.max_completion_tokens,
                                    "rows_checked": len(chosen_indices),
                                    "valid_json_count": canary_quality["valid_json_count"],
                                    "finish_reason_length_count": canary_quality["finish_reason_length_count"],
                                    "empty_content_count": canary_quality["empty_content_count"],
                                    "http_fatal_error_count": canary_quality["http_fatal_error_count"],
                                    "accepted_unique_count": len(accepted),
                                    "passed": True,
                                    "reason_code": "OK",
                                    "input_sha256": in_sha,
                                    "canary_verified_path": canary_rel_path or f"verified_outputs/{sname}_verified.jsonl",
                                }
                        else:
                            cpm.pop(spec.model, None)
                combined_state_view[sname] = shard_summary
                save_json_pretty_lf(state_path, state, mode=0o600)
                shard_reports.append(
                    {
                        **shard_summary,
                        "canary_quality_gate": canary_quality,
                        "selected_rows": len(chosen_indices),
                        "completed_rows_in_scope": completed_in_scope,
                        "ambiguous_rows_in_scope": ambiguous_in_scope,
                    }
                )
                continue

            accepted, vsummary = verify_and_deduplicate_jsonl(
                ordered_lines,
                track=spec.track,
                run_live_lean=run_live_lean,
                run_leanchecker=run_leanchecker,
                default_model=spec.model,
                external_seen_hashes=per_shard_hashes,
                external_seen_record_ids=per_shard_rids,
                leanchecker_timeout_sec=lc_to,
                reject_trivial_identities=is_phase2,
            )
            full_canary_quality: dict[str, Any] | None = None
            if max_rows is not None or canary_rows_per_model is not None:
                full_canary_quality = evaluate_canary_quality_gate(
                    vsummary,
                    total_rows=len(chosen_indices),
                    http_fatal_error_count=shard_http_fatals,
                )
                vsummary["canary_quality_gate"] = full_canary_quality
                canary_gate_records.append((sname, full_canary_quality))
            p2_acc_floor: dict[str, Any] | None = None
            if is_phase2 and full_canary_quality is None:
                p2_acc_floor = evaluate_phase2_acceptance_floor(len(accepted), len(chosen_indices))
                vsummary["phase2_acceptance_floor"] = p2_acc_floor
            target_status = _target_verified_status(
                spec,
                run_live_lean=run_live_lean,
                run_leanchecker=run_leanchecker,
            )
            eff_target = target_status
            if spec.track == "track_b" and vsummary.get("had_lean_records"):
                if run_live_lean and run_leanchecker:
                    eff_target = "verified_lean_kernel"
                elif run_live_lean:
                    eff_target = "verified_lean_axioms_only"
                else:
                    eff_target = "verified_static_only"

            if vsummary.get("toolchain_missing"):
                _remove_regular_file_nofollow(ver_out_path)
                in_run_hashes_by_track[spec.track].pop(sname, None)
                in_run_rids_by_track[spec.track].pop(sname, None)
                shard_st = "verification_failed"
                all_scope_verified = False
                all_full_shards_verified = False
                failures.append(
                    {
                        "shard_name": sname,
                        "row_index": -1,
                        "custom_id": "",
                        "reason_code": "ERR_LEAN436_MISSING",
                        "detail": "pinned Lean 4.36.0 toolchain unavailable",
                    }
                )
            elif full_canary_quality is not None and not full_canary_quality["passed"]:
                _remove_regular_file_nofollow(ver_out_path)
                in_run_hashes_by_track[spec.track].pop(sname, None)
                in_run_rids_by_track[spec.track].pop(sname, None)
                shard_st = "verification_failed"
                all_scope_verified = False
                all_full_shards_verified = False
                failures.append(
                    {
                        "shard_name": sname,
                        "row_index": -1,
                        "custom_id": "",
                        "reason_code": "ERR_CANARY_QUALITY_GATE",
                        "detail": (
                            f"canary quality gate failed for {sname} ({len(chosen_indices)}/{full_count} rows): "
                            f"{full_canary_quality['detail']}"
                        ),
                        "valid_json_count": full_canary_quality["valid_json_count"],
                        "finish_reason_length_count": full_canary_quality["finish_reason_length_count"],
                        "empty_content_count": full_canary_quality["empty_content_count"],
                        "truncation_rate": full_canary_quality["truncation_rate"],
                        "rejected_counts": vsummary["rejected_counts"],
                    }
                )
            elif len(accepted) == 0:
                _remove_regular_file_nofollow(ver_out_path)
                in_run_hashes_by_track[spec.track].pop(sname, None)
                in_run_rids_by_track[spec.track].pop(sname, None)
                shard_st = "verification_failed"
                all_scope_verified = False
                all_full_shards_verified = False
                failures.append(
                    {
                        "shard_name": sname,
                        "row_index": -1,
                        "custom_id": "",
                        "reason_code": "ERR_ZERO_ACCEPTED_RECORDS",
                        "detail": f"0 accepted records for {sname}",
                        "rejected_counts": vsummary["rejected_counts"],
                    }
                )
            elif p2_acc_floor is not None and not p2_acc_floor["passed"]:
                _remove_regular_file_nofollow(ver_out_path)
                in_run_hashes_by_track[spec.track].pop(sname, None)
                in_run_rids_by_track[spec.track].pop(sname, None)
                shard_st = "verification_failed"
                all_scope_verified = False
                all_full_shards_verified = False
                failures.append(
                    {
                        "shard_name": sname,
                        "row_index": -1,
                        "custom_id": "",
                        "reason_code": "ERR_PHASE2_ACCEPTANCE_FLOOR",
                        "detail": f"Phase-2 acceptance floor failed for {sname}: {p2_acc_floor['detail']}",
                        "acceptance_rate": p2_acc_floor["acceptance_rate"],
                        "rejected_counts": vsummary["rejected_counts"],
                    }
                )
            else:
                ver_bytes = b"".join(canonical_json_bytes(r) for r in accepted)
                write_lf_file_atomic(ver_out_path, ver_bytes)
                _remove_stale_canary_files(results_dir, sname, keep_name=None)
                shard_st = eff_target
                acc_h, acc_r = _extract_accepted_dedup_sets(spec.track, accepted)
                in_run_hashes_by_track[spec.track][sname] = acc_h
                in_run_rids_by_track[spec.track][sname] = acc_r
                if shard_st not in verified_states:
                    all_scope_verified = False
                    all_full_shards_verified = False

            shard_summary = _summarize_chat_ledger(
                spec,
                led,
                total_shard_rows=full_count,
                status=shard_st,
                verification_summary=vsummary,
            )
            chat_state["shards"][sname] = shard_summary
            if is_phase2 and canary_rows_per_model is not None and full_canary_quality is not None:
                cpm = chat_state.setdefault("canary_passed_models", {})
                if isinstance(cpm, dict):
                    can_pass_model = (
                        shard_st in verified_states
                        and full_canary_quality["passed"] is True
                        and len(accepted) > 0
                        and ambiguous_in_scope == 0
                        and len(amb_map) == 0
                    )
                    if can_pass_model:
                        if (not offline_verify_only) or (spec.model in cpm):
                            cpm[spec.model] = {
                                "shard_name": sname,
                                "model": spec.model,
                                "reasoning_effort": spec.reasoning_effort,
                                "max_completion_tokens": spec.max_completion_tokens,
                                "rows_checked": len(chosen_indices),
                                "valid_json_count": full_canary_quality["valid_json_count"],
                                "finish_reason_length_count": full_canary_quality["finish_reason_length_count"],
                                "empty_content_count": full_canary_quality["empty_content_count"],
                                "http_fatal_error_count": full_canary_quality["http_fatal_error_count"],
                                "accepted_unique_count": len(accepted),
                                "passed": True,
                                "reason_code": "OK",
                                "input_sha256": in_sha,
                                "canary_verified_path": f"verified_outputs/{sname}_verified.jsonl",
                            }
                    else:
                        cpm.pop(spec.model, None)
            combined_state_view[sname] = shard_summary
            save_json_pretty_lf(state_path, state, mode=0o600)
            full_rep: dict[str, Any] = {
                **shard_summary,
                "selected_rows": len(chosen_indices),
                "completed_rows_in_scope": completed_in_scope,
                "ambiguous_rows_in_scope": ambiguous_in_scope,
            }
            if full_canary_quality is not None:
                full_rep["canary_quality_gate"] = full_canary_quality
            shard_reports.append(full_rep)

        if skipped_ambiguous_failures:
            failures.extend(skipped_ambiguous_failures)
        failures.sort(
            key=lambda f: (
                str(f.get("shard_name", "")),
                int(f.get("row_index", -1)),
                str(f.get("custom_id", "")),
                str(f.get("reason_code", "")),
            )
        )
        total_completed_in_scope = sum(int(sr["completed_rows_in_scope"]) for sr in shard_reports)
        total_prompt_tok = sum(int(sr["actual_prompt_tokens"]) for sr in shard_reports)
        total_comp_tok = sum(int(sr["actual_completion_tokens"]) for sr in shard_reports)
        total_fallback_cnt = sum(int(sr["usage_fallback_count"]) for sr in shard_reports)

        dispatch_ok = (not budget_halted) and (len(failures) == 0) and all_selected_completed
        verified_all = dispatch_ok and all_full_shards_verified
        overall_pass = dispatch_ok and all_scope_verified
        if verified_all:
            verification_status = "verified"
        elif overall_pass and any_partial_canary:
            verification_status = "partial_canary"
        elif budget_halted:
            verification_status = "halted_budget"
        elif any_ambiguous_in_scope and not all_selected_completed:
            verification_status = "halted_ambiguous"
        elif not all_selected_completed:
            verification_status = "halted_http"
        else:
            verification_status = "failed"

        headroom_q = max_budget_usd - actual_spent_total
        overrun_q = (-headroom_q) if headroom_q < 0 else Fraction(0)
        nonneg_headroom_q = headroom_q if headroom_q > 0 else Fraction(0)

        out_payload: dict[str, Any] = {
            "schema_version": SCHEMA_VERSION,
            "mode": "verify_chat_offline" if offline_verify_only else "live_chat",
            "overall_pass": overall_pass,
            "dispatch_ok": dispatch_ok,
            "verified_all": verified_all,
            "verification_status": verification_status,
            "budget_halted": budget_halted,
            "halted_reason": halted_reason,
            "concurrency": conc,
            "max_rows": max_rows,
            "total_selected_rows": total_selected_rows,
            "rows_skipped_already_completed": skipped_already_completed,
            "rows_skipped_ambiguous": skipped_ambiguous_tombstoned,
            "rows_recovered_from_jsonl": recovered_from_jsonl_count,
            "rows_dispatched_this_run": dispatched_this_run,
            "rows_completed_this_run": completed_this_run,
            "rows_total_completed": total_completed_in_scope,
            "http_retries_total": http_retries_total,
            "usage_fallback_count": total_fallback_cnt,
            "failures": failures,
            "actual_usage_summary": {
                "run_reconciled_usd": fraction_to_usd_str(run_reconciled_usd, 6),
                "run_reconciled_usd_q": _fraction_q(run_reconciled_usd),
                "cumulative_spent_usd": fraction_to_usd_str(actual_spent_total, 6),
                "cumulative_spent_usd_q": _fraction_q(actual_spent_total),
                "cumulative_track_a_usd": fraction_to_usd_str(actual_spent_by_track["track_a"], 6),
                "cumulative_track_a_usd_q": _fraction_q(actual_spent_by_track["track_a"]),
                "cumulative_track_b_usd": fraction_to_usd_str(actual_spent_by_track["track_b"], 6),
                "cumulative_track_b_usd_q": _fraction_q(actual_spent_by_track["track_b"]),
                "ambiguous_spend_usd": fraction_to_usd_str(amb_total, 6),
                "ambiguous_spend_usd_q": _fraction_q(amb_total),
                "max_budget_usd": fraction_to_usd_str(max_budget_usd, 6),
                "budget_headroom_usd": fraction_to_usd_str(nonneg_headroom_q, 6),
                "budget_overrun_usd": fraction_to_usd_str(overrun_q, 6),
                "budget_overrun_usd_q": _fraction_q(overrun_q),
                "total_prompt_tokens": total_prompt_tok,
                "total_completion_tokens": total_comp_tok,
            },
            "shards": shard_reports,
            "state_path": str(state_path.name),
        }
        if offline_verify_only:
            out_payload["network_calls"] = 0
            out_payload["live_spend_usd"] = "0.000000"
        if is_phase2:
            out_payload["phase"] = 2
            out_payload["canary_mode"] = canary_rows_per_model is not None
            out_payload["canary_rows_per_model"] = canary_rows_per_model
            out_payload["phase1_dedup_audit"] = phase1_dedup_audit
        if excluded:
            out_payload["excluded_models"] = list(excluded)
            out_payload["active_models"] = sorted(active_models)
        if canary_gate_records:
            agg_rows = sum(int(cg["total_rows"]) for _, cg in canary_gate_records)
            agg_valid = sum(int(cg["valid_json_count"]) for _, cg in canary_gate_records)
            agg_len = sum(int(cg["finish_reason_length_count"]) for _, cg in canary_gate_records)
            agg_empty = sum(int(cg["empty_content_count"]) for _, cg in canary_gate_records)
            agg_http_err = sum(int(cg.get("http_fatal_error_count", 0)) for _, cg in canary_gate_records)
            agg_passed = all(cg["passed"] is True for _, cg in canary_gate_records)
            agg_trunc_q = Fraction(agg_len, agg_rows) if agg_rows > 0 else Fraction(0, 1)
            agg_valid_q = Fraction(agg_valid, agg_rows) if agg_rows > 0 else Fraction(0, 1)
            agg_cg_obj: dict[str, Any] = {
                "passed": agg_passed,
                "reason_code": "OK" if agg_passed else "ERR_CANARY_QUALITY_GATE",
                "total_rows": agg_rows,
                "valid_json_count": agg_valid,
                "finish_reason_length_count": agg_len,
                "empty_content_count": agg_empty,
                "http_fatal_error_count": agg_http_err,
                "truncation_rate": _fraction_q(agg_trunc_q),
                "valid_json_rate": _fraction_q(agg_valid_q),
                "shards_checked": [sn for sn, _ in canary_gate_records],
            }
            if is_phase2:
                cpm_map = chat_state.get("canary_passed_models")
                passed_models_list = (
                    sorted(
                        m
                        for m, ent in cpm_map.items()
                        if isinstance(ent, Mapping) and ent.get("passed") is True
                    )
                    if isinstance(cpm_map, Mapping)
                    else []
                )
                agg_cg_obj["models_passed"] = passed_models_list
                if excluded:
                    agg_cg_obj["required_models"] = sorted(active_models)
                    agg_cg_obj["excluded_models"] = list(excluded)
                    agg_cg_obj["all_active_models_passed"] = active_models.issubset(
                        set(passed_models_list)
                    )
                else:
                    agg_cg_obj["required_models"] = sorted(PHASE2_REQUIRED_CANARY_MODELS)
                agg_cg_obj["all_three_families_passed"] = PHASE2_REQUIRED_CANARY_MODELS.issubset(
                    set(passed_models_list)
                )
                chat_state["canary_quality_gate"] = dict(agg_cg_obj)
                save_json_pretty_lf(state_path, state, mode=0o600)
            out_payload["canary_quality_gate"] = agg_cg_obj
        return out_payload


# ---------------------------------------------------------------------------
# Dry-Run Staging & CLI Entrypoint
# ---------------------------------------------------------------------------


def select_specs(
    track_arg: str,
    *,
    only_shard: str | None = None,
    phase: int = 1,
    exclude_models: Sequence[str] | str | None = None,
) -> tuple[BatchSpec, ...]:
    ph = require_exact_int(phase, "phase")
    require(ph in (1, 2), "ERR_INVALID_PHASE", f"phase {ph} must be 1 or 2", SchemaValidationError)
    if ph == 2:
        require(
            track_arg in ("all", "track_b"),
            "ERR_PHASE2_TRACK_A_FORBIDDEN",
            "Phase-2 is strictly yield-optimized Track-B Lean 4.36.0 synthesis (--track track_a disallowed)",
            SchemaValidationError,
        )
        base_specs = PHASE2_BATCH_SPECS
        known_keys = {s.batch_key for s in PHASE2_BATCH_SPECS}
    else:
        if track_arg == "all":
            base_specs = ALL_BATCH_SPECS
        elif track_arg == "track_a":
            base_specs = TRACK_A_SPECS
        elif track_arg == "track_b":
            base_specs = TRACK_B_SPECS
        else:
            raise SchemaValidationError("ERR_INVALID_TRACK_ARG", f"unknown track selector {track_arg!r}")
        known_keys = {s.batch_key for s in ALL_BATCH_SPECS}
    if only_shard is None:
        selected = base_specs
    else:
        require(
            isinstance(only_shard, str) and only_shard in known_keys,
            "ERR_UNKNOWN_SHARD",
            f"unknown --only-shard {only_shard!r}; expected one of {sorted(known_keys)}",
            SchemaValidationError,
        )
        matched = tuple(s for s in base_specs if s.batch_key == only_shard)
        require(
            len(matched) == 1,
            "ERR_SHARD_TRACK_MISMATCH",
            f"--only-shard {only_shard!r} does not belong to --track {track_arg!r}",
            SchemaValidationError,
        )
        selected = matched
    if exclude_models is not None:
        return filter_specs_excluding_models(selected, exclude_models)
    return selected


def _dryrun_subset_tag(specs: Sequence[BatchSpec]) -> str | None:
    spec_tuple = tuple(specs)
    if spec_tuple == ALL_BATCH_SPECS or spec_tuple == PHASE2_BATCH_SPECS:
        return None
    if spec_tuple == TRACK_A_SPECS:
        return "track_a"
    if spec_tuple == TRACK_B_SPECS:
        return "track_b"
    keys_digest = sha256_bytes(",".join(s.batch_key for s in spec_tuple).encode("utf-8"))[:12]
    return f"subset_{keys_digest}"


def run_dry_run(
    *,
    specs: Sequence[BatchSpec],
    output_dir: Path,
    key_path: Path,
    skip_key_stat: bool,
    max_budget_usd: Fraction,
    track_a_cap_usd: Fraction,
    track_b_cap_usd: Fraction,
    phase2_mode: bool = False,
    phase1_dir: Path | None = None,
    require_phase1_disk: bool = False,
    exclude_models: Sequence[str] | None = None,
) -> dict[str, Any]:
    """Zero-spend ($0.00), zero-HTTP staging + pre-flight budget & manifest verification."""
    excluded = parse_exclude_models(exclude_models)
    if excluded:
        specs = filter_specs_excluding_models(specs, excluded)
    key_meta: dict[str, Any]
    if skip_key_stat:
        key_meta = {"skipped_for_isolated_test": True}
    else:
        key_meta = stat_meta_key_only(key_path)

    with acquire_output_dir_lock(output_dir):
        state_path = output_dir / "state.json"
        st_obj: dict[str, Any] | None = None
        existing_committed = Fraction(0)
        existing_by_track: dict[str, Fraction] = {"track_a": Fraction(0), "track_b": Fraction(0)}
        if state_path.exists() or (output_dir / "results_chat").is_dir():
            st_obj = load_or_init_state(state_path) if state_path.exists() else {"schema_version": SCHEMA_VERSION, "batches": {}}
            existing_committed, existing_by_track = compute_committed_worst_case_breakdown(
                st_obj,
                exclude_keys=frozenset(s.batch_key for s in specs),
                output_dir=output_dir,
            )

        payloads, plan = build_and_price_plan(
            specs,
            max_budget_usd=max_budget_usd,
            track_a_cap_usd=track_a_cap_usd,
            track_b_cap_usd=track_b_cap_usd,
            already_committed_usd=existing_committed,
            already_committed_by_track=existing_by_track,
            phase2_mode=phase2_mode,
            phase1_dir=phase1_dir,
            require_phase1_disk=require_phase1_disk,
        )
        if st_obj is not None:
            summary_by_key = {b["batch_key"]: b for b in plan["batches"]}
            overrun_tot, overrun_tr = compute_spec_overrun_breakdown(st_obj, summary_by_key)
            if overrun_tot > 0:
                payloads, plan = build_and_price_plan(
                    specs,
                    max_budget_usd=max_budget_usd,
                    track_a_cap_usd=track_a_cap_usd,
                    track_b_cap_usd=track_b_cap_usd,
                    already_committed_usd=existing_committed + overrun_tot,
                    already_committed_by_track={
                        "track_a": existing_by_track["track_a"] + overrun_tr["track_a"],
                        "track_b": existing_by_track["track_b"] + overrun_tr["track_b"],
                    },
                    phase2_mode=phase2_mode,
                    phase1_dir=phase1_dir,
                    require_phase1_disk=require_phase1_disk,
                )

        subset_tag = _dryrun_subset_tag(specs)
        sha_audit = (
            verify_staged_sha256sums(
                output_dir,
                specs,
                loaded_shas={b["batch_key"]: b["jsonl_sha256"] for b in plan["batches"]},
                verify_disk_if_present=True,
            )
            if subset_tag is not None
            else None
        )

        inputs_dir = output_dir / "inputs"
        sha_lines: list[str] = []
        for spec in specs:
            fname = f"inputs/{spec.batch_key}.jsonl"
            raw = payloads[spec.batch_key]
            write_lf_file_atomic(inputs_dir / f"{spec.batch_key}.jsonl", raw)
            sha_lines.append(f"{sha256_bytes(raw)}  {fname}")

        manifest_name = "dryrun_manifest.json" if subset_tag is None else f"dryrun_manifest_{subset_tag}.json"
        sums_name = "SHA256SUMS" if subset_tag is None else f"SHA256SUMS.{subset_tag}"

        dryrun_report: dict[str, Any] = {
            "schema_version": SCHEMA_VERSION,
            "mode": "dry_run",
            "network_calls": 0,
            "live_spend_usd": "0.000000",
            "credential_metadata": key_meta,
            "manifest_filename": manifest_name,
            "sha256sums_filename": sums_name,
            "plan": plan,
        }
        if excluded:
            dryrun_report["excluded_models"] = list(excluded)
            dryrun_report["active_models"] = sorted({s.model for s in specs})
            dryrun_report["plan"]["excluded_models"] = list(excluded)
            dryrun_report["plan"]["active_models"] = sorted({s.model for s in specs})
            if sha_audit is not None:
                dryrun_report["plan"]["sha256sums_audit"] = sha_audit
        manifest_bytes = canonical_json_bytes(dryrun_report)
        write_lf_file_atomic(output_dir / manifest_name, manifest_bytes)
        sha_lines.append(f"{sha256_bytes(manifest_bytes)}  {manifest_name}")
        sha_lines.sort(key=lambda ln: ln.split("  ", 1)[1])
        write_lf_file_atomic(output_dir / sums_name, ("\n".join(sha_lines) + "\n").encode("utf-8"))
        return dryrun_report


def build_arg_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Fail-closed Meta API (https://api.meta.ai/v1) Wave-2 Batch Synthesizer",
    )
    parser.add_argument(
        "--dry-run",
        action="store_true",
        default=False,
        help="Explicitly request zero-HTTP dry-run staging (default when --live/--probe-readonly omitted).",
    )
    parser.add_argument(
        "--probe-readonly",
        action="store_true",
        default=False,
        help="Execute $0.00 read-only GET /v1/{status,models,batches,files} capability check only.",
    )
    parser.add_argument(
        "--live",
        action="store_true",
        default=False,
        help="Enable live Meta API batch submission (REQUIRES --confirm-live-spend).",
    )
    parser.add_argument(
        "--confirm-live-spend",
        action="store_true",
        default=False,
        help="Explicit second safety gate confirming authorized live Meta API spend.",
    )
    parser.add_argument(
        "--phase2",
        action="store_true",
        default=False,
        help="Enable Meta Wave-2 Phase-2 yield-optimized Lean 4.36.0 (low @ 6144) shards, strict Phase-1 dedup, and $58.00 hard fail-closed budget ceiling.",
    )
    parser.add_argument(
        "--phase2-canary",
        action="store_true",
        default=False,
        help="Enable Phase-2 canary-first mode (--mode chat only; <=5 rows per model family, strict ERR_CANARY_QUALITY_GATE).",
    )
    parser.add_argument(
        "--canary-rows-per-model",
        type=int,
        default=None,
        help=f"Rows per model family for --phase2-canary ([1, {PHASE2_CANARY_MAX_ROWS_PER_MODEL}], default: {PHASE2_CANARY_MAX_ROWS_PER_MODEL}).",
    )
    parser.add_argument(
        "--phase1-dir",
        type=Path,
        default=None,
        help="Path to Phase-1 staged directory for strict Phase-1/Phase-2 prompt-hash deduplication (default: staged/, read-only).",
    )
    parser.add_argument(
        "--track",
        choices=("all", "track_a", "track_b"),
        default="all",
        help="Select which synthesis track(s) to stage or submit (default: all).",
    )
    parser.add_argument(
        "--max-budget-usd",
        default=None,
        help="Hard cumulative worst-case USD cap (Phase-1 default: 60.00; Phase-2 default/hard ceiling: 58.00; Phase-2 canary: 0.10 low-cost / <=1.00 multi-family).",
    )
    parser.add_argument(
        "--track-a-cap-usd",
        default=None,
        help="Hard Track A worst-case USD sub-cap (Phase-1 default: 30.00; Phase-2 default: 0.00).",
    )
    parser.add_argument(
        "--track-b-cap-usd",
        default=None,
        help="Hard Track B worst-case USD sub-cap (Phase-1 default: 30.00; Phase-2 default: 58.00).",
    )
    parser.add_argument(
        "--output-dir",
        type=Path,
        default=None,
        help="Directory for staged JSONL inputs, state.json, manifests, and verified outputs (Phase-1 default: staged; Phase-2 default: staged_phase2).",
    )
    parser.add_argument(
        "--key-path",
        type=Path,
        default=DEFAULT_KEY_PATH,
        help="Path to 0600 Meta API key file (default: $HOME/Documents/aletheia/setup/chabi/meta.txt).",
    )
    parser.add_argument(
        "--require-llm-prefix",
        action="store_true",
        default=False,
        help="Require legacy 'LLM|' token prefix when loading credential file (disabled by default for current api.meta.ai tokens).",
    )
    parser.add_argument(
        "--skip-key-stat",
        action="store_true",
        default=False,
        help="Skip metadata-only key stat in --dry-run (for isolated unit tests).",
    )
    parser.add_argument(
        "--poll",
        action="store_true",
        default=False,
        help="In --live mode, round-robin poll submitted batches until completion and download/verify outputs.",
    )
    parser.add_argument(
        "--poll-interval-sec",
        type=int,
        default=15,
        help=f"Polling interval in seconds when --poll is enabled ([{MIN_POLL_INTERVAL_SEC}, {MAX_POLL_INTERVAL_SEC}], default: 15).",
    )
    parser.add_argument(
        "--max-polls",
        type=int,
        default=40,
        help=f"Maximum round-robin polling rounds ([{MIN_MAX_POLLS}, {MAX_MAX_POLLS}], default: 40).",
    )
    parser.add_argument(
        "--run-live-lean",
        action="store_true",
        default=False,
        help="Run local Lean 4.36.0 + leanchecker --fresh Victory Auditor on downloaded Track B proofs.",
    )
    parser.add_argument(
        "--leanchecker-timeout-sec",
        type=int,
        default=DEFAULT_LEANCHECKER_TIMEOUT_SEC,
        help=f"Base timeout in seconds for batched leanchecker --fresh verification (default: {DEFAULT_LEANCHECKER_TIMEOUT_SEC}).",
    )
    parser.add_argument(
        "--mode",
        choices=("batch", "chat"),
        default="batch",
        help="Execution transport: 'batch' (/v1/batches) or 'chat' (bounded-concurrency POST /v1/chat/completions).",
    )
    parser.add_argument(
        "--concurrency",
        type=int,
        default=DEFAULT_CHAT_CONCURRENCY,
        help=f"Bounded worker concurrency for --mode chat ([{MIN_CHAT_CONCURRENCY}, {MAX_CHAT_CONCURRENCY}], default: {DEFAULT_CHAT_CONCURRENCY}).",
    )
    parser.add_argument(
        "--max-rows",
        type=int,
        default=None,
        help="Optional canary row cap for --mode chat (selects deterministic prefix of N rows across chosen shards).",
    )
    parser.add_argument(
        "--only-shard",
        type=str,
        default=None,
        help="Optional single shard batch_key filter (e.g., track_b_ember_stem_p1) for targeted canaries.",
    )
    parser.add_argument(
        "--exclude-models",
        action="append",
        default=None,
        help="Optional model name(s) to exclude from active staging/dispatch (comma-separated or repeated, e.g., --exclude-models muse-wonder-1.0).",
    )
    parser.add_argument(
        "--chat-timeout-sec",
        type=int,
        default=DEFAULT_CHAT_TIMEOUT_SEC,
        help=f"Per-request HTTP timeout in seconds for --mode chat ([1, 600], default: {DEFAULT_CHAT_TIMEOUT_SEC}).",
    )
    parser.add_argument(
        "--chat-max-retries",
        type=int,
        default=DEFAULT_CHAT_MAX_RETRIES,
        help=f"Max retries on HTTP 429/5xx for --mode chat ([0, {MAX_CHAT_MAX_RETRIES}], default: {DEFAULT_CHAT_MAX_RETRIES}).",
    )
    parser.add_argument(
        "--retry-ambiguous",
        action="store_true",
        default=False,
        help="Explicit opt-in override for --mode chat to retry rows tombstoned as ambiguous_billed (default: skip fail-closed).",
    )
    parser.add_argument(
        "--verify-chat-offline",
        action="store_true",
        default=False,
        help="Offline mode: verify already-saved --mode chat results_chat/ shards and update state.json/verified_outputs ($0, 0 HTTP, never reads API key).",
    )
    parser.add_argument(
        "--verify-output-jsonl",
        type=Path,
        default=None,
        help="Offline mode: validate, deduplicate, and optionally Lean-verify a downloaded batch JSONL ($0, 0 HTTP).",
    )
    parser.add_argument(
        "--verify-track",
        choices=("track_a", "track_b"),
        default="track_a",
        help="Track schema to apply with --verify-output-jsonl (default: track_a).",
    )
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    parser = build_arg_parser()
    args = parser.parse_args(argv)
    active_api_key: str | None = None
    try:
        # Strict mode & dual-gate enforcement BEFORE any I/O or network call.
        if args.confirm_live_spend and not args.live:
            raise SecurityGuardError(
                "ERR_LIVE_FLAG_REQUIRED",
                "--confirm-live-spend cannot be used without --live",
            )
        if args.live and not args.confirm_live_spend:
            raise SecurityGuardError(
                "ERR_CONFIRM_LIVE_SPEND_REQUIRED",
                "live submission blocked fail-closed: pass BOTH --live and --confirm-live-spend",
            )
        if args.live and args.dry_run:
            raise SecurityGuardError(
                "ERR_MUTUALLY_EXCLUSIVE_MODES",
                "cannot pass both --live and --dry-run",
            )
        if args.probe_readonly and args.live:
            raise SecurityGuardError(
                "ERR_MUTUALLY_EXCLUSIVE_MODES",
                "cannot pass both --probe-readonly and --live",
            )
        if args.verify_chat_offline:
            require(
                args.mode == "chat",
                "ERR_VERIFY_CHAT_OFFLINE_MODE",
                "--verify-chat-offline requires --mode chat",
                SecurityGuardError,
            )
            require(
                not args.live
                and not args.confirm_live_spend
                and not args.probe_readonly
                and not args.dry_run
                and args.verify_output_jsonl is None,
                "ERR_MUTUALLY_EXCLUSIVE_MODES",
                "--verify-chat-offline cannot be combined with --live, --confirm-live-spend, --probe-readonly, --dry-run, or --verify-output-jsonl",
                SecurityGuardError,
            )

        is_phase2 = bool(args.phase2 or args.phase2_canary)
        if args.canary_rows_per_model is not None:
            require(
                args.phase2_canary,
                "ERR_CANARY_ROWS_REQUIRES_FLAG",
                "--canary-rows-per-model requires --phase2-canary",
                SecurityGuardError,
            )
        canary_rpm: int | None = None
        if args.phase2_canary:
            require(
                args.mode == "chat",
                "ERR_PHASE2_CANARY_CHAT_ONLY",
                "--phase2-canary requires --mode chat",
                SecurityGuardError,
            )
            require(
                args.max_rows is None,
                "ERR_MUTUALLY_EXCLUSIVE_MODES",
                "cannot combine --phase2-canary with --max-rows; use --canary-rows-per-model",
                SecurityGuardError,
            )
            canary_rpm = (
                PHASE2_CANARY_MAX_ROWS_PER_MODEL
                if args.canary_rows_per_model is None
                else require_exact_int(args.canary_rows_per_model, "canary_rows_per_model")
            )
            require(
                1 <= canary_rpm <= PHASE2_CANARY_MAX_ROWS_PER_MODEL,
                "ERR_CANARY_ROWS_LIMIT",
                f"--canary-rows-per-model {canary_rpm} outside [1, {PHASE2_CANARY_MAX_ROWS_PER_MODEL}]",
                SchemaValidationError,
            )

        effective_output_dir: Path = (
            args.output_dir
            if args.output_dir is not None
            else (DEFAULT_PHASE2_OUTPUT_DIR if is_phase2 else DEFAULT_OUTPUT_DIR)
        )
        effective_phase1_dir: Path | None = (
            args.phase1_dir if args.phase1_dir is not None else (DEFAULT_OUTPUT_DIR if is_phase2 else None)
        )
        require_phase1_disk = args.phase1_dir is not None
        if is_phase2 and effective_phase1_dir is not None:
            _require_phase2_output_dir_disjoint(effective_output_dir, effective_phase1_dir)

        if args.max_rows is not None:
            require(
                args.mode == "chat",
                "ERR_MAX_ROWS_CHAT_ONLY",
                "--max-rows is only supported with --mode chat",
                SecurityGuardError,
            )
            mr = require_exact_int(args.max_rows, "max_rows")
            require(
                1 <= mr <= 100_000,
                "ERR_MAX_ROWS_RANGE",
                f"--max-rows {mr} outside [1, 100000]",
                SchemaValidationError,
            )

        excluded_models = parse_exclude_models(args.exclude_models)
        specs = (
            select_specs(args.track, only_shard=args.only_shard, phase=2)
            if is_phase2
            else select_specs(args.track, only_shard=args.only_shard)
        )
        if excluded_models:
            specs = filter_specs_excluding_models(specs, excluded_models)

        if is_phase2:
            is_p2_canary_like = bool(args.phase2_canary or args.max_rows is not None)
            if args.phase2_canary and canary_rpm is not None:
                default_p2_budget = select_phase2_canary_default_budget(specs, canary_rpm)
            elif args.max_rows is not None:
                default_p2_budget = select_phase2_max_rows_default_budget(
                    specs,
                    require_exact_int(args.max_rows, "max_rows"),
                )
            else:
                default_p2_budget = PHASE2_HARD_BUDGET_CEILING_USD
            max_budget = (
                parse_usd_fraction(args.max_budget_usd, "max_budget_usd")
                if args.max_budget_usd is not None
                else default_p2_budget
            )
            track_a_cap = (
                parse_usd_fraction(args.track_a_cap_usd, "track_a_cap_usd")
                if args.track_a_cap_usd is not None
                else PHASE2_DEFAULT_TRACK_A_CAP_USD
            )
            track_b_cap = (
                parse_usd_fraction(args.track_b_cap_usd, "track_b_cap_usd")
                if args.track_b_cap_usd is not None
                else (max_budget if is_p2_canary_like else PHASE2_DEFAULT_TRACK_B_CAP_USD)
            )
            validate_phase2_budget_caps(
                max_budget_usd=max_budget,
                track_a_cap_usd=track_a_cap,
                track_b_cap_usd=track_b_cap,
                canary_mode=is_p2_canary_like,
            )
        else:
            max_budget = parse_usd_fraction(
                args.max_budget_usd if args.max_budget_usd is not None else "60.00",
                "max_budget_usd",
            )
            track_a_cap = parse_usd_fraction(
                args.track_a_cap_usd if args.track_a_cap_usd is not None else "30.00",
                "track_a_cap_usd",
            )
            track_b_cap = parse_usd_fraction(
                args.track_b_cap_usd if args.track_b_cap_usd is not None else "30.00",
                "track_b_cap_usd",
            )

        conc = require_exact_int(args.concurrency, "concurrency")
        require(
            MIN_CHAT_CONCURRENCY <= conc <= MAX_CHAT_CONCURRENCY,
            "ERR_CONCURRENCY_RANGE",
            f"--concurrency {conc} outside [{MIN_CHAT_CONCURRENCY}, {MAX_CHAT_CONCURRENCY}]",
            SchemaValidationError,
        )
        chat_retries = require_exact_int(args.chat_max_retries, "chat_max_retries")
        require(
            0 <= chat_retries <= MAX_CHAT_MAX_RETRIES,
            "ERR_CHAT_RETRY_RANGE",
            f"--chat-max-retries {chat_retries} outside [0, {MAX_CHAT_MAX_RETRIES}]",
            SchemaValidationError,
        )
        chat_timeout = require_exact_int(args.chat_timeout_sec, "chat_timeout_sec")
        require(
            1 <= chat_timeout <= 600,
            "ERR_TIMEOUT_RANGE",
            f"--chat-timeout-sec {chat_timeout} outside [1, 600]",
            SchemaValidationError,
        )
        if args.retry_ambiguous:
            require(
                args.mode == "chat",
                "ERR_RETRY_AMBIGUOUS_CHAT_ONLY",
                "--retry-ambiguous is only supported with --mode chat",
                SecurityGuardError,
            )

        if args.verify_output_jsonl is not None:
            require(
                not args.live and not args.probe_readonly,
                "ERR_MUTUALLY_EXCLUSIVE_MODES",
                "--verify-output-jsonl cannot be combined with --live or --probe-readonly",
                SecurityGuardError,
            )
            with acquire_output_dir_lock(effective_output_dir):
                raw_bytes = read_regular_file_bytes(args.verify_output_jsonl)
                try:
                    raw_text = raw_bytes.decode("utf-8", errors="strict").replace("\r\n", "\n")
                except UnicodeDecodeError as exc:
                    raise SafeIOError("ERR_FILE_NON_UTF8", "verify input file is not valid UTF-8") from exc
                accepted, summary = verify_and_deduplicate_jsonl(
                    raw_text.splitlines(),
                    track=args.verify_track,
                    run_live_lean=args.run_live_lean,
                    run_leanchecker=args.run_live_lean,
                    leanchecker_timeout_sec=args.leanchecker_timeout_sec,
                )
                overall_ok = (len(accepted) > 0) and (not summary.get("toolchain_missing"))
                ver_out = effective_output_dir / "verified_outputs" / f"{args.verify_output_jsonl.stem}_verified.jsonl"
                if overall_ok:
                    write_lf_file_atomic(ver_out, b"".join(canonical_json_bytes(r) for r in accepted))
                else:
                    _remove_regular_file_nofollow(ver_out)
                result = {
                    "schema_version": SCHEMA_VERSION,
                    "mode": "verify_offline",
                    "overall_pass": overall_ok,
                    "network_calls": 0,
                    "live_spend_usd": "0.000000",
                    "summary": summary,
                }
                sys.stdout.write(canonical_json_bytes(result).decode("utf-8"))
                return 0 if overall_ok else 1

        if args.verify_chat_offline:
            result = execute_live_chat(
                client=None,
                specs=specs,
                output_dir=effective_output_dir,
                max_budget_usd=max_budget,
                track_a_cap_usd=track_a_cap,
                track_b_cap_usd=track_b_cap,
                concurrency=conc,
                max_rows=args.max_rows,
                max_retries=chat_retries,
                retry_ambiguous=args.retry_ambiguous,
                run_live_lean=args.run_live_lean,
                run_leanchecker=args.run_live_lean,
                leanchecker_timeout_sec=args.leanchecker_timeout_sec,
                offline_verify_only=True,
                phase2_mode=is_phase2,
                phase1_dir=effective_phase1_dir,
                require_phase1_disk=require_phase1_disk,
                canary_rows_per_model=canary_rpm,
                exclude_models=excluded_models or None,
            )
            sys.stdout.write(canonical_json_bytes(result).decode("utf-8"))
            return 0 if result.get("overall_pass") is True else 1

        if args.probe_readonly:
            active_api_key = load_meta_api_key(args.key_path, require_llm_prefix=args.require_llm_prefix)
            client = MetaBatchHTTPClient(active_api_key)
            result = client.probe_readonly()
            sys.stdout.write(canonical_json_bytes(result).decode("utf-8"))
            return 0

        if args.live:
            if is_phase2 and not args.phase2_canary:
                p2_state_path = effective_output_dir / "state.json"
                require(
                    p2_state_path.exists(),
                    "ERR_PHASE2_CANARY_REQUIRED",
                    (
                        "Phase-2 live dispatch blocked before key read: state.json missing; "
                        "run --phase2 --phase2-canary --mode chat --live --confirm-live-spend first"
                    ),
                    SecurityGuardError,
                )
                validate_phase2_three_family_canary_receipt(
                    load_json_strict(p2_state_path),
                    required_models=frozenset(s.model for s in specs),
                )
            active_api_key = load_meta_api_key(args.key_path, require_llm_prefix=args.require_llm_prefix)
            if args.mode == "chat":
                client = MetaBatchHTTPClient(active_api_key, timeout_sec=chat_timeout)
                result = execute_live_chat(
                    client=client,
                    specs=specs,
                    output_dir=effective_output_dir,
                    max_budget_usd=max_budget,
                    track_a_cap_usd=track_a_cap,
                    track_b_cap_usd=track_b_cap,
                    concurrency=conc,
                    max_rows=args.max_rows,
                    max_retries=chat_retries,
                    retry_ambiguous=args.retry_ambiguous,
                    run_live_lean=args.run_live_lean,
                    run_leanchecker=args.run_live_lean,
                    leanchecker_timeout_sec=args.leanchecker_timeout_sec,
                    phase2_mode=is_phase2,
                    phase1_dir=effective_phase1_dir,
                    require_phase1_disk=require_phase1_disk,
                    canary_rows_per_model=canary_rpm,
                    exclude_models=excluded_models or None,
                )
            else:
                client = MetaBatchHTTPClient(active_api_key)
                result = execute_live_batches(
                    client=client,
                    specs=specs,
                    output_dir=effective_output_dir,
                    max_budget_usd=max_budget,
                    track_a_cap_usd=track_a_cap,
                    track_b_cap_usd=track_b_cap,
                    poll_batches=args.poll,
                    poll_interval_sec=args.poll_interval_sec,
                    max_polls=args.max_polls,
                    run_live_lean=args.run_live_lean,
                    run_leanchecker=args.run_live_lean,
                    leanchecker_timeout_sec=args.leanchecker_timeout_sec,
                    phase2_mode=is_phase2,
                    phase1_dir=effective_phase1_dir,
                    require_phase1_disk=require_phase1_disk,
                    exclude_models=excluded_models or None,
                )
            sys.stdout.write(canonical_json_bytes(result).decode("utf-8"))
            return 0 if result.get("overall_pass") is True else 1

        # Default: strictly zero-HTTP --dry-run
        if args.mode == "chat":
            report = run_chat_dry_run(
                specs=specs,
                output_dir=effective_output_dir,
                key_path=args.key_path,
                skip_key_stat=args.skip_key_stat,
                max_budget_usd=max_budget,
                track_a_cap_usd=track_a_cap,
                track_b_cap_usd=track_b_cap,
                concurrency=conc,
                max_rows=args.max_rows,
                phase2_mode=is_phase2,
                phase1_dir=effective_phase1_dir,
                require_phase1_disk=require_phase1_disk,
                canary_rows_per_model=canary_rpm,
                exclude_models=excluded_models or None,
            )
        else:
            report = run_dry_run(
                specs=specs,
                output_dir=effective_output_dir,
                key_path=args.key_path,
                skip_key_stat=args.skip_key_stat,
                max_budget_usd=max_budget,
                track_a_cap_usd=track_a_cap,
                track_b_cap_usd=track_b_cap,
                phase2_mode=is_phase2,
                phase1_dir=effective_phase1_dir,
                require_phase1_disk=require_phase1_disk,
                exclude_models=excluded_models or None,
            )
        sys.stdout.write(canonical_json_bytes(report).decode("utf-8"))
        return 0
    except Wave2Error as exc:
        err_obj = {
            "overall_pass": False,
            "error_code": exc.code,
            "error_message": redact_secrets(str(exc), active_api_key),
        }
        sys.stdout.write(canonical_json_bytes(err_obj).decode("utf-8"))
        return 1
    except Exception as exc:
        # P2-3: Never leak unredacted stack trace or non-JSON stdout on unexpected top-level exceptions.
        err_obj = {
            "overall_pass": False,
            "error_code": "ERR_UNEXPECTED",
            "error_message": redact_secrets(f"{type(exc).__name__}: {exc}", active_api_key),
        }
        sys.stdout.write(canonical_json_bytes(err_obj).decode("utf-8"))
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
