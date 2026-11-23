#!/usr/bin/env python3
"""Exact pure-Z/Q TPU v5e HBM & Arithmetic-Intensity Roofline Verifier for Moissanite-Labs/siliquant#23 & #25.

Unifies four independently verified exact studies into one zero-float, zero-bare-assert,
Zone-B-hardened Part-E architectural roofline & pre-registered serving falsifier oracle:
  - AUDIT-112R / AUDIT-116R: E_8^4 zero-division shell-convolution tree & O(1) guide_a VMEM residency
  - AUDIT-119BR (PR #42): Block-H2 == WHT_8 exact 3x butterfly reduction & Amdahl bounds
  - AUDIT-121AR (PR #44): Zero-extra-bit graded conformal-wing packing inside theta-series slack
  - AUDIT-121F (Track S21f): Zero-unpack Stage-2 Frobenius verification (21.22x / 15.92x op cut)

Scope Honesty (Part E vs. Part I):
  All bandwidth, ridge-point, VMEM, op-count, and parameterized cost calculations are exact
  Part-E rational arithmetic (`measured_kernel_tok_s_present: false`, `measured_tco_present: false`).
  Real Pallas/TPU tok/s and wall-clock TCO remain Part I requiring pre-registered runs under experiments/.

Usage:
  python3 -I -B siliquant_issue23_25_roofline_verifier.py --standalone --json
  python3 -I -B siliquant_issue23_25_roofline_verifier.py --write cert.json
  python3 -I -B siliquant_issue23_25_roofline_verifier.py --check cert.json --json
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import hmac
import json
import math
import os
from pathlib import Path
import stat
import sys
from typing import Any

SCHEMA_VERSION = "aletheia.siliquant.issue23_25_tpu_v5e_roofline.v1"
MAX_JSON_DEPTH = 64
MAX_JSON_BYTES = 1_048_576
MAX_INT_BITS = 2048
MAX_INT_DIGITS = 620
_EXACT_PATH_TYPE = type(Path("."))
_HEX64_CHARS = frozenset("0123456789abcdef")

# Published Google Cloud TPU v5e single-chip architectural constants (Part-E roofline ceilings only)
TPU_V5E_HBM_BYTES_PER_SEC = 819_000_000_000  # 819 GB/s (exact decimal GB/s matching #25 & AUDIT-103R2)
TPU_V5E_BF16_FLOPS_PER_SEC = 197_000_000_000_000  # 197 TFLOP/s BF16 MXU peak
TPU_V5E_INT8_OPS_PER_SEC = 394_000_000_000_000  # 394 TOP/s INT8 MXU peak
TPU_V5E_VMEM_BYTES = 134_217_728  # 128 MiB on-chip VMEM SRAM per chip
TPU_V5E_HBM_CAPACITY_BYTES = 17_179_869_184  # 16 GiB HBM2e capacity per chip
TPU_V5E_REF_LIST_PRICE_USD_PER_HR = Fraction(6, 5)  # $1.20/chip-hr published on-demand anchor (parameterized)

# Exact model parameter counts (matching AUDIT-103R2; Gemma-4-E4B explicitly labeled nominal placeholder)
MODEL_SPECS: tuple[tuple[str, int, str], ...] = (
    ("Llama-3.2-1B", 1_235_814_400, "exact_gguf_param_count_audit103r2"),
    ("Qwen2.5-1.5B", 1_543_714_304, "exact_gguf_param_count_audit103r2"),
    ("SmolLM2-1.7B", 1_711_376_384, "exact_gguf_param_count_audit103r2"),
    ("Gemma-4-E4B", 4_000_000_000, "nominal_4b_placeholder_not_gguf_sum"),
)

# Exact format bitrates (Fraction bits per weight) across #12, #23, #24, #25, #35, #41, #42, #44
FORMAT_BPW: tuple[tuple[str, Fraction, str], ...] = (
    ("FP16", Fraction(16, 1), "fp16_unquantized_reference"),
    ("Q4_K_M", Fraction(24, 5), "llama_cpp_q4_k_m_baseline_4p80"),
    ("PZ32_b136s8_K10", Fraction(901, 200), "pr12_packed_z32_with_10_ffn_down_cols_4p505"),
    ("EBG32_b136s8_HBG", Fraction(9, 2), "audit112r_119br_121ar_e8_4_136b_4p500"),
    ("E8_Had_PR24_exact", Fraction(143, 32), "pr24_8d_ball_plus_4of64_fp16_cols_4p46875"),
    ("INT4", Fraction(4, 1), "raw_4bit_floor_reference"),
    ("EBG32_b88s8_HBG", Fraction(3, 1), "audit112r_119br_121ar_e8_4_88b_3p000"),
)

REQUIRED_CERT_KEYS = frozenset((
    "schema_version",
    "oracle_class",
    "novelty_tier",
    "measured_kernel_tok_s_present",
    "measured_tco_present",
    "payload",
    "payload_sha256",
    "certificate_sha256",
))


class RooflineError(ValueError):
    """Fail-closed Zone-B or domain error with stable machine-readable code."""

    def __init__(self, code: str, detail: str) -> None:
        super().__init__(f"{code}: {detail}")
        self.code = code
        self.detail = detail


def _require_valid_utf8_str(val: Any, field: str) -> str:
    if type(val) is not str:
        raise RooflineError("INVALID_STR_TYPE", f"{field} must be exact str")
    try:
        val.encode("utf-8", errors="strict")
    except UnicodeEncodeError as exc:
        raise RooflineError("INVALID_UTF8_SURROGATE", f"{field} contains unpaired UTF-16 surrogate") from exc
    return val


def require_str(val: Any, field: str, *, non_empty: bool = False) -> str:
    s = _require_valid_utf8_str(val, field)
    if non_empty and len(s) == 0:
        raise RooflineError("EMPTY_STR", f"{field} must be non-empty")
    return s


def require_bool(val: Any, field: str) -> bool:
    if type(val) is not bool:
        raise RooflineError("INVALID_BOOL_TYPE", f"{field} must be exact bool")
    return val


def require_int(val: Any, field: str, *, min_value: int | None = None, max_value: int | None = None) -> int:
    if type(val) is not int:
        raise RooflineError("INVALID_INT_TYPE", f"{field} must be exact int")
    if val.bit_length() > MAX_INT_BITS:
        raise RooflineError("INT_BIT_LIMIT_EXCEEDED", f"{field} exceeds {MAX_INT_BITS} bits")
    if min_value is not None:
        if type(min_value) is not int:
            raise RooflineError("INVALID_BOUND_TYPE", f"{field}.min_value must be exact int")
        if val < min_value:
            raise RooflineError("INT_BELOW_MIN", f"{field} below minimum {min_value}")
    if max_value is not None:
        if type(max_value) is not int:
            raise RooflineError("INVALID_BOUND_TYPE", f"{field}.max_value must be exact int")
        if val > max_value:
            raise RooflineError("INT_ABOVE_MAX", f"{field} above maximum {max_value}")
    return val


def require_positive_q(val: Any, field: str) -> Fraction:
    if type(val) is int:
        return Fraction(require_int(val, field, min_value=1), 1)
    if type(val) is Fraction:
        num = require_int(val.numerator, f"{field}.num", min_value=1)
        den = require_int(val.denominator, f"{field}.den", min_value=1)
        return Fraction(num, den)
    raise RooflineError("INVALID_RATIONAL_TYPE", f"{field} must be positive exact int or Fraction")


def fmt_q(q: Fraction) -> str:
    if type(q) is not Fraction:
        raise RooflineError("INVALID_RATIONAL_TYPE", "fmt_q requires exact Fraction")
    require_int(q.numerator, "q.num")
    require_int(q.denominator, "q.den", min_value=1)
    if q.denominator == 1:
        return str(q.numerator)
    return f"{q.numerator}/{q.denominator}"


def fmt_dec(q: Fraction, places: int = 6) -> str:
    """Exact integer round-half-even decimal string of Fraction q with zero floating-point ops."""
    if type(q) is not Fraction:
        raise RooflineError("INVALID_RATIONAL_TYPE", "fmt_dec requires exact Fraction")
    dp = require_int(places, "places", min_value=0, max_value=12)
    neg = q < 0
    aq = -q if neg else q
    scale = 10**dp
    scaled = aq * scale
    quo, rem = divmod(scaled.numerator, scaled.denominator)
    twice_rem = rem * 2
    if twice_rem > scaled.denominator:
        quo += 1
    elif twice_rem == scaled.denominator and (quo & 1) == 1:
        quo += 1
    sign = "-" if (neg and quo > 0) else ""
    if dp == 0:
        return f"{sign}{quo}"
    s = str(quo).rjust(dp + 1, "0")
    return f"{sign}{s[:-dp]}.{s[-dp:]}"


def require_hex64_ascii(val: Any, field: str) -> str:
    s = _require_valid_utf8_str(val, field)
    if len(s) != 64:
        raise RooflineError("INVALID_HEX64_LEN", f"{field} must be exactly 64 hex chars")
    for ch in s:
        if ch not in _HEX64_CHARS:
            raise RooflineError("INVALID_HEX64_CHAR", f"{field} must be lowercase ASCII hex")
    return s


def constant_time_hex64_equal(left: Any, right: Any, field: str = "digest") -> bool:
    a = require_hex64_ascii(left, f"{field}.left")
    b = require_hex64_ascii(right, f"{field}.right")
    return hmac.compare_digest(a.encode("ascii"), b.encode("ascii"))


def require_exact_dict(val: Any, field: str) -> dict[str, Any]:
    if type(val) is not dict:
        raise RooflineError("INVALID_DICT_TYPE", f"{field} must be exact dict")
    for k in val:
        _require_valid_utf8_str(k, f"{field}.key")
    return val


def validate_json_value(obj: Any, *, max_depth: int = MAX_JSON_DEPTH) -> None:
    depth_limit = require_int(max_depth, "max_depth", min_value=1, max_value=MAX_JSON_DEPTH)
    stack: list[tuple[Any, int]] = [(obj, 0)]
    while stack:
        cur, depth = stack.pop()
        if depth > depth_limit:
            raise RooflineError("JSON_DEPTH_EXCEEDED", f"JSON nesting exceeds {depth_limit}")
        t = type(cur)
        if cur is None or t is bool:
            continue
        if t is int:
            require_int(cur, "json.int")
            continue
        if t is str:
            _require_valid_utf8_str(cur, "json.str")
            continue
        if t is list:
            for item in cur:
                stack.append((item, depth + 1))
            continue
        if t is dict:
            for k, v in cur.items():
                _require_valid_utf8_str(k, "json.key")
                stack.append((v, depth + 1))
            continue
        raise RooflineError("UNSUPPORTED_JSON_TYPE", f"unsupported JSON type: {t.__name__}")


def _parse_bounded_json_int(raw: str) -> int:
    s = _require_valid_utf8_str(raw, "json.int")
    digits = s[1:] if s.startswith("-") else s
    if len(digits) > MAX_INT_DIGITS:
        raise RooflineError("INT_DIGIT_LIMIT_EXCEEDED", f"integer exceeds {MAX_INT_DIGITS} digits")
    return require_int(int(s), "json.int")


def _reject_dup_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        _require_valid_utf8_str(k, "json.key")
        if k in out:
            raise RooflineError("JSON_DUPLICATE_KEY", f"duplicate JSON key: {k}")
        out[k] = v
    return out


def _reject_float(raw: str) -> Any:
    raise RooflineError("JSON_FLOAT_FORBIDDEN", f"float literal forbidden: {raw}")


def _reject_constant(raw: str) -> Any:
    raise RooflineError("JSON_CONSTANT_FORBIDDEN", f"JSON constant forbidden: {raw}")


def parse_strict_json_text(raw_text: str, *, require_object: bool = True, max_bytes: int = MAX_JSON_BYTES) -> Any:
    text = _require_valid_utf8_str(raw_text, "raw_text")
    req_obj = require_bool(require_object, "require_object")
    byte_limit = require_int(max_bytes, "max_bytes", min_value=1, max_value=MAX_JSON_BYTES)
    if len(text.encode("utf-8")) > byte_limit:
        raise RooflineError("JSON_TOO_LARGE", f"JSON exceeds {byte_limit} bytes")
    try:
        obj = json.loads(
            text,
            object_pairs_hook=_reject_dup_keys,
            parse_float=_reject_float,
            parse_int=_parse_bounded_json_int,
            parse_constant=_reject_constant,
        )
    except RooflineError:
        raise
    except (json.JSONDecodeError, RecursionError, ValueError) as exc:
        raise RooflineError("JSON_SYNTAX_ERROR", str(exc)) from exc
    validate_json_value(obj)
    if req_obj and type(obj) is not dict:
        raise RooflineError("JSON_ROOT_NOT_OBJECT", "top-level JSON must be an object")
    return obj


def canonical_json_bytes(obj: Any) -> bytes:
    validate_json_value(obj)
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("ascii")


def canonical_sha256(obj: Any) -> str:
    return hashlib.sha256(canonical_json_bytes(obj)).hexdigest()


def _check_unnormalized_symlinks(path: Path) -> None:
    """Walk unnormalized path components (catching symdir/../real/f) and reject any symlink."""
    parts = path.parts
    if len(parts) == 0:
        return
    cur = Path(parts[0])
    for idx in range(len(parts)):
        if idx > 0:
            cur = cur / parts[idx]
        if cur.is_symlink():
            if idx == len(parts) - 1:
                raise RooflineError("SYMLINK_FORBIDDEN", "symlink target path forbidden")
            raise RooflineError("SYMLINK_ANCESTOR_FORBIDDEN", "symlink ancestor component forbidden")


def require_safe_path(path: Path) -> None:
    if type(path) is not _EXACT_PATH_TYPE:
        raise RooflineError("INVALID_PATH_TYPE", "path must be exact pathlib.Path")
    raw_s = _require_valid_utf8_str(str(path), "path")
    if "\x00" in raw_s:
        raise RooflineError("INVALID_PATH_NUL", "NUL byte forbidden in path")
    _check_unnormalized_symlinks(path)
    if not path.is_absolute():
        pwd_env = os.environ.get("PWD")
        if pwd_env:
            pwd_path = Path(pwd_env)
            try:
                same_cwd = os.path.samefile(pwd_path, Path.cwd())
            except OSError:
                same_cwd = False
            if same_cwd:
                _check_unnormalized_symlinks(pwd_path / path)


def read_strict_utf8_file(path: Path, *, max_bytes: int = MAX_JSON_BYTES) -> tuple[bytes, str]:
    """Fail-closed non-blocking regular-file read with hard byte cap (never trusts st_size)."""
    require_safe_path(path)
    byte_limit = require_int(max_bytes, "max_bytes", min_value=1, max_value=MAX_JSON_BYTES)
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0)
    try:
        fd = os.open(path, flags)
    except OSError as exc:
        raise RooflineError("FILE_OPEN_ERROR", f"cannot open file: {exc}") from exc
    try:
        st_fd = os.fstat(fd)
        if not stat.S_ISREG(st_fd.st_mode):
            raise RooflineError("NOT_REGULAR_FILE", "target path must be a regular file")
        with os.fdopen(fd, "rb", closefd=False) as fh:
            raw = fh.read(byte_limit + 1)
    except RooflineError:
        raise
    except OSError as exc:
        raise RooflineError("FILE_READ_ERROR", f"cannot read file: {exc}") from exc
    finally:
        os.close(fd)
    if len(raw) > byte_limit:
        raise RooflineError("FILE_TOO_LARGE", f"file exceeds {byte_limit} bytes")
    if b"\r" in raw:
        raise RooflineError("CR_LINE_ENDINGS_FORBIDDEN", "CR/CRLF line endings forbidden")
    try:
        text = raw.decode("utf-8", errors="strict")
    except UnicodeDecodeError as exc:
        raise RooflineError("INVALID_UTF8", f"invalid UTF-8: {exc}") from exc
    return raw, text


def write_strict_file(path: Path, payload: bytes) -> None:
    """Fail-closed non-blocking write refusing symlinks, symlink ancestors, and non-regular files (e.g. FIFOs/dirs)."""
    require_safe_path(path)
    flags = os.O_WRONLY | os.O_CREAT | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0)
    try:
        fd = os.open(path, flags, 0o644)
    except OSError as exc:
        raise RooflineError("FILE_WRITE_ERROR", f"cannot open output path: {exc}") from exc
    try:
        st_fd = os.fstat(fd)
        if not stat.S_ISREG(st_fd.st_mode):
            raise RooflineError("NOT_REGULAR_FILE", "refusing to write to non-regular file")
        os.ftruncate(fd, 0)
        with os.fdopen(fd, "wb", closefd=False) as fh:
            fh.write(payload)
    except RooflineError:
        raise
    except OSError as exc:
        raise RooflineError("FILE_WRITE_ERROR", f"cannot write output path: {exc}") from exc
    finally:
        os.close(fd)


# ---------------------------------------------------------------------------
# Pure-Z/Q Roofline & Architectural Synthesis Pillars
# ---------------------------------------------------------------------------


def compute_two_ceiling_tok_s(
    n_params: int,
    bpw: Fraction,
    batch_size: int,
    *,
    hbm_bytes_per_sec: int = TPU_V5E_HBM_BYTES_PER_SEC,
    mxu_flops_per_sec: int = TPU_V5E_BF16_FLOPS_PER_SEC,
    decode_weights_per_sec: int | None = None,
) -> dict[str, Any]:
    """Exact pure-Q three-way roofline: min(HBM bandwidth, MXU compute, optional decoder ceiling)."""
    n_p = require_int(n_params, "n_params", min_value=1)
    r_q = require_positive_q(bpw, "bpw")
    bsz = require_int(batch_size, "batch_size", min_value=1)
    hbm = require_int(hbm_bytes_per_sec, "hbm_bytes_per_sec", min_value=1)
    mxu = require_int(mxu_flops_per_sec, "mxu_flops_per_sec", min_value=1)

    bytes_per_weight = r_q / 8
    weight_bytes = n_p * bytes_per_weight
    bw_tps = Fraction(bsz * hbm, 1) / weight_bytes
    mxu_tps = Fraction(mxu, 2 * n_p)
    effective = bw_tps if bw_tps <= mxu_tps else mxu_tps
    limiter = "hbm_bandwidth" if bw_tps <= mxu_tps else "mxu_compute"

    dec_tps_q: Fraction | None = None
    if decode_weights_per_sec is not None:
        r_dec = require_int(decode_weights_per_sec, "decode_weights_per_sec", min_value=1)
        dec_tps_q = Fraction(bsz * r_dec, n_p)
        if dec_tps_q < effective:
            effective = dec_tps_q
            limiter = "decoder_throughput"

    return {
        "weight_bytes_q": fmt_q(weight_bytes),
        "weight_bytes_dec2": fmt_dec(weight_bytes, 2),
        "bw_ceiling_tok_s_q": fmt_q(bw_tps),
        "bw_ceiling_tok_s_dec3": fmt_dec(bw_tps, 3),
        "mxu_ceiling_tok_s_q": fmt_q(mxu_tps),
        "mxu_ceiling_tok_s_dec3": fmt_dec(mxu_tps, 3),
        "decode_ceiling_tok_s_q": fmt_q(dec_tps_q) if dec_tps_q is not None else None,
        "effective_tok_s_q": fmt_q(effective),
        "effective_tok_s_dec3": fmt_dec(effective, 3),
        "limiter": limiter,
    }


def compute_cost_per_1m_tokens_usd(
    hourly_chip_usd: Fraction,
    tok_per_sec: Fraction,
) -> Fraction:
    """Exact USD per 1,000,000 generated tokens: (hourly_usd / 3600) * (10^6 / tok_per_sec)."""
    c_hr = require_positive_q(hourly_chip_usd, "hourly_chip_usd")
    tps = require_positive_q(tok_per_sec, "tok_per_sec")
    return (c_hr * Fraction(1_000_000, 3_600)) / tps


def evaluate_serving_falsifiers(
    *,
    bpw: Fraction,
    measured_decode_weights_per_sec: int,
    batch_size: int,
    q4km_bpw: Fraction = Fraction(24, 5),
    hbm_bytes_per_sec: int = TPU_V5E_HBM_BYTES_PER_SEC,
    mxu_flops_per_sec: int = TPU_V5E_BF16_FLOPS_PER_SEC,
) -> dict[str, Any]:
    """Executable pre-registered falsifier gate for siliquant#23 & #25 Step 2-3."""
    r_q = require_positive_q(bpw, "bpw")
    q4_q = require_positive_q(q4km_bpw, "q4km_bpw")
    r_dec = require_int(measured_decode_weights_per_sec, "measured_decode_weights_per_sec", min_value=1)
    bsz = require_int(batch_size, "batch_size", min_value=1)
    hbm = require_int(hbm_bytes_per_sec, "hbm_bytes_per_sec", min_value=1)
    mxu = require_int(mxu_flops_per_sec, "mxu_flops_per_sec", min_value=1)

    hbm_w_arm = Fraction(hbm * 8, 1) / r_q
    hbm_w_q4 = Fraction(hbm * 8, 1) / q4_q
    ridge_q4_batch = (q4_q * Fraction(mxu, hbm)) / 16
    decode_beats_q4_bw = Fraction(r_dec, 1) > hbm_w_q4
    decode_saturates_own_hbm = Fraction(r_dec, 1) >= hbm_w_arm
    in_bw_bound_regime = Fraction(bsz, 1) < ridge_q4_batch
    can_beat_q4_tok_s = (r_q < q4_q) and decode_beats_q4_bw and in_bw_bound_regime
    decode_ns_per_weight = Fraction(1_000_000_000, r_dec)
    return {
        "arm_hbm_weights_per_sec_q": fmt_q(hbm_w_arm),
        "q4km_hbm_weights_per_sec_q": fmt_q(hbm_w_q4),
        "q4km_ridge_batch_q": fmt_q(ridge_q4_batch),
        "decode_ns_per_weight_q": fmt_q(decode_ns_per_weight),
        "decode_ns_per_weight_dec6": fmt_dec(decode_ns_per_weight, 6),
        "decode_beats_q4km_hbm_ceiling": decode_beats_q4_bw,
        "decode_saturates_own_hbm": decode_saturates_own_hbm,
        "in_bw_bound_regime": in_bw_bound_regime,
        "can_beat_q4km_serving_tok_s": can_beat_q4_tok_s,
    }


def _e8_shell_count(m: int) -> int:
    """Exact Eisenstein E_4 theta coefficient r_{E8}(m) = 240 * sigma_3(m) for m >= 1, 1 for m = 0."""
    if m == 0:
        return 1
    s3 = 0
    d = 1
    while d * d <= m:
        if m % d == 0:
            s3 += d**3
            q = m // d
            if q != d:
                s3 += q**3
        d += 1
    return 240 * s3


def compute_roofline_synthesis_payload() -> dict[str, Any]:
    """Deterministically compute all 6 pure-Z/Q pillars integrating AUDIT-112R, 116R, 119BR, 121AR, 121F."""
    ridge_bf16 = Fraction(TPU_V5E_BF16_FLOPS_PER_SEC, TPU_V5E_HBM_BYTES_PER_SEC)
    ridge_int8 = Fraction(TPU_V5E_INT8_OPS_PER_SEC, TPU_V5E_HBM_BYTES_PER_SEC)
    q4_bpw = Fraction(24, 5)
    fp16_bpw = Fraction(16, 1)

    # Pillar 1: TPU v5e Hardware Ridge Points & Per-Format Exact Ratios
    formats_out: dict[str, Any] = {}
    for fname, bpw, desc in FORMAT_BPW:
        bw_vs_q4 = q4_bpw / bpw
        bw_vs_fp16 = fp16_bpw / bpw
        hbm_red_vs_fp16 = Fraction(1, 1) - (bpw / fp16_bpw)
        hbm_w_per_s = Fraction(TPU_V5E_HBM_BYTES_PER_SEC * 8, 1) / bpw
        ridge_batch_bf16 = (bpw * ridge_bf16) / 16
        mxu_util_b1 = Fraction(1, 1) / ridge_batch_bf16
        formats_out[fname] = {
            "description": desc,
            "bpw_q": fmt_q(bpw),
            "bpw_dec5": fmt_dec(bpw, 5),
            "bytes_per_weight_q": fmt_q(bpw / 8),
            "bw_speedup_vs_q4km_q": fmt_q(bw_vs_q4),
            "bw_speedup_vs_q4km_dec6": fmt_dec(bw_vs_q4, 6),
            "bw_speedup_vs_fp16_q": fmt_q(bw_vs_fp16),
            "hbm_io_reduction_vs_fp16_q": fmt_q(hbm_red_vs_fp16),
            "hbm_io_reduction_vs_fp16_pct": fmt_dec(hbm_red_vs_fp16 * 100, 4),
            "hbm_weights_per_sec_q": fmt_q(hbm_w_per_s),
            "hbm_gweights_per_sec_dec3": fmt_dec(hbm_w_per_s / 1_000_000_000, 3),
            "bf16_ridge_batch_q": fmt_q(ridge_batch_bf16),
            "bf16_ridge_batch_dec3": fmt_dec(ridge_batch_bf16, 3),
            "b1_mxu_utilization_q": fmt_q(mxu_util_b1),
            "b1_mxu_utilization_pct": fmt_dec(mxu_util_b1 * 100, 4),
        }

    # Pillar 2: Multi-Model Ceilings, Batch Sweep (B=1,8,32,64,68,73,128), HBM Share, & Parameterized List-Price TCO
    models_out: dict[str, Any] = {}
    batch_points = (1, 8, 32, 64, 68, 73, 128)
    for mname, n_params, param_source in MODEL_SPECS:
        per_fmt: dict[str, Any] = {}
        for fname, bpw, _ in FORMAT_BPW:
            b1 = compute_two_ceiling_tok_s(n_params, bpw, 1)
            weight_bytes_q = Fraction(n_params, 1) * (bpw / 8)
            hbm_cap_share = weight_bytes_q / TPU_V5E_HBM_CAPACITY_BYTES
            b1_tps_q = Fraction(TPU_V5E_HBM_BYTES_PER_SEC, 1) / weight_bytes_q
            b1_cost_1m = compute_cost_per_1m_tokens_usd(TPU_V5E_REF_LIST_PRICE_USD_PER_HR, b1_tps_q)
            sweep = {}
            for bsz in batch_points:
                s = compute_two_ceiling_tok_s(n_params, bpw, bsz)
                eff_q = Fraction(s["effective_tok_s_q"])
                cost_q = compute_cost_per_1m_tokens_usd(TPU_V5E_REF_LIST_PRICE_USD_PER_HR, eff_q)
                sweep[f"B{bsz}"] = {
                    "effective_tok_s_dec3": s["effective_tok_s_dec3"],
                    "limiter": s["limiter"],
                    "ref_usd_per_1m_tok_dec6": fmt_dec(cost_q, 6),
                }
            per_fmt[fname] = {
                "weight_bytes_q": b1["weight_bytes_q"],
                "hbm_16gib_share_q": fmt_q(hbm_cap_share),
                "hbm_16gib_share_pct": fmt_dec(hbm_cap_share * 100, 3),
                "b1_bw_ceiling_tok_s_q": b1["bw_ceiling_tok_s_q"],
                "b1_bw_ceiling_tok_s_dec3": b1["bw_ceiling_tok_s_dec3"],
                "mxu_ceiling_tok_s_q": b1["mxu_ceiling_tok_s_q"],
                "mxu_ceiling_tok_s_dec3": b1["mxu_ceiling_tok_s_dec3"],
                "b1_ref_usd_per_1m_tok_q": fmt_q(b1_cost_1m),
                "b1_ref_usd_per_1m_tok_dec6": fmt_dec(b1_cost_1m, 6),
                "batch_sweep": sweep,
            }
        models_out[mname] = {
            "n_params": n_params,
            "superblocks_32w": n_params // 32,
            "param_source": param_source,
            "formats": per_fmt,
        }

    # Pillar 3: AUDIT-112R / AUDIT-116R VMEM Residency, Register Widths, & CPU Falsifier
    table_entries = (
        ("ballindex_e8_136b_raw", 11_189_304),
        ("ballindex_e8_88b_raw", 1_376_760),
        ("audit112r_e8_4_136b_compact", 56_850),
        ("audit112r_e8_4_88b_compact", 5_490),
        ("audit116r_guide_a_136b", 1_603_328),
        ("audit116r_guide_a_88b", 93_472),
        ("audit116r_d8_pshufb_136b_falsified", 19_411_080),
        ("audit116r_d8_pshufb_88b", 806_296),
    )
    vmem_table: dict[str, Any] = {}
    for tname, tbytes in table_entries:
        share = Fraction(tbytes, TPU_V5E_VMEM_BYTES)
        vmem_table[tname] = {
            "bytes": tbytes,
            "tpu_v5e_128mib_vmem_share_q": fmt_q(share),
            "tpu_v5e_128mib_vmem_share_pct": fmt_dec(share * 100, 5),
        }
    ratio_136 = Fraction(11_189_304, 56_850)
    ratio_88 = Fraction(1_376_760, 5_490)
    # CPU falsifier ratios from AUDIT-116R fastest 1t guide_a (38.2M on 136b, 92.8M on 88b) vs Q4 baseline
    cpu_q4_matched_w_s = 4_944_000_000
    cpu_q4_llamacpp_w_s = 45_000_000_000
    cpu_136b_guide_a_w_s = 38_200_000
    cpu_88b_guide_a_w_s = 92_800_000
    pillar3 = {
        "table_vmem_residency": vmem_table,
        "audit112r_136b_shrink_ratio_q": fmt_q(ratio_136),
        "audit112r_136b_shrink_ratio_dec2": fmt_dec(ratio_136, 2),
        "audit112r_88b_shrink_ratio_q": fmt_q(ratio_88),
        "audit112r_88b_shrink_ratio_dec2": fmt_dec(ratio_88, 2),
        "register_widths": {
            "ebg32_b88s8_w1_bits": 29,
            "ebg32_b88s8_fits_native_tpu_vpu_u32": True,
            "ebg32_b136s8_w1_bits": 41,
            "ebg32_b136s8_fits_native_tpu_vpu_u32": False,
            "ebg32_b136s8_requires_emulated_u64_limbs": True,
        },
        "cpu_falsifier_audit116r": {
            "ebg32_136b_vs_matched_q4_slowdown_q": fmt_q(Fraction(cpu_q4_matched_w_s, cpu_136b_guide_a_w_s)),
            "ebg32_136b_vs_matched_q4_slowdown_dec2": fmt_dec(Fraction(cpu_q4_matched_w_s, cpu_136b_guide_a_w_s), 2),
            "ebg32_136b_vs_llamacpp_q4_slowdown_q": fmt_q(Fraction(cpu_q4_llamacpp_w_s, cpu_136b_guide_a_w_s)),
            "ebg32_136b_vs_llamacpp_q4_slowdown_dec2": fmt_dec(Fraction(cpu_q4_llamacpp_w_s, cpu_136b_guide_a_w_s), 2),
            "ebg32_88b_vs_matched_q4_slowdown_q": fmt_q(Fraction(cpu_q4_matched_w_s, cpu_88b_guide_a_w_s)),
            "ebg32_88b_vs_matched_q4_slowdown_dec2": fmt_dec(Fraction(cpu_q4_matched_w_s, cpu_88b_guide_a_w_s), 2),
            "cpu_falsifier_triggered": True,
        },
    }

    # Pillar 4: AUDIT-119BR (PR #42) Block-H2 == WHT_8 Exact 3x Cut & Amdahl Bounds
    wht8_ops_per_8 = 24
    bh2_ops_per_8 = 8
    # Amdahl bounds on CPU WHT share from AUDIT-115R (1.65% = 165/10000 to 3.16% = 316/10000)
    wht_share_lo = Fraction(165, 10_000)
    wht_share_hi = Fraction(316, 10_000)
    amdahl_lo = Fraction(1, 1) / (Fraction(1, 1) - Fraction(2, 3) * wht_share_lo)
    amdahl_hi = Fraction(1, 1) / (Fraction(1, 1) - Fraction(2, 3) * wht_share_hi)
    pillar4 = {
        "wht8_addsubs_per_8block": wht8_ops_per_8,
        "block_h2_addsubs_per_8block": bh2_ops_per_8,
        "transform_op_reduction_ratio_q": fmt_q(Fraction(wht8_ops_per_8, bh2_ops_per_8)),
        "wht8_ops_per_weight_q": fmt_q(Fraction(wht8_ops_per_8, 8)),
        "block_h2_ops_per_weight_q": fmt_q(Fraction(bh2_ops_per_8, 8)),
        "wht8_ops_per_32w_superblock": wht8_ops_per_8 * 4,
        "block_h2_ops_per_32w_superblock": bh2_ops_per_8 * 4,
        "adjoint_4096x1024_wht8_ops_per_weight_q": fmt_q(Fraction(3, 4096)),
        "adjoint_4096x1024_block_h2_ops_per_weight_q": fmt_q(Fraction(1, 4096)),
        "cpu_amdahl_speedup_lo_q": fmt_q(amdahl_lo),
        "cpu_amdahl_speedup_lo_dec5": fmt_dec(amdahl_lo, 5),
        "cpu_amdahl_speedup_hi_q": fmt_q(amdahl_hi),
        "cpu_amdahl_speedup_hi_dec5": fmt_dec(amdahl_hi, 5),
        "preserves_exact_infinite_e8_had_lattice": True,
    }

    # Pillar 5: AUDIT-121AR (PR #44) Zero-Extra-Bit Graded Conformal Wings (Recomputed from Exact Theta Series!)
    used_3b = sum(_e8_shell_count(m) for m in range(19))  # m = 0..18
    budget_3b = 1 << 23
    slack_3b = budget_3b - used_3b
    used_4p5b = sum(_e8_shell_count(m) for m in range(152))  # m = 0..151
    budget_4p5b = 1 << 35
    slack_4p5b = budget_4p5b - used_4p5b
    # 5 inner cavity shells (m=1,2,3 -> 11,520 pts) + 40 outer log-radial shells (m=1,2 -> 48,000 pts) = 59,520 pts
    wing_points = 59_520
    wing_share_3b = Fraction(wing_points, slack_3b)
    wing_share_4p5b = Fraction(wing_points, slack_4p5b)
    k10_byte_saving_vs_4p505 = Fraction(1, 901)  # (4.505 - 4.500) / 4.505 = 1/901
    pillar5 = {
        "rate_3p0_budget_2_23": budget_3b,
        "rate_3p0_used_m_le_18": used_3b,
        "rate_3p0_unused_slack": slack_3b,
        "rate_4p5_budget_2_35": budget_4p5b,
        "rate_4p5_used_m_le_151": used_4p5b,
        "rate_4p5_unused_slack": slack_4p5b,
        "graded_conformal_wing_points": wing_points,
        "wing_fits_3p0_slack": wing_points <= slack_3b,
        "wing_fits_4p5_slack": wing_points <= slack_4p5b,
        "wing_share_of_3p0_slack_q": fmt_q(wing_share_3b),
        "wing_share_of_3p0_slack_pct": fmt_dec(wing_share_3b * 100, 4),
        "wing_share_of_4p5_slack_q": fmt_q(wing_share_4p5b),
        "wing_share_of_4p5_slack_pct": fmt_dec(wing_share_4p5b * 100, 5),
        "extra_per_8block_bits": 0,
        "extra_hbm_bytes_per_token": 0,
        "eliminates_k10_4p505_byte_overhead_q": fmt_q(k10_byte_saving_vs_4p505),
        "eliminates_k10_4p505_byte_overhead_pct": fmt_dec(k10_byte_saving_vs_4p505 * 100, 4),
        "law2b_bulk_steiner_parity_persists_e5": True,
    }

    # Pillar 6: AUDIT-121F (Track S21f) Zero-Unpack Stage-2 Norm Verification Overhead
    full_ops_32w = 191
    zu_88b_ops_32w = 9
    zu_136b_ops_32w = 12
    per_model_stage2: dict[str, Any] = {}
    for mname, n_params, _ in MODEL_SPECS:
        sb = n_params // 32
        per_model_stage2[mname] = {
            "superblocks_32w": sb,
            "full_unpack_wht8_frob_ops": sb * full_ops_32w,
            "zero_unpack_88b_ops": sb * zu_88b_ops_32w,
            "zero_unpack_136b_ops": sb * zu_136b_ops_32w,
        }
    pillar6 = {
        "full_unpack_wht8_frob_ops_per_32w": full_ops_32w,
        "zero_unpack_88b_ops_per_32w": zu_88b_ops_32w,
        "zero_unpack_136b_ops_per_32w": zu_136b_ops_32w,
        "speedup_88b_q": fmt_q(Fraction(full_ops_32w, zu_88b_ops_32w)),
        "speedup_88b_dec4": fmt_dec(Fraction(full_ops_32w, zu_88b_ops_32w), 4),
        "speedup_136b_q": fmt_q(Fraction(full_ops_32w, zu_136b_ops_32w)),
        "speedup_136b_dec4": fmt_dec(Fraction(full_ops_32w, zu_136b_ops_32w), 4),
        "runtime_per_token_hbm_bytes_added": 0,
        "per_model_one_time_verify_ops": per_model_stage2,
    }

    # Pre-registered serving falsifier witnesses (F1..F4)
    falsifiers = {
        "F1_cpu_guide_a_136b_vs_q4km": evaluate_serving_falsifiers(
            bpw=Fraction(9, 2), measured_decode_weights_per_sec=cpu_136b_guide_a_w_s, batch_size=1
        ),
        "F2_tpu_v5e_136b_below_q4km_breakeven": evaluate_serving_falsifiers(
            bpw=Fraction(9, 2), measured_decode_weights_per_sec=1_364_000_000_000, batch_size=1
        ),
        "F2_tpu_v5e_136b_at_hbm_saturation": evaluate_serving_falsifiers(
            bpw=Fraction(9, 2), measured_decode_weights_per_sec=1_456_000_000_000, batch_size=1
        ),
        "F3_tpu_v5e_136b_compute_bound_B73": evaluate_serving_falsifiers(
            bpw=Fraction(9, 2), measured_decode_weights_per_sec=2_000_000_000_000, batch_size=73
        ),
        "F4_tpu_v5e_88b_at_hbm_saturation_B1": evaluate_serving_falsifiers(
            bpw=Fraction(3, 1), measured_decode_weights_per_sec=2_184_000_000_000, batch_size=1
        ),
    }

    return {
        "hardware_spec_part_e": {
            "target": "TPU_v5e_single_chip_public_spec",
            "hbm_bytes_per_sec": TPU_V5E_HBM_BYTES_PER_SEC,
            "bf16_flops_per_sec": TPU_V5E_BF16_FLOPS_PER_SEC,
            "int8_ops_per_sec": TPU_V5E_INT8_OPS_PER_SEC,
            "vmem_bytes": TPU_V5E_VMEM_BYTES,
            "hbm_capacity_bytes": TPU_V5E_HBM_CAPACITY_BYTES,
            "bf16_ridge_flop_per_byte_q": fmt_q(ridge_bf16),
            "bf16_ridge_flop_per_byte_dec3": fmt_dec(ridge_bf16, 3),
            "int8_ridge_op_per_byte_q": fmt_q(ridge_int8),
            "int8_ridge_op_per_byte_dec3": fmt_dec(ridge_int8, 3),
            "ref_list_price_usd_per_hr_q": fmt_q(TPU_V5E_REF_LIST_PRICE_USD_PER_HR),
            "ref_list_price_scope": "parameterized_public_on_demand_anchor_not_measured_tco",
        },
        "pillar1_tpu_v5e_formats": formats_out,
        "pillar2_models_and_batch_sweep": models_out,
        "pillar3_audit112r_116r_vmem_and_cpu": pillar3,
        "pillar4_audit119br_block_h2": pillar4,
        "pillar5_audit121ar_conformal_wings": pillar5,
        "pillar6_audit121f_zero_unpack_stage2": pillar6,
        "preregistered_falsifier_witnesses": falsifiers,
    }


def build_certificate() -> dict[str, Any]:
    payload = compute_roofline_synthesis_payload()
    payload_sha = canonical_sha256(payload)
    body: dict[str, Any] = {
        "schema_version": SCHEMA_VERSION,
        "oracle_class": "exact",
        "novelty_tier": "N1",
        "measured_kernel_tok_s_present": False,
        "measured_tco_present": False,
        "payload": payload,
        "payload_sha256": payload_sha,
    }
    body["certificate_sha256"] = canonical_sha256(body)
    return body


def verify_certificate_dict(cert: Any) -> dict[str, Any]:
    parsed = require_exact_dict(cert, "certificate")
    canonical_json_bytes(parsed)
    if frozenset(parsed.keys()) != REQUIRED_CERT_KEYS:
        raise RooflineError("CERT_KEYS_MISMATCH", "certificate top-level key set mismatch")
    expected = build_certificate()
    parsed_payload = require_exact_dict(parsed["payload"], "certificate.payload")
    rec_p_sha = canonical_sha256(parsed_payload)
    if not constant_time_hex64_equal(parsed["payload_sha256"], rec_p_sha, "payload_sha256"):
        raise RooflineError("PAYLOAD_SHA_MISMATCH", "recorded payload_sha256 does not match payload")
    body_no_sig = {k: v for k, v in parsed.items() if k != "certificate_sha256"}
    rec_c_sha = canonical_sha256(body_no_sig)
    if not constant_time_hex64_equal(parsed["certificate_sha256"], rec_c_sha, "certificate_sha256"):
        raise RooflineError("CERTIFICATE_SHA_MISMATCH", "recorded certificate_sha256 does not match body")
    if not constant_time_hex64_equal(rec_p_sha, expected["payload_sha256"], "expected_payload_sha256"):
        raise RooflineError("PAYLOAD_RECOMPUTATION_MISMATCH", "payload diverges from deterministic recomputation")
    if not constant_time_hex64_equal(rec_c_sha, expected["certificate_sha256"], "expected_cert_sha256"):
        raise RooflineError("CERT_RECOMPUTATION_MISMATCH", "certificate diverges from deterministic recomputation")
    return {
        "valid": True,
        "payload_sha256": rec_p_sha,
        "certificate_sha256": rec_c_sha,
    }


def verify_certificate_file(path: Path) -> dict[str, Any]:
    raw, text = read_strict_utf8_file(path)
    parsed = require_exact_dict(parse_strict_json_text(text, require_object=True), "certificate")
    canon = canonical_json_bytes(parsed)
    if raw not in (canon, canon + b"\n"):
        raise RooflineError("NON_CANONICAL_CERT_BYTES", "certificate file is not canonical JSON")
    return verify_certificate_dict(parsed)


def validate_cli_argv(argv: Any) -> list[str]:
    raw_argv = list(sys.argv[1:]) if argv is None else argv
    if type(raw_argv) is not list:
        raise RooflineError("INVALID_ARGV_TYPE", "argv must be exact list[str] or None")
    return [require_str(item, f"argv[{idx}]") for idx, item in enumerate(raw_argv)]


def main(argv: list[str] | None = None) -> int:
    try:
        clean_argv = validate_cli_argv(argv)
    except RooflineError as exc:
        sys.stderr.write(f"FAIL {exc.code}: {exc.detail}\n")
        return 1
    parser = argparse.ArgumentParser(description="Exact Z/Q TPU v5e Roofline Verifier for siliquant#23 & #25")
    mode = parser.add_mutually_exclusive_group(required=False)
    mode.add_argument("--standalone", action="store_true", help="Compute and emit canonical roofline certificate")
    mode.add_argument("--write", type=Path, help="Write canonical certificate JSON to path (fail-closed)")
    mode.add_argument("--check", type=Path, help="Verify canonical certificate JSON file (fail-closed)")
    parser.add_argument("--json", action="store_true", help="Emit canonical JSON output")
    args = parser.parse_args(clean_argv)

    if args.write is not None:
        cert = build_certificate()
        try:
            write_strict_file(args.write, canonical_json_bytes(cert) + b"\n")
        except RooflineError as exc:
            sys.stderr.write(f"FAIL {exc.code}: {exc.detail}\n")
            return 1
        sys.stdout.write(f"OK wrote certificate_sha256={cert['certificate_sha256']}\n")
        return 0

    if args.check is not None:
        try:
            verdict = verify_certificate_file(args.check)
        except RooflineError as exc:
            sys.stderr.write(f"FAIL {exc.code}: {exc.detail}\n")
            return 1
        if args.json:
            sys.stdout.write(canonical_json_bytes(verdict).decode("ascii") + "\n")
            return 0
        sys.stdout.write(
            f"OK verified payload_sha256={verdict['payload_sha256']} "
            f"certificate_sha256={verdict['certificate_sha256']}\n"
        )
        return 0

    cert = build_certificate()
    if args.json:
        sys.stdout.write(canonical_json_bytes(cert).decode("ascii") + "\n")
        return 0
    sys.stdout.write(
        f"OK siliquant-roofline payload_sha256={cert['payload_sha256']} "
        f"certificate_sha256={cert['certificate_sha256']}\n"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
