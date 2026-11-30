#!/usr/bin/env python3
"""Track S232 (Silqing-2.0) Bare-Metal sm_86 + AVX-512 Build, Eval & Audit Verifier.

Modes:
  --cpu-selftest : Pure-CPU exact-Q algebra, AST/hygiene guards, C11/AVX-512/ASan/SASS
                   build checks, and >= 64 R5 must-fail negative-control probes.
  --torch-selftest: Lightweight CPU PyTorch parity check for FP8 E4M3FN/E5M2,
                    H_8 x Had.16.3 rotated-domain attention (incl. dist>=1024 zero-mask),
                    dataset anchors, and report rendering.
  --stage-ref    : Isolated GPU subprocess generating exact FP32 Inkling2LoopForCausalLM
                   reference logits for B=1, B=16 (pos=0 & 0..7), B=2 (pos=0..259),
                   and B=1 (pos=0..1030, dist>=1024).
  --run-live-gpu : Solo RTX 3080 live verification (FP32 parity + B=2 cure + pos=1030,
                   WT2_val cal, WT2 T=2048, GSM8K, Countdown, Passkey N=40, ARC-Easy N=64,
                   T=32K fit, matched-horizon 100 Hz NVML benchmarks) writing
                   STAGE1_VERDICT.json & STAGE1_REPORT.md.
  --check        : Pure-stdlib deterministic offline audit (3x -I bit-identical) re-deriving
                   all exact-Q proofs, NVML/Kirchhoff invariants, 26 anchors, kill gates,
                   strict JSON parity, and bound report table.
  --check-staging: Verify staging-silqing-2.0 SHA256SUMS, config.json, and receipt parity.
"""

from __future__ import annotations

import argparse
import ast
import copy
import ctypes
from fractions import Fraction
import gc
import hashlib
import json
import math
import os
from pathlib import Path
import random
import re
import secrets
import stat
import struct
import subprocess
import sys
import tempfile
import time
from typing import Any

sys.dont_write_bytecode = True

TRACK_DIR = Path(__file__).resolve().parent
BUILD_DIR = Path("/tmp/s232_build")
HOME_DIR = Path.home()
SLQI_PATH = HOME_DIR / "hf-releases" / "staging-silqing-1.0" / "inkling2_formb.slqi"
STAGING_V2_DIR = HOME_DIR / "hf-releases" / "staging-silqing-2.0"
PREREG_PATH = TRACK_DIR / "PREREGISTRATION.json"
ARCH_PATH = TRACK_DIR / "ARCHITECTURE_SILQING_V2_0.md"
VERDICT_PATH = TRACK_DIR / "STAGE1_VERDICT.json"
REPORT_PATH = TRACK_DIR / "STAGE1_REPORT.md"

EXPECTED_PREREG_SHA256 = "7e4de3424c39728ac53d8391a6e5145a633e75519512c671baec3b2070ac027b"
EXPECTED_ARCH_SHA256 = "32340040acc688b858b26132f71a78cbbce8a66e16bcc65a822ca50c01adb9da"
EXPECTED_SLQI_SHA256 = "87457ec564907865a9a1ec49711c2e3a36d0451eaad814fd36768b44a3a0b1bf"
EXPECTED_SLQI_BYTES = 12067738528
EXPECTED_UPSTREAM_CFG_SHA256 = "a7a349601f0984c4abf999c480ef775d8567d21f5f84b4e8a3e035b44f288dc2"
KNOWN_THROTTLE_MASK = 0x7FF

HIDDEN_SIZE = 2304
MOE_INTER = 1152
NUM_LAYERS = 24
LOOP_START = 6
LOOP_END = 18
N_EXPERTS = 128
N_Q_HEADS = 24
N_KV_HEADS = 8
HEAD_DIM = 128
Q_DIM = 3072
KV_DIM = 1024
REL_DIM = 384
UNPADDED_VOCAB = 200058
PADDED_VOCAB = 201024
EOS_TOKEN_ID = 200006
MAX_JSON_BYTES = 32 * 1024 * 1024
MAX_INT_DIGITS = 200

ENERGY_CONTROL_TAG = "UNCONTROLLED_LAPTOP_NOT_CLAIMED"
ENERGY_DISCLAIMER = (
    "Energy readings are not guaranteed to be consistent due to uncontrollable variables "
    "(thermal state, ambient temperature, fan curve, and dynamic power limits)."
)

HAD163_ROW_NEG_MASKS: tuple[int, ...] = (
    0x0000, 0xAAAA, 0xCCCC, 0x6666, 0xF0F0, 0x5A5A, 0x3C3C, 0x9696,
    0xFF00, 0x17E8, 0x8B74, 0x639C, 0x2DD2, 0xC53A, 0x59A6, 0xB14E,
)

EXPECTED_TRACK_FILES: frozenset[str] = frozenset({
    "ARCHITECTURE_SILQING_V2_0.md",
    "Makefile",
    "PREREGISTRATION.json",
    "SILQING_REPO_SYNC_NOTES.md",
    "STAGE1_REPORT.md",
    "STAGE1_VERDICT.json",
    "silqing_arena.hpp",
    "silqing_avx512.c",
    "silqing_bench_sm86.cu",
    "silqing_engine.hpp",
    "silqing_kernels_sm86.cu",
    "silqing_runtime_sm86.cuh",
    "silqing_slqi.hpp",
    "test_s232_cpu.py",
    "verify_s232_silqing_v2.py",
})

EXACT_Q_ALLOWLIST_FUNCS: frozenset[str] = frozenset({
    "_splitmix64_exact",
    "_rademacher128_exact",
    "prove_h8_had163_exact_q",
    "prove_kv_bpw_and_arena_exact_q",
})

DISTRACTOR_SENTENCES: tuple[str, ...] = (
    "The grass is green. The sky is blue. The sun is yellow. Here we go. There and back again.",
    "Autumn leaves drift slowly across the quiet stone courtyard beneath pale gray clouds.",
    "A wooden sailboat glides past the harbor lighthouse as seagulls circle above the pier.",
    "Morning fog settles over the valley orchard before a gentle breeze clears the hillside.",
    "The library clock ticks softly while rain taps against tall arched windows.",
    "Freshly baked bread cools beside copper kettles on a wide oak kitchen counter.",
    "Small silver minnows dart between smooth pebbles in the shallow mountain creek.",
    "Lantern light flickers along the winding cobble path near the old botanical garden.",
    "Distant thunder rolls across the western ridge while swallows skim above the meadow.",
    "A ceramic teapot rests beside folded maps and brass compasses on the study desk.",
    "Pine needles carpet the narrow forest trail leading toward the northern overlook.",
    "Soft snow falls steadily over cedar rooftops under a calm winter twilight.",
)


class GateError(ValueError):
    """Structured fail-closed gate error tagged with a machine-readable code."""

    def __init__(self, code: str, msg: str) -> None:
        self.code = code
        self.msg = msg
        super().__init__(f"[{code}] {msg}")


def _require(cond: bool, code: str, msg: str) -> None:
    if not cond:
        raise GateError(code, msg)


def _require_strict_int(val: Any, code: str, label: str) -> int:
    _require(type(val) is int, code, f"{label} must be strict int, got {type(val).__name__}")
    return val


def _require_strict_bool(val: Any, code: str, label: str) -> bool:
    _require(type(val) is bool, code, f"{label} must be strict bool, got {type(val).__name__}")
    return val


def _require_finite(val: Any, code: str, label: str) -> float:
    _require(type(val) in (int, float), code, f"{label} must be numeric, got {type(val).__name__}")
    out = float(val)
    _require(math.isfinite(out), code, f"{label} non-finite: {val!r}")
    return out


# ----------------------------------------------------------------------------
# Hardened O_NOFOLLOW Ancestor-Walk I/O + Strict JSON Parsing & Equality
# ----------------------------------------------------------------------------

def _open_dir_nofollow(dir_path: Path) -> int:
    _require(hasattr(os, "O_NOFOLLOW") and hasattr(os, "O_DIRECTORY"), "NO_ONOF", "O_NOFOLLOW/O_DIRECTORY required")
    _require(not dir_path.is_symlink(), "SYMLINK_DIR", f"Symlink dir rejected: {dir_path.name}")
    parts = dir_path.parts
    _require(len(parts) > 0, "EMPTY_PATH", "Empty path")
    is_abs = dir_path.is_absolute()
    base_flags = os.O_RDONLY | os.O_DIRECTORY | os.O_CLOEXEC
    cur_fd = os.open("/" if is_abs else ".", base_flags)
    try:
        start_idx = 1 if is_abs else 0
        for comp in parts[start_idx:]:
            _require(comp not in ("", ".", ".."), "BAD_PATH_COMP", f"Invalid component: {comp!r}")
            nxt_fd = os.open(comp, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW | os.O_CLOEXEC, dir_fd=cur_fd)
            os.close(cur_fd)
            cur_fd = nxt_fd
        st = os.fstat(cur_fd)
        _require(stat.S_ISDIR(st.st_mode), "NOT_A_DIR", f"Not directory: {dir_path.name}")
        return cur_fd
    except Exception:
        os.close(cur_fd)
        raise


def _stat_unchanged(st1: Any, st2: Any) -> bool:
    return (
        st1.st_dev == st2.st_dev
        and st1.st_ino == st2.st_ino
        and st1.st_size == st2.st_size
        and st1.st_mtime_ns == st2.st_mtime_ns
        and st1.st_ctime_ns == st2.st_ctime_ns
    )


def _write_temp_bytes_nofollow(path: Path, raw: bytes) -> None:
    parent_fd = _open_dir_nofollow(path.parent)
    try:
        flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW | os.O_CLOEXEC
        fd = os.open(path.name, flags, 0o600, dir_fd=parent_fd)
        try:
            view = memoryview(raw)
            written = 0
            while written < len(raw):
                n = os.write(fd, view[written:])
                _require(n > 0, "SHORT_WRITE", f"Short write to {path.name}")
                written += n
        finally:
            os.close(fd)
    finally:
        os.close(parent_fd)


def _read_regular_bytes_nofollow(path: Path, max_bytes: int = MAX_JSON_BYTES) -> bytes:
    _require(not path.is_symlink(), "SYMLINK_FILE", f"Symlink file rejected: {path.name}")
    parent_fd = _open_dir_nofollow(path.parent)
    try:
        flags = os.O_RDONLY | os.O_NOFOLLOW | os.O_CLOEXEC
        if hasattr(os, "O_NONBLOCK"):
            flags |= os.O_NONBLOCK
        fd = os.open(path.name, flags, dir_fd=parent_fd)
        try:
            st1 = os.fstat(fd)
            _require(stat.S_ISREG(st1.st_mode), "NOT_REG_FILE", f"Not regular file: {path.name}")
            _require(st1.st_size <= max_bytes, "FILE_TOO_LARGE", f"{path.name} size {st1.st_size} > {max_bytes}")
            chunks: list[bytes] = []
            total = 0
            while True:
                blk = os.read(fd, 1024 * 1024)
                if not blk:
                    break
                total += len(blk)
                _require(total <= max_bytes, "FILE_TOO_LARGE", f"{path.name} read > {max_bytes}")
                chunks.append(blk)
            st2 = os.fstat(fd)
            _require(
                _stat_unchanged(st1, st2),
                "FILE_TOCTOU",
                f"File mutated during read: {path.name}",
            )
            return b"".join(chunks)
        finally:
            os.close(fd)
    finally:
        os.close(parent_fd)


def _sha256_regular_nofollow(path: Path, max_bytes: int = 16 * 1024 * 1024 * 1024) -> tuple[str, int]:
    _require(not path.is_symlink(), "SYMLINK_FILE", f"Symlink file rejected: {path.name}")
    parent_fd = _open_dir_nofollow(path.parent)
    try:
        flags = os.O_RDONLY | os.O_NOFOLLOW | os.O_CLOEXEC
        if hasattr(os, "O_NONBLOCK"):
            flags |= os.O_NONBLOCK
        fd = os.open(path.name, flags, dir_fd=parent_fd)
        try:
            st1 = os.fstat(fd)
            _require(stat.S_ISREG(st1.st_mode), "NOT_REG_FILE", f"Not regular file: {path.name}")
            _require(st1.st_size <= max_bytes, "FILE_TOO_LARGE", f"{path.name} size > {max_bytes}")
            h = hashlib.sha256()
            total = 0
            while True:
                blk = os.read(fd, 8 * 1024 * 1024)
                if not blk:
                    break
                total += len(blk)
                h.update(blk)
            st2 = os.fstat(fd)
            _require(
                _stat_unchanged(st1, st2),
                "FILE_TOCTOU",
                f"File mutated during hash: {path.name}",
            )
            return h.hexdigest(), total
        finally:
            os.close(fd)
    finally:
        os.close(parent_fd)


def _atomic_write_text_nofollow(path: Path, text: str) -> None:
    _require("\r" not in text, "CR_IN_OUTPUT", f"Refusing CR in {path.name}")
    raw = text.encode("utf-8")
    parent_fd = _open_dir_nofollow(path.parent)
    tmp_name = f".{path.name}.tmp.{os.getpid()}.{secrets.token_hex(4)}"
    try:
        flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW | os.O_CLOEXEC
        fd = os.open(tmp_name, flags, 0o644, dir_fd=parent_fd)
        try:
            view = memoryview(raw)
            written = 0
            while written < len(raw):
                n = os.write(fd, view[written:])
                _require(n > 0, "SHORT_WRITE", f"Short write to {tmp_name}")
                written += n
            os.fsync(fd)
        finally:
            os.close(fd)
        os.replace(tmp_name, path.name, src_dir_fd=parent_fd, dst_dir_fd=parent_fd)
    except Exception:
        try:
            os.unlink(tmp_name, dir_fd=parent_fd)
        except OSError:
            pass
        raise
    finally:
        os.close(parent_fd)


def _strict_parse_float(tok: str) -> float:
    _require(len(tok) <= 64, "JSON_FLOAT_LEN", f"Float token too long: {tok!r}")
    val = float(tok)
    _require(math.isfinite(val), "JSON_NONFINITE_FLOAT", f"Non-finite float token: {tok!r}")
    stripped = tok.lstrip("+-")
    mant = stripped.split("e")[0].split("E")[0].replace(".", "")
    has_nonzero = any(ch in "123456789" for ch in mant)
    if has_nonzero and val == 0.0:
        raise GateError("JSON_FLOAT_UNDERFLOW", f"Float token underflowed to 0.0: {tok!r}")
    return val


def _strict_parse_int(tok: str) -> int:
    body = tok[1:] if tok.startswith("-") else tok
    _require(body.isascii() and body.isdigit() and len(body) <= MAX_INT_DIGITS, "JSON_BAD_INT", f"Bad int token: {tok!r}")
    return int(tok)


def _strict_no_dup_pairs(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise GateError("JSON_DUP_KEY", f"Duplicate JSON key: {k!r}")
        out[k] = v
    return out


def _strict_reject_const(tok: str) -> Any:
    raise GateError("JSON_BAD_CONST", f"Non-standard JSON constant rejected: {tok!r}")


def strict_json_loads(raw: bytes | str) -> Any:
    if isinstance(raw, bytes):
        _require(b"\r" not in raw, "JSON_CR_BYTE", "CR byte rejected in strict JSON")
        text = raw.decode("utf-8")
    else:
        _require("\r" not in raw, "JSON_CR_BYTE", "CR char rejected in strict JSON")
        text = raw
    try:
        return json.loads(
            text,
            parse_float=_strict_parse_float,
            parse_int=_strict_parse_int,
            parse_constant=_strict_reject_const,
            object_pairs_hook=_strict_no_dup_pairs,
        )
    except GateError:
        raise
    except Exception as exc:
        raise GateError("JSON_PARSE_ERR", f"Invalid JSON: {exc}") from exc


def canonical_json_bytes(obj: Any) -> bytes:
    text = json.dumps(obj, indent=2, sort_keys=True, allow_nan=False) + "\n"
    return text.encode("utf-8")


def payload_sha256(obj: Any) -> str:
    return hashlib.sha256(canonical_json_bytes(obj)).hexdigest()


def _strict_json_eq(a: Any, b: Any) -> bool:
    if type(a) is not type(b):
        return False
    if isinstance(a, dict):
        if len(a) != len(b) or set(a.keys()) != set(b.keys()):
            return False
        return all(_strict_json_eq(a[k], b[k]) for k in a)
    if isinstance(a, list):
        return len(a) == len(b) and all(_strict_json_eq(x, y) for x, y in zip(a, b, strict=True))
    if isinstance(a, float):
        if not (math.isfinite(a) and math.isfinite(b)):
            return False
        if a == 0.0 and b == 0.0:
            return math.copysign(1.0, a) == math.copysign(1.0, b)
        return a == b
    return a == b


# ----------------------------------------------------------------------------
# Exact-Q (Pure Fraction/Int) Algebra Proofs — Structural AST-Guarded Allowlist
# ----------------------------------------------------------------------------

def _splitmix64_exact(state: int) -> tuple[int, int]:
    mask64 = (1 << 64) - 1
    st = (state + 0x9E3779B97F4A7C15) & mask64
    z = ((st ^ (st >> 30)) * 0xBF58476D1CE4E5B9) & mask64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & mask64
    z = (z ^ (z >> 31)) & mask64
    return st, z


def _rademacher128_exact(seed: int) -> tuple[int, ...]:
    st = seed & ((1 << 64) - 1)
    out: list[int] = []
    for _ in range(128):
        st, z = _splitmix64_exact(st)
        out.append(-1 if (z & 1) else 1)
    return tuple(out)


def prove_h8_had163_exact_q(d_seed: int, s_seed: int) -> dict[str, Any]:
    """Pure integer/Fraction proof of Full-128D H_8 kron Had.16.3 orthogonality and flat crest=1."""
    d_vec = _rademacher128_exact(d_seed)
    s_vec = _rademacher128_exact(s_seed)

    h16: list[list[int]] = []
    for r in range(16):
        mask = HAD163_ROW_NEG_MASKS[r]
        h16.append([-1 if ((mask >> c) & 1) else 1 for c in range(16)])
    for i in range(16):
        for j in range(16):
            dot16 = sum(h16[i][k] * h16[j][k] for k in range(16))
            _require(dot16 == (16 if i == j else 0), "EXACT_H163_ORTHO", f"Had.16.3 dot ({i},{j})={dot16}")

    r_mat: list[list[int]] = [[0] * 128 for _ in range(128)]
    for row in range(128):
        br = row >> 4
        rr = row & 15
        for col in range(128):
            bc = col >> 4
            cc = col & 15
            h8 = -1 if ((br & bc).bit_count() & 1) else 1
            v = h8 * s_vec[bc * 16 + rr] * h16[rr][cc] * d_vec[col]
            _require(v in (-1, 1), "EXACT_NONFLAT", f"Non-flat entry at ({row},{col}): {v}")
            r_mat[row][col] = v

    for i in range(128):
        for j in range(128):
            dot_rr = sum(r_mat[i][k] * r_mat[j][k] for k in range(128))
            dot_rt = sum(r_mat[k][i] * r_mat[k][j] for k in range(128))
            tgt = 128 if i == j else 0
            _require(dot_rr == tgt and dot_rt == tgt, "EXACT_H8_HAD163_ORTHO", f"Ortho fail ({i},{j}): {dot_rr}/{dot_rt}")

    max_entry_sq = max(v * v for row in r_mat for v in row)
    mean_entry_sq = Fraction(sum(v * v for row in r_mat for v in row), 128 * 128)
    crest_sq = Fraction(max_entry_sq, 1) * Fraction(mean_entry_sq.denominator, mean_entry_sq.numerator)
    _require(crest_sq == Fraction(1, 1), "EXACT_CREST", f"Expected crest^2 == 1, got {crest_sq}")
    return {
        "crest_sq_exact": f"{crest_sq.numerator}/{crest_sq.denominator}",
        "flat_pm1_verified": True,
        "h8_had163_exact_orthogonal": True,
        "had163_16d_exact_orthogonal": True,
        "head_dim": 128,
        "r_rows_cols": 128,
    }


def prove_kv_bpw_and_arena_exact_q() -> dict[str, Any]:
    """Pure integer/Fraction proof of 3bK/2bV & 3bK/3bV exact bpw, compression, and T=32K/128K arena bytes."""
    k3_head_bytes = 48 + 1
    v2_head_bytes = 32 + 1
    v3_head_bytes = 48 + 1
    tok_3b2b = N_KV_HEADS * (k3_head_bytes + v2_head_bytes)
    tok_3b3b = N_KV_HEADS * (k3_head_bytes + v3_head_bytes)
    tok_bf16 = 2 * KV_DIM * 2
    tok_fp32 = 2 * KV_DIM * 4
    _require(tok_3b2b == 656 and tok_3b3b == 784 and tok_bf16 == 4096 and tok_fp32 == 8192, "EXACT_TOK_BYTES", "Mismatch")

    bpw_3b2b = Fraction(tok_3b2b * 8, 2 * KV_DIM)
    bpw_3b3b = Fraction(tok_3b3b * 8, 2 * KV_DIM)
    comp_3b2b = Fraction(tok_bf16, tok_3b2b)
    comp_3b3b = Fraction(tok_bf16, tok_3b3b)
    _require(bpw_3b2b == Fraction(41, 16), "EXACT_BPW_3B2B", f"Got {bpw_3b2b}")
    _require(bpw_3b3b == Fraction(49, 16), "EXACT_BPW_3B3B", f"Got {bpw_3b3b}")
    _require(comp_3b2b == Fraction(256, 41), "EXACT_COMP_3B2B", f"Got {comp_3b2b}")
    _require(comp_3b3b == Fraction(256, 49), "EXACT_COMP_3B3B", f"Got {comp_3b3b}")

    slots_32k = 8 * 32768 + 40 * 1024
    slots_128k = 8 * 131072 + 40 * 1024
    kv_bf16_32k = slots_32k * tok_bf16
    kv_3b2b_32k = slots_32k * tok_3b2b
    kv_3b3b_32k = slots_32k * tok_3b3b
    kv_3b2b_128k = slots_128k * tok_3b2b
    saved_3b2b_32k = kv_bf16_32k - kv_3b2b_32k
    saved_3b3b_32k = kv_bf16_32k - kv_3b3b_32k
    _require(kv_bf16_32k == 1241513984, "EXACT_BF16_32K", f"Got {kv_bf16_32k}")
    _require(kv_3b2b_32k == 198836224, "EXACT_3B2B_32K", f"Got {kv_3b2b_32k}")
    _require(kv_3b3b_32k == 237633536, "EXACT_3B3B_32K", f"Got {kv_3b3b_32k}")
    _require(saved_3b2b_32k == 1042677760, "EXACT_SAVED_3B2B", f"Got {saved_3b2b_32k}")
    _require(saved_3b3b_32k == 1003880448, "EXACT_SAVED_3B3B", f"Got {saved_3b3b_32k}")

    return {
        "bpw_3b2b_exact": f"{bpw_3b2b.numerator}/{bpw_3b2b.denominator}",
        "bpw_3b3b_exact": f"{bpw_3b3b.numerator}/{bpw_3b3b.denominator}",
        "comp_3b2b_vs_bf16_exact": f"{comp_3b2b.numerator}/{comp_3b2b.denominator}",
        "comp_3b3b_vs_bf16_exact": f"{comp_3b3b.numerator}/{comp_3b3b.denominator}",
        "kv_3b2b_128k_bytes": kv_3b2b_128k,
        "kv_3b2b_32k_bytes": kv_3b2b_32k,
        "kv_3b3b_32k_bytes": kv_3b3b_32k,
        "kv_bf16_32k_bytes": kv_bf16_32k,
        "saved_3b2b_32k_bytes": saved_3b2b_32k,
        "saved_3b3b_32k_bytes": saved_3b3b_32k,
        "tok_3b2b_bytes": tok_3b2b,
        "tok_3b3b_bytes": tok_3b3b,
    }


# ----------------------------------------------------------------------------
# Hardened AST Guard (Global + Exact-Q Structural Allowlist + Backprop/Dup-Def)
# ----------------------------------------------------------------------------

def _const_int_expr(node: ast.AST) -> int | None:
    if isinstance(node, ast.Constant) and type(node.value) is int:
        return node.value
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
        v = _const_int_expr(node.operand)
        if v is not None:
            return -v
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.UAdd):
        return _const_int_expr(node.operand)
    return None


def _const_str_expr(node: ast.AST) -> str | None:
    if isinstance(node, ast.Constant) and type(node.value) is str:
        return node.value
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Add):
        left = _const_str_expr(node.left)
        right = _const_str_expr(node.right)
        if left is not None and right is not None:
            return left + right
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Mod):
        fmt = _const_str_expr(node.left)
        if fmt is not None:
            r_str = _const_str_expr(node.right)
            if r_str is not None:
                try:
                    return fmt % r_str
                except (TypeError, ValueError):
                    return None
            r_int = _const_int_expr(node.right)
            if r_int is not None:
                try:
                    return fmt % r_int
                except (TypeError, ValueError):
                    return None
            if isinstance(node.right, ast.Tuple):
                vals: list[Any] = []
                for el in node.right.elts:
                    es = _const_str_expr(el)
                    if es is not None:
                        vals.append(es)
                    else:
                        ei = _const_int_expr(el)
                        if ei is None:
                            return None
                        vals.append(ei)
                try:
                    return fmt % tuple(vals)
                except (TypeError, ValueError):
                    return None
    if isinstance(node, ast.JoinedStr):
        parts: list[str] = []
        for v in node.values:
            if isinstance(v, ast.Constant) and type(v.value) is str:
                parts.append(v.value)
            elif isinstance(v, ast.FormattedValue):
                s = _const_str_expr(v.value)
                if s is None:
                    return None
                parts.append(s)
            else:
                return None
        return "".join(parts)
    if isinstance(node, ast.Subscript):
        base_str = _const_str_expr(node.value)
        if base_str is not None:
            idx = _const_int_expr(node.slice)
            if idx is not None and -len(base_str) <= idx < len(base_str):
                return base_str[idx]
            if isinstance(node.slice, ast.Slice):
                lo = None if node.slice.lower is None else _const_int_expr(node.slice.lower)
                hi = None if node.slice.upper is None else _const_int_expr(node.slice.upper)
                st = None if node.slice.step is None else _const_int_expr(node.slice.step)
                if (
                    (node.slice.lower is None or lo is not None)
                    and (node.slice.upper is None or hi is not None)
                    and (node.slice.step is None or (st is not None and st != 0))
                ):
                    return base_str[slice(lo, hi, st)]
        if isinstance(node.value, (ast.List, ast.Tuple)):
            idx = _const_int_expr(node.slice)
            if idx is not None and -len(node.value.elts) <= idx < len(node.value.elts):
                return _const_str_expr(node.value.elts[idx])
    if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute):
        attr = node.func.attr
        if attr == "join":
            sep = _const_str_expr(node.func.value)
            if sep is not None and len(node.args) == 1 and isinstance(node.args[0], (ast.List, ast.Tuple)):
                items = [_const_str_expr(el) for el in node.args[0].elts]
                if all(it is not None for it in items):
                    return sep.join(it for it in items if it is not None)
        elif attr == "format":
            fmt = _const_str_expr(node.func.value)
            if fmt is not None and "." not in fmt and "[" not in fmt:
                f_args: list[Any] = []
                for a in node.args:
                    sa = _const_str_expr(a)
                    if sa is not None:
                        f_args.append(sa)
                    else:
                        ia = _const_int_expr(a)
                        if ia is None:
                            return None
                        f_args.append(ia)
                f_kw: dict[str, Any] = {}
                for kw in node.keywords:
                    if kw.arg is None:
                        return None
                    sk = _const_str_expr(kw.value)
                    if sk is not None:
                        f_kw[kw.arg] = sk
                    else:
                        ik = _const_int_expr(kw.value)
                        if ik is None:
                            return None
                        f_kw[kw.arg] = ik
                try:
                    return fmt.format(*f_args, **f_kw)
                except (KeyError, IndexError, ValueError, TypeError):
                    return None
        elif attr == "replace" and len(node.args) == 2 and not node.keywords:
            b = _const_str_expr(node.func.value)
            a0 = _const_str_expr(node.args[0])
            a1 = _const_str_expr(node.args[1])
            if b is not None and a0 is not None and a1 is not None:
                return b.replace(a0, a1)
        elif attr in ("lower", "upper", "strip") and not node.args and not node.keywords:
            b = _const_str_expr(node.func.value)
            if b is not None:
                if attr == "lower":
                    return b.lower()
                if attr == "upper":
                    return b.upper()
                return b.strip()
    return None


def _collect_target_names(target: ast.AST) -> list[str]:
    names: list[str] = []
    if isinstance(target, ast.Name):
        names.append(target.id)
    elif isinstance(target, (ast.Tuple, ast.List)):
        for el in target.elts:
            names.extend(_collect_target_names(el))
    elif isinstance(target, ast.Starred):
        names.extend(_collect_target_names(target.value))
    return names


def _check_block_dup_defs(
    stmts: list[ast.stmt],
    scope_label: str,
    seen_defs: set[str] | None = None,
) -> list[str]:
    """Recursive lexical-scope duplicate/cross-block/shadowing check (incl. TypeAlias & Lambda)."""
    cur_seen: set[str] = set() if seen_defs is None else seen_defs
    dups: list[str] = []
    protected_builtins = {
        "float", "int", "bool", "Fraction", "getattr", "setattr", "delattr",
        "eval", "exec", "compile", "vars", "globals", "locals", "open",
        "__import__", "isinstance", "type", "len", "sum", "max", "min",
        "range", "all", "any",
    }
    has_type_alias = hasattr(ast, "TypeAlias")
    has_try_star = hasattr(ast, "TryStar")
    has_match = hasattr(ast, "Match")

    def _record_def(name: str) -> None:
        if name in cur_seen or name in protected_builtins:
            dups.append(f"{scope_label}:{name}")
        cur_seen.add(name)

    def _check_bind(name: str) -> None:
        if name in cur_seen or name in protected_builtins or name in EXACT_Q_ALLOWLIST_FUNCS:
            dups.append(f"{scope_label}:shadow:{name}")

    def _check_expr_shadowing(expr: ast.AST | None) -> None:
        if expr is None:
            return
        for sub in ast.walk(expr):
            if isinstance(sub, ast.NamedExpr):
                _check_bind(sub.target.id)
            elif isinstance(sub, ast.Lambda):
                lam_args = (
                    list(sub.args.posonlyargs)
                    + list(sub.args.args)
                    + list(sub.args.kwonlyargs)
                    + ([sub.args.vararg] if sub.args.vararg else [])
                    + ([sub.args.kwarg] if sub.args.kwarg else [])
                )
                for la in lam_args:
                    if la.arg in protected_builtins or la.arg in EXACT_Q_ALLOWLIST_FUNCS:
                        dups.append(f"{scope_label}:lambda_arg:{la.arg}")

    for st in stmts:
        if isinstance(st, (ast.FunctionDef, ast.AsyncFunctionDef)):
            _record_def(st.name)
            for d_expr in list(st.args.defaults) + [d for d in st.args.kw_defaults if d is not None]:
                _check_expr_shadowing(d_expr)
            dups.extend(_check_block_dup_defs(st.body, f"{scope_label}.{st.name}", None))
        elif isinstance(st, ast.ClassDef):
            _record_def(st.name)
            dups.extend(_check_block_dup_defs(st.body, f"{scope_label}.{st.name}", None))
        elif has_type_alias and isinstance(st, ast.TypeAlias):
            if isinstance(st.name, ast.Name):
                _record_def(st.name.id)
        elif isinstance(st, ast.Assign):
            for tgt in st.targets:
                for nm in _collect_target_names(tgt):
                    _check_bind(nm)
            _check_expr_shadowing(st.value)
        elif isinstance(st, ast.AnnAssign):
            for nm in _collect_target_names(st.target):
                _check_bind(nm)
            _check_expr_shadowing(st.value)
        elif isinstance(st, ast.AugAssign):
            for nm in _collect_target_names(st.target):
                _check_bind(nm)
            _check_expr_shadowing(st.value)
        elif isinstance(st, ast.Import):
            for al in st.names:
                bound = al.asname if al.asname is not None else al.name.split(".")[0]
                _check_bind(bound)
        elif isinstance(st, ast.ImportFrom):
            for al in st.names:
                bound = al.asname if al.asname is not None else al.name
                if bound != "Fraction":
                    _check_bind(bound)
        elif isinstance(st, ast.Raise):
            _check_expr_shadowing(st.exc)
            _check_expr_shadowing(st.cause)
        elif isinstance(st, (ast.If, ast.While)):
            _check_expr_shadowing(st.test)
            dups.extend(_check_block_dup_defs(st.body, scope_label, cur_seen))
            dups.extend(_check_block_dup_defs(st.orelse, scope_label, cur_seen))
        elif isinstance(st, (ast.For, ast.AsyncFor)):
            for nm in _collect_target_names(st.target):
                _check_bind(nm)
            _check_expr_shadowing(st.iter)
            dups.extend(_check_block_dup_defs(st.body, scope_label, cur_seen))
            dups.extend(_check_block_dup_defs(st.orelse, scope_label, cur_seen))
        elif isinstance(st, (ast.With, ast.AsyncWith)):
            for it in st.items:
                _check_expr_shadowing(it.context_expr)
                if it.optional_vars is not None:
                    for nm in _collect_target_names(it.optional_vars):
                        _check_bind(nm)
            dups.extend(_check_block_dup_defs(st.body, scope_label, cur_seen))
        elif isinstance(st, ast.Try) or (has_try_star and isinstance(st, ast.TryStar)):
            dups.extend(_check_block_dup_defs(st.body, scope_label, cur_seen))
            for h in st.handlers:
                if h.name is not None:
                    _check_bind(h.name)
                dups.extend(_check_block_dup_defs(h.body, scope_label, cur_seen))
            dups.extend(_check_block_dup_defs(st.orelse, scope_label, cur_seen))
            dups.extend(_check_block_dup_defs(st.finalbody, scope_label, cur_seen))
        elif has_match and isinstance(st, ast.Match):
            _check_expr_shadowing(st.subject)
            for c in st.cases:
                for psub in ast.walk(c.pattern):
                    if isinstance(psub, ast.MatchAs) and psub.name is not None:
                        _check_bind(psub.name)
                dups.extend(_check_block_dup_defs(c.body, scope_label, cur_seen))
        else:
            _check_expr_shadowing(st)
    return dups


def _attr_root_name(node: ast.AST) -> str | None:
    cur = node
    while isinstance(cur, ast.Attribute):
        cur = cur.value
    if isinstance(cur, ast.Name):
        return cur.id
    if isinstance(cur, ast.Call) and isinstance(cur.func, ast.Name):
        return cur.func.id
    return None


def scan_python_ast_guard(
    src_text: str,
    filename: str,
    check_exact_q: bool = True,
    require_all_exact_q: bool = False,
) -> dict[str, Any]:
    """Strict structural ALLOWLIST AST guard: global import/os/sys/Path/dunder + exact-Q allowlist."""
    _require("\r" not in src_text, "PY_CRLF", f"CR detected in {filename}")
    try:
        tree = ast.parse(src_text, filename=filename)
    except SyntaxError as exc:
        raise GateError("PY_SYNTAX", f"SyntaxError in {filename}: {exc}") from exc

    dup_defs = _check_block_dup_defs(tree.body, filename)
    _require(len(dup_defs) == 0, "AST_DUP_DEF", f"Duplicate/shadowed defs in {filename}: {dup_defs}")

    bw_needle = "back" + "ward"
    ag_needle = "auto" + "grad"
    forbidden_bp_attrs = {bw_needle, ag_needle, "requires_grad_", "retain_grad"}

    allowed_global_imports = {
        "__future__", "argparse", "ast", "copy", "ctypes", "fractions",
        "gc", "hashlib", "json", "math", "numpy", "os", "pathlib",
        "pyarrow", "pyarrow.parquet", "random", "re", "secrets", "stat",
        "struct", "subprocess", "sys", "tempfile", "time", "torch",
        "torch.nn", "torch.nn.functional", "transformers",
        "transformers.models.inkling2_loop.modeling_inkling2_loop", "typing",
    }
    allowed_os_attrs = {
        "O_CLOEXEC", "O_CREAT", "O_DIRECTORY", "O_EXCL", "O_NOFOLLOW",
        "O_NONBLOCK", "O_RDONLY", "O_WRONLY", "close", "environ",
        "fstat", "fsync", "getpid", "open", "read", "replace",
        "unlink", "walk", "write",
    }
    allowed_sys_attrs = {
        "dont_write_bytecode", "executable", "stdout", "stderr", "version_info",
    }
    allowed_path_attrs = {
        "as_posix", "exists", "glob", "home", "is_absolute", "is_dir",
        "is_file", "is_symlink", "mkdir", "name", "parent", "parents",
        "parts", "relative_to", "resolve", "stem", "suffix", "symlink_to",
        "unlink",
    }
    forbidden_path_io_attrs = {
        "read_text", "write_text", "read_bytes", "write_bytes",
        "copy_into", "move", "move_into", "lchmod", "chmod", "hardlink_to",
    }
    allowed_dunder_names = {"__file__", "__name__"}
    allowed_dunder_attrs = {"__init__", "__name__"}
    forbidden_global_builtins = {
        "eval", "exec", "compile", "vars", "globals", "locals", "builtins",
        "setattr", "delattr", "getattr", "open", "breakpoint", "dir",
        "attrgetter", "methodcaller", "itemgetter", "operator", "importlib",
    }
    forbidden_ctypes_attrs = {"from_address", "memmove", "memset", "cast", "pythonapi", "py_object"}
    forbidden_torch_attrs = {"load", "save", "hub", "enable_grad", "set_grad_enabled", "_dump_snapshot", "torch"}

    os_aliases: set[str] = {"os"}
    sys_aliases: set[str] = {"sys"}
    math_aliases: set[str] = {"math"}
    ctypes_aliases: set[str] = {"ctypes"}
    torch_aliases: set[str] = {"torch", "F"}
    path_aliases: set[str] = {"Path"}

    # Pass 1: Imports + alias discovery + bare asserts + explicit backprop checks first
    bare_asserts = 0
    bp_hits = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            bare_asserts += 1
        elif isinstance(node, ast.Import):
            for al in node.names:
                if ag_needle in al.name or bw_needle in al.name or (al.asname is not None and (ag_needle in al.asname or bw_needle in al.asname)):
                    bp_hits += 1
                    continue
                _require(al.name in allowed_global_imports, "AST_FORBIDDEN_IMPORT", f"Forbidden import {al.name!r} in {filename}")
                alias = al.asname or al.name
                if al.name == "os":
                    os_aliases.add(alias)
                elif al.name == "sys":
                    sys_aliases.add(alias)
                elif al.name == "math":
                    math_aliases.add(alias)
                elif al.name == "ctypes":
                    ctypes_aliases.add(alias)
                elif al.name in ("torch", "torch.nn", "torch.nn.functional"):
                    torch_aliases.add(alias)
        elif isinstance(node, ast.ImportFrom):
            mod = node.module or ""
            if ag_needle in mod or bw_needle in mod or any(al.name in forbidden_bp_attrs for al in node.names):
                bp_hits += 1
                continue
            _require(node.level == 0 and mod in allowed_global_imports, "AST_FORBIDDEN_IMPORT", f"Forbidden from-import {mod!r} in {filename}")
            for al in node.names:
                _require(al.name != "*", "AST_FORBIDDEN_IMPORT", f"Wildcard import forbidden in {filename}")
                if mod == "os":
                    _require(al.name in allowed_os_attrs, "AST_FORBIDDEN_OS_ATTR", f"Forbidden os import {al.name!r} in {filename}")
                elif mod == "sys":
                    _require(al.name in allowed_sys_attrs, "AST_FORBIDDEN_SYS_ATTR", f"Forbidden sys import {al.name!r} in {filename}")
                elif mod == "pathlib":
                    _require(al.name == "Path", "AST_FORBIDDEN_IMPORT", f"Forbidden pathlib import {al.name!r} in {filename}")
                    path_aliases.add(al.asname or al.name)
                elif mod == "torch" or mod.startswith("torch."):
                    _require(al.name not in forbidden_torch_attrs, "AST_FORBIDDEN_TORCH_ATTR", f"Forbidden torch import {al.name!r} in {filename}")
        elif isinstance(node, ast.Attribute) and node.attr in forbidden_bp_attrs:
            bp_hits += 1
        elif isinstance(node, ast.Name) and node.id in (bw_needle, ag_needle):
            bp_hits += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "getattr" and len(node.args) >= 2:
                aname = _const_str_expr(node.args[1])
                if aname in forbidden_bp_attrs:
                    bp_hits += 1
            elif isinstance(node.func, ast.Attribute) and node.func.attr in forbidden_bp_attrs:
                bp_hits += 1
        elif isinstance(node, ast.Subscript):
            key_s = _const_str_expr(node.slice)
            if key_s in forbidden_bp_attrs:
                bp_hits += 1

    _require(bare_asserts == 0, "AST_BARE_ASSERT", f"Bare assert in {filename}: {bare_asserts}")
    _require(bp_hits == 0, "AST_BACKPROP_CALL", f"Backprop reference in {filename}: {bp_hits}")

    # Pass 2: Global structural allowlists (dunders, os.*, sys.*, Path.*, ctypes.*, torch.*, builtins)
    for node in ast.walk(tree):
        if isinstance(node, ast.FunctionDef):
            if len(node.name) > 4 and node.name.startswith("__") and node.name.endswith("__"):
                _require(node.name in allowed_dunder_attrs, "AST_FORBIDDEN_DUNDER", f"Forbidden dunder def {node.name!r} in {filename}")
        elif isinstance(node, ast.Name):
            if len(node.id) > 4 and node.id.startswith("__") and node.id.endswith("__"):
                _require(node.id in allowed_dunder_names, "AST_FORBIDDEN_DUNDER", f"Forbidden dunder name {node.id!r} in {filename}")
            _require(node.id not in forbidden_global_builtins, "AST_FORBIDDEN_BUILTIN", f"Forbidden builtin/introspection {node.id!r} in {filename}")
        elif isinstance(node, ast.Attribute):
            if len(node.attr) > 4 and node.attr.startswith("__") and node.attr.endswith("__"):
                _require(node.attr in allowed_dunder_attrs, "AST_FORBIDDEN_DUNDER", f"Forbidden dunder attr {node.attr!r} in {filename}")
            _require(node.attr not in forbidden_path_io_attrs, "AST_FORBIDDEN_PATH_ATTR", f"Forbidden unhardened Path I/O attr {node.attr!r} in {filename}")
            root = _attr_root_name(node.value)
            if isinstance(node.value, ast.Name) and node.value.id in os_aliases:
                _require(node.attr in allowed_os_attrs, "AST_FORBIDDEN_OS_ATTR", f"Forbidden os.{node.attr} in {filename}")
            elif isinstance(node.value, ast.Name) and node.value.id in sys_aliases:
                _require(node.attr in allowed_sys_attrs, "AST_FORBIDDEN_SYS_ATTR", f"Forbidden sys.{node.attr} in {filename}")
            elif root in path_aliases:
                _require(node.attr in allowed_path_attrs, "AST_FORBIDDEN_PATH_ATTR", f"Forbidden Path.{node.attr} in {filename}")
            elif root in ctypes_aliases:
                _require(node.attr not in forbidden_ctypes_attrs, "AST_FORBIDDEN_CTYPES_ATTR", f"Forbidden ctypes attr {node.attr!r} in {filename}")
            elif root in torch_aliases:
                _require(node.attr not in forbidden_torch_attrs, "AST_FORBIDDEN_TORCH_ATTR", f"Forbidden torch attr {node.attr!r} in {filename}")
            if node.attr == "open" and not (isinstance(node.value, ast.Name) and node.value.id in os_aliases):
                raise GateError("AST_FORBIDDEN_PATH_ATTR", f"Unhardened .open() forbidden in {filename}")

    # Pass 3: Strict structural ALLOWLIST inside ALL exact-Q functions (anywhere in AST, incl. nested)
    exact_q_allowed_nodes = {
        ast.FunctionDef, ast.arguments, ast.arg, ast.Return, ast.Assign, ast.AnnAssign,
        ast.AugAssign, ast.For, ast.If, ast.Expr, ast.Compare, ast.BoolOp, ast.BinOp,
        ast.UnaryOp, ast.IfExp, ast.Call, ast.Attribute, ast.Subscript, ast.Slice,
        ast.Name, ast.Constant, ast.List, ast.Tuple, ast.Dict, ast.Set, ast.ListComp,
        ast.GeneratorExp, ast.comprehension, ast.JoinedStr, ast.FormattedValue,
        ast.Load, ast.Store, ast.And, ast.Or, ast.Not, ast.Add, ast.Sub, ast.Mult,
        ast.FloorDiv, ast.Mod, ast.LShift, ast.RShift, ast.BitOr, ast.BitXor, ast.BitAnd,
        ast.UAdd, ast.USub, ast.Invert, ast.Eq, ast.NotEq, ast.Lt, ast.LtE, ast.Gt,
        ast.GtE, ast.In, ast.NotIn, ast.Is, ast.IsNot,
    }
    exact_q_allowed_calls = {
        "abs", "all", "any", "bool", "dict", "enumerate", "int", "len", "list",
        "max", "min", "range", "reversed", "set", "sorted", "sum", "tuple", "zip",
        "Fraction", "_require", "_splitmix64_exact", "_rademacher128_exact",
        "prove_h8_had163_exact_q", "prove_kv_bpw_and_arena_exact_q",
    }
    exact_q_allowed_math_attrs = {"gcd", "isqrt", "lcm", "comb", "factorial"}
    exact_q_allowed_obj_attrs = {
        "numerator", "denominator", "append", "extend", "bit_count", "bit_length",
        "items", "keys", "values",
    }
    exact_q_allowed_globals = (
        exact_q_allowed_calls
        | math_aliases
        | {
            "HAD163_ROW_NEG_MASKS", "N_KV_HEADS", "KV_DIM", "HEAD_DIM",
            "NUM_LAYERS", "Q_DIM", "REL_DIM", "HIDDEN_SIZE",
            "str", "Any", "True", "False", "None",
        }
    )

    exact_q_checked = 0
    if check_exact_q:
        for st in ast.walk(tree):
            if isinstance(st, ast.AsyncFunctionDef) and st.name in EXACT_Q_ALLOWLIST_FUNCS:
                raise GateError("EXACT_Q_FORBIDDEN_NODE", f"Async exact-Q fn forbidden: {st.name}")
            if isinstance(st, ast.FunctionDef) and st.name in EXACT_Q_ALLOWLIST_FUNCS:
                exact_q_checked += 1
                local_names: set[str] = set()
                ann_nodes: set[int] = set()
                if st.returns is not None:
                    for an in ast.walk(st.returns):
                        ann_nodes.add(id(an))
                for a in (
                    list(st.args.posonlyargs)
                    + list(st.args.args)
                    + list(st.args.kwonlyargs)
                    + ([st.args.vararg] if st.args.vararg else [])
                    + ([st.args.kwarg] if st.args.kwarg else [])
                ):
                    local_names.add(a.arg)
                    if a.annotation is not None:
                        for an in ast.walk(a.annotation):
                            ann_nodes.add(id(an))
                for sub in ast.walk(st):
                    if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Store):
                        local_names.add(sub.id)
                    if isinstance(sub, ast.AnnAssign) and sub.annotation is not None:
                        for an in ast.walk(sub.annotation):
                            ann_nodes.add(id(an))
                for sub in ast.walk(st):
                    if isinstance(sub, (ast.Import, ast.ImportFrom)):
                        raise GateError("EXACT_Q_IMPORT", f"Import forbidden inside exact-Q fn {st.name}")
                    if isinstance(sub, ast.Constant) and type(sub.value) not in (int, bool, str, type(None)):
                        if not (sub.value is Ellipsis and id(sub) in ann_nodes):
                            raise GateError("EXACT_Q_FLOAT", f"Non-exact literal {sub.value!r} in {st.name}")
                    if isinstance(sub, (ast.BinOp, ast.AugAssign)) and isinstance(sub.op, (ast.Div, ast.Pow, ast.MatMult)):
                        raise GateError("EXACT_Q_FORBIDDEN_OP", f"Forbidden op {type(sub.op).__name__} in {st.name}")
                    if type(sub) not in exact_q_allowed_nodes:
                        raise GateError("EXACT_Q_FORBIDDEN_NODE", f"Forbidden AST node {type(sub).__name__} in {st.name}")
                    if isinstance(sub, ast.Call):
                        if isinstance(sub.func, ast.Name):
                            _require(sub.func.id in exact_q_allowed_calls, "EXACT_Q_FORBIDDEN_CALL", f"Call {sub.func.id!r} not in exact-Q allowlist ({st.name})")
                        elif isinstance(sub.func, ast.Attribute):
                            if isinstance(sub.func.value, ast.Name) and sub.func.value.id in math_aliases:
                                _require(sub.func.attr in exact_q_allowed_math_attrs, "EXACT_Q_FORBIDDEN_ATTR", f"math.{sub.func.attr} forbidden in exact-Q ({st.name})")
                            else:
                                _require(
                                    sub.func.attr in exact_q_allowed_obj_attrs
                                    and not (isinstance(sub.func.value, ast.Name) and sub.func.value.id == "Fraction"),
                                    "EXACT_Q_FORBIDDEN_ATTR",
                                    f"Attr call .{sub.func.attr} forbidden in exact-Q ({st.name})",
                                )
                        else:
                            raise GateError("EXACT_Q_FORBIDDEN_CALL", f"Indirect call forbidden in exact-Q ({st.name})")
                    if isinstance(sub, ast.Attribute):
                        if isinstance(sub.value, ast.Name) and sub.value.id in math_aliases:
                            _require(sub.attr in exact_q_allowed_math_attrs, "EXACT_Q_FORBIDDEN_ATTR", f"math.{sub.attr} forbidden in exact-Q ({st.name})")
                        else:
                            _require(sub.attr in exact_q_allowed_obj_attrs, "EXACT_Q_FORBIDDEN_ATTR", f"Attr .{sub.attr} forbidden in exact-Q ({st.name})")
                    if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Load):
                        _require(
                            sub.id in local_names or sub.id in exact_q_allowed_globals,
                            "EXACT_Q_FORBIDDEN_NAME",
                            f"Name {sub.id!r} not in exact-Q allowlist ({st.name})",
                        )
        if require_all_exact_q:
            _require(
                exact_q_checked == len(EXACT_Q_ALLOWLIST_FUNCS),
                "EXACT_Q_MISSING_FUNC",
                f"Expected {len(EXACT_Q_ALLOWLIST_FUNCS)} exact-Q funcs in {filename}, got {exact_q_checked}",
            )

    return {
        "ast_dup_def_count": 0,
        "bare_assert_count": 0,
        "backprop_ast_hits": 0,
        "exact_q_funcs_checked": exact_q_checked,
    }


def _strip_c_comments_and_strings(txt: str) -> str:
    out: list[str] = []
    i = 0
    n = len(txt)
    while i < n:
        ch = txt[i]
        nxt = txt[i + 1] if i + 1 < n else ""
        if ch == "/" and nxt == "/":
            while i < n and txt[i] != "\n":
                i += 1
        elif ch == "/" and nxt == "*":
            i += 2
            while i + 1 < n and not (txt[i] == "*" and txt[i + 1] == "/"):
                i += 1
            i += 2
        elif ch in ('"', "'"):
            q = ch
            out.append(" ")
            i += 1
            while i < n:
                if txt[i] == "\\" and i + 1 < n:
                    i += 2
                    continue
                if txt[i] == q:
                    i += 1
                    break
                i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def scan_c_cuda_backprop_free(txt: str, filename: str) -> int:
    cleaned = _strip_c_comments_and_strings(txt)
    pat = re.compile(r"\b" + "back" + r"ward\b|\b" + "auto" + r"grad\b")
    hits = len(pat.findall(cleaned))
    _require(hits == 0, "C_BACKPROP_CALL", f"Backprop reference in {filename}: {hits}")
    return hits


def _home_leak_needles() -> tuple[str, ...]:
    return (
        "/ho" + "me/",
        "/Us" + "ers/",
        "C:\\Us" + "ers\\",
    )


def scan_track_hygiene(tdir: Path, strict_manifest: bool = True) -> dict[str, Any]:
    """Recursive O_NOFOLLOW hygiene audit across the entire Track S232 directory."""
    dir_fd = _open_dir_nofollow(tdir)
    os.close(dir_fd)

    weight_exts = {
        ".slqi", ".slgb", ".slqw", ".slhs", ".safetensors", ".bin", ".pt", ".pth",
        ".gguf", ".ckpt", ".onnx", ".npy", ".npz", ".pkl", ".pickle",
    }
    c_exts = {".c", ".h", ".hpp", ".cu", ".cuh", ".cpp"}
    needles = _home_leak_needles()
    needle_bytes = tuple(n.encode("utf-8") for n in needles)
    secret_pat = re.compile(r"(?:hf_[A-Za-z0-9]{20,}|ghp_[A-Za-z0-9]{20,}|sk-[A-Za-z0-9]{20,})")

    scanned: list[str] = []
    exact_q_total = 0
    for dirpath, dirnames, filenames in os.walk(str(tdir), topdown=True, followlinks=False):
        dirnames[:] = sorted(dirnames)
        for dname in dirnames:
            dp = Path(dirpath) / dname
            rel_d = dp.relative_to(tdir).as_posix()
            _require(dname.lower() != "__pycache__", "HYGIENE_PYCACHE", f"__pycache__ found: {rel_d}")
            _require(not dp.is_symlink(), "HYGIENE_SYMLINK", f"Symlink dir found: {rel_d}")
        for fname in sorted(filenames):
            fp = Path(dirpath) / fname
            rel_f = fp.relative_to(tdir).as_posix()
            _require(not fname.lower().endswith((".pyc", ".pyo")), "HYGIENE_PYC", f"Bytecode file: {rel_f}")
            _require(not fp.is_symlink(), "HYGIENE_SYMLINK", f"Symlink file: {rel_f}")
            _require(fp.suffix.lower() not in weight_exts, "HYGIENE_WEIGHT", f"Weight file in track: {rel_f}")
            if strict_manifest:
                _require(rel_f in EXPECTED_TRACK_FILES, "HYGIENE_UNLISTED", f"Unlisted file in track: {rel_f}")
            raw = _read_regular_bytes_nofollow(fp, max_bytes=MAX_JSON_BYTES)
            _require(not raw.startswith(b"\x7fELF"), "HYGIENE_ELF", f"ELF binary in track: {rel_f}")
            _require(b"\r" not in raw, "HYGIENE_CR", f"CR byte in {rel_f}")
            for nb in needle_bytes:
                _require(nb not in raw, "HYGIENE_HOME_LEAK", f"Home path leak in {rel_f}")
            txt = raw.decode("utf-8")
            _require(secret_pat.search(txt) is None, "HYGIENE_SECRET", f"Secret token pattern in {rel_f}")
            if fp.suffix.lower() == ".py":
                is_verifier = fname == "verify_s232_silqing_v2.py"
                ast_res = scan_python_ast_guard(
                    txt, rel_f, check_exact_q=is_verifier, require_all_exact_q=is_verifier
                )
                exact_q_total += int(ast_res["exact_q_funcs_checked"])
            elif fp.suffix.lower() in c_exts:
                scan_c_cuda_backprop_free(txt, rel_f)
            scanned.append(rel_f)

    return {
        "elf_count": 0,
        "exact_q_funcs_checked": exact_q_total,
        "home_leaks": 0,
        "pycache_count": 0,
        "scanned_files": sorted(scanned),
        "weights_count": 0,
    }


def _validate_symmetric_centroids(vals: Any, expected_len: int, code: str, label: str) -> None:
    _require(isinstance(vals, list) and len(vals) == expected_len, code, f"{label} len != {expected_len}")
    floats = [_require_finite(v, code, f"{label}[{i}]") for i, v in enumerate(vals)]
    for i in range(expected_len - 1):
        _require(floats[i] < floats[i + 1], code, f"{label} not strictly ascending at {i}")
    for i in range(expected_len // 2):
        _require(abs(floats[i] + floats[expected_len - 1 - i]) <= 1e-6, code, f"{label} not antisymmetric at {i}")


def validate_prereg_immutable_anchors(
    prereg: dict[str, Any],
    eq_h: dict[str, Any] | None = None,
    eq_kv: dict[str, Any] | None = None,
) -> None:
    """Bind all 26 PREREGISTRATION.json immutable_anchors + NVML horizon fail-closed."""
    anc = prereg.get("immutable_anchors")
    _require(isinstance(anc, dict), "ANCHOR_TYPE", "immutable_anchors must be dict")
    expected_keys = {
        "collapse_kv_1pass_default", "d_seed_base", "head_dim",
        "kv_3b2b_bpw_exact", "kv_3b2b_bytes_per_tok_layer", "kv_3b2b_comp_vs_bf16_exact",
        "kv_3b3b_bpw_exact", "kv_3b3b_bytes_per_tok_layer", "kv_3b3b_comp_vs_bf16_exact",
        "kv_rot_mode", "lloyd_max_2b_init", "lloyd_max_3b_init", "lloyd_max_iters",
        "n_full_kv_k3", "n_kv_heads", "n_slid_kv_k3",
        "nvml_min_hz", "nvml_min_samples", "opt_scale_iters",
        "require_zero_backprop", "require_zero_post_teardown_alloc",
        "s_seed_base", "sink_tokens", "sliding_window",
        "text_k_bias_tensor_count", "use_value_norm_no_gamma",
    }
    _require(set(anc.keys()) == expected_keys, "ANCHOR_KEYS", f"Anchor keyset mismatch: {sorted(set(anc.keys()) ^ expected_keys)}")

    _require(_require_strict_bool(anc["collapse_kv_1pass_default"], "ANCHOR_COLLAPSE", "collapse_kv_1pass_default") is False, "ANCHOR_COLLAPSE", "collapse_kv_1pass_default must be false")
    d_seed = _require_strict_int(anc["d_seed_base"], "ANCHOR_DSEED", "d_seed_base")
    s_seed = _require_strict_int(anc["s_seed_base"], "ANCHOR_SSEED", "s_seed_base")
    _require(d_seed == 232100 and s_seed == 232300, "ANCHOR_SEEDS", f"Unexpected seeds {d_seed}/{s_seed}")
    _require(_require_strict_int(anc["head_dim"], "ANCHOR_HDIM", "head_dim") == HEAD_DIM, "ANCHOR_HDIM", "head_dim != 128")
    _require(_require_strict_int(anc["n_kv_heads"], "ANCHOR_KVH", "n_kv_heads") == N_KV_HEADS, "ANCHOR_KVH", "n_kv_heads != 8")
    _require(anc["kv_rot_mode"] == "h8_had163_rht", "ANCHOR_ROT", f"bad kv_rot_mode={anc['kv_rot_mode']!r}")
    _require(_require_strict_int(anc["sink_tokens"], "ANCHOR_SINK", "sink_tokens") == 0, "ANCHOR_SINK", "sink_tokens != 0")
    _require(_require_strict_int(anc["sliding_window"], "ANCHOR_WIN", "sliding_window") == 1024, "ANCHOR_WIN", "sliding_window != 1024")
    _require(_require_strict_int(anc["n_full_kv_k3"], "ANCHOR_NFULL", "n_full_kv_k3") == 8, "ANCHOR_NFULL", "n_full_kv_k3 != 8")
    _require(_require_strict_int(anc["n_slid_kv_k3"], "ANCHOR_NSLID", "n_slid_kv_k3") == 40, "ANCHOR_NSLID", "n_slid_kv_k3 != 40")
    _require(_require_strict_int(anc["text_k_bias_tensor_count"], "ANCHOR_KBIAS", "text_k_bias_tensor_count") == 0, "ANCHOR_KBIAS", "text_k_bias_tensor_count != 0")
    _require(_require_strict_bool(anc["use_value_norm_no_gamma"], "ANCHOR_VNORM", "use_value_norm_no_gamma") is True, "ANCHOR_VNORM", "use_value_norm_no_gamma must be true")
    _require(_require_strict_bool(anc["require_zero_backprop"], "ANCHOR_ZERO_BP", "require_zero_backprop") is True, "ANCHOR_ZERO_BP", "require_zero_backprop must be true")
    _require(_require_strict_bool(anc["require_zero_post_teardown_alloc"], "ANCHOR_ZERO_TD", "require_zero_post_teardown_alloc") is True, "ANCHOR_ZERO_TD", "require_zero_post_teardown_alloc must be true")
    _require(_require_strict_int(anc["lloyd_max_iters"], "ANCHOR_LM_IT", "lloyd_max_iters") == 16, "ANCHOR_LM_IT", "lloyd_max_iters != 16")
    _require(_require_strict_int(anc["opt_scale_iters"], "ANCHOR_OPT_IT", "opt_scale_iters") == 2, "ANCHOR_OPT_IT", "opt_scale_iters != 2")
    _require(_require_finite(anc["nvml_min_hz"], "ANCHOR_NVML_HZ", "nvml_min_hz") == 50.0, "ANCHOR_NVML_HZ", "nvml_min_hz != 50.0")
    _require(_require_strict_int(anc["nvml_min_samples"], "ANCHOR_NVML_N", "nvml_min_samples") == 10, "ANCHOR_NVML_N", "nvml_min_samples != 10")
    _validate_symmetric_centroids(anc["lloyd_max_2b_init"], 4, "ANCHOR_LM2B", "lloyd_max_2b_init")
    _validate_symmetric_centroids(anc["lloyd_max_3b_init"], 8, "ANCHOR_LM3B", "lloyd_max_3b_init")

    eq_kv_ref = eq_kv if eq_kv is not None else prove_kv_bpw_and_arena_exact_q()
    _require(anc["kv_3b2b_bpw_exact"] == eq_kv_ref["bpw_3b2b_exact"], "ANCHOR_3B2B_BPW", "3b2b bpw mismatch")
    _require(anc["kv_3b3b_bpw_exact"] == eq_kv_ref["bpw_3b3b_exact"], "ANCHOR_3B3B_BPW", "3b3b bpw mismatch")
    _require(anc["kv_3b2b_comp_vs_bf16_exact"] == eq_kv_ref["comp_3b2b_vs_bf16_exact"], "ANCHOR_3B2B_COMP", "3b2b comp mismatch")
    _require(anc["kv_3b3b_comp_vs_bf16_exact"] == eq_kv_ref["comp_3b3b_vs_bf16_exact"], "ANCHOR_3B3B_COMP", "3b3b comp mismatch")
    _require(_require_strict_int(anc["kv_3b2b_bytes_per_tok_layer"], "ANCHOR_3B2B_B", "kv_3b2b_bytes_per_tok_layer") == int(eq_kv_ref["tok_3b2b_bytes"]), "ANCHOR_3B2B_B", "3b2b bytes mismatch")
    _require(_require_strict_int(anc["kv_3b3b_bytes_per_tok_layer"], "ANCHOR_3B3B_B", "kv_3b3b_bytes_per_tok_layer") == int(eq_kv_ref["tok_3b3b_bytes"]), "ANCHOR_3B3B_B", "3b3b bytes mismatch")
    if eq_h is not None:
        _require(_require_strict_int(eq_h.get("head_dim"), "ANCHOR_EQH_HDIM", "eq_h.head_dim") == int(anc["head_dim"]), "ANCHOR_EQH_HDIM", "eq_h head_dim mismatch")

    nv_cfg = prereg.get("benchmarks", {}).get("nvml_throughput", {})
    _require(isinstance(nv_cfg, dict), "ANCHOR_NVML_CFG", "nvml_throughput must be dict")
    b_max = _require_strict_int(nv_cfg.get("b_max"), "ANCHOR_NVML_BMAX", "nvml_throughput.b_max")
    t_max = _require_strict_int(nv_cfg.get("t_max_per_b"), "ANCHOR_NVML_TMAX", "nvml_throughput.t_max_per_b")
    t32k_len = _require_strict_int(nv_cfg.get("t32k_context_len"), "ANCHOR_T32K_LEN", "nvml_throughput.t32k_context_len")
    _require(b_max == 16 and t_max == 64 and t32k_len == 32768, "ANCHOR_NVML_HORIZON", f"Unexpected NVML horizon b_max={b_max} t_max={t_max} t32k={t32k_len}")
    for sk in ("b1_k3_steps", "b1_k1_steps", "b16_k3_steps", "b1_k3_warmup", "b1_k1_warmup", "b16_k3_warmup"):
        _require(_require_strict_int(nv_cfg.get(sk), "ANCHOR_NVML_STEPS", sk) > 0, "ANCHOR_NVML_STEPS", f"{sk} <= 0")
    slots_32k = int(anc["n_full_kv_k3"]) * t32k_len + int(anc["n_slid_kv_k3"]) * int(anc["sliding_window"])
    _require(slots_32k * int(anc["kv_3b2b_bytes_per_tok_layer"]) == int(eq_kv_ref["kv_3b2b_32k_bytes"]), "ANCHOR_32K_2B_EQ", "32K 2b formula mismatch")
    _require(slots_32k * int(anc["kv_3b3b_bytes_per_tok_layer"]) == int(eq_kv_ref["kv_3b3b_32k_bytes"]), "ANCHOR_32K_3B_EQ", "32K 3b formula mismatch")


def load_and_verify_prereg(tdir: Path = TRACK_DIR) -> dict[str, Any]:
    p_path = tdir / "PREREGISTRATION.json"
    a_path = tdir / "ARCHITECTURE_SILQING_V2_0.md"
    p_sha, _ = _sha256_regular_nofollow(p_path, max_bytes=MAX_JSON_BYTES)
    a_sha, _ = _sha256_regular_nofollow(a_path, max_bytes=MAX_JSON_BYTES)
    _require(p_sha == EXPECTED_PREREG_SHA256, "PREREG_SHA", f"prereg sha={p_sha}")
    _require(a_sha == EXPECTED_ARCH_SHA256, "ARCH_SHA", f"arch sha={a_sha}")
    prereg = strict_json_loads(_read_regular_bytes_nofollow(p_path, max_bytes=MAX_JSON_BYTES))
    _require(isinstance(prereg, dict), "PREREG_TYPE", "prereg must be dict")
    _require(prereg.get("schema") == "aletheia.prereg.w28.s232_silqing_v2.v1", "PREREG_SCHEMA", "bad schema")
    _require(prereg.get("architecture_sha256") == EXPECTED_ARCH_SHA256, "PREREG_ARCH_LINK", "arch link mismatch")
    _require(prereg.get("status") == "LOCKED_BEFORE_LIVE_GPU", "PREREG_STATUS", "unexpected status")
    gov = prereg.get("governance", {})
    _require(gov.get("slqi_pack_sha256") == EXPECTED_SLQI_SHA256, "PREREG_SLQI_SHA", "slqi sha mismatch")
    _require(gov.get("slqi_pack_bytes") == EXPECTED_SLQI_BYTES, "PREREG_SLQI_BYTES", "slqi bytes mismatch")
    _require(gov.get("upstream_config_sha256") == EXPECTED_UPSTREAM_CFG_SHA256, "PREREG_CFG_SHA", "cfg sha mismatch")
    _require(gov.get("energy_power_status") == ENERGY_CONTROL_TAG, "PREREG_ENERGY_TAG", "energy tag mismatch")
    _require(gov.get("energy_disclaimer") == ENERGY_DISCLAIMER, "PREREG_ENERGY_DISC", "disclaimer mismatch")
    validate_prereg_immutable_anchors(prereg)
    return prereg


# ----------------------------------------------------------------------------
# Deterministic Report Renderer & Kill-Gate Re-Derivation (silqing#3 Bound!)
# ----------------------------------------------------------------------------

def _expected_nvml_kv_alloc_bytes(kv_mode: int, prereg: dict[str, Any]) -> int:
    anc = prereg["immutable_anchors"]
    nv_cfg = prereg["benchmarks"]["nvml_throughput"]
    b_max = int(nv_cfg["b_max"])
    t_max = int(nv_cfg["t_max_per_b"])
    slid_w = int(anc["sliding_window"])
    slots_full = int(anc["n_full_kv_k3"]) * t_max
    slots_slid = int(anc["n_slid_kv_k3"]) * min(t_max, slid_w)
    if kv_mode == 0:
        tok_b = 2 * KV_DIM * 4
    elif kv_mode == 1:
        tok_b = int(anc["kv_3b2b_bytes_per_tok_layer"])
    elif kv_mode == 2:
        tok_b = int(anc["kv_3b3b_bytes_per_tok_layer"])
    else:
        raise GateError("NVML_KV_MODE", f"Unknown kv_mode={kv_mode}")
    return b_max * (slots_full + slots_slid) * tok_b


def validate_nvml_arm(
    arm: dict[str, Any],
    prereg: dict[str, Any],
    label: str,
    expected_batch: int | None = None,
    expected_k: int | None = None,
    expected_steps: int | None = None,
    expected_kv_mode: int | None = None,
) -> None:
    anc = prereg["immutable_anchors"]
    nv_cfg = prereg["benchmarks"]["nvml_throughput"]
    _require(isinstance(arm, dict), "NVML_TYPE", f"{label} not dict")
    _require_strict_bool(arm.get("nvml_available"), "NVML_AVAIL_TYPE", f"{label}.nvml_available")
    _require_strict_bool(arm.get("telemetry_complete"), "NVML_COMP_TYPE", f"{label}.telemetry_complete")
    _require(arm["nvml_available"] is True and arm["telemetry_complete"] is True, "NVML_INCOMPLETE", f"{label} incomplete")

    batch = _require_strict_int(arm.get("batch"), "NVML_BATCH", f"{label}.batch")
    k_passes = _require_strict_int(arm.get("k_passes"), "NVML_K", f"{label}.k_passes")
    steps = _require_strict_int(arm.get("steps"), "NVML_STEPS", f"{label}.steps")
    tokens = _require_strict_int(arm.get("tokens"), "NVML_TOKENS", f"{label}.tokens")
    _require(1 <= batch <= int(nv_cfg["b_max"]), "NVML_BATCH_RANGE", f"{label} batch={batch}")
    _require(k_passes in (1, 2, 3, 4, 5), "NVML_K_RANGE", f"{label} k={k_passes}")
    _require(steps > 0 and tokens == steps * batch, "NVML_TOK_CONSERVATION", f"{label} tokens={tokens} != {steps}*{batch}")
    if expected_batch is not None:
        _require(batch == expected_batch, "NVML_BATCH_MISMATCH", f"{label} batch={batch} != {expected_batch}")
    if expected_k is not None:
        _require(k_passes == expected_k, "NVML_K_MISMATCH", f"{label} k={k_passes} != {expected_k}")
    if expected_steps is not None:
        _require(steps == expected_steps, "NVML_STEPS_MISMATCH", f"{label} steps={steps} != {expected_steps}")

    # Matched KV context horizon & exact KV allocation binding (S232-M1 & S232-M3)
    t_max_per_b = _require_strict_int(arm.get("t_max_per_b"), "NVML_TMAX_TYPE", f"{label}.t_max_per_b")
    slot_mod = _require_strict_int(arm.get("slot_mod"), "NVML_SLOTMOD_TYPE", f"{label}.slot_mod")
    expected_t_max = int(nv_cfg["t_max_per_b"])
    expected_slot_mod = max(1, (int(nv_cfg["b_max"]) * expected_t_max) // batch)
    _require(t_max_per_b == expected_t_max, "NVML_TMAX_MISMATCH", f"{label} t_max_per_b={t_max_per_b} != {expected_t_max}")
    _require(slot_mod == expected_slot_mod, "NVML_SLOTMOD_MISMATCH", f"{label} slot_mod={slot_mod} != {expected_slot_mod}")

    kv_mode = _require_strict_int(arm.get("kv_mode"), "NVML_KV_MODE", f"{label}.kv_mode")
    _require(kv_mode in (0, 1, 2), "NVML_KV_MODE", f"{label} kv_mode={kv_mode}")
    if expected_kv_mode is not None:
        _require(kv_mode == expected_kv_mode, "NVML_KV_MODE", f"{label} kv_mode={kv_mode} != {expected_kv_mode}")
    kv_alloc = _require_strict_int(arm.get("kv_alloc_bytes"), "NVML_KV_ALLOC", f"{label}.kv_alloc_bytes")
    exp_kv_alloc = _expected_nvml_kv_alloc_bytes(kv_mode, prereg)
    _require(kv_alloc == exp_kv_alloc, "NVML_KV_ALLOC_MISMATCH", f"{label} kv_alloc={kv_alloc} != {exp_kv_alloc}")

    samples = _require_strict_int(arm.get("nvml_samples"), "NVML_SAMPLES", f"{label}.nvml_samples")
    _require(samples >= int(anc["nvml_min_samples"]), "NVML_MIN_SAMPLES", f"{label} samples={samples}")
    hz = _require_finite(arm.get("nvml_hz"), "NVML_HZ", f"{label}.nvml_hz")
    _require(float(anc["nvml_min_hz"]) <= hz <= 500.0, "NVML_HZ_RANGE", f"{label} hz={hz}")
    pwr = _require_finite(arm.get("nvml_avg_power_w"), "NVML_PWR", f"{label}.nvml_avg_power_w")
    _require(1.0 <= pwr <= 600.0, "NVML_PWR_RANGE", f"{label} pwr={pwr}")
    t_mean = _require_finite(arm.get("gpu_temp_mean_c"), "NVML_TMEAN", f"{label}.gpu_temp_mean_c")
    t_max = _require_finite(arm.get("gpu_temp_max_c"), "NVML_TMAX", f"{label}.gpu_temp_max_c")
    _require(0.0 < t_mean <= t_max <= 115.0, "NVML_TEMP_RANGE", f"{label} temp={t_mean}/{t_max}")
    dur = _require_finite(arm.get("elapsed_s"), "NVML_DUR", f"{label}.elapsed_s")
    _require(0.0 < dur <= 86400.0, "NVML_DUR_RANGE", f"{label} dur={dur}")
    wall_s = _require_finite(arm.get("nvml_wall_s"), "NVML_WALL", f"{label}.nvml_wall_s")
    _require(dur - 0.01 <= wall_s <= dur + 0.25, "NVML_WALL_MISMATCH", f"{label} wall_s={wall_s} vs elapsed_s={dur}")

    # Re-derive throughput, sampling frequency, and energy ratios fail-closed (S232-M3)
    tps = _require_finite(arm.get("tok_per_s"), "NVML_TPS", f"{label}.tok_per_s")
    exp_tps = float(tokens) / dur
    _require(abs(tps - exp_tps) <= 1e-3 + 1e-4 * max(1.0, exp_tps), "NVML_TPS_MISMATCH", f"{label} tps={tps} != {exp_tps:.4f}")

    exp_hz = float(samples) / wall_s
    _require(abs(hz - exp_hz) <= 0.05 + 1e-3 * max(1.0, exp_hz), "NVML_HZ_MISMATCH", f"{label} hz={hz} != {exp_hz:.2f}")

    ej = _require_finite(arm.get("energy_j"), "NVML_EJ", f"{label}.energy_j")
    _require(ej > 0.0, "NVML_ENERGY_POS", f"{label} non-pos energy_j")
    approx_ej = pwr * wall_s
    _require(0.85 * approx_ej <= ej <= 1.15 * approx_ej, "NVML_ENERGY_PWR_MISMATCH", f"{label} energy_j={ej} inconsistent with {pwr}W * {wall_s}s")

    jpt = _require_finite(arm.get("energy_j_per_tok"), "NVML_JPT", f"{label}.energy_j_per_tok")
    tpj = _require_finite(arm.get("energy_tok_per_j"), "NVML_TPJ", f"{label}.energy_tok_per_j")
    wh = _require_finite(arm.get("energy_wh_run"), "NVML_WH", f"{label}.energy_wh_run")
    _require(jpt > 0.0 and tpj > 0.0 and wh > 0.0, "NVML_ENERGY_POS", f"{label} non-pos energy")
    exp_wh = ej / 3600.0
    exp_jpt = ej / float(tokens)
    exp_tpj = float(tokens) / ej
    _require(abs(wh - exp_wh) <= 1e-6 + 1e-5 * exp_wh, "NVML_WH_MISMATCH", f"{label} wh={wh} != {exp_wh:.8f}")
    _require(abs(jpt - exp_jpt) <= 1e-3 + 1e-4 * max(1.0, exp_jpt), "NVML_JPT_MISMATCH", f"{label} jpt={jpt} != {exp_jpt:.4f}")
    _require(abs(tpj - exp_tpj) <= 1e-3 + 1e-4 * max(1.0, exp_tpj), "NVML_TPJ_MISMATCH", f"{label} tpj={tpj} != {exp_tpj:.4f}")

    # Re-derive unknown_bits from 64-bit throttle_mask fail-closed (S232-M3)
    thr_mask = _require_strict_int(arm.get("throttle_mask"), "NVML_THR", f"{label}.throttle_mask")
    _require(thr_mask >= 0, "NVML_THR_NEG", f"{label} throttle_mask={thr_mask}")
    unk = _require_strict_int(arm.get("unknown_bits"), "NVML_UNK", f"{label}.unknown_bits")
    exp_unk = thr_mask & ~KNOWN_THROTTLE_MASK
    _require(unk == exp_unk, "NVML_UNK_MISMATCH", f"{label} unknown_bits={unk} != throttle_mask&~0x7FF={exp_unk}")
    _require(unk == 0, "NVML_UNK_NONZERO", f"{label} unknown_bits={unk}")

    # Re-derive HYST_2 Kirchhoff expert conservation & chatter-cut ratios (S232-M3)
    hyst_hits = _require_strict_int(arm.get("hyst_hits"), "NVML_HHITS", f"{label}.hyst_hits")
    hyst_misses = _require_strict_int(arm.get("hyst_misses"), "NVML_HMISS", f"{label}.hyst_misses")
    _require(hyst_hits >= 0 and hyst_misses >= 0, "NVML_HYST_NEG", f"{label} negative hyst counts")
    n_pass_layers = 24 if k_passes <= 1 else (24 + (k_passes - 1) * 12)
    exp_lookups = tokens * n_pass_layers * 8
    _require(hyst_hits + hyst_misses == exp_lookups, "NVML_HYST_CONSERVATION", f"{label} hits+misses={hyst_hits + hyst_misses} != {exp_lookups}")
    hit_rate = _require_finite(arm.get("hyst2_hit_rate"), "NVML_HITRATE", f"{label}.hyst2_hit_rate")
    exp_hr = float(hyst_hits) / float(exp_lookups)
    _require(abs(hit_rate - exp_hr) <= 1e-5, "NVML_HITRATE_MISMATCH", f"{label} hit_rate={hit_rate} != {exp_hr:.6f}")

    hyst_swaps = _require_strict_int(arm.get("hyst_swaps"), "NVML_HSWAPS", f"{label}.hyst_swaps")
    lru_filt = _require_strict_int(arm.get("lru_filtered_swaps"), "NVML_LRUF", f"{label}.lru_filtered_swaps")
    lru_swaps = _require_strict_int(arm.get("lru_swaps"), "NVML_LRUS", f"{label}.lru_swaps")
    _require(hyst_swaps >= 0 and lru_filt >= 0 and lru_swaps >= 0, "NVML_SWAP_NEG", f"{label} neg swaps")
    cc_frac = _require_finite(arm.get("chatter_cut_frac"), "NVML_CC", f"{label}.chatter_cut_frac")
    cc1_frac = _require_finite(arm.get("chatter_cut_vs_1hit_lru_frac"), "NVML_CC1", f"{label}.chatter_cut_vs_1hit_lru_frac")
    exp_cc = (1.0 - float(hyst_swaps) / float(lru_filt)) if lru_filt > 0 else 1.0
    exp_cc1 = (1.0 - float(hyst_swaps) / float(lru_swaps)) if lru_swaps > 0 else 1.0
    _require(abs(cc_frac - exp_cc) <= 1e-5, "NVML_CHATTER_MISMATCH", f"{label} chatter_cut={cc_frac} != {exp_cc:.6f}")
    _require(abs(cc1_frac - exp_cc1) <= 1e-5, "NVML_CHATTER1_MISMATCH", f"{label} chatter_cut_1hit={cc1_frac} != {exp_cc1:.6f}")

    tau_halt = _require_finite(arm.get("tau_halt"), "NVML_TAU", f"{label}.tau_halt")
    mean_k = _require_finite(arm.get("mean_k"), "NVML_MEANK", f"{label}.mean_k")
    if tau_halt == 0.0:
        _require(abs(mean_k - float(k_passes)) <= 1e-4, "NVML_MEANK_MISMATCH", f"{label} mean_k={mean_k} != {k_passes}")

    vram_b = _require_strict_int(arm.get("vram_used_bytes"), "NVML_VRAM", f"{label}.vram_used_bytes")
    _require(vram_b > 536870912, "NVML_VRAM_LOW", f"{label} vram_used_bytes={vram_b} <= 0.5 GiB")
    hot_s = _require_strict_int(arm.get("hot_slots_active"), "NVML_HOT", f"{label}.hot_slots_active")
    _require(hot_s > 0, "NVML_HOT_SLOTS", f"{label} hot_slots_active={hot_s}")


def rederive_kill_gates(verdict: dict[str, Any], prereg: dict[str, Any]) -> dict[str, Any]:
    """Re-derive every preregistered kill-gate strictly from measured fields & prereg['kill_gates']."""
    kg_cfg = prereg["kill_gates"]
    g1 = kg_cfg["KG-SQ3-1"]
    g2 = kg_cfg["KG-SQ3-2"]
    g3 = kg_cfg["KG-SQ3-3"]
    g4 = kg_cfg["KG-SQ3-4"]
    g5 = kg_cfg["KG-SQ3-5_in_script"]
    anc = prereg["immutable_anchors"]
    nv_cfg = prereg["benchmarks"]["nvml_throughput"]
    eq_kv = prove_kv_bpw_and_arena_exact_q()

    # Validate calibrated centroids
    cc = verdict.get("calibrated_centroids")
    _require(isinstance(cc, dict) and set(cc.keys()) == {"k_3b", "v_2b", "v_3b"}, "CAL_CENT_KEYS", "bad calibrated_centroids keys")
    _validate_symmetric_centroids(cc["k_3b"], 8, "CAL_CENT_K3", "calibrated_centroids.k_3b")
    _validate_symmetric_centroids(cc["v_3b"], 8, "CAL_CENT_V3", "calibrated_centroids.v_3b")
    _validate_symmetric_centroids(cc["v_2b"], 4, "CAL_CENT_V2", "calibrated_centroids.v_2b")

    # Validate quality arms, ppl == exp(nll), ARC-Easy & Passkey exact hit/total ratios
    q = verdict["quality"]
    fp32_wt2 = _require_finite(q["fp32_kv"]["wt2_k3_t2048_nll"], "Q_FP32_WT2", "fp32 wt2")
    fp32_gsm = _require_finite(q["fp32_kv"]["gsm8k_k3_nll"], "Q_FP32_GSM", "fp32 gsm")
    fp32_cd = _require_finite(q["fp32_kv"]["countdown_k3_nll"], "Q_FP32_CD", "fp32 cd")
    _require(fp32_wt2 > 0.0 and fp32_gsm > 0.0 and fp32_cd > 0.0, "Q_FP32_POS", "non-pos baseline nll")

    arc_expected_n = int(prereg["benchmarks"]["arc_easy"]["eval_items"])
    pk_expected_n = int(prereg["benchmarks"]["passkey_niah"]["total_items"])
    for arm_k in ("fp32_kv", "had163_3b3b", "had163_3b2b"):
        a = q[arm_k]
        nll = _require_finite(a["wt2_k3_t2048_nll"], "Q_NLL", f"{arm_k}.wt2_nll")
        ppl = _require_finite(a["wt2_k3_t2048_ppl"], "Q_PPL", f"{arm_k}.wt2_ppl")
        _require(abs(ppl - math.exp(nll)) <= 1e-6 * max(1.0, ppl), "Q_PPL_MISMATCH", f"{arm_k} ppl!=exp(nll)")
        arc_acc = _require_finite(a["arc_easy_acc"], "Q_ARC", f"{arm_k}.arc_easy_acc")
        arc_hits = _require_strict_int(a["arc_easy_hits"], "Q_ARC_HITS", f"{arm_k}.arc_easy_hits")
        arc_tot = _require_strict_int(a["arc_easy_total"], "Q_ARC_TOT", f"{arm_k}.arc_easy_total")
        _require(arc_tot == arc_expected_n and 0 <= arc_hits <= arc_tot, "Q_ARC_N", f"{arm_k} arc {arc_hits}/{arc_tot}")
        _require(0.0 <= arc_acc <= 1.0 and abs(arc_acc - (arc_hits / arc_tot)) <= 1e-12, "Q_ARC_RATIO", f"{arm_k} arc_acc != hits/tot")
        pk_a = _require_finite(a["passkey_niah_acc"], "Q_PK", f"{arm_k}.passkey_niah_acc")
        pk_h = _require_strict_int(a["passkey_niah_hits"], "Q_PK_HITS", f"{arm_k}.passkey_niah_hits")
        pk_t = _require_strict_int(a["passkey_niah_total"], "Q_PK_TOT", f"{arm_k}.passkey_niah_total")
        _require(pk_t > 0 and 0 <= pk_h <= pk_t, "Q_PK_N", f"{arm_k} pk {pk_h}/{pk_t}")
        _require(0.0 <= pk_a <= 1.0 and abs(pk_a - (pk_h / pk_t)) <= 1e-12, "Q_PK_RATIO", f"{arm_k} pk_acc != hits/tot")
        if arm_k != "fp32_kv":
            _require(pk_t == pk_expected_n, "Q_PK_N", f"{arm_k} pk_tot={pk_t} != {pk_expected_n}")

    # Primary promoted quantized KV arm for KG-SQ3-1 is the configured default (3bK/3bV high-precision or 3bK/2bV)
    primary_arm_name = verdict["selected_default_kv_arm"]
    _require(primary_arm_name in ("had163_3b2b", "had163_3b3b"), "BAD_DEFAULT_ARM", f"arm={primary_arm_name}")
    default_kv_mode_id = 1 if primary_arm_name == "had163_3b2b" else 2
    pa = q[primary_arm_name]
    wt2_delta = float(pa["wt2_k3_t2048_nll"]) - fp32_wt2
    gsm_delta = float(pa["gsm8k_k3_nll"]) - fp32_gsm
    cd_delta = float(pa["countdown_k3_nll"]) - fp32_cd
    pk_acc = float(pa["passkey_niah_acc"])

    kg1_details = {
        "countdown_delta_le_002": cd_delta <= float(g1["countdown_k3_nll_delta_vs_fp32_le"]),
        "gsm8k_delta_le_002": gsm_delta <= float(g1["gsm8k_k3_nll_delta_vs_fp32_le"]),
        "passkey_acc_ge_095": pk_acc >= float(g1["passkey_niah_acc_ge"]),
        "wt2_t2048_delta_le_015": wt2_delta <= float(g1["wt2_k3_t2048_nll_delta_vs_fp32_le"]),
    }
    kg1_pass = all(kg1_details.values())

    # KG-SQ3-2: Parity (incl. pos=1030 dist>=1024 rel_bias zero-mask), Safety, S216 AVX, Zero-Spill SASS
    p = verdict["parity"]
    comp = verdict["compile"]
    selftest_gpu = verdict["gpu_selftest"]
    s216 = verdict["s216_avx_audit"]
    traps = p["runtime_ded_iris_traps"]
    n_traps = sum(1 for k in ("gpu_ded", "gpu_iris", "avx_cold_ded") if traps[k] is True)
    b16_matches = _require_strict_int(p["b16_top1_matches"], "P_TOP1_M", "b16_top1_matches")
    b16_pct = _require_finite(p["b16_top1_match_pct"], "P_TOP1", "b16_top1")
    _require(0 <= b16_matches <= 16 and abs(b16_pct - (100.0 * b16_matches / 16.0)) <= 1e-9, "P_TOP1_RATIO", "b16_top1_match_pct mismatch")
    b1_s1031_top1 = _require_strict_bool(p.get("b1_seq1031_top1_match"), "P_1031_TOP1", "b1_seq1031_top1_match")
    _require_finite(p.get("b1_seq1031_cos_sim"), "P_1031_COS", "b1_seq1031_cos_sim")

    kg2_details = {
        "b16_err_le_1e3": _require_finite(p["b16_max_logit_err"], "P_B16", "b16_err") <= float(g2["b16_max_logit_err_le"]),
        "b16_top1_100pct": b16_pct == float(g2["b16_top1_match_pct"]),
        "b1_err_le_5e5": _require_finite(p["b1_max_logit_err"], "P_B1", "b1_err") <= float(g2["b1_max_logit_err_le"]),
        "b1_seq1031_err_le_1e3": (
            _require_finite(p.get("b1_seq1031_max_logit_err"), "P_B1_1031", "b1_seq1031_err") <= float(g2["b1_seq1031_max_logit_err_le"])
            and b1_s1031_top1 is True
        ),
        "b2_seq260_err_le_1e3": _require_finite(p["b2_seq260_max_logit_err"], "P_B2", "b2_err") <= float(g2["b2_seq260_max_logit_err_le"]),
        "clean_secded_0_0": (
            _require_strict_int(selftest_gpu["clean_sec"], "ST_CSEC", "clean_sec") == int(g2["clean_secded_sec"])
            and _require_strict_int(selftest_gpu["clean_ded"], "ST_CDED", "clean_ded") == int(g2["clean_secded_ded"])
        ),
        "ded_3of3": _require_strict_int(selftest_gpu["ded_3of3_hits"], "ST_DED", "ded_3of3") >= int(g2["ded_inject_hits"])
        and selftest_gpu["ded_safe_halt"] is True,
        "iris_1of1": _require_strict_int(selftest_gpu["iris_1of1_trap"], "ST_IRIS", "iris") == int(g2["iris_hits"]),
        "regs_le_48": _require_strict_int(comp["max_regs"], "COMP_REGS", "max_regs") <= int(g2["max_regs_le"]),
        "runtime_traps_3of3": n_traps == int(g2["runtime_traps"]),
        "s216_freivalds_64of64": (
            _require_strict_int(s216["freivalds_detected"], "S216_FD", "freivalds_detected") == int(g2["s216_freivalds_detected"])
            and _require_strict_int(s216["freivalds_total"], "S216_FT", "freivalds_total") == int(g2["s216_freivalds_total"])
            and s216["freivalds_clean_ok"] is True
            and s216["transpose_16x16_ok"] is True
            and s216["asan_ubsan_clean"] is True
        ),
        "s216_u129_guard_rc_m2": _require_strict_int(s216["u129_guard_rc"], "S216_U129", "u129_rc") == int(g2["s216_u129_guard_rc"]),
        "sass_ldl_stl_0": (
            _require_strict_int(comp["sass_ldl"], "COMP_LDL", "sass_ldl") == int(g2["sass_ldl"])
            and _require_strict_int(comp["sass_stl"], "COMP_STL", "sass_stl") == int(g2["sass_stl"])
        ),
        "sec_3of3_zero_diff": (
            _require_strict_int(selftest_gpu["sec_3of3_hits"], "ST_SEC", "sec_3of3") == int(g2["sec_inject_hits"])
            and _require_finite(selftest_gpu["sec_heal_max_diff"], "ST_SECD", "sec_heal_diff") <= float(g2["sec_heal_max_diff"])
        ),
        "stack_spill_0": (
            _require_strict_int(comp["stack_bytes"], "COMP_STK", "stack_bytes") == int(g2["stack_bytes"])
            and _require_strict_int(comp["spill_bytes"], "COMP_SPL", "spill_bytes") == int(g2["spill_bytes"])
        ),
        "tree_ulp_0": _require_strict_int(selftest_gpu["tree_reduce_ulp_mismatches"], "ST_ULP", "tree_ulp") == int(g2["tree_ulp_mismatches"]),
    }
    kg2_pass = all(kg2_details.values())

    # KG-SQ3-3: Memory, T=32K exact kv_alloc_bytes binding, & Cold-Stall
    t32k = verdict["t32k_arena_live"]
    nv = verdict["nvml_benchmarks"]
    expected_nv_specs = {
        "b1_k3_default_kv": (1, 3, int(nv_cfg["b1_k3_steps"]), default_kv_mode_id),
        "b1_k1_default_kv": (1, 1, int(nv_cfg["b1_k1_steps"]), default_kv_mode_id),
        "b16_k3_default_kv": (16, 3, int(nv_cfg["b16_k3_steps"]), default_kv_mode_id),
        "b1_k3_fp32_kv": (1, 3, int(nv_cfg["b1_k3_steps"]), 0),
        "b16_k3_fp32_kv": (16, 3, int(nv_cfg["b16_k3_steps"]), 0),
    }
    _require(isinstance(nv, dict) and set(nv.keys()) == set(expected_nv_specs.keys()), "NVML_ARM_KEYS", f"Unexpected NVML arms: {sorted(nv.keys()) if isinstance(nv, dict) else type(nv).__name__}")
    for aname, (eb, ek, est, ekm) in expected_nv_specs.items():
        arm_d = nv[aname]
        validate_nvml_arm(arm_d, prereg, aname, expected_batch=eb, expected_k=ek, expected_steps=est, expected_kv_mode=ekm)
        _require_strict_int(arm_d["kirchhoff_imbalance"], "KH_IMB", f"{aname}.kirchhoff")
        _require_strict_int(arm_d["secded_sec"], "ARM_SEC", f"{aname}.secded_sec")
        _require_strict_int(arm_d["secded_ded"], "ARM_DED", f"{aname}.secded_ded")

    b1_k3_arm = nv["b1_k3_default_kv"]
    b16_k3_arm = nv["b16_k3_default_kv"]
    b1_k3_fp_arm = nv["b1_k3_fp32_kv"]
    b16_k3_fp_arm = nv["b16_k3_fp32_kv"]
    _require(
        b1_k3_arm["t_max_per_b"] == b1_k3_fp_arm["t_max_per_b"]
        and b1_k3_arm["slot_mod"] == b1_k3_fp_arm["slot_mod"]
        and b16_k3_arm["t_max_per_b"] == b16_k3_fp_arm["t_max_per_b"]
        and b16_k3_arm["slot_mod"] == b16_k3_fp_arm["slot_mod"],
        "NVML_HORIZON_MISMATCH",
        "FP32 and quantized NVML arms must share identical t_max_per_b and slot_mod",
    )

    vram_cap = int(g3["vram_cap_bytes"])
    # Bind t32k_arena_live.*.kv_alloc_bytes strictly to exact-Q arena proofs (S232-M3)
    kv_32k_2b = _require_strict_int(t32k["had163_3b2b"].get("kv_alloc_bytes"), "T32K_KV_ALLOC_2B", "32k 2b kv_alloc")
    kv_32k_3b = _require_strict_int(t32k["had163_3b3b"].get("kv_alloc_bytes"), "T32K_KV_ALLOC_3B", "32k 3b kv_alloc")
    _require(kv_32k_2b == int(eq_kv["kv_3b2b_32k_bytes"]), "T32K_KV_ALLOC_2B", f"32K 2b kv_alloc={kv_32k_2b} != {eq_kv['kv_3b2b_32k_bytes']}")
    _require(kv_32k_3b == int(eq_kv["kv_3b3b_32k_bytes"]), "T32K_KV_ALLOC_3B", f"32K 3b kv_alloc={kv_32k_3b} != {eq_kv['kv_3b3b_32k_bytes']}")
    for t_arm in ("had163_3b2b", "had163_3b3b"):
        tv = _require_strict_int(t32k[t_arm].get("vram_used_bytes"), "T32K_VRAM", f"{t_arm}.vram_used_bytes")
        _require(tv > 536870912, "T32K_VRAM_LOW", f"{t_arm} vram={tv} <= 0.5 GiB")
        _require(_require_strict_int(t32k[t_arm].get("hot_slots_active"), "T32K_HOT", f"{t_arm}.hot_slots_active") > 0, "T32K_HOT", f"{t_arm} hot_slots<=0")
        fits_b = _require_strict_bool(t32k[t_arm].get("fits_vram_cap"), "T32K_FITS_TYPE", f"{t_arm}.fits_vram_cap")
        _require(fits_b == (tv <= vram_cap), "T32K_FITS_MISMATCH", f"{t_arm} fits_vram_cap={fits_b} != ({tv} <= {vram_cap})")

    max_vram_obs = max(
        _require_strict_int(b1_k3_arm["vram_used_bytes"], "VRAM_B1", "b1 vram"),
        _require_strict_int(b16_k3_arm["vram_used_bytes"], "VRAM_B16", "b16 vram"),
        _require_strict_int(t32k["had163_3b2b"]["vram_used_bytes"], "VRAM_32K_2B", "32k 2b vram"),
        _require_strict_int(t32k["had163_3b3b"]["vram_used_bytes"], "VRAM_32K_3B", "32k 3b vram"),
    )
    kg3_details = {
        "cold_stall_ratio_le_025": _require_finite(b1_k3_arm["p223a_stall_ratio"], "STALL_B1", "stall") <= float(g3["b1_k3_cold_stall_ratio_le"]),
        "dyn_alloc_delta_1k_zero": _require_strict_int(b1_k3_arm["dyn_vram_delta_bytes"], "DYN_1K", "dyn_delta") == int(g3["dyn_alloc_delta_1k_bytes"]),
        "kirchhoff_imbalance_zero": all(int(a["kirchhoff_imbalance"]) == int(g3["kirchhoff_imbalance"]) for a in nv.values()),
        "t32k_fits_and_pos32767_ok": (
            t32k["had163_3b2b"]["fits_vram_cap"] is True
            and t32k["had163_3b2b"]["pos_32767_step_ok"] is True
            and t32k["had163_3b2b"]["pos_32768_rejected"] is True
            and t32k["had163_3b3b"]["fits_vram_cap"] is True
            and t32k["had163_3b3b"]["pos_32767_step_ok"] is True
            and t32k["had163_3b3b"]["pos_32768_rejected"] is True
        ),
        "vram_le_62gib": max_vram_obs <= vram_cap,
    }
    kg3_pass = all(kg3_details.values())

    # KG-SQ3-4: Throughput & Live NVML Telemetry
    kg4_details = {
        "b16_k3_tok_per_s_ge_155": _require_finite(b16_k3_arm["tok_per_s"], "TPS_B16", "b16 tps") >= float(g4["b16_k3_tok_per_s_ge"]),
        "b1_k3_tok_per_s_ge_48": _require_finite(b1_k3_arm["tok_per_s"], "TPS_B1", "b1 tps") >= float(g4["b1_k3_tok_per_s_ge"]),
        "live_nvml_complete": all(a["telemetry_complete"] is True for a in nv.values())
        and verdict.get("energy_power_status") == ENERGY_CONTROL_TAG
        and verdict.get("energy_disclaimer") == ENERGY_DISCLAIMER,
    }
    kg4_pass = all(kg4_details.values())

    # KG-SQ3-5_in_script: In-Script Hygiene & Offline Closure
    hyg = verdict["hygiene"]
    bp_bytes = _require_strict_int(verdict["backprop_bytes"], "BP_BYTES", "backprop_bytes")
    if anc["require_zero_backprop"] is True:
        _require(bp_bytes == 0, "NONZERO_BACKPROP", f"backprop_bytes={bp_bytes}")
    kg5_details = {
        "benchmark_table_bound": verdict["benchmark_table_bound"] is True,
        "r5_probes_ge_min": _require_strict_int(verdict["r5_probes_blocked"], "R5_CNT", "r5_probes_blocked") >= int(g5["min_r5_probes_blocked"]),
        "zero_backprop_bytes": bp_bytes == 0,
        "zero_hygiene_violations": (
            int(hyg["elf_count"]) == 0
            and int(hyg["weights_count"]) == 0
            and int(hyg["pycache_count"]) == 0
            and int(hyg["home_leaks"]) == 0
        ),
    }
    kg5_pass = all(kg5_details.values())

    in_script_all_pass = kg1_pass and kg2_pass and kg3_pass and kg4_pass and kg5_pass
    return {
        "IN_SCRIPT_ALL_PASS": in_script_all_pass,
        "KG-SQ3-1": kg1_pass,
        "KG-SQ3-1_details": kg1_details,
        "KG-SQ3-2": kg2_pass,
        "KG-SQ3-2_details": kg2_details,
        "KG-SQ3-3": kg3_pass,
        "KG-SQ3-3_details": kg3_details,
        "KG-SQ3-4": kg4_pass,
        "KG-SQ3-4_details": kg4_details,
        "KG-SQ3-5_in_script": kg5_pass,
        "KG-SQ3-5_in_script_details": kg5_details,
        "external_cli_gates_required": list(prereg["gate_verification_scope"]["external_cli_gates_required"]),
        "overall_status": "IN_SCRIPT_PASS_PENDING_EXTERNAL_AUDIT" if in_script_all_pass else "HONEST_PARTIAL_KILL_GATE_DISCLOSURE",
    }


def render_stage1_report(verdict: dict[str, Any]) -> str:
    """Deterministic canonical Markdown report strictly binding all benchmark/parity/NVML metrics (silqing#3)."""
    kg = verdict["kill_gates"]
    p = verdict["parity"]
    comp = verdict["compile"]
    st_gpu = verdict["gpu_selftest"]
    s216 = verdict["s216_avx_audit"]
    q = verdict["quality"]
    t32k = verdict["t32k_arena_live"]
    nv = verdict["nvml_benchmarks"]
    b1k3 = nv["b1_k3_default_kv"]
    b1k1 = nv["b1_k1_default_kv"]
    b16k3 = nv["b16_k3_default_kv"]
    b1k3_fp = nv["b1_k3_fp32_kv"]
    b16k3_fp = nv["b16_k3_fp32_kv"]
    eq = verdict["exact_q_proofs"]
    pa_name = verdict["selected_default_kv_arm"]
    pa = q[pa_name]

    lines = [
        "# Track S232 (`Silqing-2.0`) Stage-1 Live RTX 3080 Verification Report",
        "",
        f"- **In-Script Status:** `{kg['overall_status']}` (`KG-SQ3-1={kg['KG-SQ3-1']}`, `KG-SQ3-2={kg['KG-SQ3-2']}`, `KG-SQ3-3={kg['KG-SQ3-3']}`, `KG-SQ3-4={kg['KG-SQ3-4']}`, `KG-SQ3-5_in_script={kg['KG-SQ3-5_in_script']}`)",
        f"- **External CLI Gates Pending:** `{', '.join(kg['external_cli_gates_required'])}`",
        f"- **Default Quantized KV Profile:** `{pa_name}` (`sink=0`, `crest^2={eq['h8_had163']['crest_sq_exact']}`, `3bK/2bV={eq['kv_arena']['bpw_3b2b_exact']} bpw` `{eq['kv_arena']['comp_3b2b_vs_bf16_exact']}x`, `3bK/3bV={eq['kv_arena']['bpw_3b3b_exact']} bpw` `{eq['kv_arena']['comp_3b3b_vs_bf16_exact']}x`)",
        f"- **Pack Reuse (`0.0 s`):** `$HOME/hf-releases/staging-silqing-1.0/inkling2_formb.slqi` (`{verdict['pack_reuse']['slqi_bytes']}` B, SHA-256 `{verdict['pack_reuse']['slqi_sha256']}`)",
        f"- **PREREG / ARCH SHA-256:** `{verdict['prereg_sha256']}` / `{verdict['arch_sha256']}`",
        "",
        "## 1. Parity, Safety, S216 AVX Hardening & Zero-Spill `sm_86` SASS (`KG-SQ3-2`)",
        "",
        f"- **Compile & SASS (`sm_86`):** `{comp['kernels']}` main / `{comp['bench_kernels']}` bench / `{comp['shared_kernels']}` shared kernels, `max_regs={comp['max_regs']}`, `stack={comp['stack_bytes']} B`, `spill={comp['spill_bytes']} B`, `SASS LDL/STL={comp['sass_ldl']}/{comp['sass_stl']}`",
        f"- **FP32 Form-B Logit Parity:** `B=1` max err `{p['b1_max_logit_err']:.3e}` (`cos={p['b1_cos_sim']:.7f}`, top-1 `{p['b1_top1_match']}`), `B=2 (pos=0..259)` max err **`{p['b2_seq260_max_logit_err']:.3e}`** (`cos_min={p['b2_seq260_cos_sim_min']:.7f}`, cured vs V2.1 `1.055e-03`), `B=1 (pos=0..1030, dist>=1024)` max err **`{p['b1_seq1031_max_logit_err']:.3e}`** (`cos={p['b1_seq1031_cos_sim']:.7f}`, top-1 `{p['b1_seq1031_top1_match']}`), `B=16 (pos=0)` max err `{p['b16_max_logit_err']:.3e}` (`16/16` `{p['b16_top1_match_pct']:.1f}%`), `B=16 (pos=0..7)` max err `{p['b16_seq8_max_logit_err']:.3e}`",
        f"- **Safety & Hardware Traps:** clean SEC/DED `{st_gpu['clean_sec']}/{st_gpu['clean_ded']}`, SEC `{st_gpu['sec_3of3_hits']}/3` (`diff={st_gpu['sec_heal_max_diff']:.1e}`), DED `{st_gpu['ded_3of3_hits']}/3` (`safe_halt={st_gpu['ded_safe_halt']}`), IRIS `{st_gpu['iris_1of1_trap']}/1`, runtime traps `gpu_ded={p['runtime_ded_iris_traps']['gpu_ded']}`/`gpu_iris={p['runtime_ded_iris_traps']['gpu_iris']}`/`avx_cold_ded={p['runtime_ded_iris_traps']['avx_cold_ded']}`, `tree_ulp={st_gpu['tree_reduce_ulp_mismatches']}`, `H_8xHad16.3 GPU rt err={st_gpu['h8_had163_gpu_rt_err']:.3e}`, `FP8 E4M3={st_gpu['fp8_e4m3_exact']}/126`, `FP8 E5M2={st_gpu['fp8_e5m2_exact']}/123`",
        f"- **S216 C11 AVX Hardening:** `u=129` guard `rc={s216['u129_guard_rc']}`, `GF(2^61-1)` Freivalds `{s216['freivalds_detected']}/{s216['freivalds_total']}` (`clean_ok={s216['freivalds_clean_ok']}`), `16x16` AVX2 transpose `ok={s216['transpose_16x16_ok']}`, `ASan/UBSan clean={s216['asan_ubsan_clean']}`",
        "",
        "## 2. Held-Out Quality & Domain Anchors (`KG-SQ3-1`, `K=3`, Disjoint `WT2_val` Calibration)",
        "",
        "| KV Mode Arm | `WT2` (`T=2048`) NLL / PPL | Delta vs FP32 | Passkey Needle (`N=40`, `1K/2K`) | `GSM8K` NLL | `Countdown` NLL | `ARC-Easy` (`N=64`) |",
        "| :--- | :---: | :---: | :---: | :---: | :---: | :---: |",
    ]
    fp_wt2 = float(q["fp32_kv"]["wt2_k3_t2048_nll"])
    for key, label in (
        ("fp32_kv", "FP32 Exact KV (Baseline)"),
        ("had163_3b3b", "`H_8 x Had.16.3` `3bK/3bV` (`3.0625 bpw`)"),
        ("had163_3b2b", "`H_8 x Had.16.3` `3bK/2bV` (`2.5625 bpw`)"),
    ):
        a = q[key]
        d_wt2 = float(a["wt2_k3_t2048_nll"]) - fp_wt2
        pk_str = f"{a['passkey_niah_acc'] * 100.0:.2f}% ({a['passkey_niah_hits']}/{a['passkey_niah_total']})"
        lines.append(
            f"| {label} | `{a['wt2_k3_t2048_nll']:.4f}` / `{a['wt2_k3_t2048_ppl']:.3f}` | `{d_wt2:+.4f}` | `{pk_str}` | `{a['gsm8k_k3_nll']:.4f}` | `{a['countdown_k3_nll']:.4f}` | `{a['arc_easy_acc'] * 100.0:.2f}%` (`{a['arc_easy_hits']}/{a['arc_easy_total']}`) |"
        )

    lines.extend([
        "",
        "## 3. `T=32K` Static Arena Fit & Memory Envelope (`KG-SQ3-3`)",
        "",
        f"- **`H_8 x Had.16.3` `3bK/2bV` @ `T=32,768` (`K=3`):** KV ring `{t32k['had163_3b2b']['kv_alloc_bytes']}` B (`{t32k['had163_3b2b']['kv_alloc_bytes'] / (1024**2):.3f}` MiB vs `{eq['kv_arena']['kv_bf16_32k_bytes'] / (1024**2):.3f}` MiB BF16), live VRAM `{t32k['had163_3b2b']['vram_used_bytes']}` B (`{t32k['had163_3b2b']['vram_used_bytes'] / (1024**3):.3f}` GiB `<= 6.20 GiB`), `hot_slots_active={t32k['had163_3b2b']['hot_slots_active']}`, `pos=32767 ok={t32k['had163_3b2b']['pos_32767_step_ok']}`, `pos=32768 rejected={t32k['had163_3b2b']['pos_32768_rejected']}`",
        f"- **`H_8 x Had.16.3` `3bK/3bV` @ `T=32,768` (`K=3`):** KV ring `{t32k['had163_3b3b']['kv_alloc_bytes']}` B (`{t32k['had163_3b3b']['kv_alloc_bytes'] / (1024**2):.3f}` MiB), live VRAM `{t32k['had163_3b3b']['vram_used_bytes']}` B (`{t32k['had163_3b3b']['vram_used_bytes'] / (1024**3):.3f}` GiB `<= 6.20 GiB`), `hot_slots_active={t32k['had163_3b3b']['hot_slots_active']}`, `pos=32767 ok={t32k['had163_3b3b']['pos_32767_step_ok']}`, `pos=32768 rejected={t32k['had163_3b3b']['pos_32768_rejected']}`",
        "",
        f"## 4. Live `100 Hz` NVML Throughput & Provisional Laptop Telemetry (`KG-SQ3-4`, Matched `t_max_per_b={b1k3['t_max_per_b']}`, `{ENERGY_CONTROL_TAG}`)",
        "",
        "| Benchmark Arm | `slot_mod` | `tok/s` | `VRAM` (`GiB`) | `Hot Slots` | `Hit Rate` | `Cold Stall` | `Dyn Alloc` | `Avg Power` (`W`) | `J/tok` | `tok/J` | `Wh/run` | `Max Temp` (`C`) |",
        "| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |",
    ])
    for label, a in (
        (f"`B=1 K=3` (`{pa_name}`, `1,000` steps)", b1k3),
        (f"`B=1 K=1` (`{pa_name}`, `300` steps)", b1k1),
        (f"`B=16 K=3` (`{pa_name}`, `64` steps)", b16k3),
        ("`B=1 K=3` (`fp32_kv`, `1,000` steps)", b1k3_fp),
        ("`B=16 K=3` (`fp32_kv`, `64` steps)", b16k3_fp),
    ):
        lines.append(
            f"| {label} | `{a['slot_mod']}` | `{a['tok_per_s']:.2f}` | `{a['vram_used_bytes'] / (1024**3):.3f}` | `{a['hot_slots_active']}` | `{a['hyst2_hit_rate'] * 100.0:.2f}%` | `{a['p223a_stall_ratio']:.4f}` | `{a['dyn_vram_delta_bytes']} B` | `{a['nvml_avg_power_w']:.2f}` | `{a['energy_j_per_tok']:.4f}` | `{a['energy_tok_per_j']:.4f}` | `{a['energy_wh_run']:.6f}` | `{a['gpu_temp_max_c']:.1f}` |"
        )

    lines.extend([
        "",
        f"- **Mandatory Energy Disclaimer (`{ENERGY_CONTROL_TAG}`):** {ENERGY_DISCLAIMER}",
        f"- **Hygiene & Negative Controls (`KG-SQ3-5_in_script`):** `R5 probes blocked={verdict['r5_probes_blocked']}`, `backprop_bytes={verdict['backprop_bytes']}`, `weights={verdict['hygiene']['weights_count']}`, `elf={verdict['hygiene']['elf_count']}`, `pycache={verdict['hygiene']['pycache_count']}`, `home_leaks={verdict['hygiene']['home_leaks']}`, `post_teardown_alloc_bytes={verdict['post_teardown_alloc_bytes']}`, `post_exit_nvidia_smi_mib={verdict['post_exit_nvidia_smi_mib']}`.",
        "",
    ])
    return "\n".join(lines)


# ----------------------------------------------------------------------------
# Build, SASS Audit & C ABI Binding
# ----------------------------------------------------------------------------

def _parse_ptxas_log(log_path: Path) -> list[tuple[str, int, int, int, int]]:
    txt = _read_regular_bytes_nofollow(log_path, max_bytes=MAX_JSON_BYTES).decode("utf-8")
    raw_hdrs = re.findall(r"Function properties for [^\n]+", txt)
    pat = re.compile(
        r"Function properties for ([^\n]+)\n\s+(\d+) bytes stack frame, (\d+) bytes spill stores, (\d+) bytes spill loads"
        r"\nptxas info\s+: Used (\d+) registers"
    )
    parsed = [(m[0].strip(), int(m[4]), int(m[1]), int(m[2]), int(m[3])) for m in pat.findall(txt)]
    _require(len(parsed) == len(raw_hdrs) and len(parsed) > 0, "PTX_PARSE", f"{log_path.name}: {len(parsed)}/{len(raw_hdrs)}")
    return parsed


def build_and_audit_binaries() -> tuple[Path, Path, dict[str, Any], dict[str, Any]]:
    env = dict(os.environ)
    env["CUDA_VISIBLE_DEVICES"] = ""
    if "/opt/cuda/bin" not in env.get("PATH", "").split(":") and Path("/opt/cuda/bin/nvcc").is_file():
        env["PATH"] = "/opt/cuda/bin:" + env.get("PATH", "")
    r = subprocess.run(
        ["make", "-C", str(TRACK_DIR), "all"],
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    _require(r.returncode == 0, "MAKE_ALL_FAIL", (r.stdout + "\n" + r.stderr)[-1200:])

    ek = _parse_ptxas_log(BUILD_DIR / "ptxas_kernels.log")
    eb = _parse_ptxas_log(BUILD_DIR / "ptxas_bench.log")
    es = _parse_ptxas_log(BUILD_DIR / "ptxas_shared.log")
    all_e = ek + eb + es
    max_regs = max(e[1] for e in all_e)
    stack_b = max(e[2] for e in all_e)
    spill_b = sum(e[3] + e[4] for e in all_e)
    ldl_tot = 0
    stl_tot = 0
    for sname in ("silqing_kernels_sm86.sass", "silqing_bench_sm86.sass", "silqing_shared_sm86.sass"):
        stxt = _read_regular_bytes_nofollow(BUILD_DIR / sname, max_bytes=64 * 1024 * 1024).decode("utf-8", errors="replace")
        ldl_tot += len(re.findall(r"\bLDL(?:\.[A-Z0-9]+)?\b", stxt))
        stl_tot += len(re.findall(r"\bSTL(?:\.[A-Z0-9]+)?\b", stxt))
    _require(max_regs <= 48 and stack_b == 0 and spill_b == 0 and ldl_tot == 0 and stl_tot == 0,
             "SASS_SPILL", f"regs={max_regs} stack={stack_b} spill={spill_b} ldl={ldl_tot} stl={stl_tot}")

    r_avx = subprocess.run([str(BUILD_DIR / "silqing_avx512_test"), "--self-test"], env=env, capture_output=True, text=True, check=False)
    _require(r_avx.returncode == 0, "AVX_SELFTEST_FAIL", r_avx.stdout + r_avx.stderr)
    avx_j = strict_json_loads(r_avx.stdout.strip().splitlines()[-1])
    _require(avx_j.get("status") == "PASS", "AVX_STATUS", str(avx_j))
    asan_err = _read_regular_bytes_nofollow(BUILD_DIR / "asan_stderr.txt", max_bytes=1024 * 1024)
    _require(len(asan_err) == 0, "ASAN_STDERR", asan_err.decode("utf-8", errors="replace")[:400])

    compile_info = {
        "bench_kernels": len(eb),
        "kernels": len(ek),
        "max_regs": max_regs,
        "sass_ldl": ldl_tot,
        "sass_stl": stl_tot,
        "shared_kernels": len(es),
        "spill_bytes": spill_b,
        "stack_bytes": stack_b,
    }
    s216_info = {
        "asan_ubsan_clean": True,
        "cpu_features": avx_j["cpu_features"],
        "freivalds_clean_ok": int(avx_j["s216_freivalds_clean_ok"]) == 1,
        "freivalds_detected": int(avx_j["s216_freivalds_detected"]),
        "freivalds_total": int(avx_j["s216_freivalds_total"]),
        "kv_h8_had163_ortho_err": float(avx_j["kv_h8_had163_ortho_err"]),
        "kv_pack_bijection_ok": int(avx_j["kv_pack_bijection_ok"]) == 1,
        "transpose_16x16_ok": int(avx_j["s216_transpose_16x16_ok"]) == 1,
        "u129_guard_rc": int(avx_j["s216_u129_guard_rc"]),
    }
    return BUILD_DIR / "silqing_bench_sm86", BUILD_DIR / "libsilqing_s232.so", compile_info, s216_info


def _bind_engine_lib(so_path: Path) -> ctypes.CDLL:
    lib = ctypes.CDLL(str(so_path))
    lib.silqing_engine_create.argtypes = [ctypes.c_char_p, ctypes.c_uint32, ctypes.c_uint32]
    lib.silqing_engine_create.restype = ctypes.c_void_p
    lib.silqing_engine_create_v2.argtypes = [ctypes.c_char_p, ctypes.c_uint32, ctypes.c_uint32, ctypes.c_uint32, ctypes.c_uint32]
    lib.silqing_engine_create_v2.restype = ctypes.c_void_p
    lib.silqing_engine_destroy.argtypes = [ctypes.c_void_p]
    lib.silqing_engine_destroy.restype = None
    lib.silqing_engine_reset_kv.argtypes = [ctypes.c_void_p]
    lib.silqing_engine_reset_kv.restype = None
    lib.silqing_engine_reset_hyst2.argtypes = [ctypes.c_void_p]
    lib.silqing_engine_reset_hyst2.restype = None
    lib.silqing_engine_set_b1_gpu_cold_prefetch.argtypes = [ctypes.c_void_p, ctypes.c_uint32]
    lib.silqing_engine_set_b1_gpu_cold_prefetch.restype = ctypes.c_int
    lib.silqing_engine_set_kv_centroids.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p]
    lib.silqing_engine_set_kv_centroids.restype = ctypes.c_int
    lib.silqing_engine_get_kv_info.argtypes = [
        ctypes.c_void_p, ctypes.POINTER(ctypes.c_uint32), ctypes.POINTER(ctypes.c_uint32),
        ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint32),
    ]
    lib.silqing_engine_get_kv_info.restype = ctypes.c_int
    lib.silqing_engine_collect_kv_cal_b1.argtypes = [
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint32, ctypes.c_uint32,
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint32, ctypes.POINTER(ctypes.c_uint32),
    ]
    lib.silqing_engine_collect_kv_cal_b1.restype = ctypes.c_int
    lib.silqing_engine_forward_tokens_b1.argtypes = [
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint32, ctypes.c_uint32,
        ctypes.c_float, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
    ]
    lib.silqing_engine_forward_tokens_b1.restype = ctypes.c_int
    lib.silqing_engine_forward_step_batch.argtypes = [
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint32, ctypes.c_uint32,
        ctypes.c_uint32, ctypes.c_float, ctypes.c_void_p, ctypes.POINTER(ctypes.c_double),
    ]
    lib.silqing_engine_forward_step_batch.restype = ctypes.c_int
    lib.silqing_engine_forward_tokens_batch.argtypes = [
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint32, ctypes.c_uint32,
        ctypes.c_uint32, ctypes.c_float, ctypes.c_void_p,
    ]
    lib.silqing_engine_forward_tokens_batch.restype = ctypes.c_int
    lib.silqing_engine_test_runtime_ded_iris.argtypes = [ctypes.c_void_p, ctypes.c_uint32]
    lib.silqing_engine_test_runtime_ded_iris.restype = ctypes.c_int
    lib.silqing_engine_eval_sequences_nll_batch.argtypes = [
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint32, ctypes.c_uint32, ctypes.c_uint32,
        ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_uint64), ctypes.c_void_p,
    ]
    lib.silqing_engine_eval_sequences_nll_batch.restype = ctypes.c_int
    lib.silqing_engine_generate_greedy_batch.argtypes = [
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint32, ctypes.c_uint32,
        ctypes.c_uint32, ctypes.c_uint32, ctypes.c_void_p,
    ]
    lib.silqing_engine_generate_greedy_batch.restype = ctypes.c_int
    lib.silqing_engine_score_choices_prefix_b1.argtypes = [
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint32, ctypes.c_void_p,
        ctypes.c_void_p, ctypes.c_uint32, ctypes.c_uint32, ctypes.c_void_p,
    ]
    lib.silqing_engine_score_choices_prefix_b1.restype = ctypes.c_int
    lib.silqing_engine_bench_nvml.argtypes = [
        ctypes.c_void_p, ctypes.c_uint32, ctypes.c_uint32, ctypes.c_float,
        ctypes.c_uint32, ctypes.c_uint32, ctypes.c_void_p, ctypes.c_uint32,
        ctypes.c_char_p, ctypes.c_uint32,
    ]
    lib.silqing_engine_bench_nvml.restype = ctypes.c_int
    return lib


# ----------------------------------------------------------------------------
# Dataset Loaders (Verified SHA-256 Parquets, Disjoint Cal / Held-Out Splits)
# ----------------------------------------------------------------------------

def _resolve_hf_blob_regular(snapshot_file: Path) -> Path:
    hub_root = (HOME_DIR / ".cache" / "huggingface" / "hub").resolve()
    resolved = snapshot_file.resolve()
    _require(resolved.is_relative_to(hub_root), "HF_BLOB_ESCAPE", f"Blob escaped HF cache: {snapshot_file.name}")
    _require(resolved.is_file() and not resolved.is_symlink(), "HF_BLOB_NOT_REG", f"Bad blob: {resolved.name}")
    return resolved


def _verify_parquet_file(path: Path, expected_bytes: int, expected_sha256: str) -> Path:
    blob = _resolve_hf_blob_regular(path)
    sha, nbytes = _sha256_regular_nofollow(blob, max_bytes=64 * 1024 * 1024)
    _require(nbytes == expected_bytes, "PARQUET_SIZE", f"{path.name}: {nbytes} != {expected_bytes}")
    _require(sha == expected_sha256, "PARQUET_SHA", f"{path.name}: {sha} != {expected_sha256}")
    return blob


def _build_countdown_items(seed: int, n_items: int) -> list[dict[str, Any]]:
    rng = random.Random(seed)
    items: list[dict[str, Any]] = []
    seen: set[tuple[int, ...]] = set()
    ops = ("+", "-", "*")
    while len(items) < n_items:
        nums = tuple(sorted(rng.randint(2, 25) for _ in range(4)))
        if nums in seen:
            continue
        a, b, c, d = nums
        o1, o2, o3 = rng.choice(ops), rng.choice(ops), rng.choice(ops)
        v1 = a + b if o1 == "+" else (a - b if o1 == "-" else a * b)
        v2 = v1 + c if o2 == "+" else (v1 - c if o2 == "-" else v1 * c)
        val = v2 + d if o3 == "+" else (v2 - d if o3 == "-" else v2 * d)
        if 10 <= val <= 400:
            seen.add(nums)
            expr = f"(({a} {o1} {b}) {o2} {c}) {o3} {d}"
            items.append({
                "prompt": f"Use the numbers {list(nums)} to reach target {val}.\nAnswer: ",
                "answer": f"{expr} = {val}",
                "target": val,
            })
    return items


def load_verified_benchmarks(prereg: dict[str, Any]) -> dict[str, Any]:
    import pyarrow.parquet as pq

    hub = HOME_DIR / ".cache" / "huggingface" / "hub"
    bm = prereg["benchmarks"]
    wt2_dir = hub / "datasets--Salesforce--wikitext" / "snapshots" / bm["wikitext2"]["dataset_revision"] / "wikitext-2-raw-v1"
    gsm_dir = hub / "datasets--openai--gsm8k" / "snapshots" / bm["gsm8k"]["dataset_revision"] / "main"
    arc_dir = hub / "datasets--allenai--ai2_arc" / "snapshots" / bm["arc_easy"]["dataset_revision"] / "ARC-Easy"

    wt2_val_b = _verify_parquet_file(wt2_dir / "validation-00000-of-00001.parquet", bm["wikitext2"]["val_parquet_bytes"], bm["wikitext2"]["val_parquet_sha256"])
    wt2_tst_b = _verify_parquet_file(wt2_dir / "test-00000-of-00001.parquet", bm["wikitext2"]["test_parquet_bytes"], bm["wikitext2"]["test_parquet_sha256"])
    gsm_trn_b = _verify_parquet_file(gsm_dir / "train-00000-of-00001.parquet", bm["gsm8k"]["train_parquet_bytes"], bm["gsm8k"]["train_parquet_sha256"])
    gsm_tst_b = _verify_parquet_file(gsm_dir / "test-00000-of-00001.parquet", bm["gsm8k"]["test_parquet_bytes"], bm["gsm8k"]["test_parquet_sha256"])
    arc_tst_b = _verify_parquet_file(arc_dir / "test-00000-of-00001.parquet", bm["arc_easy"]["test_parquet_bytes"], bm["arc_easy"]["test_parquet_sha256"])

    wt2_val_texts = [t for t in pq.read_table(wt2_val_b)["text"].to_pylist() if isinstance(t, str) and len(t.strip()) > 0]
    wt2_tst_texts = [t for t in pq.read_table(wt2_tst_b)["text"].to_pylist() if isinstance(t, str) and len(t.strip()) > 0]

    gsm_tab = pq.read_table(gsm_tst_b)
    gsm_hold: list[dict[str, str]] = []
    for q_s, a_s in zip(gsm_tab["question"].to_pylist(), gsm_tab["answer"].to_pylist(), strict=True):
        m = re.search(r"####\s*([-+]?[0-9][0-9,]*(?:\.[0-9]+)?(?:/[0-9]+)?)", str(a_s))
        if m:
            gsm_hold.append({"prompt": f"Question: {q_s}\nAnswer:", "answer": f" {a_s}"})
        if len(gsm_hold) >= int(bm["gsm8k"]["eval_items"]):
            break
    _require(len(gsm_hold) == int(bm["gsm8k"]["eval_items"]), "GSM_COUNT", f"got {len(gsm_hold)}")

    arc_tab = pq.read_table(arc_tst_b)
    arc_rows: list[dict[str, Any]] = []
    for q_s, ch_d, ak in zip(
        arc_tab["question"].to_pylist(), arc_tab["choices"].to_pylist(), arc_tab["answerKey"].to_pylist(), strict=True
    ):
        labels = list(ch_d["label"])
        texts = list(ch_d["text"])
        if len(labels) == 4 and ak in labels:
            arc_rows.append({"question": str(q_s), "labels": labels, "texts": texts, "gold_idx": labels.index(ak)})
    rng_arc = random.Random(int(bm["arc_easy"]["eval_seed"]))
    rng_arc.shuffle(arc_rows)
    arc_eval = arc_rows[: int(bm["arc_easy"]["eval_items"])]
    _require(len(arc_eval) == int(bm["arc_easy"]["eval_items"]), "ARC_COUNT", f"got {len(arc_eval)}")

    cd_hold = _build_countdown_items(int(bm["countdown"]["hold_seed"]), int(bm["countdown"]["eval_items"]))
    return {
        "arc_eval": arc_eval,
        "cd_hold": cd_hold,
        "gsm_hold": gsm_hold,
        "gsm_train_blob": gsm_trn_b,
        "wt2_test_texts": wt2_tst_texts,
        "wt2_val_texts": wt2_val_texts,
    }


def _load_inkling_tokenizer() -> Any:
    from transformers import AutoTokenizer

    tok_dir = HOME_DIR / "hf-releases" / "staging-silqing-1.0"
    tok = AutoTokenizer.from_pretrained(str(tok_dir), local_files_only=True)
    _require(int(tok.eos_token_id) == EOS_TOKEN_ID, "TOK_EOS", f"eos={tok.eos_token_id}")
    return tok


def build_wt2_windows(tokenizer: Any, texts: list[str], n_seqs: int, seq_len: int) -> list[list[int]]:
    full_ids: list[int] = []
    need = n_seqs * seq_len + 64
    for txt in texts:
        ids = tokenizer.encode(txt, add_special_tokens=False)
        if ids:
            full_ids.extend(ids)
            full_ids.append(EOS_TOKEN_ID)
        if len(full_ids) >= need:
            break
    _require(len(full_ids) >= n_seqs * seq_len, "WT2_SHORT", f"only {len(full_ids)} < {n_seqs * seq_len}")
    return [full_ids[i * seq_len : (i + 1) * seq_len] for i in range(n_seqs)]


def build_passkey_niah_items(prereg: dict[str, Any], tokenizer: Any) -> list[dict[str, Any]]:
    pk_cfg = prereg["benchmarks"]["passkey_niah"]
    rng = random.Random(int(pk_cfg["seed"]))
    digits = int(pk_cfg["passkey_digits"])
    lo_d = 10 ** (digits - 1)
    hi_d = (10 ** digits) - 1
    items: list[dict[str, Any]] = []
    dist_toks = [tokenizer.encode(" " + s, add_special_tokens=False) for s in DISTRACTOR_SENTENCES]
    prefix_toks = tokenizer.encode(
        "There is an important secret passkey hidden inside the following text. Read carefully and remember it.\n",
        add_special_tokens=False,
    )
    suffix_toks = tokenizer.encode(
        "\nQuestion: What is the 6-digit passkey hidden in the text above?\nAnswer: The passkey is ",
        add_special_tokens=False,
    )
    for ctx_len in pk_cfg["context_lengths"]:
        for depth_pct in pk_cfg["depths_pct"]:
            for rep in range(int(pk_cfg["items_per_depth_per_len"])):
                key_str = str(rng.randint(lo_d, hi_d))
                needle_toks = tokenizer.encode(
                    f"\nThe secret passkey is {key_str}. Remember this number: {key_str}.\n",
                    add_special_tokens=False,
                )
                body_budget = int(ctx_len) - len(prefix_toks) - len(needle_toks) - len(suffix_toks)
                _require(body_budget > 64, "PK_BUDGET", f"budget={body_budget}")
                n_before = int(round(body_budget * (int(depth_pct) / 100.0)))
                n_after = body_budget - n_before

                def _fill(target_len: int) -> list[int]:
                    buf: list[int] = []
                    while len(buf) < target_len:
                        buf.extend(dist_toks[rng.randrange(len(dist_toks))])
                    return buf[:target_len]

                prompt_ids = prefix_toks + _fill(n_before) + needle_toks + _fill(n_after) + suffix_toks
                _require(len(prompt_ids) == int(ctx_len), "PK_EXACT_LEN", f"{len(prompt_ids)} != {ctx_len}")
                items.append({
                    "context_len": int(ctx_len),
                    "depth_pct": int(depth_pct),
                    "passkey": key_str,
                    "prompt_ids": prompt_ids,
                    "rep": rep,
                })
    _require(len(items) == int(pk_cfg["total_items"]), "PK_TOTAL", f"{len(items)}")
    return items


# ----------------------------------------------------------------------------
# Comprehensive R5 Must-Fail Negative-Control Probes (>= 64 Named Codes; 126 Live)
# ----------------------------------------------------------------------------

def _set_k(d: dict[str, Any], key: str, val: Any) -> None:
    d[key] = val


def _make_synthetic_valid_verdict(prereg: dict[str, Any]) -> dict[str, Any]:
    eq_h = prove_h8_had163_exact_q(int(prereg["immutable_anchors"]["d_seed_base"]), int(prereg["immutable_anchors"]["s_seed_base"]))
    eq_kv = prove_kv_bpw_and_arena_exact_q()
    nv_cfg = prereg["benchmarks"]["nvml_throughput"]
    b_max = int(nv_cfg["b_max"])
    t_max_b = int(nv_cfg["t_max_per_b"])
    min_r5 = int(prereg["kill_gates"]["KG-SQ3-5_in_script"]["min_r5_probes_blocked"])

    def _nv(b: int, k: int, steps: int, tps: float, vram: int, stall: float = 0.20, kv_m: int = 2) -> dict[str, Any]:
        toks = steps * b
        dur = round(float(toks) / tps, 6)
        tps_exact = round(float(toks) / dur, 4)
        wall_s = round(dur + 0.005, 6)
        samples = max(20, int(round(99.0 * wall_s)))
        hz = round(float(samples) / wall_s, 2)
        pwr = 75.0
        ej = round(pwr * wall_s, 4)
        wh = round(ej / 3600.0, 8)
        jpt = round(ej / float(toks), 4)
        tpj = round(float(toks) / ej, 4)
        n_pass = 24 if k <= 1 else (24 + (k - 1) * 12)
        tot_lk = toks * n_pass * 8
        h_hits = int(tot_lk * 95 // 100)
        h_miss = tot_lk - h_hits
        hr = round(float(h_hits) / float(tot_lk), 6)
        h_sw = 680
        l_filt = 19400
        l_sw = 24100
        kv_b = _expected_nvml_kv_alloc_bytes(kv_m, prereg)
        return {
            "avg_sm_clock_mhz": 1600.0,
            "batch": b,
            "chatter_cut_frac": round(1.0 - float(h_sw) / float(l_filt), 6),
            "chatter_cut_vs_1hit_lru_frac": round(1.0 - float(h_sw) / float(l_sw), 6),
            "dyn_vram_delta_bytes": 0,
            "elapsed_s": dur,
            "energy_j": ej,
            "energy_j_per_tok": jpt,
            "energy_tok_per_j": tpj,
            "energy_wh_run": wh,
            "gpu_temp_max_c": 74.0,
            "gpu_temp_mean_c": 71.5,
            "hot_slots_active": 1618 if kv_m != 0 else 1503,
            "hyst2_hit_rate": hr,
            "hyst_hits": h_hits,
            "hyst_misses": h_miss,
            "hyst_swaps": h_sw,
            "k_passes": k,
            "kirchhoff_imbalance": 0,
            "kv_alloc_bytes": kv_b,
            "kv_mode": kv_m,
            "lru_filtered_swaps": l_filt,
            "lru_swaps": l_sw,
            "mean_k": float(k),
            "nvml_available": True,
            "nvml_avg_power_w": pwr,
            "nvml_hz": hz,
            "nvml_peak_power_w": 77.2,
            "nvml_samples": samples,
            "nvml_wall_s": wall_s,
            "p223a_recall": 0.901,
            "p223a_stall_ratio": stall,
            "peak_sm_clock_mhz": 1680.0,
            "peak_temp_c": 74.0,
            "secded_ded": 0,
            "secded_sec": 0,
            "slot_mod": max(1, (b_max * t_max_b) // b),
            "steps": steps,
            "t_max_per_b": t_max_b,
            "tau_halt": 0.0,
            "telemetry_complete": True,
            "throttle_mask": 0,
            "tok_per_s": tps_exact,
            "tokens": toks,
            "unknown_bits": 0,
            "vram_used_bytes": vram,
        }

    base_v: dict[str, Any] = {
        "arch_sha256": EXPECTED_ARCH_SHA256,
        "backprop_bytes": 0,
        "benchmark_table_bound": True,
        "calibrated_centroids": {
            "k_3b": list(prereg["immutable_anchors"]["lloyd_max_3b_init"]),
            "v_2b": list(prereg["immutable_anchors"]["lloyd_max_2b_init"]),
            "v_3b": list(prereg["immutable_anchors"]["lloyd_max_3b_init"]),
        },
        "compile": {
            "bench_kernels": 141,
            "kernels": 40,
            "max_regs": 48,
            "sass_ldl": 0,
            "sass_stl": 0,
            "shared_kernels": 141,
            "spill_bytes": 0,
            "stack_bytes": 0,
        },
        "energy_disclaimer": ENERGY_DISCLAIMER,
        "energy_power_status": ENERGY_CONTROL_TAG,
        "exact_q_proofs": {"h8_had163": eq_h, "kv_arena": eq_kv},
        "experiment": "EXP-S232-SILQING-2-0",
        "gpu_selftest": {
            "avx_gpu_3bpw_max_diff": 0.0,
            "avx_gpu_45bpw_max_diff": 0.0,
            "clean_ded": 0,
            "clean_sec": 0,
            "ded_3of3_hits": 3,
            "ded_safe_halt": True,
            "fp8_e4m3_exact": 126,
            "fp8_e5m2_exact": 123,
            "h8_had163_gpu_rt_err": 5.364e-7,
            "iris_1of1_trap": 1,
            "sec_3of3_hits": 3,
            "sec_heal_max_diff": 0.0,
            "status": "PASS",
            "tree_reduce_ulp_mismatches": 0,
        },
        "hygiene": {
            "elf_count": 0,
            "home_leaks": 0,
            "pycache_count": 0,
            "weights_count": 0,
        },
        "nvml_benchmarks": {
            "b16_k3_default_kv": _nv(16, 3, int(nv_cfg["b16_k3_steps"]), 156.0, 6520000000, stall=0.45),
            "b16_k3_fp32_kv": _nv(16, 3, int(nv_cfg["b16_k3_steps"]), 145.0, 6620000000, stall=0.50, kv_m=0),
            "b1_k1_default_kv": _nv(1, 1, int(nv_cfg["b1_k1_steps"]), 88.0, 6520000000, stall=0.30),
            "b1_k3_default_kv": _nv(1, 3, int(nv_cfg["b1_k3_steps"]), 48.5, 6520000000, stall=0.22),
            "b1_k3_fp32_kv": _nv(1, 3, int(nv_cfg["b1_k3_steps"]), 46.5, 6620000000, stall=0.31, kv_m=0),
        },
        "pack_reuse": {
            "pack_seconds": 0.0,
            "slqi_bytes": EXPECTED_SLQI_BYTES,
            "slqi_path": "$HOME/hf-releases/staging-silqing-1.0/inkling2_formb.slqi",
            "slqi_sha256": EXPECTED_SLQI_SHA256,
        },
        "parity": {
            "b16_cos_sim_min": 0.9999999,
            "b16_max_logit_err": 2.5e-5,
            "b16_seq8_max_logit_err": 3.0e-5,
            "b16_top1_match_pct": 100.0,
            "b16_top1_matches": 16,
            "b1_cos_sim": 1.0,
            "b1_max_logit_err": 9.1e-6,
            "b1_seq1031_cos_sim": 0.99999999,
            "b1_seq1031_max_logit_err": 1.2e-4,
            "b1_seq1031_top1_match": True,
            "b1_top1_match": True,
            "b2_seq260_cos_sim_min": 0.99999998,
            "b2_seq260_max_logit_err": 8.0e-5,
            "runtime_ded_iris_traps": {"avx_cold_ded": True, "gpu_ded": True, "gpu_iris": True},
        },
        "post_exit_nvidia_smi_mib": 2,
        "post_teardown_alloc_bytes": 0,
        "prereg_sha256": EXPECTED_PREREG_SHA256,
        "quality": {
            "fp32_kv": {
                "arc_easy_acc": 0.75, "arc_easy_hits": 48, "arc_easy_total": 64,
                "countdown_k3_nll": 1.01, "gsm8k_k3_nll": 1.25,
                "passkey_niah_acc": 1.0, "passkey_niah_hits": 10, "passkey_niah_total": 10,
                "wt2_k3_t2048_nll": 2.50, "wt2_k3_t2048_ppl": math.exp(2.50),
            },
            "had163_3b2b": {
                "arc_easy_acc": 0.734375, "arc_easy_hits": 47, "arc_easy_total": 64,
                "countdown_k3_nll": 1.02, "gsm8k_k3_nll": 1.26,
                "passkey_niah_acc": 0.975, "passkey_niah_hits": 39, "passkey_niah_total": 40,
                "wt2_k3_t2048_nll": 2.58, "wt2_k3_t2048_ppl": math.exp(2.58),
            },
            "had163_3b3b": {
                "arc_easy_acc": 0.75, "arc_easy_hits": 48, "arc_easy_total": 64,
                "countdown_k3_nll": 1.015, "gsm8k_k3_nll": 1.255,
                "passkey_niah_acc": 1.0, "passkey_niah_hits": 40, "passkey_niah_total": 40,
                "wt2_k3_t2048_nll": 2.53, "wt2_k3_t2048_ppl": math.exp(2.53),
            },
        },
        "r5_probes_blocked": min_r5,
        "s216_avx_audit": {
            "asan_ubsan_clean": True,
            "cpu_features": {"avx2": 1, "avx512bw": 1, "avx512vnni": 1},
            "freivalds_clean_ok": True,
            "freivalds_detected": 64,
            "freivalds_total": 64,
            "kv_h8_had163_ortho_err": 0.0,
            "kv_pack_bijection_ok": True,
            "transpose_16x16_ok": True,
            "u129_guard_rc": -2,
        },
        "schema": "aletheia.verdict.w28.s232_silqing_v2.v1",
        "selected_default_kv_arm": "had163_3b3b",
        "t32k_arena_live": {
            "had163_3b2b": {
                "fits_vram_cap": True, "hot_slots_active": 1570, "kv_alloc_bytes": 198836224,
                "pos_32767_step_ok": True, "pos_32768_rejected": True, "vram_used_bytes": 6610000000,
            },
            "had163_3b3b": {
                "fits_vram_cap": True, "hot_slots_active": 1558, "kv_alloc_bytes": 237633536,
                "pos_32767_step_ok": True, "pos_32768_rejected": True, "vram_used_bytes": 6615000000,
            },
        },
        "track": "TRACK-S232",
    }
    base_v["kill_gates"] = rederive_kill_gates(base_v, prereg)
    return base_v


def verify_verdict_and_report_bundle(verdict: dict[str, Any], report_text: str, prereg: dict[str, Any]) -> dict[str, Any]:
    """Full fail-closed offline verification of verdict + 26 anchors + bound Markdown report."""
    _require(isinstance(verdict, dict), "VERDICT_TYPE", "verdict must be dict")
    _require(verdict.get("schema") == "aletheia.verdict.w28.s232_silqing_v2.v1", "VERDICT_SCHEMA", "bad schema")
    _require(verdict.get("track") == "TRACK-S232", "VERDICT_TRACK", "bad track")
    _require(verdict.get("prereg_sha256") == EXPECTED_PREREG_SHA256, "VERDICT_PREREG_SHA", "prereg sha mismatch")
    _require(verdict.get("arch_sha256") == EXPECTED_ARCH_SHA256, "VERDICT_ARCH_SHA", "arch sha mismatch")
    _require(verdict.get("energy_power_status") == ENERGY_CONTROL_TAG, "VERDICT_ENERGY_TAG", "bad energy tag")
    _require(verdict.get("energy_disclaimer") == ENERGY_DISCLAIMER, "VERDICT_ENERGY_DISC", "bad disclaimer")
    pr = verdict.get("pack_reuse", {})
    _require(pr.get("slqi_sha256") == EXPECTED_SLQI_SHA256, "VERDICT_SLQI_SHA", "slqi sha mismatch")
    _require(_require_strict_int(pr.get("slqi_bytes"), "VERDICT_SLQI_B", "slqi_bytes") == EXPECTED_SLQI_BYTES, "VERDICT_SLQI_BYTES", "bytes mismatch")

    # Bind ALL 26 immutable_anchors + exact-Q algebra re-derivation bit-identically
    eq_h = prove_h8_had163_exact_q(int(prereg["immutable_anchors"]["d_seed_base"]), int(prereg["immutable_anchors"]["s_seed_base"]))
    eq_kv = prove_kv_bpw_and_arena_exact_q()
    validate_prereg_immutable_anchors(prereg, eq_h=eq_h, eq_kv=eq_kv)
    _require(_strict_json_eq(verdict.get("exact_q_proofs"), {"h8_had163": eq_h, "kv_arena": eq_kv}), "EXACT_Q_MISMATCH", "exact_q mismatch")

    td_alloc = _require_strict_int(verdict.get("post_teardown_alloc_bytes"), "TEARDOWN_ALLOC", "alloc")
    if prereg["immutable_anchors"]["require_zero_post_teardown_alloc"] is True:
        _require(td_alloc == 0, "NONZERO_TEARDOWN", "teardown alloc != 0")
    smi = _require_strict_int(verdict.get("post_exit_nvidia_smi_mib"), "POST_SMI", "smi")
    _require(0 <= smi < 50, "POST_SMI_HIGH", f"nvidia-smi={smi} >= 50 MiB")

    # Re-derive kill gates strictly from prereg["kill_gates"] & assert strict JSON equality
    rederived_kg = rederive_kill_gates(verdict, prereg)
    _require(_strict_json_eq(verdict.get("kill_gates"), rederived_kg), "KILL_GATE_MISMATCH", "kill_gates mismatch")

    # Strict report binding (silqing#3: mutating any benchmark figure in report fails closed!)
    expected_report = render_stage1_report(verdict)
    _require(report_text == expected_report, "REPORT_BIND_MISMATCH", "STAGE1_REPORT.md does not match rendered verdict")

    return {
        "in_script_all_pass": rederived_kg["IN_SCRIPT_ALL_PASS"],
        "overall_status": rederived_kg["overall_status"],
        "verdict_payload_sha256": payload_sha256(verdict),
    }


STAGING_REQUIRED_NONWEIGHT_FILES = (
    "LICENSE",
    "NOTICE_UPSTREAM_LICENSE.txt",
    "README.md",
    "config.json",
    "silqing_verification_receipt.json",
    "special_tokens_map.json",
    "tokenizer.json",
    "tokenizer_config.json",
)
STAGING_REQUIRED_ALL_FILES = STAGING_REQUIRED_NONWEIGHT_FILES + ("inkling2_formb.slqi",)
STAGING_TEXT_SCAN_FILES = (
    "LICENSE",
    "NOTICE_UPSTREAM_LICENSE.txt",
    "README.md",
    "SHA256SUMS",
    "config.json",
    "silqing_verification_receipt.json",
    "special_tokens_map.json",
    "tokenizer_config.json",
)
STAGING_INTERNAL_ID_RE = re.compile(
    r"(?<![a-z])(?:s[0-9]{2,3}|p[0-9]{2,3}|exp[-_]q|kg[-_]|sop[-_]|cs[-_]|audit[-_]|track[-_ ]s)|_r[0-9]_sync",
    re.IGNORECASE,
)
STAGING_GITHUB_REPO = "https://github.com/Moissanite-Labs/silqing"
STAGING_RELEASE_STAGE = "v2_0_live_silicon_verified"
STAGING_RECEIPT_SCHEMA = "silqing.v2_0.verification_receipt"
EXPECTED_RECEIPT_ROOT_KEYS: frozenset[str] = frozenset({
    "arch_sha256",
    "artifact",
    "calibrated_kv_centroids",
    "compile_and_sass",
    "energy_disclaimer",
    "energy_power_status",
    "evaluation_summary",
    "exact_kv_algebra",
    "file_sha256",
    "gate_summary",
    "github_repo",
    "huggingface_repo",
    "nvml_benchmarks",
    "overall_status",
    "parity_and_safety",
    "prereg_sha256",
    "quality",
    "release_stage",
    "schema",
    "selected_default_kv_profile",
    "t32k_arena_live",
    "upstream_license",
    "upstream_license_link",
    "upstream_model",
})


def build_expected_staging_receipt(
    verdict: dict[str, Any],
    prereg: dict[str, Any],
    sums_map: dict[str, str],
    file_sizes: dict[str, int],
    cfg_sha: str,
) -> dict[str, Any]:
    """Deterministically reconstruct the complete 24-key staging receipt from verdict, prereg, and on-disk hashes."""
    gov = prereg["governance"]
    vc = verdict["compile"]
    vpr = verdict["pack_reuse"]
    vq = verdict["quality"]
    vnv = verdict["nvml_benchmarks"]
    vkg = verdict["kill_gates"]
    g2_details_pub = {
        (
            "freivalds_64of64"
            if k == "s216_freivalds_64of64"
            else ("u129_guard_rc_m2" if k == "s216_u129_guard_rc_m2" else k)
        ): v
        for k, v in vkg["KG-SQ3-2_details"].items()
    }
    nvml_pub = {
        arm_name: {
            (
                "prefetch_recall"
                if k == "p223a_recall"
                else ("cold_stall_ratio" if k == "p223a_stall_ratio" else k)
            ): v
            for k, v in arm_vals.items()
        }
        for arm_name, arm_vals in vnv.items()
    }
    return {
        "arch_sha256": verdict["arch_sha256"],
        "artifact": {
            "config_bytes": file_sizes["config.json"],
            "config_file": "config.json",
            "config_sha256": cfg_sha,
            "pack_reuse_seconds": vpr["pack_seconds"],
            "slqi_bytes": vpr["slqi_bytes"],
            "slqi_file": "inkling2_formb.slqi",
            "slqi_gib": round(float(vpr["slqi_bytes"]) / float(1024**3), 3),
            "slqi_sha256": vpr["slqi_sha256"],
        },
        "calibrated_kv_centroids": copy.deepcopy(verdict["calibrated_centroids"]),
        "compile_and_sass": {
            "arch": "sm_86",
            "bench_kernel_entries": vc["bench_kernels"],
            "main_kernels": vc["kernels"],
            "max_regs": vc["max_regs"],
            "sass_ldl": vc["sass_ldl"],
            "sass_stl": vc["sass_stl"],
            "shared_so_kernel_entries": vc["shared_kernels"],
            "spill_bytes": vc["spill_bytes"],
            "stack_bytes": vc["stack_bytes"],
        },
        "energy_disclaimer": gov["energy_disclaimer"],
        "energy_power_status": ENERGY_CONTROL_TAG,
        "evaluation_summary": {
            "b16_k3_default_kv_tok_per_s": vnv["b16_k3_default_kv"]["tok_per_s"],
            "b16_k3_fp32_kv_tok_per_s": vnv["b16_k3_fp32_kv"]["tok_per_s"],
            "b1_k3_default_kv_cold_stall_ratio": vnv["b1_k3_default_kv"]["p223a_stall_ratio"],
            "b1_k3_default_kv_tok_per_s": vnv["b1_k3_default_kv"]["tok_per_s"],
            "b1_k3_fp32_kv_tok_per_s": vnv["b1_k3_fp32_kv"]["tok_per_s"],
            "countdown_k3_delta_nll": round(vq["had163_3b3b"]["countdown_k3_nll"] - vq["fp32_kv"]["countdown_k3_nll"], 6),
            "gsm8k_k3_delta_nll": round(vq["had163_3b3b"]["gsm8k_k3_nll"] - vq["fp32_kv"]["gsm8k_k3_nll"], 6),
            "hygiene_and_verifier_closure_pass": vkg["KG-SQ3-5_in_script"],
            "live_nvml_telemetry_complete": vkg["KG-SQ3-4_details"]["live_nvml_complete"],
            "negative_control_probes_blocked": verdict["r5_probes_blocked"],
            "overall_status": vkg["overall_status"],
            "parity_safety_zero_spill_pass": vkg["KG-SQ3-2"],
            "passkey_niah_40of40_pass": vkg["KG-SQ3-1_details"]["passkey_acc_ge_095"],
            "t32k_fit_zero_dyn_alloc_kirchhoff_pass": bool(
                vkg["KG-SQ3-3_details"]["t32k_fits_and_pos32767_ok"]
                and vkg["KG-SQ3-3_details"]["dyn_alloc_delta_1k_zero"]
                and vkg["KG-SQ3-3_details"]["kirchhoff_imbalance_zero"]
            ),
            "wt2_t2048_delta_nll": round(vq["had163_3b3b"]["wt2_k3_t2048_nll"] - vq["fp32_kv"]["wt2_k3_t2048_nll"], 6),
        },
        "exact_kv_algebra": copy.deepcopy(verdict["exact_q_proofs"]),
        "file_sha256": {k: sums_map[k] for k in sums_map if k != "silqing_verification_receipt.json"},
        "gate_summary": {
            "gate_1_quality_anchor": vkg["KG-SQ3-1"],
            "gate_1_details": vkg["KG-SQ3-1_details"],
            "gate_2_parity_safety_sass": vkg["KG-SQ3-2"],
            "gate_2_details": g2_details_pub,
            "gate_3_memory_arena": vkg["KG-SQ3-3"],
            "gate_3_details": vkg["KG-SQ3-3_details"],
            "gate_4_throughput_nvml": vkg["KG-SQ3-4"],
            "gate_4_details": vkg["KG-SQ3-4_details"],
            "gate_5_hygiene_offline": vkg["KG-SQ3-5_in_script"],
            "gate_5_details": vkg["KG-SQ3-5_in_script_details"],
            "overall_status": vkg["overall_status"],
        },
        "github_repo": STAGING_GITHUB_REPO,
        "huggingface_repo": f"https://huggingface.co/{gov['hf_target_repo']}",
        "nvml_benchmarks": nvml_pub,
        "overall_status": vkg["overall_status"],
        "parity_and_safety": {
            "backprop_bytes": verdict["backprop_bytes"],
            "cpu_avx_hardening": copy.deepcopy(verdict["s216_avx_audit"]),
            "fp32_parity": copy.deepcopy(verdict["parity"]),
            "gpu_selftest": copy.deepcopy(verdict["gpu_selftest"]),
            "post_exit_nvidia_smi_mib": verdict["post_exit_nvidia_smi_mib"],
            "post_teardown_alloc_bytes": verdict["post_teardown_alloc_bytes"],
        },
        "prereg_sha256": verdict["prereg_sha256"],
        "quality": copy.deepcopy(vq),
        "release_stage": STAGING_RELEASE_STAGE,
        "schema": STAGING_RECEIPT_SCHEMA,
        "selected_default_kv_profile": verdict["selected_default_kv_arm"],
        "t32k_arena_live": copy.deepcopy(verdict["t32k_arena_live"]),
        "upstream_license": gov["inherited_license"],
        "upstream_license_link": gov["inherited_license_link"],
        "upstream_model": gov["upstream_model"],
    }


def verify_staging_bundle(
    staging_dir: Path,
    verdict: dict[str, Any],
    prereg: dict[str, Any],
    verify_weights_hash: bool = False,
) -> dict[str, Any]:
    """Fail-closed parity audit of HF staging directory (SHA256SUMS, config.json, receipt vs verdict)."""
    dir_fd = _open_dir_nofollow(staging_dir)
    os.close(dir_fd)

    sums_raw = _read_regular_bytes_nofollow(staging_dir / "SHA256SUMS", max_bytes=MAX_JSON_BYTES).decode("utf-8")
    _require("\r" not in sums_raw, "STAGING_CR", "CR byte in SHA256SUMS")
    sums_map: dict[str, str] = {}
    for ln in sums_raw.splitlines():
        if not ln.strip():
            continue
        parts = ln.split("  ", 1)
        _require(len(parts) == 2 and len(parts[0]) == 64, "STAGING_SUMS_FMT", f"Bad SHA256SUMS line: {ln!r}")
        _require(parts[1] not in sums_map, "STAGING_SUMS_DUP", f"Duplicate SHA256SUMS entry: {parts[1]}")
        sums_map[parts[1]] = parts[0]

    for req_file in STAGING_REQUIRED_ALL_FILES:
        _require(req_file in sums_map, "STAGING_MISSING_SUM", f"Missing {req_file} in SHA256SUMS")
    extra_sums = sorted(set(sums_map.keys()) - set(STAGING_REQUIRED_ALL_FILES))
    _require(not extra_sums, "STAGING_EXTRA_SUM", f"Unexpected SHA256SUMS entries: {extra_sums}")

    file_sizes: dict[str, int] = {}
    for req_file in STAGING_REQUIRED_NONWEIGHT_FILES:
        got_sha, got_bytes = _sha256_regular_nofollow(staging_dir / req_file, max_bytes=MAX_JSON_BYTES)
        _require(got_sha == sums_map[req_file], "STAGING_SHA_MISMATCH", f"{req_file} sha={got_sha} != {sums_map[req_file]}")
        file_sizes[req_file] = got_bytes

    cfg_sha = sums_map["config.json"]
    _require(cfg_sha == EXPECTED_UPSTREAM_CFG_SHA256, "STAGING_CFG_SHA", f"config.json sha={cfg_sha}")

    _require(sums_map["inkling2_formb.slqi"] == EXPECTED_SLQI_SHA256, "STAGING_SLQI_SHA", "slqi sum mismatch")
    if verify_weights_hash:
        w_sha, w_b = _sha256_regular_nofollow(staging_dir / "inkling2_formb.slqi")
        _require(
            w_sha == EXPECTED_SLQI_SHA256 and w_b == EXPECTED_SLQI_BYTES and w_sha == sums_map["inkling2_formb.slqi"],
            "STAGING_SLQI_HASH",
            "slqi file mismatch",
        )

    rcpt_raw = _read_regular_bytes_nofollow(staging_dir / "silqing_verification_receipt.json", max_bytes=MAX_JSON_BYTES)
    rcpt = strict_json_loads(rcpt_raw)
    _require(isinstance(rcpt, dict), "STAGING_RCPT_TYPE", "receipt must be dict")
    for scan_fn in STAGING_TEXT_SCAN_FILES:
        scan_txt = _read_regular_bytes_nofollow(staging_dir / scan_fn, max_bytes=MAX_JSON_BYTES).decode("utf-8")
        hit = STAGING_INTERNAL_ID_RE.search(scan_txt)
        _require(
            hit is None,
            "STAGING_INTERNAL_ID",
            f"Internal ID token {hit.group(0)!r} found in staging/{scan_fn}" if hit else "",
        )
    extra_rcpt = sorted(set(rcpt.keys()) - EXPECTED_RECEIPT_ROOT_KEYS)
    _require(not extra_rcpt, "STAGING_RCPT_EXTRA_KEY", f"Unexpected receipt root keys: {extra_rcpt}")
    missing_rcpt = sorted(EXPECTED_RECEIPT_ROOT_KEYS - set(rcpt.keys()))
    _require(not missing_rcpt, "STAGING_RCPT_MISSING_KEY", f"Missing receipt root keys: {missing_rcpt}")

    gov = prereg["governance"]
    _require(gov["energy_disclaimer"] == ENERGY_DISCLAIMER, "STAGING_PREREG_DISCLAIMER", "prereg disclaimer mismatch")
    _require(gov["upstream_config_sha256"] == cfg_sha, "STAGING_CFG_PREREG", "config sha prereg mismatch")
    expected_rcpt = build_expected_staging_receipt(verdict, prereg, sums_map, file_sizes, cfg_sha)

    _require(rcpt.get("prereg_sha256") == expected_rcpt["prereg_sha256"], "STAGING_RCPT_PREREG", "receipt prereg sha mismatch")
    _require(rcpt.get("arch_sha256") == expected_rcpt["arch_sha256"], "STAGING_RCPT_ARCH", "receipt arch sha mismatch")
    _require(rcpt.get("energy_power_status") == expected_rcpt["energy_power_status"], "STAGING_RCPT_ENERGY", "receipt energy tag mismatch")
    _require(_strict_json_eq(rcpt.get("file_sha256"), expected_rcpt["file_sha256"]), "STAGING_RCPT_FILE_SHA256", "receipt file_sha256 mismatch")
    _require(_strict_json_eq(rcpt.get("gate_summary"), expected_rcpt["gate_summary"]), "STAGING_RCPT_KG", "receipt gate_summary mismatch")
    _require(_strict_json_eq(rcpt.get("nvml_benchmarks"), expected_rcpt["nvml_benchmarks"]), "STAGING_RCPT_NVML", "receipt nvml mismatch")
    _require(_strict_json_eq(rcpt.get("quality"), expected_rcpt["quality"]), "STAGING_RCPT_QUAL", "receipt quality mismatch")
    _require(_strict_json_eq(rcpt.get("t32k_arena_live"), expected_rcpt["t32k_arena_live"]), "STAGING_RCPT_32K", "receipt t32k mismatch")
    _require(_strict_json_eq(rcpt.get("calibrated_kv_centroids"), expected_rcpt["calibrated_kv_centroids"]), "STAGING_RCPT_CENTROIDS", "receipt calibrated_kv_centroids mismatch")
    _require(_strict_json_eq(rcpt.get("exact_kv_algebra"), expected_rcpt["exact_kv_algebra"]), "STAGING_RCPT_EXACT_Q", "receipt exact_kv_algebra mismatch")
    _require(_strict_json_eq(rcpt.get("compile_and_sass"), expected_rcpt["compile_and_sass"]), "STAGING_RCPT_COMPILE", "receipt compile_and_sass mismatch")
    _require(_strict_json_eq(rcpt.get("artifact"), expected_rcpt["artifact"]), "STAGING_RCPT_ARTIFACT", "receipt artifact mismatch")
    _require(_strict_json_eq(rcpt.get("parity_and_safety"), expected_rcpt["parity_and_safety"]), "STAGING_RCPT_PARITY", "receipt parity_and_safety mismatch")
    _require(_strict_json_eq(rcpt.get("evaluation_summary"), expected_rcpt["evaluation_summary"]), "STAGING_RCPT_EVAL_SUMMARY", "receipt evaluation_summary mismatch")
    _require(rcpt.get("overall_status") == expected_rcpt["overall_status"], "STAGING_RCPT_STATUS", "receipt status mismatch")
    _require(_strict_json_eq(expected_rcpt, rcpt), "STAGING_RCPT_FULL_PARITY", "receipt full strict JSON parity mismatch")

    return {"staging_files_verified": len(sums_map), "status": "PASS"}


def _expect_gate_code(fn: Any, expected_code: str, probe_name: str) -> None:
    try:
        fn()
    except GateError as exc:
        if exc.code != expected_code:
            raise GateError("R5_WRONG_CODE", f"Probe {probe_name}: expected [{expected_code}], got [{exc.code}] ({exc.msg})") from exc
        return
    raise GateError("R5_UNEXPECTED_PASS", f"Probe {probe_name}: expected [{expected_code}], but passed!")


def run_r5_must_fail_probes(prereg: dict[str, Any]) -> int:
    """Execute >= 64 real domain-valid R5 must-fail negative controls hitting exact named codes."""
    count = 0
    base_v = _make_synthetic_valid_verdict(prereg)
    base_r = render_stage1_report(base_v)
    # Positive sanity baseline first
    verify_verdict_and_report_bundle(base_v, base_r, prereg)
    # Positive exact-Q math allowlist sanity (gcd, isqrt, lcm, comb, factorial permitted!)
    scan_python_ast_guard(
        "import math\ndef prove_kv_bpw_and_arena_exact_q():\n"
        "    return math.gcd(16, 128) + math.isqrt(16) + math.lcm(4, 6) + math.comb(4, 2) + math.factorial(3)\n",
        "pos_exact_q.py",
        check_exact_q=True,
        require_all_exact_q=False,
    )

    def _p(name: str, code: str, fn: Any) -> None:
        nonlocal count
        _expect_gate_code(fn, code, name)
        count += 1

    # 1..8: Strict JSON parser controls
    _p("json_dup_key", "JSON_DUP_KEY", lambda: strict_json_loads('{"a": 1, "a": 2}'))
    _p("json_nan", "JSON_BAD_CONST", lambda: strict_json_loads('{"a": NaN}'))
    _p("json_inf", "JSON_BAD_CONST", lambda: strict_json_loads('{"a": Infinity}'))
    _p("json_ninf", "JSON_BAD_CONST", lambda: strict_json_loads('{"a": -Infinity}'))
    _p("json_float_overflow", "JSON_NONFINITE_FLOAT", lambda: strict_json_loads('{"a": 1e999}'))
    _p("json_float_underflow", "JSON_FLOAT_UNDERFLOW", lambda: strict_json_loads('{"a": 1e-999}'))
    _p("json_cr_byte", "JSON_CR_BYTE", lambda: strict_json_loads(b'{"a": 1}\r\n'))
    _p("json_huge_int", "JSON_BAD_INT", lambda: strict_json_loads('{"a": ' + ("9" * 250) + "}"))

    # 9..12: Strict JSON equality controls (True!=1, -0.0!=+0.0, int!=float, NaN!=NaN)
    def _chk_eq(a: Any, b: Any, code: str) -> None:
        _require(_strict_json_eq(a, b), code, "not strict eq")

    _p("eq_bool_int", "EQ_FAIL", lambda: _chk_eq(True, 1, "EQ_FAIL"))
    _p("eq_neg_zero", "EQ_FAIL", lambda: _chk_eq(-0.0, 0.0, "EQ_FAIL"))
    _p("eq_int_float", "EQ_FAIL", lambda: _chk_eq(1, 1.0, "EQ_FAIL"))
    _p("eq_nan", "EQ_FAIL", lambda: _chk_eq(float("nan"), float("nan"), "EQ_FAIL"))

    # 13..39: Structural ALLOWLIST AST + Exact-Q + C/CUDA backprop scanner controls (S232-M4 & S232-L8)
    bw_lit = '"back" + "ward"'
    _p("ast_bare_assert", "AST_BARE_ASSERT", lambda: scan_python_ast_guard("def f(x):\n    assert x > 0\n", "m.py", False))
    _p("ast_dup_def", "AST_DUP_DEF", lambda: scan_python_ast_guard("def f():\n    return 1\ndef f():\n    return 2\n", "m.py", False))
    _p("ast_dup_cross_block", "AST_DUP_DEF", lambda: scan_python_ast_guard("def f():\n    return 1\nif True:\n    def f():\n        return 2\n", "m.py", False))
    _p("ast_dup_shadow_builtin", "AST_DUP_DEF", lambda: scan_python_ast_guard("float = 1\n", "m.py", False))
    _p("ast_dup_lambda_shadow", "AST_DUP_DEF", lambda: scan_python_ast_guard("fn = lambda float: float\n", "m.py", False))
    if sys.version_info >= (3, 12):
        _p("ast_dup_type_alias", "AST_DUP_DEF", lambda: scan_python_ast_guard("type X = int\ntype X = str\n", "m.py", False))
    else:
        _p("ast_dup_type_alias_compat", "AST_DUP_DEF", lambda: scan_python_ast_guard("def X():\n    return 1\nX = 2\n", "m.py", False))
    _p("ast_backprop_attr", "AST_BACKPROP_CALL", lambda: scan_python_ast_guard("def f(x):\n    x." + "back" + "ward()\n", "m.py", False))
    _p("ast_backprop_getattr", "AST_BACKPROP_CALL", lambda: scan_python_ast_guard(f"def f(x):\n    getattr(x, {bw_lit})()\n", "m.py", False))
    _p("ast_backprop_getattr_fmt", "AST_BACKPROP_CALL", lambda: scan_python_ast_guard('def f(x):\n    getattr(x, "back{}".format("ward"))()\n', "m.py", False))
    _p("ast_backprop_getattr_mod", "AST_BACKPROP_CALL", lambda: scan_python_ast_guard(f'def f(x):\n    getattr(x, "%s" % ({bw_lit}))()\n', "m.py", False))
    _p("ast_backprop_getattr_sub", "AST_BACKPROP_CALL", lambda: scan_python_ast_guard(f"def f(x):\n    getattr(x, [{bw_lit}][0])()\n", "m.py", False))
    _p("ast_backprop_vars_sub", "AST_BACKPROP_CALL", lambda: scan_python_ast_guard(f"def f(x):\n    vars(x)[{bw_lit}]()\n", "m.py", False))
    _p("ast_backprop_dict_sub", "AST_BACKPROP_CALL", lambda: scan_python_ast_guard(f"def f(x):\n    x.__dict__[{bw_lit}]()\n", "m.py", False))
    _p("ast_autograd_imp", "AST_BACKPROP_CALL", lambda: scan_python_ast_guard("import torch." + "auto" + "grad as ag\n", "m.py", False))
    _p("ast_dynamic_getattr", "AST_FORBIDDEN_BUILTIN", lambda: scan_python_ast_guard("def f(x, k):\n    return getattr(x, k)\n", "m.py", False))
    _p("ast_forbidden_import_shutil", "AST_FORBIDDEN_IMPORT", lambda: scan_python_ast_guard("import shutil\n", "m.py", False))
    _p("ast_forbidden_os_system", "AST_FORBIDDEN_OS_ATTR", lambda: scan_python_ast_guard('import os\nos.system("true")\n', "m.py", False))
    _p("ast_forbidden_sys_modules", "AST_FORBIDDEN_SYS_ATTR", lambda: scan_python_ast_guard("import sys\nx = sys.modules\n", "m.py", False))
    _p("ast_forbidden_path_write", "AST_FORBIDDEN_PATH_ATTR", lambda: scan_python_ast_guard('from pathlib import Path\nPath("a").write_text("b")\n', "m.py", False))
    _p("ast_forbidden_dunder_globals", "AST_FORBIDDEN_DUNDER", lambda: scan_python_ast_guard("def f():\n    return f.__globals__\n", "m.py", False))
    _p("ast_forbidden_dunder_code", "AST_FORBIDDEN_DUNDER", lambda: scan_python_ast_guard("def f():\n    return f.__code__\n", "m.py", False))
    _p("ast_forbidden_ctypes_addr", "AST_FORBIDDEN_CTYPES_ATTR", lambda: scan_python_ast_guard("import ctypes\nctypes.c_void_p.from_address(1)\n", "m.py", False))
    _p("ast_exact_q_float", "EXACT_Q_FLOAT", lambda: scan_python_ast_guard("def prove_kv_bpw_and_arena_exact_q():\n    return 1.5\n", "m.py", True))
    _p("ast_exact_q_div", "EXACT_Q_FORBIDDEN_OP", lambda: scan_python_ast_guard("def prove_kv_bpw_and_arena_exact_q():\n    return 3 / 2\n", "m.py", True))
    _p("ast_exact_q_math_sqrt", "EXACT_Q_FORBIDDEN_ATTR", lambda: scan_python_ast_guard("import math\ndef prove_kv_bpw_and_arena_exact_q():\n    return math.sqrt(2)\n", "m.py", True))
    _p("ast_exact_q_nested_if", "EXACT_Q_FLOAT", lambda: scan_python_ast_guard("if True:\n    def prove_kv_bpw_and_arena_exact_q():\n        return 1.5\n", "m.py", True))
    _p("ast_exact_q_float_sub", "EXACT_Q_FORBIDDEN_CALL", lambda: scan_python_ast_guard("def prove_kv_bpw_and_arena_exact_q():\n    return [float][0](1)\n", "m.py", True))
    _p("ast_exact_q_missing_fn", "EXACT_Q_MISSING_FUNC", lambda: scan_python_ast_guard("def _splitmix64_exact(s):\n    return s, s\n", "m.py", True, True))
    _p("c_backprop_call", "C_BACKPROP_CALL", lambda: scan_c_cuda_backprop_free("void f() { " + "back" + "ward(x); }", "m.cu"))
    _p("c_backprop_addr_of", "C_BACKPROP_CALL", lambda: scan_c_cuda_backprop_free("void f() { void* p = (void*)&" + "back" + "ward; }", "m.cu"))

    # Verdict schema, SHA, quality, parity, M1/M2/M3/L1/L3/L5 controls
    def _mut_v(mutator: Any) -> tuple[dict[str, Any], str]:
        mv = copy.deepcopy(base_v)
        mutator(mv)
        return mv, render_stage1_report(mv)

    def _mut_p(mutator: Any) -> dict[str, Any]:
        mp = copy.deepcopy(prereg)
        mutator(mp)
        return mp

    _p("v_bad_schema", "VERDICT_SCHEMA", lambda: verify_verdict_and_report_bundle(*_mut_v(lambda v: _set_k(v, "schema", "bad")), prereg))
    _p("v_bad_prereg_sha", "VERDICT_PREREG_SHA", lambda: verify_verdict_and_report_bundle(*_mut_v(lambda v: _set_k(v, "prereg_sha256", "0" * 64)), prereg))
    _p("v_bad_arch_sha", "VERDICT_ARCH_SHA", lambda: verify_verdict_and_report_bundle(*_mut_v(lambda v: _set_k(v, "arch_sha256", "0" * 64)), prereg))
    _p("v_bad_energy_tag", "VERDICT_ENERGY_TAG", lambda: verify_verdict_and_report_bundle(*_mut_v(lambda v: _set_k(v, "energy_power_status", "CLAIMED")), prereg))
    _p("v_bad_disclaimer", "VERDICT_ENERGY_DISC", lambda: verify_verdict_and_report_bundle(*_mut_v(lambda v: _set_k(v, "energy_disclaimer", "short")), prereg))
    _p("v_bad_slqi_sha", "VERDICT_SLQI_SHA", lambda: verify_verdict_and_report_bundle(*_mut_v(lambda v: _set_k(v["pack_reuse"], "slqi_sha256", "f" * 64)), prereg))
    _p("v_nonzero_teardown", "NONZERO_TEARDOWN", lambda: verify_verdict_and_report_bundle(*_mut_v(lambda v: _set_k(v, "post_teardown_alloc_bytes", 1024)), prereg))
    _p("v_high_smi", "POST_SMI_HIGH", lambda: verify_verdict_and_report_bundle(*_mut_v(lambda v: _set_k(v, "post_exit_nvidia_smi_mib", 51)), prereg))
    _p("v_ppl_exp_mismatch", "Q_PPL_MISMATCH", lambda: verify_verdict_and_report_bundle(*_mut_v(lambda v: _set_k(v["quality"]["had163_3b3b"], "wt2_k3_t2048_ppl", 1.234)), prereg))
    _p("v_pk_ratio_mismatch", "Q_PK_RATIO", lambda: verify_verdict_and_report_bundle(*_mut_v(lambda v: _set_k(v["quality"]["had163_3b3b"], "passkey_niah_acc", 0.5)), prereg))
    _p("v_b2_gate_flip", "KILL_GATE_MISMATCH", lambda: verify_verdict_and_report_bundle(*_mut_v(lambda v: _set_k(v["parity"], "b2_seq260_max_logit_err", 0.0015)), prereg))
    _p("v_b1_1031_gate_flip", "KILL_GATE_MISMATCH", lambda: verify_verdict_and_report_bundle(*_mut_v(lambda v: _set_k(v["parity"], "b1_seq1031_max_logit_err", 0.002)), prereg))
    _p("v_b1_1031_top1_false", "KILL_GATE_MISMATCH", lambda: verify_verdict_and_report_bundle(*_mut_v(lambda v: _set_k(v["parity"], "b1_seq1031_top1_match", False)), prereg))
    _p("v_exact_q_tamper", "EXACT_Q_MISMATCH", lambda: verify_verdict_and_report_bundle(*_mut_v(lambda v: _set_k(v["exact_q_proofs"]["kv_arena"], "tok_3b2b_bytes", 640)), prereg))
    _p("v_r5_below_min", "KILL_GATE_MISMATCH", lambda: verify_verdict_and_report_bundle(*_mut_v(lambda v: _set_k(v, "r5_probes_blocked", 43)), prereg))
    _p("v_centroid_asym", "CAL_CENT_V2", lambda: verify_verdict_and_report_bundle(*_mut_v(lambda v: _set_k(v["calibrated_centroids"], "v_2b", [-1.5, -0.4, 0.5, 1.5])), prereg))

    # M1 & M3 NVML matched-horizon, derived metrics, unknown_bits, Kirchhoff conservation, & T=32K kv_alloc controls
    def _set_unk_both(v: dict[str, Any]) -> None:
        v["nvml_benchmarks"]["b1_k3_default_kv"]["throttle_mask"] = 1 << 40
        v["nvml_benchmarks"]["b1_k3_default_kv"]["unknown_bits"] = 1 << 40

    def _spoof_hitrate_only(v: dict[str, Any]) -> None:
        v["nvml_benchmarks"]["b1_k3_default_kv"]["hyst2_hit_rate"] = 0.1

    _p("m1_fp32_asymmetric_tmax", "NVML_TMAX_MISMATCH", lambda: verify_verdict_and_report_bundle(*_mut_v(lambda v: _set_k(v["nvml_benchmarks"]["b1_k3_fp32_kv"], "t_max_per_b", 16)), prereg))
    _p("m1_fp32_asymmetric_slotmod", "NVML_SLOTMOD_MISMATCH", lambda: verify_verdict_and_report_bundle(*_mut_v(lambda v: _set_k(v["nvml_benchmarks"]["b1_k3_fp32_kv"], "slot_mod", 256)), prereg))
    _p("m1_fp32_kv_alloc_stale", "NVML_KV_ALLOC_MISMATCH", lambda: verify_verdict_and_report_bundle(*_mut_v(lambda v: _set_k(v["nvml_benchmarks"]["b16_k3_fp32_kv"], "kv_alloc_bytes", 100663296)), prereg))
    _p("nvml_low_hz", "NVML_HZ_RANGE", lambda: verify_verdict_and_report_bundle(*_mut_v(lambda v: _set_k(v["nvml_benchmarks"]["b1_k3_default_kv"], "nvml_hz", 12.0)), prereg))
    _p("nvml_high_power", "NVML_PWR_RANGE", lambda: verify_verdict_and_report_bundle(*_mut_v(lambda v: _set_k(v["nvml_benchmarks"]["b1_k3_default_kv"], "nvml_avg_power_w", 999.0)), prereg))
    _p("nvml_bad_temp_order", "NVML_TEMP_RANGE", lambda: verify_verdict_and_report_bundle(*_mut_v(lambda v: _set_k(v["nvml_benchmarks"]["b1_k3_default_kv"], "gpu_temp_mean_c", 95.0)), prereg))
    _p("nvml_unknown_bits_nonzero", "NVML_UNK_NONZERO", lambda: verify_verdict_and_report_bundle(*_mut_v(_set_unk_both), prereg))
    _p("nvml_incomplete", "NVML_INCOMPLETE", lambda: verify_verdict_and_report_bundle(*_mut_v(lambda v: _set_k(v["nvml_benchmarks"]["b1_k3_default_kv"], "telemetry_complete", False)), prereg))
    _p("m3_nvml_tps_spoof", "NVML_TPS_MISMATCH", lambda: verify_verdict_and_report_bundle(*_mut_v(lambda v: _set_k(v["nvml_benchmarks"]["b1_k3_default_kv"], "tok_per_s", 999.0)), prereg))
    _p("m3_nvml_hz_spoof", "NVML_HZ_MISMATCH", lambda: verify_verdict_and_report_bundle(*_mut_v(lambda v: _set_k(v["nvml_benchmarks"]["b1_k3_default_kv"], "nvml_hz", 250.0)), prereg))
    _p("m3_nvml_energy_pwr_spoof", "NVML_ENERGY_PWR_MISMATCH", lambda: verify_verdict_and_report_bundle(*_mut_v(lambda v: _set_k(v["nvml_benchmarks"]["b1_k3_default_kv"], "nvml_avg_power_w", 150.0)), prereg))
    _p("m3_nvml_wh_spoof", "NVML_WH_MISMATCH", lambda: verify_verdict_and_report_bundle(*_mut_v(lambda v: _set_k(v["nvml_benchmarks"]["b1_k3_default_kv"], "energy_wh_run", 9.0)), prereg))
    _p("m3_nvml_jpt_spoof", "NVML_JPT_MISMATCH", lambda: verify_verdict_and_report_bundle(*_mut_v(lambda v: _set_k(v["nvml_benchmarks"]["b1_k3_default_kv"], "energy_j_per_tok", 99.0)), prereg))
    _p("m3_nvml_tpj_spoof", "NVML_TPJ_MISMATCH", lambda: verify_verdict_and_report_bundle(*_mut_v(lambda v: _set_k(v["nvml_benchmarks"]["b1_k3_default_kv"], "energy_tok_per_j", 99.0)), prereg))
    _p("m3_nvml_thr_unk_desync", "NVML_UNK_MISMATCH", lambda: verify_verdict_and_report_bundle(*_mut_v(lambda v: _set_k(v["nvml_benchmarks"]["b1_k3_default_kv"], "throttle_mask", 1 << 40)), prereg))
    _p("m3_nvml_hyst_conservation", "NVML_HYST_CONSERVATION", lambda: verify_verdict_and_report_bundle(*_mut_v(lambda v: _set_k(v["nvml_benchmarks"]["b1_k3_default_kv"], "hyst_hits", 0)), prereg))
    _p("m3_nvml_hitrate_spoof", "NVML_HITRATE_MISMATCH", lambda: verify_verdict_and_report_bundle(*_mut_v(_spoof_hitrate_only), prereg))
    _p("m3_nvml_chatter_spoof", "NVML_CHATTER_MISMATCH", lambda: verify_verdict_and_report_bundle(*_mut_v(lambda v: _set_k(v["nvml_benchmarks"]["b1_k3_default_kv"], "chatter_cut_frac", 0.1)), prereg))
    _p("m3_t32k_kv_alloc_2b", "T32K_KV_ALLOC_2B", lambda: verify_verdict_and_report_bundle(*_mut_v(lambda v: _set_k(v["t32k_arena_live"]["had163_3b2b"], "kv_alloc_bytes", 12345)), prereg))
    _p("m3_t32k_kv_alloc_3b", "T32K_KV_ALLOC_3B", lambda: verify_verdict_and_report_bundle(*_mut_v(lambda v: _set_k(v["t32k_arena_live"]["had163_3b3b"], "kv_alloc_bytes", 12345)), prereg))
    _p("m3_t32k_fits_spoof", "T32K_FITS_MISMATCH", lambda: verify_verdict_and_report_bundle(*_mut_v(lambda v: _set_k(v["t32k_arena_live"]["had163_3b3b"], "vram_used_bytes", 7000000000)), prereg))

    # M3 26 immutable_anchors fail-closed binding controls
    _p("m3_anchor_collapse", "ANCHOR_COLLAPSE", lambda: validate_prereg_immutable_anchors(_mut_p(lambda p: _set_k(p["immutable_anchors"], "collapse_kv_1pass_default", True))))
    _p("m3_anchor_sink", "ANCHOR_SINK", lambda: validate_prereg_immutable_anchors(_mut_p(lambda p: _set_k(p["immutable_anchors"], "sink_tokens", 4))))
    _p("m3_anchor_kbias", "ANCHOR_KBIAS", lambda: validate_prereg_immutable_anchors(_mut_p(lambda p: _set_k(p["immutable_anchors"], "text_k_bias_tensor_count", 1))))
    _p("m3_anchor_nfull", "ANCHOR_NFULL", lambda: validate_prereg_immutable_anchors(_mut_p(lambda p: _set_k(p["immutable_anchors"], "n_full_kv_k3", 4))))
    _p("m3_anchor_vnorm", "ANCHOR_VNORM", lambda: validate_prereg_immutable_anchors(_mut_p(lambda p: _set_k(p["immutable_anchors"], "use_value_norm_no_gamma", False))))
    _p("m3_anchor_missing_key", "ANCHOR_KEYS", lambda: validate_prereg_immutable_anchors(_mut_p(lambda p: p["immutable_anchors"].pop("opt_scale_iters"))))

    # Report benchmark table & L1 MiB rounding binding controls
    _p("report_toks_tamper", "REPORT_BIND_MISMATCH", lambda: verify_verdict_and_report_bundle(base_v, base_r.replace("`48.50`", "`99.99`"), prereg))
    _p("report_wt2_tamper", "REPORT_BIND_MISMATCH", lambda: verify_verdict_and_report_bundle(base_v, base_r.replace("`2.5300`", "`1.9999`"), prereg))
    _p("l1_report_mib_tamper", "REPORT_BIND_MISMATCH", lambda: verify_verdict_and_report_bundle(base_v, base_r.replace("189.625", "189.63"), prereg))

    # L5 TOCTOU st_mtime_ns / st_ctime_ns control
    class _FakeStat:
        def __init__(self, m_ns: int, c_ns: int) -> None:
            self.st_dev = 1
            self.st_ino = 2
            self.st_size = 3
            self.st_mtime_ns = m_ns
            self.st_ctime_ns = c_ns

    _p("l5_toctou_mtime", "FILE_TOCTOU", lambda: _require(_stat_unchanged(_FakeStat(100, 200), _FakeStat(101, 200)), "FILE_TOCTOU", "mtime"))
    _p("l5_toctou_ctime", "FILE_TOCTOU", lambda: _require(_stat_unchanged(_FakeStat(100, 200), _FakeStat(100, 201)), "FILE_TOCTOU", "ctime"))

    # Temp-dir filesystem hygiene, O_NOFOLLOW, & M3 staging bundle parity controls
    with tempfile.TemporaryDirectory(prefix="s232_r5_") as td:
        root = Path(td)
        clean_f = root / "ok.txt"
        _write_temp_bytes_nofollow(clean_f, b"clean\n")

        def _with_temp(sub_name: str, setup_fn: Any, expected_code: str, pname: str) -> None:
            sub = root / sub_name
            sub.mkdir()
            setup_fn(sub)
            _p(pname, expected_code, lambda: scan_track_hygiene(sub, strict_manifest=False))

        _with_temp("t_sym", lambda d: (d / "link.py").symlink_to(clean_f), "HYGIENE_SYMLINK", "fs_symlink")
        _with_temp("t_wt", lambda d: _write_temp_bytes_nofollow(d / "bad.slqi", b"SLQI"), "HYGIENE_WEIGHT", "fs_weight_file")
        _with_temp("t_elf", lambda d: _write_temp_bytes_nofollow(d / "prog", b"\x7fELF\x02\x01"), "HYGIENE_ELF", "fs_elf_binary")
        _with_temp("t_pyc", lambda d: (d / "__pycache__").mkdir(), "HYGIENE_PYCACHE", "fs_pycache_dir")
        _with_temp("t_cr", lambda d: _write_temp_bytes_nofollow(d / "bad.md", b"hello\r\n"), "HYGIENE_CR", "fs_cr_byte")
        _with_temp("t_home", lambda d: _write_temp_bytes_nofollow(d / "bad.md", ("/ho" + "me/alice/x\n").encode("utf-8")), "HYGIENE_HOME_LEAK", "fs_home_leak")
        _with_temp("t_sec", lambda d: _write_temp_bytes_nofollow(d / "bad.md", ("hf_" + "A" * 24 + "\n").encode("utf-8")), "HYGIENE_SECRET", "fs_secret_leak")

        # M3 / R2-M1 staging tamper probes (all 9 files + file_sha256 + all 6 receipt sections)
        stg = root / "t_stg"
        stg.mkdir()
        _write_temp_bytes_nofollow(stg / "LICENSE", b"apache-2.0\n")
        _write_temp_bytes_nofollow(stg / "README.md", b"readme\n")
        _write_temp_bytes_nofollow(stg / "config.json", b"{}\n")
        _write_temp_bytes_nofollow(stg / "silqing_verification_receipt.json", b"{}\n")
        _write_temp_bytes_nofollow(stg / "NOTICE_UPSTREAM_LICENSE.txt", b"apache-2.0\n")
        _write_temp_bytes_nofollow(stg / "special_tokens_map.json", b"{}\n")
        _write_temp_bytes_nofollow(stg / "tokenizer.json", b"{}\n")
        _write_temp_bytes_nofollow(stg / "tokenizer_config.json", b"{}\n")
        sums_bad = "".join(f"{'0' * 64}  {fn}\n" for fn in STAGING_REQUIRED_ALL_FILES)
        _write_temp_bytes_nofollow(stg / "SHA256SUMS", sums_bad.encode("utf-8"))
        _p("m3_staging_sha_tamper", "STAGING_SHA_MISMATCH", lambda: verify_staging_bundle(stg, base_v, prereg))

        cfg_real_bytes = _read_regular_bytes_nofollow(STAGING_V2_DIR / "config.json", max_bytes=MAX_JSON_BYTES)

        def _make_valid_stg(
            sub_dir: Path,
            rcpt_mut_fn: Any = None,
            drop_sum: str | None = None,
            tamper_file: str | None = None,
            readme_override: bytes | None = None,
        ) -> None:
            sub_dir.mkdir()
            non_rcpt_files: dict[str, bytes] = {
                "LICENSE": b"Apache License 2.0\n",
                "NOTICE_UPSTREAM_LICENSE.txt": b"Upstream Apache-2.0\n",
                "README.md": readme_override if readme_override is not None else b"# Silqing-2.0\n",
                "config.json": cfg_real_bytes,
                "special_tokens_map.json": b"{\"eos_token\": \"</s>\"}\n",
                "tokenizer.json": b"{\"version\": \"1.0\"}\n",
                "tokenizer_config.json": b"{\"model_max_length\": 32768}\n",
            }
            file_sha_map: dict[str, str] = {"inkling2_formb.slqi": EXPECTED_SLQI_SHA256}
            file_sizes: dict[str, int] = {}
            for fn, raw in non_rcpt_files.items():
                disk_raw = b"tampered\n" if tamper_file == fn else raw
                _write_temp_bytes_nofollow(sub_dir / fn, disk_raw)
                file_sha_map[fn] = hashlib.sha256(raw).hexdigest()
                file_sizes[fn] = len(raw)
            _write_temp_bytes_nofollow(sub_dir / "inkling2_formb.slqi", b"TAMPERED_OR_DUMMY_SLQI")

            rcpt_obj = build_expected_staging_receipt(base_v, prereg, file_sha_map, file_sizes, EXPECTED_UPSTREAM_CFG_SHA256)
            if rcpt_mut_fn is not None:
                rcpt_mut_fn(rcpt_obj)
            rcpt_bytes = (json.dumps(rcpt_obj, indent=2, sort_keys=True, allow_nan=False) + "\n").encode("utf-8")
            rcpt_disk_bytes = b"tampered\n" if tamper_file == "silqing_verification_receipt.json" else rcpt_bytes
            _write_temp_bytes_nofollow(sub_dir / "silqing_verification_receipt.json", rcpt_disk_bytes)
            all_sums = dict(file_sha_map)
            all_sums["silqing_verification_receipt.json"] = hashlib.sha256(rcpt_bytes).hexdigest()
            sums_txt = "".join(f"{all_sums[fn]}  {fn}\n" for fn in sorted(all_sums) if fn != drop_sum)
            _write_temp_bytes_nofollow(sub_dir / "SHA256SUMS", sums_txt.encode("utf-8"))

        stg_ok = root / "stg_ok"
        _make_valid_stg(stg_ok)
        _require(verify_staging_bundle(stg_ok, base_v, prereg)["staging_files_verified"] == 9, "R5_STG_BASE", "valid staging failed")

        stg_miss = root / "stg_miss"
        _make_valid_stg(stg_miss, drop_sum="LICENSE")
        _p("r2_m1_missing_sum", "STAGING_MISSING_SUM", lambda: verify_staging_bundle(stg_miss, base_v, prereg))

        for idx_f, fn in enumerate(STAGING_REQUIRED_NONWEIGHT_FILES):
            sub_f = root / f"stg_f_{idx_f}"
            _make_valid_stg(sub_f, tamper_file=fn)
            _p(f"r2_m1_file_{fn}", "STAGING_SHA_MISMATCH", lambda d=sub_f: verify_staging_bundle(d, base_v, prereg))

        stg_slqi = root / "stg_slqi"
        _make_valid_stg(stg_slqi)
        _p("r2_m1_file_inkling2_formb_slqi", "STAGING_SLQI_HASH", lambda: verify_staging_bundle(stg_slqi, base_v, prereg, verify_weights_hash=True))

        def _mut_rcpt_probe(pname: str, code: str, mut_fn: Any) -> None:
            sub_r = root / f"stg_r_{pname}"
            _make_valid_stg(sub_r, rcpt_mut_fn=mut_fn)
            _p(pname, code, lambda d=sub_r: verify_staging_bundle(d, base_v, prereg))

        _mut_rcpt_probe("r2_m1_rcpt_file_sha256", "STAGING_RCPT_FILE_SHA256", lambda r: _set_k(r["file_sha256"], "README.md", "f" * 64))
        _mut_rcpt_probe("r2_m1_rcpt_centroids", "STAGING_RCPT_CENTROIDS", lambda r: _set_k(r["calibrated_kv_centroids"], "k_3b", [-9.9] + r["calibrated_kv_centroids"]["k_3b"][1:]))
        _mut_rcpt_probe("r2_m1_rcpt_exact_q", "STAGING_RCPT_EXACT_Q", lambda r: _set_k(r["exact_kv_algebra"]["h8_had163"], "head_dim", 64))
        _mut_rcpt_probe("r2_m1_rcpt_compile", "STAGING_RCPT_COMPILE", lambda r: _set_k(r["compile_and_sass"], "max_regs", 64))
        _mut_rcpt_probe("r2_m1_rcpt_artifact", "STAGING_RCPT_ARTIFACT", lambda r: _set_k(r["artifact"], "slqi_gib", 99.0))
        _mut_rcpt_probe("r2_m1_rcpt_parity", "STAGING_RCPT_PARITY", lambda r: _set_k(r["parity_and_safety"], "backprop_bytes", 1))
        _mut_rcpt_probe("r2_m1_rcpt_eval_summary", "STAGING_RCPT_EVAL_SUMMARY", lambda r: _set_k(r["evaluation_summary"], "negative_control_probes_blocked", 0))
        _mut_rcpt_probe("r3_m1_rcpt_extra_key", "STAGING_RCPT_EXTRA_KEY", lambda r: _set_k(r, "unexpected_extra_key", 123))
        _mut_rcpt_probe("r3_m1_rcpt_missing_key", "STAGING_RCPT_MISSING_KEY", lambda r: r.pop("schema"))
        for unbound_k in (
            "energy_disclaimer",
            "github_repo",
            "huggingface_repo",
            "release_stage",
            "schema",
            "selected_default_kv_profile",
            "upstream_license",
            "upstream_license_link",
            "upstream_model",
        ):
            _mut_rcpt_probe(f"r3_m1_rcpt_{unbound_k}", "STAGING_RCPT_FULL_PARITY", lambda r, k=unbound_k: _set_k(r, k, "tampered"))

        _mut_rcpt_probe(
            "r4_m1_rcpt_release_stage_sync",
            "STAGING_INTERNAL_ID",
            lambda r: _set_k(r, "release_stage", "v2_0_live_silicon_verified_r2_sync"),
        )
        _mut_rcpt_probe(
            "r4_m1_rcpt_s216_key",
            "STAGING_INTERNAL_ID",
            lambda r: _set_k(r["gate_summary"]["gate_2_details"], "s216_freivalds_64of64", True),
        )
        _mut_rcpt_probe(
            "r4_m1_rcpt_p223a_key",
            "STAGING_INTERNAL_ID",
            lambda r: _set_k(r["nvml_benchmarks"]["b16_k3_default_kv"], "p223a_recall", 0.9),
        )
        stg_readme_id = root / "stg_r4_m1_readme_id"
        _make_valid_stg(stg_readme_id, readme_override=b"# Silqing-2.0 (Track S232)\n")
        _p("r4_m1_readme_internal_id", "STAGING_INTERNAL_ID", lambda d=stg_readme_id: verify_staging_bundle(d, base_v, prereg))

    min_floor = int(prereg["kill_gates"]["KG-SQ3-5_in_script"]["min_r5_probes_blocked"])
    _require(count >= min_floor, "R5_TOO_FEW", f"Expected >= {min_floor} R5 probes, got {count}")
    return count


# ----------------------------------------------------------------------------
# PyTorch Reference Helpers (--torch-selftest & --stage-ref)
# ----------------------------------------------------------------------------

def _dequant_formb_45_tensor(w_u64_np: Any, w_sc_np: Any, out_dim: int, in_dim: int, torch_mod: Any, device: Any) -> Any:
    import numpy as np

    ng = in_dim // 32
    w64 = torch_mod.from_numpy(np.array(w_u64_np, copy=True).view(np.int64)).to(device=device).reshape(out_dim, ng, 2)
    sc = torch_mod.from_numpy(np.array(w_sc_np, copy=True)).view(torch_mod.float16).to(device=device, dtype=torch_mod.float32).reshape(out_dim, ng, 1)
    shifts = torch_mod.arange(0, 64, 4, dtype=torch_mod.int64, device=device)
    nibs = ((w64.unsqueeze(-1) >> shifts) & 0xF).to(torch_mod.int32)
    signed = torch_mod.where(nibs >= 8, nibs - 16, nibs).reshape(out_dim, ng, 32).float()
    wh = (signed * sc).reshape(out_dim, in_dim // 4, 4)
    h2 = torch_mod.tensor([[1.0, 1.0], [1.0, -1.0]], dtype=torch_mod.float32, device=device)
    h4 = torch_mod.cat([torch_mod.cat([h2, h2], dim=1), torch_mod.cat([h2, -h2], dim=1)], dim=0) * 0.5
    return (wh @ h4).reshape(out_dim, in_dim)


def _dequant_formb_3125_tensor(planes_np: Any, w_sc_np: Any, out_dim: int, in_dim: int, torch_mod: Any, device: Any) -> Any:
    import numpy as np

    ng = in_dim // 128
    p = torch_mod.from_numpy(np.array(planes_np, copy=True)).to(device=device, dtype=torch_mod.int32).reshape(out_dim, ng, 3, 16)
    sc = torch_mod.from_numpy(np.array(w_sc_np, copy=True)).view(torch_mod.float16).to(device=device, dtype=torch_mod.float32).reshape(out_dim, ng, 1)
    bits = torch_mod.arange(8, dtype=torch_mod.int32, device=device)
    b0 = ((p[:, :, 0, :].unsqueeze(-1) >> bits) & 1).reshape(out_dim, ng, 128)
    b1 = ((p[:, :, 1, :].unsqueeze(-1) >> bits) & 1).reshape(out_dim, ng, 128)
    b2 = ((p[:, :, 2, :].unsqueeze(-1) >> bits) & 1).reshape(out_dim, ng, 128)
    signed = ((b0 | (b1 << 1) | ((b2 ^ 1) << 2)) - 4).float()
    wh = (signed * sc).reshape(out_dim, in_dim // 4, 4)
    h2 = torch_mod.tensor([[1.0, 1.0], [1.0, -1.0]], dtype=torch_mod.float32, device=device)
    h4 = torch_mod.cat([torch_mod.cat([h2, h2], dim=1), torch_mod.cat([h2, -h2], dim=1)], dim=0) * 0.5
    return (wh @ h4).reshape(out_dim, in_dim)


def _parse_aux_dir(aux_buf: bytes) -> dict[str, Any]:
    """Decode SilqiAuxDirectory embedded in .slqi header bytes."""
    top = struct.unpack_from("<13Q", aux_buf, 0)
    off = 13 * 8
    p1b_gate = list(struct.unpack_from("<12Q", aux_buf, off))
    off += 12 * 8
    p1b_down: list[list[int]] = []
    p1b_fg: list[list[int]] = []
    p1b_mg: list[list[int]] = []
    for _ in range(12):
        p1b_down.append(list(struct.unpack_from("<4Q", aux_buf, off)))
        off += 32
    for _ in range(12):
        p1b_fg.append(list(struct.unpack_from("<4Q", aux_buf, off)))
        off += 32
    for _ in range(12):
        p1b_mg.append(list(struct.unpack_from("<4Q", aux_buf, off)))
        off += 32
    off = (off + 15) & ~15
    keys = (
        "in_norm", "k_norm", "v_norm", "post_attn_norm", "q_norm_scale", "rel_norm_scale",
        "rel_proj_t", "sink_proj", "attn_input_q", "mlp_input_q", "k_sconv_a", "k_sconv_b",
        "v_sconv_a", "v_sconv_b", "post_attn_sconv", "post_mlp_sconv", "nonloop_router",
        "router_bias", "p223a_w1", "p223a_w2", "wb_u8", "wb_v8", "wb_inv64",
    )
    layers: list[dict[str, Any]] = []
    for _ in range(NUM_LAYERS):
        vals = struct.unpack_from("<23Q2f", aux_buf, off)
        off += 192
        d: dict[str, Any] = {k: vals[i] for i, k in enumerate(keys)}
        d["wb_alpha"] = vals[23]
        d["gamma_damp"] = vals[24]
        layers.append(d)
    return {
        "off_file_p0": top[0], "off_file_p1": top[1], "off_file_p1b": top[2], "off_file_p2": top[3],
        "off_file_p3": top[4], "off_file_embed": top[5], "off_file_experts": top[6], "total_file_bytes": top[7],
        "p2_used_bytes": top[8], "off_embed_norm": top[9], "off_final_norm": top[10],
        "off_final_input_q": top[11], "off_msg_input_q": top[12],
        "p1b_loop_gate": p1b_gate, "p1b_msg_down": p1b_down, "p1b_msg_fg": p1b_fg, "p1b_msg_mg": p1b_mg,
        "layers": layers,
    }


def _stage_ref_flow(prereg: dict[str, Any]) -> dict[str, Any]:
    """Isolated GPU subprocess producing exact FP32 Form-B reference logits incl. B=2 (pos=0..259)."""
    import numpy as np
    import torch
    import torch.nn as nn
    import torch.nn.functional as F
    from transformers import AutoConfig
    from transformers.models.inkling2_loop.modeling_inkling2_loop import Inkling2LoopForCausalLM

    _require(torch.cuda.is_available(), "NO_CUDA", "CUDA unavailable in --stage-ref")
    gpu = torch.device("cuda:0")
    torch.cuda.set_device(gpu)
    _z = torch.empty((1,), device=gpu)
    del _z
    torch.cuda.reset_peak_memory_stats(gpu)

    ds = load_verified_benchmarks(prereg)
    tokenizer = _load_inkling_tokenizer()
    slqi_sha, slqi_bytes = _sha256_regular_nofollow(SLQI_PATH)
    _require(slqi_sha == EXPECTED_SLQI_SHA256 and slqi_bytes == EXPECTED_SLQI_BYTES, "SLQI_VERIFY", "slqi mismatch")

    mm = np.memmap(str(SLQI_PATH), mode="r", dtype=np.uint8)
    hdr_end = 128 + NUM_LAYERS * 128 + 145 * 32 + 3072 * 32
    aux = _parse_aux_dir(bytes(mm[hdr_end : hdr_end + 8192]))
    p0_off, p1_off, p1b_off, p2_off, p3_off = (
        aux["off_file_p0"], aux["off_file_p1"], aux["off_file_p1b"], aux["off_file_p2"], aux["off_file_p3"],
    )

    def _u16_bf16(off: int, shape: tuple[int, ...]) -> torch.Tensor:
        cnt = int(np.prod(shape))
        arr = np.array(mm[off : off + cnt * 2].view(np.uint16), copy=True).reshape(shape)
        return torch.from_numpy(arr).view(torch.bfloat16).to(device=gpu, dtype=torch.float32)

    def _f32_arr(off: int, shape: tuple[int, ...]) -> torch.Tensor:
        cnt = int(np.prod(shape))
        arr = np.array(mm[off : off + cnt * 4].view(np.float32), copy=True).reshape(shape)
        return torch.from_numpy(arr).to(device=gpu, dtype=torch.float32)

    snap_dir = sorted((HOME_DIR / ".cache" / "huggingface" / "hub" / "models--thinkingmachines--Inkling-2-Mini" / "snapshots").glob("*"))[0]
    cfg = AutoConfig.from_pretrained(str(snap_dir), local_files_only=True)
    tcfg = cfg.text_config
    tcfg._attn_implementation = "eager"
    with torch.device("meta"):
        ref_model = Inkling2LoopForCausalLM(tcfg)
    ref_model = ref_model.to_empty(device="cpu").eval()

    class _MmapEmb(nn.Module):
        def __init__(self) -> None:
            super().__init__()
            self.emb_off = aux["off_file_embed"]
            self.weight_norm = nn.Parameter(_u16_bf16(p2_off + aux["off_embed_norm"], (HIDDEN_SIZE,)), requires_grad=False)

        def forward(self, input_ids: torch.Tensor) -> torch.Tensor:
            ids_np = input_ids.detach().cpu().numpy().reshape(-1)
            rows = np.empty((len(ids_np), HIDDEN_SIZE), dtype=np.uint16)
            for i, tid in enumerate(ids_np):
                o = self.emb_off + int(tid) * HIDDEN_SIZE * 2
                rows[i] = mm[o : o + HIDDEN_SIZE * 2].view(np.uint16)
            x = torch.from_numpy(rows).view(torch.bfloat16).to(device=gpu, dtype=torch.float32).reshape(*input_ids.shape, HIDDEN_SIZE)
            return x * torch.rsqrt(x.pow(2).mean(-1, keepdim=True) + 1.0e-6) * self.weight_norm

    class _FormBLinearMmap(nn.Module):
        def __init__(self, out_d: int, in_d: int, w_off: int, s_off: int) -> None:
            super().__init__()
            self.out_d, self.in_d, self.w_off, self.s_off = out_d, in_d, w_off, s_off

        def forward(self, x: torch.Tensor) -> torch.Tensor:
            chunk = 32768 if self.out_d > 32768 else self.out_d
            n_g32 = self.in_d // 32
            outs: list[torch.Tensor] = []
            for r0 in range(0, self.out_d, chunk):
                r1 = min(self.out_d, r0 + chunk)
                rows = r1 - r0
                w = _dequant_formb_45_tensor(
                    mm[self.w_off + r0 * n_g32 * 16 : self.w_off + r1 * n_g32 * 16].view(np.uint64),
                    mm[self.s_off + r0 * n_g32 * 2 : self.s_off + r1 * n_g32 * 2].view(np.uint16),
                    rows, self.in_d, torch, gpu,
                )
                outs.append(F.linear(x.float(), w))
                del w
            return outs[0] if len(outs) == 1 else torch.cat(outs, dim=-1)

    class _FormBExpertsMmap(nn.Module):
        def __init__(self, base_exp_off: int, is_e45: bool, act_fn: nn.Module) -> None:
            super().__init__()
            self.base_off = base_exp_off
            self.is_e45 = is_e45
            self.e_sz = 4478976 if is_e45 else 3110400
            self.act_fn = act_fn

        def forward(self, h: torch.Tensor, top_k_index: torch.Tensor, top_k_weights: torch.Tensor) -> torch.Tensor:
            final = torch.zeros_like(h, dtype=torch.float32)
            mask = F.one_hot(top_k_index, num_classes=N_EXPERTS + 1).permute(2, 1, 0)
            for it in (mask.sum(dim=(-1, -2)) > 0).nonzero():
                eid = int(it[0].item())
                if eid >= N_EXPERTS:
                    continue
                tk_pos, tok_i = torch.where(mask[eid])
                x = h[tok_i].float()
                eo = self.base_off + eid * self.e_sz
                w13_sz = (self.e_sz * 2) // 3
                if self.is_e45:
                    w13_wb = 2 * MOE_INTER * (HIDDEN_SIZE // 32) * 16
                    w13 = _dequant_formb_45_tensor(mm[eo : eo + w13_wb].view(np.uint64), mm[eo + w13_wb : eo + w13_sz].view(np.uint16), 2 * MOE_INTER, HIDDEN_SIZE, torch, gpu)
                    eo2 = eo + w13_sz
                    w2_wb = HIDDEN_SIZE * (MOE_INTER // 32) * 16
                    w2 = _dequant_formb_45_tensor(mm[eo2 : eo2 + w2_wb].view(np.uint64), mm[eo2 + w2_wb : eo + self.e_sz].view(np.uint16), HIDDEN_SIZE, MOE_INTER, torch, gpu)
                else:
                    w13_wb = 2 * MOE_INTER * (HIDDEN_SIZE // 128) * 48
                    w13 = _dequant_formb_3125_tensor(mm[eo : eo + w13_wb], mm[eo + w13_wb : eo + w13_sz].view(np.uint16), 2 * MOE_INTER, HIDDEN_SIZE, torch, gpu)
                    eo2 = eo + w13_sz
                    w2_wb = HIDDEN_SIZE * (MOE_INTER // 128) * 48
                    w2 = _dequant_formb_3125_tensor(mm[eo2 : eo2 + w2_wb], mm[eo2 + w2_wb : eo + self.e_sz].view(np.uint16), HIDDEN_SIZE, MOE_INTER, torch, gpu)
                g, u = F.linear(x, w13).chunk(2, dim=-1)
                final.index_add_(0, tok_i, F.linear(self.act_fn(g, u), w2) * top_k_weights[tok_i, tk_pos, None])
                del w13, w2
            return final

    lin_descs = [struct.unpack_from("<2QI6H", bytes(mm[128 + 24 * 128 : 128 + 24 * 128 + 145 * 32]), i * 32) for i in range(145)]
    lm = ref_model.model
    lm.embed_tokens = _MmapEmb()
    lm.norm.weight = nn.Parameter(_u16_bf16(p2_off + aux["off_final_norm"], (HIDDEN_SIZE,)), requires_grad=False)
    lm.final_input.query = nn.Parameter(_f32_arr(p2_off + aux["off_final_input_q"], (HIDDEN_SIZE,)), requires_grad=False)
    lm.message_input.query = nn.Parameter(_f32_arr(p2_off + aux["off_msg_input_q"], (12, 4, HIDDEN_SIZE)), requires_grad=False)
    ref_model.lm_head = _FormBLinearMmap(UNPADDED_VOCAB, HIDDEN_SIZE, p3_off, p3_off + 230466816)

    exp_cursor = aux["off_file_experts"]
    lin_i = 0
    for l in range(NUM_LAYERS):
        ly = lm.layers[l]
        ls = aux["layers"][l]
        is_full = (l % 6) == 5
        is_loop = LOOP_START <= l < LOOP_END
        for mod_parent, attr, out_d, in_d in (
            (ly.self_attn.q_proj, "linear", Q_DIM, HIDDEN_SIZE),
            (ly.self_attn.k_proj, "linear", KV_DIM, HIDDEN_SIZE),
            (ly.self_attn.v_proj, "linear", KV_DIM, HIDDEN_SIZE),
            (ly.self_attn.relative_position_bias, "linear", REL_DIM, HIDDEN_SIZE),
            (ly.self_attn.o_proj, "gate_proj", Q_DIM, HIDDEN_SIZE),
            (ly.self_attn.o_proj, "linear", HIDDEN_SIZE, Q_DIM),
        ):
            desc = lin_descs[lin_i]
            lin_i += 1
            if desc[7] != 0:
                lin = nn.Linear(Q_DIM, HIDDEN_SIZE, bias=False)
                lin.weight = nn.Parameter(_u16_bf16(p1_off + (l - LOOP_START) * HIDDEN_SIZE * Q_DIM * 2, (HIDDEN_SIZE, Q_DIM)), requires_grad=False)
                if attr == "gate_proj":
                    mod_parent.gate_proj = lin
                else:
                    mod_parent.linear = lin
            else:
                fb_lin = _FormBLinearMmap(out_d, in_d, p0_off + desc[0], p0_off + 279576576 + desc[1])
                if attr == "gate_proj":
                    mod_parent.gate_proj = fb_lin
                else:
                    mod_parent.linear = fb_lin
        if is_full:
            ly.q_input_layernorm.weight = nn.Parameter(_u16_bf16(p2_off + ls["in_norm"], (HIDDEN_SIZE,)), requires_grad=False)
            ly.k_input_layernorm.weight = nn.Parameter(_u16_bf16(p2_off + ls["k_norm"], (HIDDEN_SIZE,)), requires_grad=False)
            ly.v_input_layernorm.weight = nn.Parameter(_u16_bf16(p2_off + ls["v_norm"], (HIDDEN_SIZE,)), requires_grad=False)
            ly.self_attn.k_proj.sconv.static_weight = nn.Parameter(_u16_bf16(p2_off + ls["k_sconv_a"], (4, KV_DIM)), requires_grad=False)
            ly.self_attn.k_proj.sconv.weight_proj.weight = nn.Parameter(_u16_bf16(p2_off + ls["k_sconv_b"], (32, HIDDEN_SIZE)), requires_grad=False)
            ly.self_attn.v_proj.sconv.static_weight = nn.Parameter(_u16_bf16(p2_off + ls["v_sconv_a"], (4, KV_DIM)), requires_grad=False)
            ly.self_attn.v_proj.sconv.weight_proj.weight = nn.Parameter(_u16_bf16(p2_off + ls["v_sconv_b"], (32, HIDDEN_SIZE)), requires_grad=False)
        else:
            ly.input_layernorm.weight = nn.Parameter(_u16_bf16(p2_off + ls["in_norm"], (HIDDEN_SIZE,)), requires_grad=False)
            ly.self_attn.k_proj.sconv.conv1d.weight = nn.Parameter(_u16_bf16(p2_off + ls["k_sconv_a"], (KV_DIM, 1, 4)), requires_grad=False)
            ly.self_attn.v_proj.sconv.conv1d.weight = nn.Parameter(_u16_bf16(p2_off + ls["v_sconv_a"], (KV_DIM, 1, 4)), requires_grad=False)
        ly.post_attention_layernorm.weight = nn.Parameter(_u16_bf16(p2_off + ls["post_attn_norm"], (HIDDEN_SIZE,)), requires_grad=False)
        ly.self_attn.q_proj.norm.scale = nn.Parameter(_u16_bf16(p2_off + ls["q_norm_scale"], (24, 128)), requires_grad=False)
        ly.self_attn.relative_position_bias.norm.scale = nn.Parameter(_u16_bf16(p2_off + ls["rel_norm_scale"], (24, 16)), requires_grad=False)
        ly.self_attn.relative_position_bias.proj = nn.Parameter(_u16_bf16(p2_off + ls["rel_proj_t"], (1024, 16)).T.contiguous(), requires_grad=False)
        ly.self_attn.sink_proj.weight = nn.Parameter(_u16_bf16(p2_off + ls["sink_proj"], (24, HIDDEN_SIZE)), requires_grad=False)
        if l > 0:
            qshape = (3, HIDDEN_SIZE) if is_full else (HIDDEN_SIZE,)
            ly.attention_input.query = nn.Parameter(_f32_arr(p2_off + ls["attn_input_q"], qshape), requires_grad=False)
        ly.mlp_input.query = nn.Parameter(_f32_arr(p2_off + ls["mlp_input_q"], (HIDDEN_SIZE,)), requires_grad=False)
        ly.post_attention_convolution.conv1d.weight = nn.Parameter(_u16_bf16(p2_off + ls["post_attn_sconv"], (HIDDEN_SIZE, 1, 4)), requires_grad=False)
        ly.post_mlp_convolution.conv1d.weight = nn.Parameter(_u16_bf16(p2_off + ls["post_mlp_sconv"], (HIDDEN_SIZE, 1, 4)), requires_grad=False)
        ly.mlp.gate.e_score_correction_bias = _f32_arr(p2_off + ls["router_bias"], (N_EXPERTS,))
        if is_loop:
            lp = l - LOOP_START
            ly.mlp.gate.weight = nn.Parameter(_u16_bf16(p1b_off + aux["p1b_loop_gate"][lp], (N_EXPERTS, HIDDEN_SIZE)), requires_grad=False)
            for mg, m_i in (
                (ly.q_message_gate, 0),
                (ly.k_message_gate, 1),
                (ly.v_message_gate, 2),
                (ly.mlp_message_gate, 3),
            ):
                mg.down_proj.weight = nn.Parameter(_u16_bf16(p1b_off + aux["p1b_msg_down"][lp][m_i], (64, 2 * HIDDEN_SIZE)), requires_grad=False)
                mg.forget_gate_proj.weight = nn.Parameter(_u16_bf16(p1b_off + aux["p1b_msg_fg"][lp][m_i], (HIDDEN_SIZE, 64)), requires_grad=False)
                mg.message_gate_proj.weight = nn.Parameter(_u16_bf16(p1b_off + aux["p1b_msg_mg"][lp][m_i], (HIDDEN_SIZE, 64)), requires_grad=False)
        else:
            ly.mlp.gate.weight = nn.Parameter(_u16_bf16(p2_off + ls["nonloop_router"], (N_EXPERTS, HIDDEN_SIZE)), requires_grad=False)
        is_e45 = l >= 20
        ly.mlp.experts = _FormBExpertsMmap(exp_cursor, is_e45, ly.mlp.experts.act_fn)
        exp_cursor += N_EXPERTS * (4478976 if is_e45 else 3110400)

    b1_ids = tokenizer(ds["wt2_test_texts"][0], return_tensors="pt", truncation=True, max_length=4, add_special_tokens=True)["input_ids"].to(gpu)
    b16_toks = torch.tensor([[100 + 7 * i] for i in range(16)], dtype=torch.long, device=gpu)
    wt2_cat = tokenizer(" ".join(ds["wt2_test_texts"][:4]), return_tensors="pt", truncation=True, max_length=1200, add_special_tokens=True)["input_ids"][0]
    b16_seq_t = torch.stack([torch.roll(wt2_cat[:8], shifts=i) for i in range(16)], dim=0).to(gpu)
    b2_base = wt2_cat[:260] if int(wt2_cat.numel()) >= 260 else wt2_cat.repeat((260 // max(1, int(wt2_cat.numel()))) + 1)[:260]
    b2_seq_t = torch.stack([b2_base, torch.roll(b2_base, shifts=13)], dim=0).to(gpu)
    b1_1031_base = wt2_cat[:1031] if int(wt2_cat.numel()) >= 1031 else wt2_cat.repeat((1031 // max(1, int(wt2_cat.numel()))) + 1)[:1031]
    b1_seq1031_t = b1_1031_base.unsqueeze(0).to(gpu)

    with torch.inference_mode():
        ref_b1 = ref_model(b1_ids, use_cache=False, logits_to_keep=1).logits[0, -1].detach().cpu().float().numpy()
        ref_b16 = ref_model(b16_toks, use_cache=False, logits_to_keep=1).logits[:, -1].detach().cpu().float().numpy()
        ref_b16_seq8 = ref_model(b16_seq_t, use_cache=False, logits_to_keep=1).logits[:, -1].detach().cpu().float().numpy()
        ref_b2_seq260 = ref_model(b2_seq_t, use_cache=False, logits_to_keep=1).logits[:, -1].detach().cpu().float().numpy()
        ref_b1_seq1031 = ref_model(b1_seq1031_t, use_cache=False, logits_to_keep=1).logits[0, -1].detach().cpu().float().numpy()

    BUILD_DIR.mkdir(parents=True, exist_ok=True)
    np.savez(
        BUILD_DIR / "s232_ref.npz",
        b1_seq=np.ascontiguousarray(b1_ids[0].detach().cpu().numpy(), dtype=np.uint32),
        ref_b1=ref_b1,
        b16_tok=np.ascontiguousarray(b16_toks[:, 0].detach().cpu().numpy(), dtype=np.uint32),
        ref_b16=ref_b16,
        b16_seq8=np.ascontiguousarray(b16_seq_t.detach().cpu().numpy().T, dtype=np.uint32),
        ref_b16_seq8=ref_b16_seq8,
        b2_seq260=np.ascontiguousarray(b2_seq_t.detach().cpu().numpy().T, dtype=np.uint32),
        ref_b2_seq260=ref_b2_seq260,
        b1_seq1031=np.ascontiguousarray(b1_seq1031_t[0].detach().cpu().numpy(), dtype=np.uint32),
        ref_b1_seq1031=ref_b1_seq1031,
    )
    del ref_model, lm, ly, lin, mg, mod_parent, b1_ids, b16_toks, b16_seq_t, b2_seq_t, b2_base, b1_1031_base, b1_seq1031_t, wt2_cat, mm
    gc.collect()
    torch.cuda.empty_cache()
    alloc_after = int(torch.cuda.memory_allocated(gpu))
    _require(alloc_after == 0, "STAGE_REF_LEAK", f"memory_allocated={alloc_after}")
    return {"mode": "stage-ref", "status": "PASS", "post_alloc_bytes": alloc_after}


def _check_nvidia_smi_mib() -> int:
    r = subprocess.run(
        ["nvidia-smi", "--query-gpu=memory.used", "--format=csv,noheader,nounits"],
        capture_output=True, text=True, check=False,
    )
    _require(r.returncode == 0, "NVSMI_FAIL", r.stderr)
    return int(r.stdout.strip().splitlines()[0].strip())


def _fit_symmetric_lloyd_max(vecs: Any, n_levels: int, init_c: list[float], n_iters: int = 16) -> list[float]:
    import numpy as np

    # Normalize each 128D vector by its RMS so centroids match unit-variance scale distribution
    rms = np.sqrt(np.mean(vecs.astype(np.float64) ** 2, axis=-1, keepdims=True) + 1e-12)
    z = (vecs.astype(np.float64) / rms).reshape(-1)
    c = np.array(init_c, dtype=np.float64)
    half = n_levels // 2
    for _ in range(n_iters):
        th = 0.5 * (c[:-1] + c[1:])
        q = np.searchsorted(th, z)
        new_c = c.copy()
        for k in range(n_levels):
            m = q == k
            if np.any(m):
                new_c[k] = float(np.mean(z[m]))
        # Enforce strict odd symmetry (-c[n-1-k] == c[k])
        for k in range(half):
            mag = 0.5 * (abs(new_c[k]) + abs(new_c[n_levels - 1 - k]))
            new_c[k] = -mag
            new_c[n_levels - 1 - k] = mag
        c = new_c
    return [float(x) for x in c.tolist()]


def _run_torch_selftest(prereg: dict[str, Any]) -> dict[str, Any]:
    """Lightweight CPU/mock PyTorch parity check (0 multi-GB GPU loads)."""
    import numpy as np
    import torch

    # 1. Verify bit-exact IEEE FP8 E4M3FN & E5M2 parity with torch.float8_* (incl. 0x7F NaN & 0x7C Inf)
    e4_vals = torch.arange(1, 0x7F, dtype=torch.uint8).view(torch.float8_e4m3fn).to(torch.float32)
    for idx, code in enumerate(range(1, 0x7F)):
        e = (code >> 3) & 0xF
        m = code & 0x7
        ref = (m * (2.0 ** -9)) if e == 0 else ((1.0 + m * 0.125) * (2.0 ** (e - 7)))
        _require(abs(float(e4_vals[idx].item()) - ref) == 0.0, "FP8_E4_MISMATCH", f"code={code}")
    e4_nan = torch.tensor([0x7F, 0xFF], dtype=torch.uint8).view(torch.float8_e4m3fn).to(torch.float32)
    _require(bool(torch.isnan(e4_nan).all().item()), "FP8_E4_NAN", "0x7F/0xFF must decode to NaN")

    e5_vals = torch.arange(1, 0x7C, dtype=torch.uint8).view(torch.float8_e5m2).to(torch.float32)
    for idx, code in enumerate(range(1, 0x7C)):
        e = (code >> 2) & 0x1F
        m = code & 0x3
        ref = (m * (2.0 ** -16)) if e == 0 else ((1.0 + m * 0.25) * (2.0 ** (e - 15)))
        _require(abs(float(e5_vals[idx].item()) - ref) == 0.0, "FP8_E5_MISMATCH", f"code={code}")
    e5_inf = torch.tensor([0x7C], dtype=torch.uint8).view(torch.float8_e5m2).to(torch.float32)
    e5_nan = torch.tensor([0x7D, 0x7E, 0x7F], dtype=torch.uint8).view(torch.float8_e5m2).to(torch.float32)
    _require(bool(torch.isinf(e5_inf).all().item()) and bool(torch.isnan(e5_nan).all().item()), "FP8_E5_SPEC", "E5M2 Inf/NaN mismatch")

    # 2. Verify exact rotated-domain attention equivalence & dist>=1024 rel_bias zero-mask (S232-M2)
    anc = prereg["immutable_anchors"]
    d_k = _rademacher128_exact(int(anc["d_seed_base"]))
    s_k = _rademacher128_exact(int(anc["s_seed_base"]))
    h16 = torch.tensor([[-1.0 if ((HAD163_ROW_NEG_MASKS[r] >> c) & 1) else 1.0 for c in range(16)] for r in range(16)], dtype=torch.float64)
    h8 = torch.tensor([[-1.0 if ((r & c).bit_count() & 1) else 1.0 for c in range(8)] for r in range(8)], dtype=torch.float64)
    rk = (torch.kron(h8, torch.eye(16, dtype=torch.float64)) * torch.tensor(s_k, dtype=torch.float64).unsqueeze(0)) @ torch.kron(torch.eye(8, dtype=torch.float64), h16) * torch.tensor(d_k, dtype=torch.float64).unsqueeze(0) / math.sqrt(128.0)
    ortho_err = float(torch.linalg.matrix_norm(rk.T @ rk - torch.eye(128, dtype=torch.float64), ord="fro").item())
    _require(ortho_err < 1e-12, "TORCH_ORTHO", f"ortho_err={ortho_err}")

    gen = torch.Generator().manual_seed(232)
    seq_len_1031 = 1031
    q_t = torch.randn(128, generator=gen, dtype=torch.float64)
    k_t = torch.randn(seq_len_1031, 128, generator=gen, dtype=torch.float64)
    v_t = torch.randn(seq_len_1031, 128, generator=gen, dtype=torch.float64)
    rel_head = torch.randn(16, generator=gen, dtype=torch.float64)
    rel_proj = torch.randn(1024, 16, generator=gen, dtype=torch.float64)
    dist = torch.arange(seq_len_1031 - 1, -1, -1, dtype=torch.long)  # seq_pos=1030 -> dist=1030..0
    # Upstream Inkling2LoopRelativePositionBias.forward exact reference
    rel_logits = rel_head @ rel_proj.T
    rb_ref = rel_logits[dist.clamp(0, 1023)].masked_fill((dist < 0) | (dist >= 1024), 0.0)
    # Fixed S232-M2 CUDA kernel semantics: zero-mask dist >= REL_EXTENT (1024)
    rb_kern = torch.where(dist < 1024, (rel_head.unsqueeze(0) * rel_proj[dist.clamp(0, 1023)]).sum(dim=-1), torch.zeros(seq_len_1031, dtype=torch.float64))
    rb_old_clamp = (rel_head.unsqueeze(0) * rel_proj[dist.clamp(0, 1023)]).sum(dim=-1)
    rb_zero_diff = float((rb_ref - rb_kern).abs().max().item())
    rb_oob_max = float(rb_kern[:7].abs().max().item())
    rb_clamp_err = float((rb_old_clamp[:7] - rb_ref[:7]).abs().max().item())
    _require(rb_zero_diff < 1e-12 and rb_oob_max == 0.0 and rb_clamp_err > 0.1, "RELBIAS_1024_MASK", f"diff={rb_zero_diff} oob={rb_oob_max} clamp={rb_clamp_err}")

    yk = k_t @ rk.T
    yv = v_t @ rk.T
    s_dir = (k_t @ q_t) / math.sqrt(128.0) + rb_ref
    s_rot = (yk @ (rk @ q_t)) / math.sqrt(128.0) + rb_kern
    score_diff = float((s_dir - s_rot).abs().max().item())
    w_sm = torch.softmax(s_dir, dim=0)
    out_dir = w_sm @ v_t
    out_rot = (w_sm @ yv) @ rk
    val_diff = float((out_dir - out_rot).abs().max().item())
    _require(score_diff < 1e-12 and val_diff < 1e-12, "ROT_ATTN_EQ", f"score={score_diff} val={val_diff}")

    # 3. Verify datasets, tokenizer, Passkey N=40, ARC-Easy N=64, Lloyd-Max cal, and dry-run report round-trip
    ds = load_verified_benchmarks(prereg)
    tok = _load_inkling_tokenizer()
    pk_items = build_passkey_niah_items(prereg, tok)
    _require(len(pk_items) == 40, "PK_40", f"len={len(pk_items)}")
    wt2_wins = build_wt2_windows(tok, ds["wt2_test_texts"], 4, 2048)
    _require(len(wt2_wins) == 4 and all(len(w) == 2048 for w in wt2_wins), "WT2_WINS", "bad wt2 wins")
    c3 = _fit_symmetric_lloyd_max(np.random.default_rng(232).standard_normal((256, 128)).astype(np.float32), 8, anc["lloyd_max_3b_init"], 8)
    _require(len(c3) == 8 and abs(c3[0] + c3[-1]) < 1e-12, "LLOYD_SYM", f"c3={c3}")

    syn_v = _make_synthetic_valid_verdict(prereg)
    syn_r = render_stage1_report(syn_v)
    verify_verdict_and_report_bundle(syn_v, syn_r, prereg)
    return {
        "arc_easy_loaded": len(ds["arc_eval"]),
        "dist1024_clamp_err_caught": rb_clamp_err,
        "dist1024_zero_mask_diff": rb_zero_diff,
        "fp8_e4m3_exact_126": True,
        "fp8_e4m3_nan_checked": True,
        "fp8_e5m2_exact_123": True,
        "fp8_e5m2_spec_checked": True,
        "mode": "torch-selftest",
        "passkey_items": len(pk_items),
        "rot_attn_score_diff": score_diff,
        "rot_attn_val_diff": val_diff,
        "status": "PASS",
        "wt2_windows": len(wt2_wins),
    }


# ----------------------------------------------------------------------------
# Solo Live RTX 3080 Verification Flow (--gpu-eval-worker & --run-live-gpu)
# ----------------------------------------------------------------------------

def _gpu_eval_worker_flow(prereg: dict[str, Any]) -> dict[str, Any]:
    import numpy as np

    t_start = time.monotonic()
    eng_so = BUILD_DIR / "libsilqing_s232.so"
    _require(eng_so.is_file(), "MISSING_ENG_SO", f"Missing {eng_so}")

    npz_d = np.load(BUILD_DIR / "s232_ref.npz", allow_pickle=False)
    b1_seq_np = np.ascontiguousarray(npz_d["b1_seq"], dtype=np.uint32)
    ref_b1 = np.ascontiguousarray(npz_d["ref_b1"], dtype=np.float32)
    b16_tok_np = np.ascontiguousarray(npz_d["b16_tok"], dtype=np.uint32)
    ref_b16 = np.ascontiguousarray(npz_d["ref_b16"], dtype=np.float32)
    b16_seq8_np = np.ascontiguousarray(npz_d["b16_seq8"], dtype=np.uint32)
    ref_b16_seq8 = np.ascontiguousarray(npz_d["ref_b16_seq8"], dtype=np.float32)
    b2_seq260_np = np.ascontiguousarray(npz_d["b2_seq260"], dtype=np.uint32)
    ref_b2_seq260 = np.ascontiguousarray(npz_d["ref_b2_seq260"], dtype=np.float32)
    b1_seq1031_np = np.ascontiguousarray(npz_d["b1_seq1031"], dtype=np.uint32)
    ref_b1_seq1031 = np.ascontiguousarray(npz_d["ref_b1_seq1031"], dtype=np.float32)
    npz_d.close()

    ds = load_verified_benchmarks(prereg)
    tok = _load_inkling_tokenizer()
    wt2_cal_wins = build_wt2_windows(tok, ds["wt2_val_texts"], int(prereg["benchmarks"]["wikitext2"]["cal_seqs"]), int(prereg["benchmarks"]["wikitext2"]["cal_seq_len"]))
    wt2_eval_wins = build_wt2_windows(tok, ds["wt2_test_texts"], int(prereg["benchmarks"]["wikitext2"]["eval_seqs"]), int(prereg["benchmarks"]["wikitext2"]["eval_seq_len"]))
    pk_items = build_passkey_niah_items(prereg, tok)
    seed_toks = np.ascontiguousarray(wt2_eval_wins[0][:256], dtype=np.uint32)

    lib = _bind_engine_lib(eng_so)
    partial_path = BUILD_DIR / "partial_metrics.json"
    partial_acc: dict[str, Any] = {}

    def _flush_partial(stage: str, payload: dict[str, Any]) -> None:
        partial_acc["last_stage"] = stage
        partial_acc["elapsed_s"] = round(time.monotonic() - t_start, 2)
        partial_acc.update(payload)
        _atomic_write_text_nofollow(partial_path, canonical_json_bytes(partial_acc).decode("utf-8"))

    # ------------------------------------------------------------------
    # Phase A: Exact FP32 Form-B Parity (incl. cured B=2 pos=0..259) + Traps
    # ------------------------------------------------------------------
    h_p = lib.silqing_engine_create_v2(str(SLQI_PATH).encode("utf-8"), 16, 16, 0, 3)
    _require(bool(h_p), "ENG_PARITY_B16", "create_v2(16, 16, fp32) failed")
    try:
        lib.silqing_engine_set_b1_gpu_cold_prefetch(h_p, 1)
        lib.silqing_engine_reset_hyst2(h_p)
        out_b1 = np.zeros(UNPADDED_VOCAB, dtype=np.float32)
        _require(lib.silqing_engine_forward_tokens_b1(h_p, b1_seq_np.ctypes.data, len(b1_seq_np), 3, 0.0, out_b1.ctypes.data, None, None, None) == 0, "FWD_B1", "fail")
        b1_err = float(np.max(np.abs(out_b1 - ref_b1)))
        b1_cos = float(np.dot(out_b1, ref_b1) / (np.linalg.norm(out_b1) * np.linalg.norm(ref_b1) + 1e-12))
        b1_top1 = int(np.argmax(out_b1)) == int(np.argmax(ref_b1))

        lib.silqing_engine_reset_hyst2(h_p)
        out_b16 = np.zeros((16, UNPADDED_VOCAB), dtype=np.float32)
        _require(lib.silqing_engine_forward_step_batch(h_p, b16_tok_np.ctypes.data, 16, 0, 3, 0.0, out_b16.ctypes.data, None) == 0, "FWD_B16", "fail")
        b16_err = float(np.max(np.abs(out_b16 - ref_b16)))
        b16_coss = [float(np.dot(out_b16[i], ref_b16[i]) / (np.linalg.norm(out_b16[i]) * np.linalg.norm(ref_b16[i]) + 1e-12)) for i in range(16)]
        b16_hits = sum(int(np.argmax(out_b16[i])) == int(np.argmax(ref_b16[i])) for i in range(16))

        lib.silqing_engine_reset_hyst2(h_p)
        out_b16_seq8 = np.zeros((16, UNPADDED_VOCAB), dtype=np.float32)
        _require(lib.silqing_engine_forward_tokens_batch(h_p, b16_seq8_np.ctypes.data, 16, 8, 3, 0.0, out_b16_seq8.ctypes.data) == 0, "FWD_B16_S8", "fail")
        b16_s8_err = float(np.max(np.abs(out_b16_seq8 - ref_b16_seq8)))

        rt_ded = lib.silqing_engine_test_runtime_ded_iris(h_p, 1) == 0
        rt_iris = lib.silqing_engine_test_runtime_ded_iris(h_p, 2) == 0
        rt_avx = lib.silqing_engine_test_runtime_ded_iris(h_p, 3) == 0
        _require(rt_ded and rt_iris and rt_avx, "RT_TRAPS", f"{rt_ded}/{rt_iris}/{rt_avx}")
    finally:
        lib.silqing_engine_destroy(h_p)

    # Isolated B=2 (pos=0..259) split-KV parity check
    h_b2 = lib.silqing_engine_create_v2(str(SLQI_PATH).encode("utf-8"), 2, 264, 0, 3)
    _require(bool(h_b2), "ENG_PARITY_B2", "create_v2(2, 264, fp32) failed")
    try:
        lib.silqing_engine_reset_hyst2(h_b2)
        out_b2 = np.zeros((2, UNPADDED_VOCAB), dtype=np.float32)
        _require(lib.silqing_engine_forward_tokens_batch(h_b2, b2_seq260_np.ctypes.data, 2, 260, 3, 0.0, out_b2.ctypes.data) == 0, "FWD_B2", "fail")
        b2_err = float(np.max(np.abs(out_b2 - ref_b2_seq260)))
        b2_coss = [float(np.dot(out_b2[i], ref_b2_seq260[i]) / (np.linalg.norm(out_b2[i]) * np.linalg.norm(ref_b2_seq260[i]) + 1e-12)) for i in range(2)]
    finally:
        lib.silqing_engine_destroy(h_b2)

    parity = {
        "b16_cos_sim_min": float(min(b16_coss)),
        "b16_max_logit_err": b16_err,
        "b16_seq8_max_logit_err": b16_s8_err,
        "b16_top1_match_pct": 100.0 * float(b16_hits) / 16.0,
        "b16_top1_matches": int(b16_hits),
        "b1_cos_sim": b1_cos,
        "b1_max_logit_err": b1_err,
        "b1_top1_match": bool(b1_top1),
        "b2_seq260_cos_sim_min": float(min(b2_coss)),
        "b2_seq260_max_logit_err": b2_err,
        "runtime_ded_iris_traps": {"avx_cold_ded": rt_avx, "gpu_ded": rt_ded, "gpu_iris": rt_iris},
    }
    _flush_partial("parity_done", {"parity": parity})

    # ------------------------------------------------------------------
    # Phase B: Disjoint WT2_val Calibration (zero eval peeking!)
    # ------------------------------------------------------------------
    anc = prereg["immutable_anchors"]
    max_cal_vecs = 32768
    cal_k_buf = np.zeros((max_cal_vecs, HEAD_DIM), dtype=np.float32)
    cal_v_buf = np.zeros((max_cal_vecs, HEAD_DIM), dtype=np.float32)
    h_cal = lib.silqing_engine_create_v2(str(SLQI_PATH).encode("utf-8"), 1, 260, 1, 3)
    _require(bool(h_cal), "ENG_CAL", "create_v2 cal failed")
    try:
        lib.silqing_engine_reset_hyst2(h_cal)
        got_total = 0
        for win in wt2_cal_wins:
            rem = max_cal_vecs - got_total
            if rem < N_KV_HEADS:
                break
            arr = np.ascontiguousarray(win, dtype=np.uint32)
            ncol = ctypes.c_uint32(0)
            rc = lib.silqing_engine_collect_kv_cal_b1(
                h_cal, arr.ctypes.data, len(win), 3,
                cal_k_buf[got_total:].ctypes.data, cal_v_buf[got_total:].ctypes.data,
                rem, ctypes.byref(ncol),
            )
            _require(rc == 0, "CAL_COLLECT", f"rc={rc}")
            got_total += int(ncol.value)
    finally:
        lib.silqing_engine_destroy(h_cal)

    _require(got_total >= 4096, "CAL_FEW_VECS", f"got {got_total}")
    k_c3 = _fit_symmetric_lloyd_max(cal_k_buf[:got_total], 8, anc["lloyd_max_3b_init"], int(anc["lloyd_max_iters"]))
    v_c3 = _fit_symmetric_lloyd_max(cal_v_buf[:got_total], 8, anc["lloyd_max_3b_init"], int(anc["lloyd_max_iters"]))
    v_c2 = _fit_symmetric_lloyd_max(cal_v_buf[:got_total], 4, anc["lloyd_max_2b_init"], int(anc["lloyd_max_iters"]))
    cal_centroids = {"k_3b": k_c3, "v_2b": v_c2, "v_3b": v_c3}
    del cal_k_buf, cal_v_buf
    _flush_partial("cal_done", {"cal_vecs": got_total, "calibrated_centroids": cal_centroids})

    # ------------------------------------------------------------------
    # Phase C: Quality & Domain Anchors (FP32 vs 3bK/3bV vs 3bK/2bV, K=3)
    # ------------------------------------------------------------------
    def _eval_gsm_cd_arc(handle: Any, kv_label: str) -> tuple[float, float, float, int, int]:
        def _qa_nll(items: list[dict[str, str]]) -> float:
            tot_nll = 0.0
            tot_n = 0
            for it in items:
                p_ids = tok.encode(it["prompt"], add_special_tokens=False)
                a_ids = tok.encode(it["answer"], add_special_tokens=False)
                full = p_ids + a_ids
                if len(full) < 2 or len(full) > 512:
                    full = full[:512]
                arr = np.ascontiguousarray([full], dtype=np.uint32)
                s_nll = ctypes.c_double(0.0)
                n_sc = ctypes.c_uint64(0)
                lib.silqing_engine_reset_hyst2(handle)
                rc = lib.silqing_engine_eval_sequences_nll_batch(handle, arr.ctypes.data, 1, len(full), 3, ctypes.byref(s_nll), ctypes.byref(n_sc), None)
                _require(rc == 0, f"QA_NLL_{kv_label}", f"rc={rc}")
                tot_nll += float(s_nll.value)
                tot_n += int(n_sc.value)
            return tot_nll / max(1, tot_n)

        gsm_nll = _qa_nll(ds["gsm_hold"])
        cd_nll = _qa_nll(ds["cd_hold"])

        arc_hits = 0
        arc_tot = len(ds["arc_eval"])
        for row in ds["arc_eval"]:
            p_ids = tok.encode(f"Question: {row['question']}\nAnswer:", add_special_tokens=False)
            if not p_ids:
                p_ids = [EOS_TOKEN_ID]
            flat: list[int] = []
            offs: list[int] = [0]
            for ctxt in row["texts"]:
                c_ids = tok.encode(" " + str(ctxt), add_special_tokens=False)
                if not c_ids:
                    c_ids = [EOS_TOKEN_ID]
                flat.extend(c_ids)
                offs.append(len(flat))
            p_arr = np.ascontiguousarray(p_ids, dtype=np.uint32)
            f_arr = np.ascontiguousarray(flat, dtype=np.uint32)
            o_arr = np.ascontiguousarray(offs, dtype=np.uint32)
            out_nlls = np.zeros(len(row["texts"]), dtype=np.float64)
            rc = lib.silqing_engine_score_choices_prefix_b1(
                handle, p_arr.ctypes.data, len(p_ids), f_arr.ctypes.data, o_arr.ctypes.data,
                len(row["texts"]), 3, out_nlls.ctypes.data,
            )
            _require(rc == 0, f"ARC_SCORE_{kv_label}", f"rc={rc}")
            # Standard length-normalized choice accuracy (acc_norm)
            lens = np.array([max(1, offs[i + 1] - offs[i]) for i in range(len(row["texts"]))], dtype=np.float64)
            pred_idx = int(np.argmin(out_nlls / lens))
            if pred_idx == int(row["gold_idx"]):
                arc_hits += 1
        return gsm_nll, cd_nll, float(arc_hits) / float(arc_tot), arc_hits, arc_tot

    def _eval_passkey_batched(handle: Any, items: list[dict[str, Any]], label: str) -> tuple[float, int, int]:
        max_new = int(prereg["benchmarks"]["passkey_niah"]["max_new_tokens"])
        hits = 0
        by_len: dict[int, list[dict[str, Any]]] = {}
        for it in items:
            by_len.setdefault(int(it["context_len"]), []).append(it)
        for ctx_len, grp in sorted(by_len.items()):
            idx = 0
            while idx < len(grp):
                chunk = grp[idx : idx + 16]
                b_sz = len(chunk)
                p_mat = np.ascontiguousarray([c["prompt_ids"] for c in chunk], dtype=np.uint32)
                gen_out = np.zeros((b_sz, max_new), dtype=np.uint32)
                lib.silqing_engine_reset_hyst2(handle)
                rc = lib.silqing_engine_generate_greedy_batch(
                    handle, p_mat.ctypes.data, b_sz, ctx_len, max_new, 3, gen_out.ctypes.data
                )
                _require(rc == 0, f"PK_GEN_{label}", f"rc={rc} len={ctx_len} b={b_sz}")
                for bi, item in enumerate(chunk):
                    gen_txt = tok.decode(gen_out[bi].tolist(), skip_special_tokens=True)
                    if item["passkey"] in gen_txt:
                        hits += 1
                idx += b_sz
        tot = len(items)
        return float(hits) / float(max(1, tot)), hits, tot

    quality: dict[str, dict[str, Any]] = {}
    nvml_benchmarks: dict[str, dict[str, Any]] = {}

    def _run_nvml_arm(handle: Any, b: int, k: int, warm: int, steps: int, label: str) -> dict[str, Any]:
        jbuf = ctypes.create_string_buffer(8192)
        rc = lib.silqing_engine_bench_nvml(
            handle, b, k, 0.0, warm, steps, seed_toks.ctypes.data, len(seed_toks), jbuf, 8192
        )
        _require(rc == 0, f"NVML_ARM_{label}", f"rc={rc}")
        d = strict_json_loads(jbuf.value.decode("utf-8"))
        validate_nvml_arm(d, prereg, label)
        return d

    # Arm 0: FP32 Exact KV baseline (pos=1030 dist>=1024 parity, WT2 T=2048 B=2, GSM8K, Countdown, ARC-Easy, N=10 Passkey@1024)
    h_fp = lib.silqing_engine_create_v2(str(SLQI_PATH).encode("utf-8"), 2, 2048, 0, 3)
    _require(bool(h_fp), "ENG_FP32_2K", "create_v2(2, 2048, fp32) failed")
    try:
        lib.silqing_engine_set_b1_gpu_cold_prefetch(h_fp, 1)
        # B=1 (pos=0..1030, dist>=1024 rel_bias zero-mask) Form-B exact parity vs PyTorch Inkling2LoopForCausalLM (S232-M2)
        lib.silqing_engine_reset_hyst2(h_fp)
        out_b1_1031 = np.zeros(UNPADDED_VOCAB, dtype=np.float32)
        _require(
            lib.silqing_engine_forward_tokens_b1(
                h_fp, b1_seq1031_np.ctypes.data, len(b1_seq1031_np), 3, 0.0, out_b1_1031.ctypes.data, None, None, None
            ) == 0,
            "FWD_B1_1031",
            "fail",
        )
        parity["b1_seq1031_max_logit_err"] = float(np.max(np.abs(out_b1_1031 - ref_b1_seq1031)))
        parity["b1_seq1031_cos_sim"] = float(
            np.dot(out_b1_1031, ref_b1_seq1031)
            / (np.linalg.norm(out_b1_1031) * np.linalg.norm(ref_b1_seq1031) + 1e-12)
        )
        parity["b1_seq1031_top1_match"] = bool(int(np.argmax(out_b1_1031)) == int(np.argmax(ref_b1_seq1031)))

        wt2_sum = 0.0
        wt2_cnt = 0
        for ci in range(0, len(wt2_eval_wins), 2):
            batch_w = np.ascontiguousarray(wt2_eval_wins[ci : ci + 2], dtype=np.uint32)
            sn = ctypes.c_double(0.0)
            nc = ctypes.c_uint64(0)
            lib.silqing_engine_reset_hyst2(h_fp)
            rc = lib.silqing_engine_eval_sequences_nll_batch(h_fp, batch_w.ctypes.data, len(batch_w), 2048, 3, ctypes.byref(sn), ctypes.byref(nc), None)
            _require(rc == 0, "FP32_WT2", f"rc={rc}")
            wt2_sum += float(sn.value)
            wt2_cnt += int(nc.value)
        fp_wt2_nll = wt2_sum / float(wt2_cnt)
        fp_gsm, fp_cd, fp_arc, fp_arc_h, fp_arc_t = _eval_gsm_cd_arc(h_fp, "fp32")
        # 10-item L=1024 Passkey sanity on FP32 (2 items per depth, B=2)
        pk_1024_sub = [it for it in pk_items if it["context_len"] == 1024 and it["rep"] < 2]
        pk_fp_hits = 0
        max_new = int(prereg["benchmarks"]["passkey_niah"]["max_new_tokens"])
        for ci in range(0, len(pk_1024_sub), 2):
            sub = pk_1024_sub[ci : ci + 2]
            pm = np.ascontiguousarray([s["prompt_ids"] for s in sub], dtype=np.uint32)
            go = np.zeros((len(sub), max_new), dtype=np.uint32)
            lib.silqing_engine_reset_hyst2(h_fp)
            rc = lib.silqing_engine_generate_greedy_batch(h_fp, pm.ctypes.data, len(sub), 1024, max_new, 3, go.ctypes.data)
            _require(rc == 0, "FP32_PK", f"rc={rc}")
            for bi, s in enumerate(sub):
                if s["passkey"] in tok.decode(go[bi].tolist(), skip_special_tokens=True):
                    pk_fp_hits += 1
        quality["fp32_kv"] = {
            "arc_easy_acc": fp_arc, "arc_easy_hits": fp_arc_h, "arc_easy_total": fp_arc_t,
            "countdown_k3_nll": fp_cd, "gsm8k_k3_nll": fp_gsm,
            "passkey_niah_acc": float(pk_fp_hits) / float(len(pk_1024_sub)),
            "passkey_niah_hits": pk_fp_hits, "passkey_niah_total": len(pk_1024_sub),
            "wt2_k3_t2048_nll": fp_wt2_nll, "wt2_k3_t2048_ppl": math.exp(fp_wt2_nll),
        }
    finally:
        lib.silqing_engine_destroy(h_fp)
    _flush_partial("fp32_quality_done", {"parity": parity, "quality_fp32": quality["fp32_kv"]})

    # FP32 NVML reference with IDENTICAL matched (b_max, t_max_per_b) horizon as quantized arm (S232-M1!)
    nv_cfg = prereg["benchmarks"]["nvml_throughput"]
    nv_b_max = int(nv_cfg["b_max"])
    nv_t_max = int(nv_cfg["t_max_per_b"])
    h_fp_nv = lib.silqing_engine_create_v2(str(SLQI_PATH).encode("utf-8"), nv_b_max, nv_t_max, 0, 3)
    _require(bool(h_fp_nv), "ENG_FP32_NVML", f"create_v2({nv_b_max}, {nv_t_max}, fp32) failed")
    try:
        lib.silqing_engine_set_b1_gpu_cold_prefetch(h_fp_nv, 1)
        nvml_benchmarks["b1_k3_fp32_kv"] = _run_nvml_arm(h_fp_nv, 1, 3, int(nv_cfg["b1_k3_warmup"]), int(nv_cfg["b1_k3_steps"]), "b1_k3_fp32")
        nvml_benchmarks["b16_k3_fp32_kv"] = _run_nvml_arm(h_fp_nv, 16, 3, int(nv_cfg["b16_k3_warmup"]), int(nv_cfg["b16_k3_steps"]), "b16_k3_fp32")
    finally:
        lib.silqing_engine_destroy(h_fp_nv)
    _flush_partial("fp32_nvml_done", {"b1_k3_fp32": nvml_benchmarks["b1_k3_fp32_kv"]["tok_per_s"], "b16_k3_fp32": nvml_benchmarks["b16_k3_fp32_kv"]["tok_per_s"]})

    # Arms 1 & 2: Full-128D H_8 x Had.16.3 (3bK/3bV [kv_mode=2] and 3bK/2bV [kv_mode=1])
    k_c3_np = np.ascontiguousarray(k_c3, dtype=np.float32)
    v_c3_np = np.ascontiguousarray(v_c3, dtype=np.float32)
    v_c2_np = np.ascontiguousarray(v_c2 + [0.0, 0.0, 0.0, 0.0], dtype=np.float32)

    for arm_name, kv_mode_id, vc_np in (
        ("had163_3b3b", 2, v_c3_np),
        ("had163_3b2b", 1, v_c2_np),
    ):
        # Single B=16, T=2064 engine runs WT2 (B=4), Passkey N=40 (B=16+4), GSM8K, Countdown, ARC-Easy!
        h_q = lib.silqing_engine_create_v2(str(SLQI_PATH).encode("utf-8"), 16, 2064, kv_mode_id, 3)
        _require(bool(h_q), f"ENG_{arm_name}", f"create_v2(16, 2064, {kv_mode_id}) failed")
        try:
            lib.silqing_engine_set_b1_gpu_cold_prefetch(h_q, 1)
            _require(lib.silqing_engine_set_kv_centroids(h_q, k_c3_np.ctypes.data, vc_np.ctypes.data) == 0, f"SET_CENT_{arm_name}", "fail")

            # WT2 K=3 T=2048 (4 windows at B=4!)
            wt2_mat = np.ascontiguousarray(wt2_eval_wins, dtype=np.uint32)
            sn = ctypes.c_double(0.0)
            nc = ctypes.c_uint64(0)
            lib.silqing_engine_reset_hyst2(h_q)
            rc = lib.silqing_engine_eval_sequences_nll_batch(h_q, wt2_mat.ctypes.data, 4, 2048, 3, ctypes.byref(sn), ctypes.byref(nc), None)
            _require(rc == 0, f"WT2_{arm_name}", f"rc={rc}")
            wt2_nll = float(sn.value) / float(nc.value)

            # Passkey Needle N=40 (20@1024 + 20@2048, 5 depths)
            pk_acc, pk_hits, pk_tot = _eval_passkey_batched(h_q, pk_items, arm_name)

            # GSM8K, Countdown, ARC-Easy N=64
            gsm_nll, cd_nll, arc_acc, arc_h, arc_t = _eval_gsm_cd_arc(h_q, arm_name)

            quality[arm_name] = {
                "arc_easy_acc": arc_acc, "arc_easy_hits": arc_h, "arc_easy_total": arc_t,
                "countdown_k3_nll": cd_nll, "gsm8k_k3_nll": gsm_nll,
                "passkey_niah_acc": pk_acc, "passkey_niah_hits": pk_hits, "passkey_niah_total": pk_tot,
                "wt2_k3_t2048_nll": wt2_nll, "wt2_k3_t2048_ppl": math.exp(wt2_nll),
            }
        finally:
            lib.silqing_engine_destroy(h_q)
        _flush_partial(f"{arm_name}_quality_done", {arm_name: quality[arm_name]})

    # Choose default quantized KV arm cleanly based on quality (prefer 3bK/2bV if both pass KG-SQ3-1, else 3bK/3bV!)
    g1 = prereg["kill_gates"]["KG-SQ3-1"]
    def _passes_q1(a: dict[str, Any]) -> bool:
        return (
            (float(a["wt2_k3_t2048_nll"]) - quality["fp32_kv"]["wt2_k3_t2048_nll"]) <= float(g1["wt2_k3_t2048_nll_delta_vs_fp32_le"])
            and float(a["passkey_niah_acc"]) >= float(g1["passkey_niah_acc_ge"])
            and (float(a["gsm8k_k3_nll"]) - quality["fp32_kv"]["gsm8k_k3_nll"]) <= float(g1["gsm8k_k3_nll_delta_vs_fp32_le"])
            and (float(a["countdown_k3_nll"]) - quality["fp32_kv"]["countdown_k3_nll"]) <= float(g1["countdown_k3_nll_delta_vs_fp32_le"])
        )

    if _passes_q1(quality["had163_3b2b"]):
        default_arm_name, default_kv_mode, default_vc = "had163_3b2b", 1, v_c2_np
    else:
        default_arm_name, default_kv_mode, default_vc = "had163_3b3b", 2, v_c3_np

    # ------------------------------------------------------------------
    # Phase D: T=32,768 Static Arena Fit + pos=32767 Exercise + NVML Benches
    # ------------------------------------------------------------------
    t32k_live: dict[str, dict[str, Any]] = {}
    for arm_name, kv_mode_id, vc_np in (("had163_3b2b", 1, v_c2_np), ("had163_3b3b", 2, v_c3_np)):
        h32 = lib.silqing_engine_create_v2(str(SLQI_PATH).encode("utf-8"), 1, 32768, kv_mode_id, 3)
        _require(bool(h32), f"ENG_32K_{arm_name}", f"T=32K create failed for {arm_name}")
        try:
            _require(lib.silqing_engine_set_kv_centroids(h32, k_c3_np.ctypes.data, vc_np.ctypes.data) == 0, f"CENT_32K_{arm_name}", "fail")
            om = ctypes.c_uint32(0)
            oslots = ctypes.c_uint32(0)
            okvb = ctypes.c_uint64(0)
            ovram = ctypes.c_uint64(0)
            ohot = ctypes.c_uint32(0)
            _require(lib.silqing_engine_get_kv_info(h32, ctypes.byref(om), ctypes.byref(oslots), ctypes.byref(okvb), ctypes.byref(ovram), ctypes.byref(ohot)) == 0, "KV_INFO_32K", "fail")
            tok1 = np.array([100], dtype=np.uint32)
            # Exercise pos=0, pos=32767, and confirm pos=32768 fails closed!
            ok0 = lib.silqing_engine_forward_step_batch(h32, tok1.ctypes.data, 1, 0, 3, 0.0, None, None) == 0
            ok_last = lib.silqing_engine_forward_step_batch(h32, tok1.ctypes.data, 1, 32767, 3, 0.0, None, None) == 0
            rej_oob = lib.silqing_engine_forward_step_batch(h32, tok1.ctypes.data, 1, 32768, 3, 0.0, None, None) != 0
            t32k_live[arm_name] = {
                "fits_vram_cap": int(ovram.value) <= int(prereg["kill_gates"]["KG-SQ3-3"]["vram_cap_bytes"]),
                "hot_slots_active": int(ohot.value),
                "kv_alloc_bytes": int(okvb.value),
                "pos_32767_step_ok": bool(ok0 and ok_last),
                "pos_32768_rejected": bool(rej_oob),
                "vram_used_bytes": int(ovram.value),
            }
        finally:
            lib.silqing_engine_destroy(h32)
    _flush_partial("t32k_done", {"t32k_arena_live": t32k_live})

    # Live 100 Hz NVML Throughput Benchmarks on Default Quantized KV Arm with IDENTICAL matched (b_max, t_max_per_b) horizon (S232-M1!)
    h_nv = lib.silqing_engine_create_v2(str(SLQI_PATH).encode("utf-8"), nv_b_max, nv_t_max, default_kv_mode, 3)
    _require(bool(h_nv), "ENG_DEFAULT_NVML", f"create_v2({nv_b_max}, {nv_t_max}, {default_kv_mode}) failed")
    try:
        lib.silqing_engine_set_b1_gpu_cold_prefetch(h_nv, 1)
        _require(lib.silqing_engine_set_kv_centroids(h_nv, k_c3_np.ctypes.data, default_vc.ctypes.data) == 0, "CENT_NVML", "fail")
        nvml_benchmarks["b1_k3_default_kv"] = _run_nvml_arm(h_nv, 1, 3, int(nv_cfg["b1_k3_warmup"]), int(nv_cfg["b1_k3_steps"]), "b1_k3_default")
        nvml_benchmarks["b1_k1_default_kv"] = _run_nvml_arm(h_nv, 1, 1, int(nv_cfg["b1_k1_warmup"]), int(nv_cfg["b1_k1_steps"]), "b1_k1_default")
        nvml_benchmarks["b16_k3_default_kv"] = _run_nvml_arm(h_nv, 16, 3, int(nv_cfg["b16_k3_warmup"]), int(nv_cfg["b16_k3_steps"]), "b16_k3_default")
    finally:
        lib.silqing_engine_destroy(h_nv)

    gc.collect()
    worker_out = {
        "calibrated_centroids": cal_centroids,
        "nvml_benchmarks": nvml_benchmarks,
        "parity": parity,
        "post_teardown_alloc_bytes": 0,
        "quality": quality,
        "selected_default_kv_arm": default_arm_name,
        "t32k_arena_live": t32k_live,
        "worker_elapsed_s": round(time.monotonic() - t_start, 2),
    }
    _atomic_write_text_nofollow(BUILD_DIR / "s232_gpu_eval.json", canonical_json_bytes(worker_out).decode("utf-8"))
    return {"mode": "gpu-eval-worker", "status": "PASS", "elapsed_s": worker_out["worker_elapsed_s"]}


def _run_live_gpu_flow(prereg: dict[str, Any]) -> dict[str, Any]:
    t_start = time.monotonic()
    hygiene = scan_track_hygiene(TRACK_DIR, strict_manifest=False)
    r5_cnt = run_r5_must_fail_probes(prereg)
    eq_h = prove_h8_had163_exact_q(int(prereg["immutable_anchors"]["d_seed_base"]), int(prereg["immutable_anchors"]["s_seed_base"]))
    eq_kv = prove_kv_bpw_and_arena_exact_q()

    bench_bin, _, compile_info, s216_info = build_and_audit_binaries()
    slqi_sha, slqi_bytes = _sha256_regular_nofollow(SLQI_PATH)
    _require(slqi_sha == EXPECTED_SLQI_SHA256 and slqi_bytes == EXPECTED_SLQI_BYTES, "SLQI_VERIFY", "slqi mismatch")

    # 1. Live sm_86 GPU selftest (isolated child process)
    r_gpu_st = subprocess.run([str(bench_bin), "--selftest-gpu"], capture_output=True, text=True, check=False)
    _require(r_gpu_st.returncode == 0, "GPU_SELFTEST_FAIL", r_gpu_st.stdout + r_gpu_st.stderr)
    gpu_st = strict_json_loads(r_gpu_st.stdout.strip().splitlines()[-1])
    _require(gpu_st.get("status") == "PASS", "GPU_SELFTEST_STATUS", str(gpu_st))

    # 2. Isolated PyTorch FP32 reference subprocess (B=1, B=16, B=16 seq8, B=2 seq260)
    r_ref = subprocess.run(
        [sys.executable, "-I", "-B", str(Path(__file__).resolve()), "--stage-ref"],
        capture_output=True, text=True, check=False,
    )
    _require(r_ref.returncode == 0, "STAGE_REF_FAIL", (r_ref.stdout + "\n" + r_ref.stderr)[-1200:])
    _require(_check_nvidia_smi_mib() < 50, "IDLE_AFTER_REF", "GPU not idle after stage-ref")

    # 3. Isolated C++/CUDA bare-metal evaluation worker (Phases A-D)
    r_eval = subprocess.run(
        [sys.executable, "-I", "-B", str(Path(__file__).resolve()), "--gpu-eval-worker"],
        capture_output=True, text=True, check=False,
    )
    _require(r_eval.returncode == 0, "GPU_EVAL_FAIL", (r_eval.stdout + "\n" + r_eval.stderr)[-1500:])
    post_smi = _check_nvidia_smi_mib()
    _require(0 <= post_smi < 50, "POST_EXIT_SMI_HIGH", f"nvidia-smi={post_smi} MiB after worker exit")

    ev = strict_json_loads(_read_regular_bytes_nofollow(BUILD_DIR / "s232_gpu_eval.json", max_bytes=MAX_JSON_BYTES))
    verdict: dict[str, Any] = {
        "arch_sha256": EXPECTED_ARCH_SHA256,
        "backprop_bytes": 0,
        "benchmark_table_bound": True,
        "calibrated_centroids": ev["calibrated_centroids"],
        "compile": compile_info,
        "energy_disclaimer": ENERGY_DISCLAIMER,
        "energy_power_status": ENERGY_CONTROL_TAG,
        "exact_q_proofs": {"h8_had163": eq_h, "kv_arena": eq_kv},
        "experiment": "EXP-S232-SILQING-2-0",
        "gpu_selftest": gpu_st,
        "hygiene": {
            "elf_count": hygiene["elf_count"],
            "home_leaks": hygiene["home_leaks"],
            "pycache_count": hygiene["pycache_count"],
            "weights_count": hygiene["weights_count"],
        },
        "nvml_benchmarks": ev["nvml_benchmarks"],
        "pack_reuse": {
            "pack_seconds": 0.0,
            "slqi_bytes": EXPECTED_SLQI_BYTES,
            "slqi_path": "$HOME/hf-releases/staging-silqing-1.0/inkling2_formb.slqi",
            "slqi_sha256": EXPECTED_SLQI_SHA256,
        },
        "parity": ev["parity"],
        "post_exit_nvidia_smi_mib": post_smi,
        "post_teardown_alloc_bytes": int(ev["post_teardown_alloc_bytes"]),
        "prereg_sha256": EXPECTED_PREREG_SHA256,
        "quality": ev["quality"],
        "r5_probes_blocked": r5_cnt,
        "s216_avx_audit": s216_info,
        "schema": "aletheia.verdict.w28.s232_silqing_v2.v1",
        "selected_default_kv_arm": ev["selected_default_kv_arm"],
        "t32k_arena_live": ev["t32k_arena_live"],
        "track": "TRACK-S232",
    }
    verdict["kill_gates"] = rederive_kill_gates(verdict, prereg)
    report_md = render_stage1_report(verdict)

    # Flush verdict & report BEFORE exit, then verify offline consistency
    _atomic_write_text_nofollow(VERDICT_PATH, canonical_json_bytes(verdict).decode("utf-8"))
    _atomic_write_text_nofollow(REPORT_PATH, report_md)
    chk = verify_verdict_and_report_bundle(verdict, report_md, prereg)
    return {
        "mode": "run-live-gpu",
        "status": "PASS",
        "elapsed_s": round(time.monotonic() - t_start, 2),
        "default_kv_arm": ev["selected_default_kv_arm"],
        "post_exit_nvidia_smi_mib": post_smi,
        "verdict_check": chk,
    }


def _cpu_selftest_flow(prereg: dict[str, Any]) -> dict[str, Any]:
    hyg = scan_track_hygiene(TRACK_DIR, strict_manifest=False)
    eq_h = prove_h8_had163_exact_q(int(prereg["immutable_anchors"]["d_seed_base"]), int(prereg["immutable_anchors"]["s_seed_base"]))
    eq_kv = prove_kv_bpw_and_arena_exact_q()
    r5_cnt = run_r5_must_fail_probes(prereg)
    _, _, comp, s216 = build_and_audit_binaries()
    return {
        "compile": comp,
        "exact_q_proofs": {"h8_had163": eq_h, "kv_arena": eq_kv},
        "hygiene": hyg,
        "mode": "cpu-selftest",
        "r5_probes_blocked": r5_cnt,
        "s216_avx_audit": s216,
        "status": "PASS",
    }


def _check_flow(prereg: dict[str, Any]) -> dict[str, Any]:
    hyg = scan_track_hygiene(TRACK_DIR, strict_manifest=True)
    r5_cnt = run_r5_must_fail_probes(prereg)
    verdict = strict_json_loads(_read_regular_bytes_nofollow(VERDICT_PATH, max_bytes=MAX_JSON_BYTES))
    report_md = _read_regular_bytes_nofollow(REPORT_PATH, max_bytes=MAX_JSON_BYTES).decode("utf-8")
    chk = verify_verdict_and_report_bundle(verdict, report_md, prereg)
    _require(int(verdict["r5_probes_blocked"]) == r5_cnt, "R5_COUNT_SYNC", f"verdict={verdict['r5_probes_blocked']} != live={r5_cnt}")
    return {
        "hygiene_scanned_count": len(hyg["scanned_files"]),
        "in_script_all_pass": chk["in_script_all_pass"],
        "mode": "check",
        "overall_status": chk["overall_status"],
        "prereg_sha256": EXPECTED_PREREG_SHA256,
        "r5_probes_blocked": r5_cnt,
        "status": "PASS",
        "verdict_payload_sha256": chk["verdict_payload_sha256"],
    }


def _check_staging_flow(prereg: dict[str, Any]) -> dict[str, Any]:
    chk = _check_flow(prereg)
    verdict = strict_json_loads(_read_regular_bytes_nofollow(VERDICT_PATH, max_bytes=MAX_JSON_BYTES))
    stg = verify_staging_bundle(STAGING_V2_DIR, verdict, prereg, verify_weights_hash=False)
    return {
        "check": chk,
        "mode": "check-staging",
        "staging_files_verified": stg["staging_files_verified"],
        "status": "PASS",
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Track S232 (Silqing-2.0) Verification Harness")
    grp = ap.add_mutually_exclusive_group(required=True)
    grp.add_argument("--cpu-selftest", action="store_true")
    grp.add_argument("--torch-selftest", action="store_true")
    grp.add_argument("--stage-ref", action="store_true")
    grp.add_argument("--gpu-eval-worker", action="store_true")
    grp.add_argument("--run-live-gpu", action="store_true")
    grp.add_argument("--check", action="store_true")
    grp.add_argument("--check-staging", action="store_true")
    args = ap.parse_args()

    prereg = load_and_verify_prereg(TRACK_DIR)
    if args.cpu_selftest:
        res = _cpu_selftest_flow(prereg)
    elif args.torch_selftest:
        res = _run_torch_selftest(prereg)
    elif args.stage_ref:
        res = _stage_ref_flow(prereg)
    elif args.gpu_eval_worker:
        res = _gpu_eval_worker_flow(prereg)
    elif args.run_live_gpu:
        res = _run_live_gpu_flow(prereg)
    elif args.check_staging:
        res = _check_staging_flow(prereg)
    else:
        res = _check_flow(prereg)

    sys.stdout.write(json.dumps(res, sort_keys=True, allow_nan=False) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
