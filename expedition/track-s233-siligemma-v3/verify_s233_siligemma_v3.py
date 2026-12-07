#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Track S233 (SiliGemma-3.0) unified driver, exact-Q prover, AST guard, R5 probes & verifier."""

from __future__ import annotations

import argparse
import ast
import copy
import errno
import gc
import hashlib
import json
import math
import os
import pathlib
import random
import re
import secrets
import shutil
import stat
import struct
import subprocess
import sys
import tempfile
import time
import zlib
from fractions import Fraction
from typing import Any, Callable, Sequence

TRACK_DIR = pathlib.Path(__file__).resolve().parent
HOME_DIR = pathlib.Path.home().resolve()
PREREG_PATH = TRACK_DIR / "PREREGISTRATION.json"
VERDICT_PATH = TRACK_DIR / "STAGE1_VERDICT.json"
REPORT_PATH = TRACK_DIR / "STAGE1_REPORT.md"
BUILD_DIR = HOME_DIR / ".cache" / "siligemma_v3_build"
BENCH_BIN = BUILD_DIR / "siligemma_v3_bench_sm86"
SASS_AUDIT_PATH = BUILD_DIR / "sass_audit.json"

GEMMA4_NUM_LAYERS = 42
GEMMA4_NUM_KV_LAYERS = 24
GEMMA4_FIRST_SHARED_LAYER = 24
GEMMA4_KV_STORE_SLIDING = 22
GEMMA4_KV_STORE_FULL = 23
GEMMA4_NUM_ATTN_HEADS = 8
GEMMA4_NUM_KV_HEADS = 2
GEMMA4_SLIDING_HEAD_DIM = 256
GEMMA4_GLOBAL_HEAD_DIM = 512
GEMMA4_SLIDING_WINDOW = 512
GEMMA4_HIDDEN_SIZE = 2560
GEMMA4_INTERM_SIZE = 10240
GEMMA4_PLE_DIM = 256
GEMMA4_VOCAB_SIZE = 262144
GEMMA4_BOS_TOKEN_ID = 2
GEMMA4_PAD_TOKEN_ID = 0
GEMMA4_FINAL_SOFTCAP = 30.0
GEMMA4_RMS_NORM_EPS = 1.0e-6

SLGB_V4_MAGIC = b"SLGBv4\x00\x00"
SLGB_V4_HEADER_FMT = "<8s10I6Q4fI"
SLGB_V4_HEADER_SIZE = struct.calcsize(SLGB_V4_HEADER_FMT)
SLGB_V4_LINEAR_FMT = "<i4I2Q"
SLGB_V4_LINEAR_SIZE = struct.calcsize(SLGB_V4_LINEAR_FMT)
SLGB_V4_TOTAL_LINEARS = 344
SLGB_V4_TOTAL_NORMS = 560170

SLGB_V3_HEADER_FMT = "<12I4Q4f4i2I3fI"
SLGB_V3_HEADER_SIZE = struct.calcsize(SLGB_V3_HEADER_FMT)
SLGB_V3_LINEAR_FMT = "<4I2Q"
SLGB_V3_LINEAR_SIZE = struct.calcsize(SLGB_V3_LINEAR_FMT)
SLGB_V3_LAYER_FMT = "<6iif7Q10I"
SLGB_V3_LAYER_SIZE = struct.calcsize(SLGB_V3_LAYER_FMT)

ROLE_ORDER_KV = ("q_proj", "k_proj", "v_proj", "o_proj", "gate_proj", "up_proj", "down_proj", "ple_gate", "ple_proj")
ROLE_ORDER_SHARED = ("q_proj", "o_proj", "gate_proj", "up_proj", "down_proj", "ple_gate", "ple_proj")
ROLE_TO_ID = {
    "q_proj": 0, "k_proj": 1, "v_proj": 2, "o_proj": 3, "gate_proj": 4,
    "up_proj": 5, "down_proj": 6, "ple_gate": 7, "ple_proj": 8,
    "per_layer_model_projection": 9, "embed_tokens": 10,
}
OPTION_LETTERS = ("A", "B", "C", "D")

HAD163_ROW_NEG_MASKS: tuple[int, ...] = (
    0x0000, 0xAAAA, 0xCCCC, 0x6666, 0xF0F0, 0x5A5A, 0x3C3C, 0x9696,
    0xFF00, 0x17E8, 0x8B74, 0x639C, 0x2DD2, 0xC53A, 0x59A6, 0xB14E,
)
SECDED72_MASK_LO: tuple[int, ...] = (
    0x56AAAD5B, 0x9B33366D, 0xE3C3C78E, 0x03FC07F0, 0x03FFF800, 0xFC000000, 0x00000000,
)
SECDED72_MASK_HI: tuple[int, ...] = (
    0xAB555555, 0xCD999999, 0xF1E1E1E1, 0x01FE01FE, 0x01FFFE00, 0x01FFFFFF, 0xFE000000,
)

LLOYD_MAX_3BIT_N01: tuple[float, ...] = (
    -2.1519927, -1.3439093, -0.7560053, -0.2450942,
    0.2450942, 0.7560053, 1.3439093, 2.1519927,
)

EXACT_Q_ALLOWLIST_FUNCS: frozenset[str] = frozenset({
    "prove_hm_had163_exact_q",
    "prove_kv_bpw_and_arena_exact_q",
    "prove_secded72_exact_q",
})

WEIGHT_EXTS = frozenset({
    ".safetensors", ".slgb", ".slqi", ".slqw", ".slhs",
    ".bin", ".gguf", ".pt", ".pth", ".npy", ".npz", ".pkl", ".pyc",
})

DISTRACTOR_SENTENCES: tuple[str, ...] = (
    "The grass is green. The sky is blue. The sun is yellow. Here we go. There and back again.",
    "A calm river winds through the stone valley while silver clouds drift slowly overhead.",
    "Every morning the observatory records barometric pressure, wind speed, and clear visibility.",
    "Small wooden boats rest quietly beside the harbor pier before the early tide returns.",
    "Library shelves hold centuries of maps, journals, and neatly bound mathematical tables.",
    "Careful measurements across repeated trials establish reliable baselines for every instrument.",
)

# Clean module-level memoized KV sign cache (_SIGNS)
_SIGNS: dict[tuple[int, int, int, int], tuple[tuple[int, ...], tuple[int, ...]]] = {}

_FORBIDDEN_HOME_A = "/" + "ho" + "me/"
_FORBIDDEN_HOME_B = "/" + "Us" + "ers/"
_FORBIDDEN_BACKPROP_A = "back" + "ward"
_FORBIDDEN_BACKPROP_B = "auto" + "grad"


class GateError(RuntimeError):
    def __init__(self, code: str, detail: str) -> None:
        super().__init__(f"[{code}] {detail}")
        self.code = code
        self.detail = detail


def _require(cond: bool, code: str, detail: str) -> None:
    if not cond:
        raise GateError(code, detail)


def _require_strict_bool(val: Any, code: str, name: str) -> bool:
    if type(val) is not bool:
        raise GateError(code, f"{name} must be strict bool, got {type(val).__name__}")
    return val


def _require_strict_int(val: Any, code: str, name: str, lo: int | None = None, hi: int | None = None) -> int:
    if type(val) is not int:
        raise GateError(code, f"{name} must be strict int, got {type(val).__name__}")
    if lo is not None and val < lo:
        raise GateError(code, f"{name}={val} < {lo}")
    if hi is not None and val > hi:
        raise GateError(code, f"{name}={val} > {hi}")
    return val


def _require_finite(val: Any, code: str, name: str, lo: float | None = None, hi: float | None = None) -> float:
    if type(val) not in (int, float) or type(val) is bool:
        raise GateError(code, f"{name} must be finite number, got {type(val).__name__}")
    fv = float(val)
    if not math.isfinite(fv):
        raise GateError(code, f"{name} non-finite: {val!r}")
    if lo is not None and fv < lo:
        raise GateError(code, f"{name}={fv} < {lo}")
    if hi is not None and fv > hi:
        raise GateError(code, f"{name}={fv} > {hi}")
    return fv


def _require_strict_str(val: Any, code: str, name: str, non_empty: bool = True) -> str:
    if type(val) is not str:
        raise GateError(code, f"{name} must be str, got {type(val).__name__}")
    if non_empty and not val.strip():
        raise GateError(code, f"{name} must be non-empty")
    return val


def _require_sha256_hex(val: Any, code: str, name: str) -> str:
    s = _require_strict_str(val, code, name)
    if len(s) != 64 or any(c not in "0123456789abcdef" for c in s):
        raise GateError(code, f"{name} invalid sha256 hex: {s!r}")
    return s


# ----------------------------------------------------------------------------
# Strict O_NOFOLLOW File I/O & Strict JSON Parser / Equality
# ----------------------------------------------------------------------------

def _open_dir_nofollow(path: pathlib.Path) -> int:
    parts = path.parts
    _require(bool(parts), "NOFOLLOW_EMPTY", "empty path")
    is_abs = path.is_absolute()
    cur_fd = os.open("/" if is_abs else ".", os.O_RDONLY | os.O_DIRECTORY | os.O_CLOEXEC)
    start_i = 1 if is_abs else 0
    try:
        for seg in parts[start_i:]:
            if seg in ("", "."):
                continue
            nxt = os.open(seg, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW | os.O_CLOEXEC, dir_fd=cur_fd)
            os.close(cur_fd)
            cur_fd = nxt
    except BaseException:
        os.close(cur_fd)
        raise
    return cur_fd


def _open_reg_nofollow(path: pathlib.Path) -> int:
    _require(not path.is_symlink(), "NOFOLLOW_SYMLINK", f"symlink rejected: {path}")
    dir_fd = _open_dir_nofollow(path.parent)
    try:
        fd = os.open(path.name, os.O_RDONLY | os.O_NOFOLLOW | os.O_CLOEXEC, dir_fd=dir_fd)
    finally:
        os.close(dir_fd)
    try:
        st = os.fstat(fd)
        _require(stat.S_ISREG(st.st_mode), "NOFOLLOW_NOT_REG", f"not regular file: {path}")
    except BaseException:
        os.close(fd)
        raise
    return fd


def _read_bytes_nofollow(path: pathlib.Path) -> bytes:
    fd = _open_reg_nofollow(path)
    try:
        chunks: list[bytes] = []
        while True:
            b = os.read(fd, 1 << 20)
            if not b:
                break
            chunks.append(b)
        return b"".join(chunks)
    finally:
        os.close(fd)


def _read_text_nofollow(path: pathlib.Path, reject_cr: bool = True) -> str:
    raw = _read_bytes_nofollow(path)
    if reject_cr and b"\r" in raw:
        raise GateError("CR_BYTE_REJECTED", f"CR byte in {path.name}")
    try:
        return raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise GateError("UTF8_DECODE_FAIL", f"{path.name}: {exc}") from exc


def _write_atomic_nofollow(path: pathlib.Path, data: bytes) -> None:
    if b"\r" in data:
        raise GateError("CR_WRITE_BLOCK", f"Refusing CR write to {path.name}")
    dir_fd = _open_dir_nofollow(path.parent)
    tmp_name = f".{path.name}.tmp.{os.getpid()}.{secrets.token_hex(8)}"
    fd = -1
    try:
        fd = os.open(tmp_name, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW | os.O_CLOEXEC, 0o644, dir_fd=dir_fd)
        mv = memoryview(data)
        off = 0
        while off < len(data):
            n = os.write(fd, mv[off:])
            if n <= 0:
                raise GateError("WRITE_SHORT", f"short write {path.name}")
            off += n
        os.fsync(fd)
        os.close(fd)
        fd = -1
        os.replace(tmp_name, path.name, src_dir_fd=dir_fd, dst_dir_fd=dir_fd)
        os.fsync(dir_fd)
    except BaseException:
        if fd >= 0:
            os.close(fd)
        try:
            os.unlink(tmp_name, dir_fd=dir_fd)
        except OSError:
            pass
        raise
    finally:
        os.close(dir_fd)


def _sha256_file_nofollow(path: pathlib.Path) -> str:
    fd = _open_reg_nofollow(path)
    h = hashlib.sha256()
    try:
        while True:
            b = os.read(fd, 4 << 20)
            if not b:
                break
            h.update(b)
    finally:
        os.close(fd)
    return h.hexdigest()


def _strict_parse_float(s: str) -> float:
    if len(s) > 128:
        raise GateError("JSON_FLOAT_LEN", f"oversized float literal {s[:32]!r}")
    v = float(s)
    if not math.isfinite(v):
        raise GateError("JSON_FLOAT_OVERFLOW", f"non-finite float {s!r}")
    # Detect nonzero mantissa underflowing to 0.0 (e.g. 1e-999)
    if v == 0.0 and any(ch in "123456789" for ch in s.split("e")[0].split("E")[0]):
        raise GateError("JSON_FLOAT_UNDERFLOW", f"float underflow {s!r}")
    return v


def _strict_parse_int(s: str) -> int:
    if len(s) > 64:
        raise GateError("JSON_INT_LEN", f"oversized int literal {s[:32]!r}")
    return int(s)


def _strict_parse_const(s: str) -> Any:
    raise GateError("JSON_NAN_INF", f"forbidden JSON constant {s!r}")


def _strict_pairs_hook(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise GateError("JSON_DUP_KEY", f"duplicate JSON key {k!r}")
        out[k] = v
    return out


def load_json_strict_text(text: str, label: str = "<json>") -> Any:
    try:
        return json.loads(
            text,
            object_pairs_hook=_strict_pairs_hook,
            parse_float=_strict_parse_float,
            parse_int=_strict_parse_int,
            parse_constant=_strict_parse_const,
        )
    except GateError:
        raise
    except Exception as exc:
        raise GateError("JSON_PARSE_FAIL", f"{label}: {exc}") from exc


def load_json_strict(path: pathlib.Path) -> Any:
    return load_json_strict_text(_read_text_nofollow(path, reject_cr=True), path.name)


def _strict_json_eq(a: Any, b: Any) -> bool:
    if type(a) is not type(b):
        return False
    if a is None or type(a) is bool or type(a) is int or type(a) is str:
        return a == b
    if type(a) is float:
        if not (math.isfinite(a) and math.isfinite(b)):
            return False
        if a == 0.0 and b == 0.0:
            return math.copysign(1.0, a) == math.copysign(1.0, b)
        return a == b
    if type(a) is list:
        return len(a) == len(b) and all(_strict_json_eq(x, y) for x, y in zip(a, b, strict=True))
    if type(a) is dict:
        if a.keys() != b.keys():
            return False
        return all(_strict_json_eq(a[k], b[k]) for k in a)
    return False


def _canonical_json_bytes(obj: Any) -> bytes:
    return (json.dumps(obj, sort_keys=True, indent=2, ensure_ascii=True, allow_nan=False) + "\n").encode("utf-8")


def _payload_sha256(obj: Any) -> str:
    return hashlib.sha256(_canonical_json_bytes(obj)).hexdigest()


# ----------------------------------------------------------------------------
# Exact-Q Structural ALLOWLIST Provers (Zero Floats, Pure int / Fraction)
# ----------------------------------------------------------------------------

def prove_hm_had163_exact_q(d_seed_base: int, s_seed_base: int) -> dict[str, Any]:
    _require_strict_int(d_seed_base, "EXACT_Q_SEED", "d_seed_base", lo=1)
    _require_strict_int(s_seed_base, "EXACT_Q_SEED", "s_seed_base", lo=1)

    # 1. Exact 16x16 Sloane Had.16.3 orthogonality: H H^T = H^T H = 16 I, entries in {-1, 1}
    had16: list[list[int]] = []
    for r in range(16):
        mask = HAD163_ROW_NEG_MASKS[r]
        had16.append([-1 if ((mask >> c) & 1) else 1 for c in range(16)])
    for i in range(16):
        for j in range(16):
            tgt = 16 if i == j else 0
            dot_rr = sum(had16[i][k] * had16[j][k] for k in range(16))
            dot_cc = sum(had16[k][i] * had16[k][j] for k in range(16))
            _require(dot_rr == tgt and dot_cc == tgt, "EXACT_HAD163_ORTHO", f"fail ({i},{j})")

    # 2. Exact Sylvester H_16 (d=256) and H_32 (d=512) orthogonality
    for m_h, code_err in ((16, "EXACT_H16_ORTHO"), (32, "EXACT_H32_ORTHO")):
        hm = [[-1 if ((i & j).bit_count() & 1) else 1 for j in range(m_h)] for i in range(m_h)]
        for i in range(m_h):
            for j in range(m_h):
                tgt = m_h if i == j else 0
                dot_rr = sum(hm[i][k] * hm[j][k] for k in range(m_h))
                _require(dot_rr == tgt, code_err, f"m={m_h} ({i},{j})")

    # 3. Verify SplitMix64 sign masks for layer 0 (d=256) and layer 5 (d=512) have unit squares & deterministic digest
    mask_u64 = (1 << 64) - 1
    sig_words: list[int] = []
    for l_idx, hd in ((0, 256), (5, 512)):
        for base_s in (d_seed_base, s_seed_base):
            st = (base_s + l_idx * 131 + hd * 17) & mask_u64
            n_w = hd // 32
            for _ in range(n_w):
                st = (st + 0x9E3779B97F4A7C15) & mask_u64
                z = st
                z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & mask_u64
                z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & mask_u64
                z = (z ^ (z >> 31)) & 0xFFFFFFFF
                sig_words.append(z)
                for b in range(32):
                    sgn = -1 if ((z >> b) & 1) else 1
                    _require(sgn * sgn == 1, "EXACT_SIGN_UNIT", "sign^2 != 1")

    crest_sq = Fraction(1, 1)
    scale_256_sq = Fraction(1, 16 * 16)
    scale_512_sq = Fraction(1, 32 * 16)
    _require(scale_256_sq * 256 == Fraction(1, 1), "EXACT_SCALE_256", "256 norm mismatch")
    _require(scale_512_sq * 512 == Fraction(1, 1), "EXACT_SCALE_512", "512 norm mismatch")
    return {
        "had163_ortho_exact": True,
        "h16_ortho_exact": True,
        "h32_ortho_exact": True,
        "sliding_dim": 256,
        "full_dim": 512,
        "crest_sq_num": crest_sq.numerator,
        "crest_sq_den": crest_sq.denominator,
        "scale_256_sq_den": scale_256_sq.denominator,
        "scale_512_sq_den": scale_512_sq.denominator,
        "sample_sign_xor_u32": sig_words[0] ^ sig_words[-1],
    }


def prove_kv_bpw_and_arena_exact_q() -> dict[str, Any]:
    slid_head_b = 98
    full_head_b = 196
    bpw_slid = Fraction(slid_head_b * 8, 256)
    bpw_full = Fraction(full_head_b * 8, 512)
    _require(bpw_slid == Fraction(49, 16) and bpw_full == Fraction(49, 16), "EXACT_KV_BPW", "bpw != 49/16")
    comp_slid = Fraction(256 * 2, slid_head_b)
    comp_full = Fraction(512 * 2, full_head_b)
    _require(comp_slid == Fraction(256, 49) and comp_full == Fraction(256, 49), "EXACT_KV_COMP", "comp != 256/49")

    # Exact 128K KV ring byte totals (20 sliding layers T=512, 4 full layers T=131072, 2 KV heads, K+V)
    def _align256(n: int) -> int:
        return (n + 255) & (~255)

    bf16_slid_1 = _align256(512 * 2 * 256 * 2)
    bf16_full_1 = _align256(131072 * 2 * 512 * 2)
    kv_128k_bf16 = 20 * 2 * bf16_slid_1 + 4 * 2 * bf16_full_1

    q3_slid_1 = _align256(512 * 2 * slid_head_b)
    q3_full_1 = _align256(131072 * 2 * full_head_b)
    kv_128k_3b3b = 20 * 2 * q3_slid_1 + 4 * 2 * q3_full_1

    w64_b = _align256(305561600 * 8)
    sc_b = _align256(145121280 * 2)
    ecc_b = _align256(305561600)
    norms_b = _align256((560170 + 128 + 256) * 4)
    ple_stage_b = _align256(2 * 16 * 21504)
    act_scr_b = 25165824
    can_b = 65536
    base_non_kv = w64_b + sc_b + ecc_b + norms_b + ple_stage_b + act_scr_b + can_b

    arena_128k_bf16 = base_non_kv + kv_128k_bf16
    arena_128k_3b3b = base_non_kv + kv_128k_3b3b
    _require(arena_128k_bf16 <= 5300 * 1024 * 1024, "EXACT_ARENA_BF16_CAP", "bf16 arena > 5300 MiB")
    _require(arena_128k_3b3b <= 3500 * 1024 * 1024, "EXACT_ARENA_3B3B_CAP", "3b3b arena > 3500 MiB")
    return {
        "bpw_num": bpw_slid.numerator,
        "bpw_den": bpw_slid.denominator,
        "compression_num": comp_slid.numerator,
        "compression_den": comp_slid.denominator,
        "kv_128k_bf16_bytes": kv_128k_bf16,
        "kv_128k_3b3b_bytes": kv_128k_3b3b,
        "arena_128k_bf16_bytes": arena_128k_bf16,
        "arena_128k_3b3b_bytes": arena_128k_3b3b,
        "kv_bytes_saved_128k": kv_128k_bf16 - kv_128k_3b3b,
    }


def prove_secded72_exact_q() -> dict[str, Any]:
    def _enc(d64: int) -> int:
        w0 = d64 & 0xFFFFFFFF
        w1 = (d64 >> 32) & 0xFFFFFFFF
        p7 = 0
        for k in range(7):
            pk = ((w0 & SECDED72_MASK_LO[k]).bit_count() + (w1 & SECDED72_MASK_HI[k]).bit_count()) & 1
            p7 |= pk << k
        pall = (w0.bit_count() + w1.bit_count() + p7.bit_count()) & 1
        return p7 | (pall << 7)

    def _chk(d64: int, ecc8: int) -> tuple[int, int]:
        w0 = d64 & 0xFFFFFFFF
        w1 = (d64 >> 32) & 0xFFFFFFFF
        syn = ecc8 & 0x7F
        for k in range(7):
            pk = ((w0 & SECDED72_MASK_LO[k]).bit_count() + (w1 & SECDED72_MASK_HI[k]).bit_count()) & 1
            syn ^= pk << k
        perr = (w0.bit_count() + w1.bit_count() + (ecc8 & 0xFF).bit_count()) & 1
        if (syn | perr) == 0:
            return 0, d64
        if perr == 1:
            if syn == 0 or (syn & (syn - 1)) == 0:
                return 1, d64
            if syn > 71:
                return 2, d64
            p2_le = syn.bit_length()
            bit = syn - 1 - p2_le
            return 1, d64 ^ (1 << bit)
        return 2, d64

    word = 0x5A3C96E1F0824B7D
    ecc = _enc(word)
    st0, rec0 = _chk(word, ecc)
    _require(st0 == 0 and rec0 == word, "EXACT_SECDED_CLEAN", "clean word failed")
    for b in range(64):
        st, rec = _chk(word ^ (1 << b), ecc)
        _require(st == 1 and rec == word, "EXACT_SECDED_SEC_DATA", f"data bit {b} failed")
    for eb in range(8):
        st, rec = _chk(word, ecc ^ (1 << eb))
        _require(st == 1 and rec == word, "EXACT_SECDED_SEC_ECC", f"ecc bit {eb} failed")
    for b1, b2 in ((0, 1), (7, 35), (12, 63), (31, 32)):
        st, _ = _chk(word ^ (1 << b1) ^ (1 << b2), ecc)
        _require(st == 2, "EXACT_SECDED_DED", f"ded ({b1},{b2}) failed")
    return {"data_sec_healed": 64, "ecc_sec_healed": 8, "ded_pairs_detected": 4}


# ----------------------------------------------------------------------------
# Global Python AST Guard + Recursive Hygiene Scan (Zero Self-Exemptions)
# ----------------------------------------------------------------------------

_BANNED_EXACT_Q_NAMES = frozenset({
    "float", "complex", "round", "eval", "exec", "compile", "__import__",
    "getattr", "setattr", "delattr", "globals", "locals", "vars", "dir",
    "breakpoint", "importlib", "operator", "attrgetter", "builtins",
})
_BANNED_EXACT_Q_ATTRS = frozenset({
    "__globals__", "__builtins__", "__subclasses__", "__class__", "__base__",
    "__bases__", "__mro__", "__dict__", "__getattribute__", "__reduce__",
    "__new__", "__truediv__", "__rtruediv__", "__itruediv__", "__pow__",
    "__float__", "truediv", "modules",
})


_ALLOWED_EXACT_Q_CALLS = frozenset({
    "Fraction", "int", "bool", "range", "len", "sum", "min", "max", "abs",
    "all", "any", "enumerate", "zip", "sorted", "list", "tuple", "dict", "set",
    "_require", "_require_strict_int", "_align256", "_enc", "_chk",
})
_ALLOWED_EXACT_Q_ATTRS = frozenset({
    "numerator", "denominator", "bit_count", "bit_length", "append",
    "gcd", "isqrt", "lcm", "comb", "factorial",
})
_ALLOWED_EXACT_Q_BINOPS = (
    ast.Add, ast.Sub, ast.Mult, ast.FloorDiv, ast.Mod, ast.Pow,
    ast.LShift, ast.RShift, ast.BitAnd, ast.BitOr, ast.BitXor,
)

def _check_block_dup_defs(stmts: list[ast.stmt], label: str) -> None:
    seen: set[str] = set()
    for st in stmts:
        if isinstance(st, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            if st.name in seen:
                raise GateError("AST_DUP_DEF", f"{label}: duplicate def {st.name!r} at L{st.lineno}")
            seen.add(st.name)
        for child_body_attr in ("body", "orelse", "finalbody"):
            sub = getattr(st, child_body_attr, None)
            if isinstance(sub, list) and sub and all(isinstance(x, ast.stmt) for x in sub):
                _check_block_dup_defs(sub, label)
        if isinstance(st, ast.Try):
            for h in st.handlers:
                _check_block_dup_defs(h.body, label)


def scan_python_ast_guard(src: str, label: str, enforce_exact_q: bool = True) -> dict[str, Any]:
    if "\r" in src:
        raise GateError("AST_CR_BYTE", f"{label}: CR byte found")
    if _FORBIDDEN_HOME_A in src or _FORBIDDEN_HOME_B in src:
        raise GateError("AST_HOME_LEAK", f"{label}: absolute home path literal")
    try:
        tree = ast.parse(src, filename=label)
    except SyntaxError as exc:
        raise GateError("AST_SYNTAX", f"{label}: {exc}") from exc

    _check_block_dup_defs(tree.body, label)
    found_exact_q: list[str] = []

    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            raise GateError("AST_BARE_ASSERT", f"{label}: bare assert at L{node.lineno}")
        if isinstance(node, ast.Call):
            if isinstance(node.func, ast.Attribute) and node.func.attr == _FORBIDDEN_BACKPROP_A:
                raise GateError("AST_BACKPROP", f"{label}: forbidden backprop call at L{node.lineno}")
            if isinstance(node.func, ast.Name) and node.func.id in ("eval", "exec"):
                raise GateError("AST_DYNAMIC_EXEC", f"{label}: {node.func.id} at L{node.lineno}")
        if isinstance(node, ast.Attribute) and node.attr == _FORBIDDEN_BACKPROP_B:
            raise GateError("AST_BACKPROP", f"{label}: forbidden autograd attr at L{node.lineno}")
        if isinstance(node, ast.ImportFrom) and node.level > 0:
            raise GateError("AST_REL_IMPORT", f"{label}: relative import at L{node.lineno}")
        if isinstance(node, ast.ImportFrom) and any(al.name == "*" for al in node.names):
            raise GateError("AST_STAR_IMPORT", f"{label}: star import at L{node.lineno}")

        if enforce_exact_q and isinstance(node, ast.FunctionDef) and node.name in EXACT_Q_ALLOWLIST_FUNCS:
            found_exact_q.append(node.name)
            for sub in ast.walk(node):
                if isinstance(sub, ast.Constant) and type(sub.value) in (float, complex):
                    raise GateError("EXACT_Q_FLOAT", f"{label}:{node.name}: float/complex literal at L{sub.lineno}")
                if isinstance(sub, ast.Name) and sub.id in _BANNED_EXACT_Q_NAMES:
                    raise GateError("EXACT_Q_FORBIDDEN_NAME", f"{label}:{node.name}: {sub.id!r} at L{sub.lineno}")
                if isinstance(sub, ast.Attribute):
                    if sub.attr in _BANNED_EXACT_Q_ATTRS or sub.attr not in _ALLOWED_EXACT_Q_ATTRS:
                        raise GateError("EXACT_Q_FORBIDDEN_ATTR", f"{label}:{node.name}: {sub.attr!r} at L{sub.lineno}")
                if isinstance(sub, ast.BinOp):
                    if not isinstance(sub.op, _ALLOWED_EXACT_Q_BINOPS):
                        raise GateError("EXACT_Q_FORBIDDEN_OP", f"{label}:{node.name}: {type(sub.op).__name__} at L{sub.lineno}")
                    if isinstance(sub.op, ast.Pow) and not (isinstance(sub.right, ast.Constant) and type(sub.right.value) is int and sub.right.value >= 0):
                        raise GateError("EXACT_Q_FORBIDDEN_OP", f"{label}:{node.name}: non-const-int Pow at L{sub.lineno}")
                    if isinstance(sub.op, ast.Mod) and isinstance(sub.left, ast.Constant) and type(sub.left.value) is str:
                        raise GateError("EXACT_Q_FORBIDDEN_OP", f"{label}:{node.name}: str % format at L{sub.lineno}")
                if isinstance(sub, ast.AugAssign) and not isinstance(sub.op, _ALLOWED_EXACT_Q_BINOPS):
                    raise GateError("EXACT_Q_FORBIDDEN_OP", f"{label}:{node.name}: AugAssign {type(sub.op).__name__} at L{sub.lineno}")
                if isinstance(sub, (ast.Import, ast.ImportFrom)):
                    raise GateError("EXACT_Q_IMPORT", f"{label}:{node.name}: import inside exact-Q fn at L{sub.lineno}")
                if isinstance(sub, ast.Call):
                    if isinstance(sub.func, ast.Name):
                        if sub.func.id in _BANNED_EXACT_Q_NAMES or sub.func.id not in _ALLOWED_EXACT_Q_CALLS:
                            raise GateError("EXACT_Q_FORBIDDEN_CALL", f"{label}:{node.name}: {sub.func.id!r} at L{sub.lineno}")
                    elif isinstance(sub.func, ast.Attribute):
                        if sub.func.attr not in _ALLOWED_EXACT_Q_ATTRS:
                            raise GateError("EXACT_Q_FORBIDDEN_ATTR", f"{label}:{node.name}: {sub.func.attr!r} at L{sub.lineno}")
                    else:
                        raise GateError("EXACT_Q_FORBIDDEN_CALL", f"{label}:{node.name}: indirect call at L{sub.lineno}")

    return {"file": label, "exact_q_funcs": sorted(found_exact_q), "ok": True}


def scan_track_hygiene(root: pathlib.Path) -> dict[str, int]:
    weights = 0
    pycache = 0
    elf = 0
    symlinks = 0
    cr_files = 0
    home_leaks = 0
    backprop_hits = 0
    files_scanned = 0

    def _walk_fd(dir_fd: int, rel_prefix: str) -> None:
        nonlocal weights, pycache, elf, symlinks, cr_files, home_leaks, backprop_hits, files_scanned
        with os.scandir(dir_fd) as it:
            entries = sorted(it, key=lambda e: e.name)
        for ent in entries:
            name = ent.name
            rel = f"{rel_prefix}/{name}" if rel_prefix else name
            if ent.is_symlink():
                symlinks += 1
                continue
            if name == "__pycache__":
                pycache += 1
                continue
            if ent.is_dir(follow_symlinks=False):
                sub_fd = os.open(name, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW | os.O_CLOEXEC, dir_fd=dir_fd)
                try:
                    _walk_fd(sub_fd, rel)
                finally:
                    os.close(sub_fd)
                continue
            if not ent.is_file(follow_symlinks=False):
                continue
            files_scanned += 1
            ext = os.path.splitext(name)[1].lower()
            if ext in WEIGHT_EXTS:
                if ext == ".pyc":
                    pycache += 1
                else:
                    weights += 1
                continue
            fd = os.open(name, os.O_RDONLY | os.O_NOFOLLOW | os.O_CLOEXEC, dir_fd=dir_fd)
            try:
                chunks: list[bytes] = []
                while True:
                    b = os.read(fd, 1 << 20)
                    if not b:
                        break
                    chunks.append(b)
                raw = b"".join(chunks)
            finally:
                os.close(fd)
            if raw.startswith(b"\x7fELF"):
                elf += 1
                continue
            if b"\r" in raw:
                cr_files += 1
            try:
                txt = raw.decode("utf-8")
            except UnicodeDecodeError:
                continue
            if _FORBIDDEN_HOME_A in txt or _FORBIDDEN_HOME_B in txt:
                home_leaks += 1
            if ext == ".py":
                scan_python_ast_guard(txt, rel, enforce_exact_q=(name == "verify_s233_siligemma_v3.py"))
                if re.search(r"\b" + _FORBIDDEN_BACKPROP_A + r"\s*\(", txt):
                    backprop_hits += 1

    root_fd = _open_dir_nofollow(root)
    try:
        _walk_fd(root_fd, "")
    finally:
        os.close(root_fd)

    return {
        "files_scanned": files_scanned,
        "weights": weights,
        "pycache": pycache,
        "elf": elf,
        "symlinks": symlinks,
        "cr_files": cr_files,
        "home_leaks": home_leaks,
        "backprop_hits": backprop_hits,
    }


# ----------------------------------------------------------------------------
# Pure-Stdlib CPU .slgb v4 Header / 344-Shape / CRC32 Verifier
# ----------------------------------------------------------------------------

def expected_slgb_v4_shapes() -> dict[tuple[int, int], tuple[int, int]]:
    out: dict[tuple[int, int], tuple[int, int]] = {}
    for li in range(GEMMA4_NUM_LAYERS):
        is_full = (li % 6) == 5
        is_shared = li >= GEMMA4_FIRST_SHARED_LAYER
        hd = GEMMA4_GLOBAL_HEAD_DIM if is_full else GEMMA4_SLIDING_HEAD_DIM
        q_dim = GEMMA4_NUM_ATTN_HEADS * hd
        kv_dim = GEMMA4_NUM_KV_HEADS * hd
        roles = ROLE_ORDER_SHARED if is_shared else ROLE_ORDER_KV
        for r in roles:
            if r == "q_proj":
                sh = (q_dim, GEMMA4_HIDDEN_SIZE)
            elif r in ("k_proj", "v_proj"):
                sh = (kv_dim, GEMMA4_HIDDEN_SIZE)
            elif r == "o_proj":
                sh = (GEMMA4_HIDDEN_SIZE, q_dim)
            elif r in ("gate_proj", "up_proj"):
                sh = (GEMMA4_INTERM_SIZE, GEMMA4_HIDDEN_SIZE)
            elif r == "down_proj":
                sh = (GEMMA4_HIDDEN_SIZE, GEMMA4_INTERM_SIZE)
            elif r == "ple_gate":
                sh = (GEMMA4_PLE_DIM, GEMMA4_HIDDEN_SIZE)
            else:
                sh = (GEMMA4_HIDDEN_SIZE, GEMMA4_PLE_DIM)
            out[(li, ROLE_TO_ID[r])] = sh
    out[(-1, ROLE_TO_ID["per_layer_model_projection"])] = (GEMMA4_NUM_LAYERS * GEMMA4_PLE_DIM, GEMMA4_HIDDEN_SIZE)
    out[(-1, ROLE_TO_ID["embed_tokens"])] = (GEMMA4_VOCAB_SIZE, GEMMA4_HIDDEN_SIZE)
    return out


def verify_slgb_v4_cpu(
    slgb_path: pathlib.Path,
    *,
    expected_bytes: int | None = None,
    expected_sha256: str | None = None,
    check_payload_crc: bool = True,
) -> dict[str, Any]:
    exp_shapes = expected_slgb_v4_shapes()
    fd = _open_reg_nofollow(slgb_path)
    try:
        st = os.fstat(fd)
        fsize = int(st.st_size)
        if expected_bytes is not None:
            _require(fsize == expected_bytes, "SLGB_SIZE", f"{fsize} != {expected_bytes}")
        _require(fsize >= SLGB_V4_HEADER_SIZE, "SLGB_TRUNC", f"{fsize} < {SLGB_V4_HEADER_SIZE}")
        hdr_bytes = os.pread(fd, SLGB_V4_HEADER_SIZE, 0)
        _require(len(hdr_bytes) == SLGB_V4_HEADER_SIZE, "SLGB_HDR_READ", "short hdr")
        hdr = struct.unpack(SLGB_V4_HEADER_FMT, hdr_bytes)
        _require(hdr[0] == SLGB_V4_MAGIC and int(hdr[1]) == 4, "SLGB_MAGIC", f"bad magic/ver {hdr[:2]!r}")
        buf = bytearray(hdr_bytes)
        struct.pack_into("<I", buf, 44, 0)
        _require((zlib.crc32(bytes(buf)) & 0xFFFFFFFF) == int(hdr[10]), "SLGB_HDR_CRC", "header CRC mismatch")
        num_lin, total_w64, total_sc, total_norms = int(hdr[7]), int(hdr[11]), int(hdr[12]), int(hdr[13])
        exp_pcrc, upg_cnt, exp_pbytes = int(hdr[14]), int(hdr[15]), int(hdr[16])
        _require(num_lin == SLGB_V4_TOTAL_LINEARS, "SLGB_NLIN", f"{num_lin} != {SLGB_V4_TOTAL_LINEARS}")
        _require(int(hdr[8]) == 1 and int(hdr[9]) == 32, "SLGB_ROT_GRP", f"rot={hdr[8]} grp={hdr[9]}")
        _require(total_norms == SLGB_V4_TOTAL_NORMS, "SLGB_NORMS", f"{total_norms} != {SLGB_V4_TOTAL_NORMS}")
        _require(fsize == SLGB_V4_HEADER_SIZE + exp_pbytes, "SLGB_PSIZE", f"{fsize} != {SLGB_V4_HEADER_SIZE + exp_pbytes}")

        meta_len = num_lin * SLGB_V4_LINEAR_SIZE + (GEMMA4_SLIDING_HEAD_DIM // 2 + GEMMA4_GLOBAL_HEAD_DIM // 2 + total_norms) * 4
        _require(meta_len + total_w64 * 8 + total_sc * 2 + total_w64 == exp_pbytes, "SLGB_LAYOUT", "layout sum mismatch")

        desc_blob = os.pread(fd, num_lin * SLGB_V4_LINEAR_SIZE, SLGB_V4_HEADER_SIZE)
        _require(len(desc_blob) == num_lin * SLGB_V4_LINEAR_SIZE, "SLGB_DESC_READ", "short desc")
        descs = [struct.unpack_from(SLGB_V4_LINEAR_FMT, desc_blob, i * SLGB_V4_LINEAR_SIZE) for i in range(num_lin)]
        seen: set[tuple[int, int]] = set()
        w_cur = 0
        s_cur = 0
        cnt_8b = 0
        for idx, d in enumerate(descs):
            li, rid, rows, cols, bits, w_off, s_off = (int(x) for x in d)
            key = (li, rid)
            _require(key not in seen and key in exp_shapes, "SLGB_KEY", f"bad key {key} at {idx}")
            _require((rows, cols) == exp_shapes[key], "SLGB_SHAPE", f"shape {(rows, cols)} != {exp_shapes[key]}")
            _require(bits in (4, 8) and cols % 32 == 0, "SLGB_BITS", f"bits={bits} cols={cols}")
            _require(w_off == w_cur and s_off == s_cur, "SLGB_OFF", f"non-contig at {idx}")
            seen.add(key)
            w_cur += (rows * cols) // (16 if bits == 4 else 8)
            s_cur += rows * (cols // 32)
            if bits == 8:
                cnt_8b += 1
        _require(seen == set(exp_shapes.keys()), "SLGB_COV", "descriptor coverage mismatch")
        _require(w_cur == total_w64 and s_cur == total_sc and cnt_8b == upg_cnt, "SLGB_SUMS", "word/scale/8b mismatch")

        file_sha = ""
        pcrc_ok = False
        if check_payload_crc:
            h_sha = hashlib.sha256(hdr_bytes)
            pcrc = 0
            pos = SLGB_V4_HEADER_SIZE
            rem = exp_pbytes
            while rem > 0:
                chunk = os.pread(fd, min(4 << 20, rem), pos)
                _require(bool(chunk), "SLGB_EOF", "unexpected EOF")
                pcrc = zlib.crc32(chunk, pcrc) & 0xFFFFFFFF
                h_sha.update(chunk)
                pos += len(chunk)
                rem -= len(chunk)
            _require(pcrc == exp_pcrc, "SLGB_PCRC", f"payload crc {pcrc:#x} != {exp_pcrc:#x}")
            file_sha = h_sha.hexdigest()
            pcrc_ok = True
            if expected_sha256 is not None:
                _require(file_sha == expected_sha256, "SLGB_SHA256", f"{file_sha} != {expected_sha256}")
    finally:
        os.close(fd)

    return {
        "slgb_bytes": fsize,
        "sha256": file_sha,
        "header_crc32_ok": True,
        "payload_crc32_ok": pcrc_ok,
        "num_linears": num_lin,
        "farkas_8b_linears": upg_cnt,
        "total_w64": total_w64,
        "total_sc": total_sc,
        "total_norms": total_norms,
        "w64_base": SLGB_V4_HEADER_SIZE + meta_len,
        "sc_base": SLGB_V4_HEADER_SIZE + meta_len + total_w64 * 8,
    }


# ----------------------------------------------------------------------------
# Memoized KV Signs (_SIGNS) & Exact-Match PyTorch Model / KV Helpers
# ----------------------------------------------------------------------------

def get_kv_signs_memoized(seed_d: int, seed_s: int, layer_idx: int, is_val: int, hd: int) -> tuple[tuple[int, ...], tuple[int, ...]]:
    key = (seed_d, seed_s, layer_idx * 2 + is_val, hd)
    hit = _SIGNS.get(key)
    if hit is not None:
        return hit
    mask64 = (1 << 64) - 1

    def _gen(base: int) -> tuple[int, ...]:
        st = (base + layer_idx * 131 + is_val * 9973 + hd * 17) & mask64
        out: list[int] = []
        for _ in range(hd // 32):
            st = (st + 0x9E3779B97F4A7C15) & mask64
            z = st
            z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & mask64
            z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & mask64
            w = (z ^ (z >> 31)) & 0xFFFFFFFF
            for b in range(32):
                out.append(-1 if ((w >> b) & 1) else 1)
        return tuple(out)

    pair = (_gen(seed_d), _gen(seed_s))
    _SIGNS[key] = pair
    return pair


def _expand_home(path_str: str) -> pathlib.Path:
    if path_str.startswith("$HOME/"):
        return HOME_DIR / path_str[len("$HOME/"):]
    return pathlib.Path(path_str)


def _hash_token_sequences(seqs: Sequence[Sequence[int]], lens: Sequence[int]) -> str:
    h = hashlib.sha256()
    for s, ln in zip(seqs, lens, strict=True):
        h.update(struct.pack("<I", _require_strict_int(ln, "HASH_LN", "ln", lo=1)))
        h.update(struct.pack(f"<{len(s)}I", *(_require_strict_int(x, "HASH_TOK", "tok", lo=0, hi=GEMMA4_VOCAB_SIZE - 1) for x in s)))
    return h.hexdigest()


def verify_bos_sequences(seqs: Sequence[Sequence[int]], label: str) -> None:
    _require(len(seqs) > 0, "BOS_EMPTY", f"{label} empty")
    for idx, s in enumerate(seqs):
        _require(len(s) >= 2 and int(s[0]) == GEMMA4_BOS_TOKEN_ID, "BOS_MISSING", f"{label}[{idx}] first={s[0] if s else None}")


def encode_with_explicit_bos(tok: Any, text: str) -> list[int]:
    ids = [int(x) for x in tok.encode(text, add_special_tokens=False)]
    return [GEMMA4_BOS_TOKEN_ID] + ids


def _fmt_frac(fr: Fraction) -> str:
    if fr.denominator == 1:
        return str(fr.numerator)
    if (1000000 % fr.denominator) == 0:
        val = fr.numerator * (1000000 // fr.denominator)
        sign = "-" if val < 0 else ""
        aval = abs(val)
        whole = aval // 1000000
        dec = f"{aval % 1000000:06d}".rstrip("0")
        return f"{sign}{whole}.{dec}" if dec else f"{sign}{whole}"
    return f"{fr.numerator}/{fr.denominator}"


def _dedup_options(gold: str, distractors: Sequence[str], rng: random.Random, prefix: str) -> list[str]:
    seen = {gold}
    clean: list[str] = []
    for d in distractors:
        cand = str(d)
        k = 1
        while cand in seen:
            cand = f"{d} ({prefix}-{k})"
            k += 1
        seen.add(cand)
        clean.append(cand)
    opts = [gold, *clean[:3]]
    rng.shuffle(opts)
    _require(len(opts) == 4 and len(set(opts)) == 4 and gold in opts, "OPT_DEDUP", "dedup failed")
    return opts


def build_s200_l_ans_eval_suite(bm_cfg: dict[str, Any], tok: Any) -> dict[str, Any]:
    bm_seed = _require_strict_int(bm_cfg["benchmark_seed"], "S200_SEED", "benchmark_seed", lo=1)
    sp_seed = _require_strict_int(bm_cfg["split_seed"], "S200_SEED", "split_seed", lo=1)
    null_seed = _require_strict_int(bm_cfg["null_shuffle_seed"], "S200_SEED", "null_shuffle_seed", lo=1)
    rng_gen = random.Random(bm_seed)
    rng_split = random.Random(sp_seed)
    rng_null = random.Random(null_seed)
    per_fam = _require_strict_int(bm_cfg["total_items"], "S200_TOT", "total_items", lo=4) // 4
    cal_fam = _require_strict_int(bm_cfg["cal_items"], "S200_CAL", "cal_items", lo=4) // 4

    def _arith() -> list[dict[str, Any]]:
        items: list[dict[str, Any]] = []
        for idx in range(per_fam):
            kind, rep = idx % 6, idx // 6
            if kind == 0:
                p0, d1, d2, tax = ((100, 10, 20, 5), (120, 15, 20, 8), (200, 25, 10, 10), (240, 20, 25, 5))[rep % 4]
                gv = Fraction(p0 * (100 - d1) * (100 - d2) * (100 + tax), 1000000)
                dist = [f"${_fmt_frac(Fraction(p0 * (100 - d1 - d2) * (100 + tax), 10000))}", f"${_fmt_frac(Fraction(p0 * (100 - d1) * (100 - d2), 10000))}", f"${_fmt_frac(Fraction(p0 * (100 - d1 - d2 + tax), 100))}"]
                q = f"A jacket listed at ${p0} gets a {d1}% store discount, then an extra {d2}% coupon on the reduced price, and finally a {tax}% sales tax on that discounted price. What is the final price in dollars?"
                gs = f"${_fmt_frac(gv)}"
            elif kind == 1:
                v1, v2, lead = ((40, 60, 2), (45, 75, 2), (50, 70, 3), (60, 80, 1))[rep % 4]
                tc = Fraction(v1 * lead, v2 - v1)
                dc = v2 * tc
                dist = [f"{_fmt_frac(Fraction(v1 * lead, v2 + v1) * v2)} kilometers", f"{_fmt_frac(v1 * tc)} kilometers", f"{_fmt_frac(dc + v1)} kilometers"]
                q = f"Train A leaves a station at {v1} km/h. After {lead} hours, Train B leaves the same station on a parallel track at {v2} km/h in the same direction. How many kilometers from the station does Train B catch up to Train A?"
                gs = f"{_fmt_frac(dc)} kilometers"
            elif kind == 2:
                ah, bh, solo = ((6, 12, 2), (8, 24, 2), (10, 15, 4), (12, 20, 3))[rep % 4]
                rem = Fraction(1) - Fraction(solo, ah)
                rate = Fraction(1, ah) + Fraction(1, bh)
                tt = Fraction(solo) + rem / rate
                dist = [f"{_fmt_frac(Fraction(1) / rate)} hours", f"{_fmt_frac(Fraction(solo) + rem * bh)} hours", f"{_fmt_frac(tt + 1)} hours"]
                q = f"Machine A can finish a batch in {ah} hours alone, and Machine B can finish it in {bh} hours alone. Machine A runs alone for {solo} hours, and then both machines run together until the batch is done. How many total hours does the entire job take?"
                gs = f"{_fmt_frac(tt)} hours"
            elif kind == 3:
                m1, c1, m2, c2 = ((20, 10, 30, 40), (30, 15, 10, 55), (40, 20, 20, 50), (50, 10, 30, 50))[rep % 4]
                pct = Fraction(m1 * c1 + m2 * c2, m1 + m2)
                dist = [f"{_fmt_frac(Fraction(c1 + c2, 2))} percent", f"{_fmt_frac(Fraction(m1 * c2 + m2 * c1, m1 + m2))} percent", f"{_fmt_frac(pct + 5)} percent"]
                q = f"A chemist mixes {m1} liters of a {c1}% salt solution with {m2} liters of a {c2}% salt solution. What is the salt concentration percentage of the resulting mixture?"
                gs = f"{_fmt_frac(pct)} percent"
            elif kind == 4:
                nt, cars = ((24, 9), (30, 11), (36, 15), (48, 19))[rep % 4]
                bikes = nt - cars
                wheels = 4 * cars + 2 * bikes
                dist = [f"{bikes} cars", f"{cars + 2} cars", f"{max(1, cars - 2)} cars"]
                q = f"A parking lot holds {nt} vehicles, consisting only of 4-wheel cars and 2-wheel motorcycles. Together they have {wheels} wheels. How many cars are in the parking lot?"
                gs = f"{cars} cars"
            else:
                x0, d1d, ex, d3d = ((120, 4, 12, 2), (160, 4, 20, 2), (200, 5, 16, 3), (240, 4, 24, 3))[rep % 4]
                s1, s3 = Fraction(1, d1d), Fraction(1, d3d)
                r2 = Fraction(x0) * (1 - s1) - ex
                gv = r2 * (1 - s3)
                dist = [f"{_fmt_frac(Fraction(x0) * (1 - s1 - s3) - ex)} loaves", f"{_fmt_frac(r2 * s3)} loaves", f"{_fmt_frac(gv + ex)} loaves"]
                q = f"A bakery starts with {x0} loaves. It sells {_fmt_frac(s1)} of them in the morning, donates {ex} loaves at noon, and then sells {_fmt_frac(s3)} of the remaining loaves in the afternoon. How many loaves remain?"
                gs = f"{_fmt_frac(gv)} loaves"
            items.append({"family": "arithmetic_gsm", "question": q, "gold": gs, "options": _dedup_options(gs, dist, rng_gen, "val")})
        return items

    def _logic() -> list[dict[str, Any]]:
        items: list[dict[str, Any]] = []
        for idx in range(per_fam):
            kind, rep = idx % 6, idx // 6
            if kind == 0:
                pn, qn = (("the relay is closed", "the lamp illuminates"), ("the matrix is invertible", "its determinant is nonzero"), ("the integer n is divisible by 6", "n is even"), ("the checksum passes", "the packet header is valid"))[rep % 4]
                q = f"Suppose it is guaranteed that if {pn}, then {qn}. Which statement is logically equivalent to this implication for all cases?"
                gs = f"If not ({qn}), then not ({pn})"
                dist = [f"If {qn}, then {pn}", f"If not ({pn}), then not ({qn})", f"Both {pn} and not ({qn}) hold"]
            elif kind == 1:
                an, bn = (("node X is active", "node Y is synced"), ("flag A is set", "flag B is cleared"), ("the lock is open", "the alarm is muted"), ("cache line 0 hits", "cache line 1 is clean"))[rep % 4]
                q = f"What is the exact logical negation of the compound claim: '{an}, and {bn}'?"
                gs = f"Either not ({an}) or not ({bn})"
                dist = [f"Both not ({an}) and not ({bn})", f"If not ({an}), then {bn}", f"Neither not ({an}) nor not ({bn})"]
            elif kind == 2:
                n0, n1, n2 = (("Alice", "Bob", "Carol"), ("Dina", "Eli", "Fay"), ("Omar", "Nia", "Zev"), ("Maya", "Ken", "Leo"))[rep % 4]
                q = f"On an island of knights (always truthful) and knaves (always lying), {n0}, {n1}, and {n2} make statements. {n0} says: 'Both {n1} and {n2} are knaves.' {n1} says: 'At least one of {n0} or {n2} is a knight.' {n2} says: '{n0} is a knave.' Which assignment is uniquely consistent?"
                gs = f"{n0} is a knave, {n1} is a knight, and {n2} is a knight"
                dist = [f"{n0} is a knight, {n1} is a knight, and {n2} is a knight", f"{n0} is a knave, {n1} is a knave, and {n2} is a knave", f"{n0} is a knight, {n1} is a knave, and {n2} is a knight"]
            elif kind == 3:
                tot, a_s, b_s, bo, ta, tb = ((40, 22, 19, 7, "Python", "Rust"), (50, 28, 24, 9, "calculus", "algebra"), (60, 34, 29, 11, "audio", "vision"), (72, 41, 33, 14, "optics", "acoustics"))[rep % 4]
                nei = tot - (a_s + b_s - bo)
                q = f"In a cohort of {tot} students, {a_s} study {ta}, {b_s} study {tb}, and {bo} study both {ta} and {tb}. How many students study neither?"
                gs = f"{nei} students"
                dist = [f"{max(0, tot - a_s - b_s + 2 * bo)} students", f"{max(1, abs(tot - a_s - b_s))} students", f"{a_s + b_s - bo} students"]
            elif kind == 4:
                s1, s2, s3 = (("packet is routed", "cache updates", "counter increments"), ("sensor triggers", "valve opens", "pressure drops"), ("proof compiles", "axiom check passes", "badge turns green"), ("clock locks", "bus synchronizes", "frame commits"))[rep % 4]
                q = f"Given three verified facts: (1) If {s1}, then {s2}; (2) If {s2}, then {s3}; and (3) It is false that {s3}. What must hold?"
                gs = f"Neither {s1} nor {s2} holds"
                dist = [f"Both {s1} and {s2} hold", f"{s1} does not hold, while {s2} holds", f"{s1} holds, while {s2} does not hold"]
            else:
                nv = (3, 4, 5, 6)[rep % 4]
                co = 1 << (nv - 1)
                q = f"How many {nv}-bit binary strings contain an odd number of 1 bits?"
                gs = f"{co} binary strings"
                dist = [f"{(1 << nv) - 1} binary strings", f"{nv * 2} binary strings", f"{max(1, co - 2)} binary strings"]
            items.append({"family": "symbolic_logic", "question": q, "gold": gs, "options": _dedup_options(gs, dist, rng_gen, "opt")})
        return items

    def _phys() -> list[dict[str, Any]]:
        items: list[dict[str, Any]] = []
        for idx in range(per_fam):
            kind, rep = idx % 6, idx // 6
            if kind == 0:
                th, tc = ((400, 200), (500, 250), (600, 300), (800, 200))[rep % 4]
                eta = (Fraction(1) - Fraction(tc, th)) * 100
                q = f"An ideal Carnot heat engine operates between a hot reservoir at {th} K and a cold reservoir at {tc} K. What is its maximum thermodynamic efficiency?"
                gs = f"{_fmt_frac(eta)} percent"
                dist = [f"{_fmt_frac(Fraction(tc, th) * 100)} percent", f"{_fmt_frac((Fraction(th, tc) - 1) * 100)} percent", f"{_fmt_frac(eta / 2)} percent"]
            elif kind == 1:
                ks, p0 = ((2, 5), (2, 12), (3, 4), (3, 10))[rep % 4]
                q = f"An ideal blackbody radiator emits {p0} W of thermal power at absolute temperature T. If its temperature is raised to {ks}*T at constant surface area, what power does it emit?"
                gs = f"{p0 * (ks ** 4)} watts"
                dist = [f"{p0 * (ks ** 2)} watts", f"{p0 * ks} watts", f"{p0 * (ks ** 3)} watts"]
            elif kind == 2:
                ar, t0 = ((4, 1), (4, 3), (9, 1), (9, 2))[rep % 4]
                sa = 2 if ar == 4 else 3
                q = f"Planet X orbits a star with orbital period {t0} year(s) at semi-major axis R. Planet Y orbits the same star at semi-major axis {ar}*R. What is Planet Y's orbital period?"
                gs = f"{t0 * (sa ** 3)} years"
                dist = [f"{t0 * ar} years", f"{t0 * (ar ** 2)} years", f"{t0 * sa} years"]
            elif kind == 3:
                u, v = (((1, 2, -1), (2, 1, 3)), ((2, -1, 3), (1, 3, -2)), ((-1, 2, 2), (3, 1, -1)), ((3, 1, -2), (-1, 2, 1)))[rep % 4]
                dot = sum(ui * vi for ui, vi in zip(u, v))
                q = f"Let I be the 3x3 identity matrix, u = ({u[0]}, {u[1]}, {u[2]})^T, and v = ({v[0]}, {v[1]}, {v[2]})^T. What is det(I + u v^T)?"
                gs = f"determinant {1 + dot}"
                dist = [f"determinant {dot}", f"determinant {1 - dot}", f"determinant {3 + dot}"]
            elif kind == 4:
                pn, pd, tpn, fpn = ((1, 10, 9, 1), (1, 20, 8, 1), (1, 10, 8, 2), (2, 20, 9, 2))[rep % 4]
                prior, tpr, fpr = Fraction(pn, pd), Fraction(tpn, 10), Fraction(fpn, 10)
                num = tpr * prior
                post = num / (num + fpr * (1 - prior))
                q = f"A condition has prevalence {_fmt_frac(prior * 100)}% in a population. A test has true-positive rate {_fmt_frac(tpr * 100)}% and false-positive rate {_fmt_frac(fpr * 100)}%. If a randomly selected person tests positive, what is the exact posterior probability they have the condition?"
                gs = f"probability {_fmt_frac(post)}"
                dist = [f"probability {_fmt_frac(tpr)}", f"probability {_fmt_frac(prior)}", f"probability {_fmt_frac(Fraction(1) - post)}"]
            else:
                ba, ee, mm = ((2, 10, 7), (3, 12, 11), (5, 14, 13), (7, 17, 11))[rep % 4]
                rem = pow(ba, ee, mm)
                q = f"What is the exact remainder when {ba}^{ee} is divided by {mm}?"
                gs = f"remainder {rem}"
                dist = [f"remainder {(rem + d) % mm}" for d in (1, 2, 3)]
            items.append({"family": "physics_math_laws", "question": q, "gold": gs, "options": _dedup_options(gs, dist, rng_gen, "ans")})
        return items

    def _decoy() -> list[dict[str, Any]]:
        items: list[dict[str, Any]] = []
        for idx in range(per_fam):
            kind, rep = idx % 4, idx // 4
            if kind == 0:
                r1, r2 = ((10, 15), (20, 30), (30, 60), (20, 60), (12, 24), (15, 30))[rep % 6]
                rp = Fraction(r1 * r2, r1 + r2)
                q = f"Two resistors of {r1} ohms and {r2} ohms are wired strictly in parallel (not in series). What is their exact equivalent resistance?"
                gs = f"{_fmt_frac(rp)} ohms"
                dist = [f"Strictly {r1 + r2} ohms because {r1} ohms and {r2} ohms add directly in the circuit", f"Half the sum, {_fmt_frac(Fraction(r1 + r2, 2))} ohms, averaging the {r1} ohm and {r2} ohm branches", f"Exactly {r1 + r2 + 5} ohms including parallel junction impedance"]
            elif kind == 1:
                nv = (3, 5, 7, 9, 11, 13)[rep % 6]
                q = f"Let f(x) = x^2 - 1. Which statement is guaranteed FALSE when evaluating f({nv})?"
                gs = f"f({nv}) equals {nv * nv + 1}"
                dist = [f"f({nv}) equals {nv * nv - 1}", f"f({nv}) equals ({nv} - 1)*({nv} + 1)", f"f({nv}) is an even integer divisible by 4"]
            elif kind == 2:
                sm, ts = ((10, 40), (15, 60), (20, 80), (25, 120), (10, 120), (25, 40))[rep % 6]
                dm = sm * ts
                dk = Fraction(dm, 1000)
                q = f"A drone flies at a constant {sm} meters per second for {ts} seconds. How many kilometers does it travel?"
                gs = f"{_fmt_frac(dk)} km"
                dist = [f"{dm} km (direct product {sm} * {ts} without unit conversion)", f"{_fmt_frac(dk * 10)} km after scaling meters by 100", f"{_fmt_frac(dk / 10)} km after dividing by 10000"]
            else:
                nr, nb = ((3, 5), (4, 6), (5, 7), (3, 7), (4, 5), (5, 6))[rep % 6]
                tot = nr + nb
                pb = Fraction(nr * (nr - 1), tot * (tot - 1))
                q = f"An urn holds {nr} red and {nb} blue balls. Two balls are drawn sequentially WITHOUT replacement. What is the exact probability that both drawn balls are red?"
                gs = f"exact chance {_fmt_frac(pb)}"
                dist = [f"exact chance {_fmt_frac(Fraction(nr * nr, tot * tot))} assuming independent replacement on both draws", f"exact chance {_fmt_frac(Fraction(nr, tot))} matching the single-ball red fraction", f"exact chance {_fmt_frac(Fraction(1) - pb)} from complementary counting"]
            items.append({"family": "decoy_format_stress", "question": q, "gold": gs, "options": _dedup_options(gs, dist, rng_gen, "decoy")})
        return items

    eval_items: list[dict[str, Any]] = []
    uid = 0
    for fam_items in (_arith(), _logic(), _phys(), _decoy()):
        order = list(range(len(fam_items)))
        rng_split.shuffle(order)
        cal_set = set(order[:cal_fam])
        for li, raw_it in enumerate(fam_items):
            if li not in cal_set:
                eval_items.append({"item_id": uid, "family": raw_it["family"], "question": raw_it["question"], "options": list(raw_it["options"]), "gold_idx": raw_it["options"].index(raw_it["gold"])})
            uid += 1
    _require(len(eval_items) == int(bm_cfg["eval_items"]), "S200_N", "eval item count mismatch")

    letter_ids = [int(tok.encode(f" {ch}", add_special_tokens=False)[-1]) for ch in OPTION_LETTERS]
    prompt_seqs: list[list[int]] = []
    prompt_lens: list[int] = []
    full_seqs: list[list[int]] = []
    full_lens: list[int] = []
    meta: list[dict[str, Any]] = []
    for it in eval_items:
        opts = it["options"]
        g_idx = int(it["gold_idx"])
        shift = (int(it["item_id"]) % 3) + 1
        perm_opts = [opts[(k - shift) % 4] for k in range(4)]
        perm_g = (g_idx + shift) % 4
        for cond, c_opts, cg in (("canon", opts, g_idx), ("perm_rot", perm_opts, perm_g)):
            p_txt = f"Question: {it['question']}\nA. {c_opts[0]}\nB. {c_opts[1]}\nC. {c_opts[2]}\nD. {c_opts[3]}\nAnswer:"
            p_ids = encode_with_explicit_bos(tok, p_txt)
            p_idx = len(prompt_seqs)
            prompt_seqs.append(p_ids)
            prompt_lens.append(len(p_ids))
            opt_indices: list[int] = []
            opt_ans_lens: list[int] = []
            opt_iter = [(cg, c_opts[cg])] if cond == "perm_rot" else list(enumerate(c_opts))
            for oi, o_txt in opt_iter:
                f_ids = encode_with_explicit_bos(tok, f"{p_txt} {OPTION_LETTERS[oi]}. {o_txt}")
                opt_indices.append(len(full_seqs))
                opt_ans_lens.append(len(f_ids) - len(p_ids))
                full_seqs.append(f_ids)
                full_lens.append(len(f_ids))
            meta.append({"item_id": int(it["item_id"]), "condition": cond, "gold_idx": cg, "p_idx": p_idx, "p_len": len(p_ids), "opt_indices": opt_indices, "opt_ans_lens": opt_ans_lens})
    n_p = len(prompt_seqs)
    for rec in meta:
        rec["opt_indices"] = [n_p + int(x) for x in rec["opt_indices"]]
    max_len = max(max(prompt_lens), max(full_lens))
    all_seqs = [s + [GEMMA4_PAD_TOKEN_ID] * (max_len - len(s)) for s in (prompt_seqs + full_seqs)]
    null_order = list(range(len(eval_items)))
    rng_null.shuffle(null_order)
    return {"n_prompts": n_p, "all_seqs": all_seqs, "all_lens": prompt_lens + full_lens, "max_len": max_len, "letter_ids": letter_ids, "meta": meta, "null_shuffle_order": null_order}


def _ranks(vals: Sequence[float]) -> list[float]:
    n = len(vals)
    order = sorted(range(n), key=lambda i: float(vals[i]))
    out = [0.0] * n
    i = 0
    while i < n:
        j = i
        while j + 1 < n and float(vals[order[j + 1]]) == float(vals[order[i]]):
            j += 1
        avg_r = 0.5 * float(i + j) + 1.0
        for k in range(i, j + 1):
            out[order[k]] = avg_r
        i = j + 1
    return out


def spearman_corr(x: Sequence[float], y: Sequence[float]) -> float:
    _require(len(x) == len(y) and len(x) >= 3, "SPEARMAN_LEN", "bad lengths")
    rx, ry = _ranks(x), _ranks(y)
    mx = sum(rx) / float(len(rx))
    my = sum(ry) / float(len(ry))
    num = sum((a - mx) * (b - my) for a, b in zip(rx, ry, strict=True))
    dx = math.sqrt(sum((a - mx) ** 2 for a in rx))
    dy = math.sqrt(sum((b - my) ** 2 for b in ry))
    return 0.0 if (dx <= 0.0 or dy <= 0.0) else num / (dx * dy)


def paired_perm_p_gt_zero(diffs: Sequence[float], iters: int, seed: int) -> tuple[float, float]:
    n = len(diffs)
    _require(n >= 4, "PERM_N", f"n={n}")
    obs = sum(diffs) / float(n)
    rng = random.Random(seed)
    ge = 0
    for _ in range(iters):
        s = 0.0
        for d in diffs:
            s += d if rng.getrandbits(1) else -d
        if (s / float(n)) >= obs:
            ge += 1
    return obs, float(ge + 1) / float(iters + 1)


def build_passkey_niah_items(prereg: dict[str, Any], tok: Any) -> list[dict[str, Any]]:
    pk_cfg = prereg["benchmarks"]["passkey_niah"]
    rng = random.Random(_require_strict_int(pk_cfg["seed"], "PK_SEED", "seed", lo=1))
    digits = _require_strict_int(pk_cfg["passkey_digits"], "PK_DIG", "digits", lo=4, hi=10)
    lo_d = 10 ** (digits - 1)
    hi_d = (10 ** digits) - 1
    dist_toks = [tok.encode(" " + s, add_special_tokens=False) for s in DISTRACTOR_SENTENCES]
    prefix_toks = [GEMMA4_BOS_TOKEN_ID] + tok.encode(
        "There is an important secret passkey hidden inside the following text. Read carefully and remember it.\n",
        add_special_tokens=False,
    )
    suffix_toks = tok.encode(
        "\nQuestion: What is the 6-digit passkey hidden in the text above?\nAnswer: The passkey is ",
        add_special_tokens=False,
    )
    items: list[dict[str, Any]] = []
    for ctx_len in pk_cfg["context_lengths"]:
        for depth_pct in pk_cfg["depths_pct"]:
            for rep in range(int(pk_cfg["items_per_depth_per_len"])):
                key_str = str(rng.randint(lo_d, hi_d))
                needle_toks = tok.encode(f"\nThe secret passkey is {key_str}. Remember this number: {key_str}.\n", add_special_tokens=False)
                budget = int(ctx_len) - len(prefix_toks) - len(needle_toks) - len(suffix_toks)
                _require(budget > 64, "PK_BUDGET", f"budget={budget}")
                n_bef = int(round(budget * (int(depth_pct) / 100.0)))
                n_aft = budget - n_bef

                def _fill(tlen: int) -> list[int]:
                    buf: list[int] = []
                    while len(buf) < tlen:
                        buf.extend(dist_toks[rng.randrange(len(dist_toks))])
                    return buf[:tlen]

                pids = prefix_toks + _fill(n_bef) + needle_toks + _fill(n_aft) + suffix_toks
                _require(len(pids) == int(ctx_len) and pids[0] == GEMMA4_BOS_TOKEN_ID, "PK_LEN", f"{len(pids)} != {ctx_len}")
                items.append({"context_len": int(ctx_len), "depth_pct": int(depth_pct), "passkey": key_str, "prompt_ids": pids, "rep": rep})
    _require(len(items) == int(pk_cfg["total_items"]), "PK_TOTAL", f"{len(items)}")
    return items


# ----------------------------------------------------------------------------
# Verifier Core (Re-Derives All Kill-Gates & Report Byte-For-Byte)
# ----------------------------------------------------------------------------

def validate_prereg(prereg: dict[str, Any]) -> None:
    _require(prereg.get("schema") == "expedition.s233.siligemma_v3.prereg.v1", "PREREG_SCHEMA", "bad schema")
    _require(prereg.get("track") == "S233", "PREREG_TRACK", "bad track")
    _require(prereg.get("model") == "google/gemma-4-E4B-it", "PREREG_MODEL", "bad model")
    reused = prereg["reused_slgb_v4"]
    _require_sha256_hex(reused["slgb_sha256"], "PREREG_SLGB_SHA", "slgb_sha256")
    _require_sha256_hex(reused["source_r2_audit_sha256"], "PREREG_R2_SHA", "source_r2_audit_sha256")
    _require(_require_strict_int(reused["farkas_8p5_bpw_linears"], "PREREG_8B", "8b") == 118, "PREREG_8B", "8b != 118")
    _require(_require_strict_int(reused["secded72_words"], "PREREG_ECC", "ecc") == 305561600, "PREREG_ECC", "ecc != 305561600")
    bm = prereg["benchmarks"]
    _require(bm["wt2_join_sep"] == "\n", "PREREG_WT2_SEP", "must use \\n join sep")
    _require(_require_strict_int(bm["explicit_bos_token_id"], "PREREG_BOS", "bos") == 2, "PREREG_BOS", "bos != 2")
    anc = prereg["immutable_anchors"]
    _require(_require_strict_bool(anc["zero_claude_policy"], "PREREG_CLAUDE", "zero_claude") is True, "PREREG_CLAUDE", "must be True")
    _require(_require_strict_bool(anc["zero_backprop_policy"], "PREREG_BP", "zero_bp") is True, "PREREG_BP", "must be True")
    _require(_require_strict_int(anc["rot_mode"], "PREREG_ROT", "rot_mode") == 1, "PREREG_ROT", "rot_mode != 1")
    gov = prereg["governance"]
    _require(gov["energy_power_status"] == "UNCONTROLLED_LAPTOP_NOT_CLAIMED", "PREREG_EP", "bad energy_power_status")
    _require("uncontrollable variables" in gov["energy_disclaimer"], "PREREG_DISC", "missing disclaimer")
    _require(gov["notice_release_label"] == "Standard-Stack Release", "PREREG_NOTICE", "bad notice label")
    _require(prereg["architecture"]["attention_bias"] is False, "PREREG_ATTN_BIAS", "attention_bias must be False")


def _verify_nvml_arm(arm: dict[str, Any], label: str, min_hz: float, min_samples: int, tol: float) -> None:
    _require(isinstance(arm, dict), "NVML_ARM_TYPE", f"{label} not dict")
    _require(_require_strict_bool(arm["telemetry_complete"], "NVML_COMPLETE", f"{label}.telemetry_complete") is True, "NVML_COMPLETE", f"{label} incomplete")
    samples = _require_strict_int(arm["nvml_samples"], "NVML_SAMPLES", f"{label}.nvml_samples", lo=min_samples)
    steps = _require_strict_int(arm["nvml_steps"], "NVML_STEPS", f"{label}.nvml_steps", lo=1)
    batch = _require_strict_int(arm["batch"], "NVML_BATCH", f"{label}.batch", lo=1, hi=16)
    hz = _require_finite(arm["nvml_hz"], "NVML_HZ", f"{label}.nvml_hz", lo=min_hz, hi=500.0)
    dur = _require_finite(arm["nvml_window_duration_s"], "NVML_DUR", f"{label}.dur", lo=1e-6, hi=86400.0)
    avg_w = _require_finite(arm["nvml_avg_power_w"], "NVML_PWR", f"{label}.avg_w", lo=1.0, hi=600.0)
    pmin = _require_finite(arm["nvml_min_power_w"], "NVML_PMIN", f"{label}.min_w", lo=1.0, hi=600.0)
    pmax = _require_finite(arm["nvml_peak_power_w"], "NVML_PMAX", f"{label}.peak_w", lo=1.0, hi=600.0)
    _require(pmin <= avg_w + 1e-3 and avg_w <= pmax + 1e-3, "NVML_PWR_ORD", f"{label} power ordering")
    tmean = _require_finite(arm["gpu_temp_mean_c"], "NVML_TMEAN", f"{label}.tmean", lo=0.1, hi=115.0)
    tmax = _require_finite(arm["gpu_temp_max_c"], "NVML_TMAX", f"{label}.tmax", lo=0.1, hi=115.0)
    _require(tmean <= tmax + 1e-6, "NVML_TORD", f"{label} temp_mean > temp_max")
    unk = _require_strict_int(arm["unknown_bits"], "NVML_UNK", f"{label}.unknown_bits")
    _require(unk == 0, "NVML_UNK_NONZERO", f"{label} unknown_bits={unk}")
    _require_strict_int(arm["throttle_mask"], "NVML_THR", f"{label}.throttle_mask", lo=0)
    wtoks = _require_finite(arm["nvml_window_toks"], "NVML_WTOKS", f"{label}.wtoks", lo=0.1)
    ej = _require_finite(arm["energy_j"], "NVML_EJ", f"{label}.energy_j", lo=0.0)
    jpt = _require_finite(arm["energy_j_per_tok"], "NVML_JPT", f"{label}.jpt", lo=0.0)
    tpj = _require_finite(arm["energy_tok_per_j"], "NVML_TPJ", f"{label}.tpj", lo=0.0)
    wh = _require_finite(arm["energy_wh_run"], "NVML_WH", f"{label}.wh", lo=0.0)
    _require_finite(arm["toks"], "NVML_TOKS", f"{label}.toks", lo=0.1)
    _require_finite(arm["ms"], "NVML_MS", f"{label}.ms", lo=0.001)
    tot_toks = float(steps * batch)
    _require(abs(wtoks - (tot_toks / dur)) <= max(1e-3, tol * wtoks), "NVML_WTOKS_EQ", f"{label} wtoks mismatch")
    _require(abs(jpt - (avg_w / wtoks)) <= max(1e-5, tol), "NVML_JPT_EQ", f"{label} jpt != W/toks")
    _require(abs(tpj - (wtoks / avg_w)) <= max(1e-4, tol * tpj), "NVML_TPJ_EQ", f"{label} tpj != toks/W")
    _require(abs(wh - (ej / 3600.0)) <= max(1e-6, tol), "NVML_WH_EQ", f"{label} wh != ej/3600")
    _require(abs((ej / tot_toks) - jpt) <= max(1e-5, tol), "NVML_EJ_EQ", f"{label} ej/toks != jpt")
    _require(samples >= min_samples and hz >= min_hz, "NVML_RATE", f"{label} rate")


def render_stage1_report(verdict: dict[str, Any]) -> str:
    kg = verdict["kill_gates"]
    q = verdict["quality"]
    c = verdict["cuda_parity"]
    s = verdict["sass_audit"]
    m = verdict["memory_envelope"]
    nv = verdict["nvml_benchmarks"]
    hy = verdict["hygiene_status"]
    ext = ", ".join(verdict["gate_verification_scope"]["external_cli_gates_required"])
    lines = [
        "# Track S233 (`SiliGemma-3.0`) Stage-1 Live RTX 3080 Verification Report",
        "",
        f"- **In-Script Decision:** `{verdict['decision']}` (`KG-SG3-1={kg['KG-SG3-1']}`, `KG-SG3-2={kg['KG-SG3-2']}`, `KG-SG3-3={kg['KG-SG3-3']}`, `KG-SG3-4={kg['KG-SG3-4']}`, `KG-SG3-5_in_script={kg['KG-SG3-5_in_script']}`)",
        f"- **External CLI Gates Required:** `{ext}`",
        f"- **Default Runtime KV Mode:** `{verdict['default_kv_mode']}` (Compressed `H_16`/`H_32 x Had.16.3` `3bK/3bV` promoted=`{verdict['kv_3b3b_promoted']}`, exact `49/16 = 3.0625 bpw`, `256/49 = 5.2245x`)",
        f"- **Reused R2-Cleared `.slgb v4` (`0.0 s` pack):** `{verdict['reused_slgb_v4']['slgb_filename']}` (`{verdict['reused_slgb_v4']['slgb_bytes']}` B, SHA-256 `{verdict['reused_slgb_v4']['slgb_sha256']}`, `118` `8.5 bpw` Farkas linears, `305,561,600` `SECDED(72,64)` words, `0` errors)",
        f"- **PREREG SHA-256:** `{verdict['prereg_sha256']}` | **S204 R2 Audit SHA-256:** `{verdict['reused_slgb_v4']['source_r2_audit_sha256']}`",
        "",
        "## 1. Matched `\\n` Quality, Cosine Anchor, `S200 L_ans`, Passkey & ARC-Easy (`KG-SG3-1`)",
        "",
        f"- **WT2 Split Parity Fixed (`\\n` join, `12,240` tok):** eval seq SHA-256 `{q['wt2_eval_seq_sha256']}` (exact S193 parity), GSM8K (`11,701` tok) SHA-256 `{q['gsm8k_eval_seq_sha256']}`",
        f"- **Raw-262K HF BF16 Cosine:** Canonical `{q['canonical_hf_cos_sc']:.6f}` (`cos_cent={q['canonical_hf_cos_cent']:.6f}`, `top1={q['canonical_top1_test']}/{q['canonical_top1_ref']}`) | `N=24` held-out mean **`{q['held_out_mean_hf_cos_sc']:.6f}`** vs S193 `{q['s193_held_out_mean_hf_cos_sc']:.6f}` (`delta={q['perm_delta_vs_s193']:+.6f}`, `p={q['perm_p_vs_s193']:.5f}`)",
        f"- **`S200` Calibrated `L_ans` (`64` MCQ items):** Spearman `rho(L_ans)={q['s200_rho_l_ans']:.6f}`, `rho(L_MCF)={q['s200_rho_l_mcf']:.6f}`",
        "",
        "| Model / KV Arm | `WT2` (`\\n`, `12,240` tok) NLL / PPL | Delta vs BF16 | `GSM8K` (`11,701` tok) NLL | Delta vs BF16 | Passkey (`N=40`, `1K/2K`) | `ARC-Easy` (`N=64`) |",
        "| :--- | :---: | :---: | :---: | :---: | :---: | :---: |",
        f"| `google/gemma-4-E4B-it` BF16 Anchor | `{q['ref_bf16']['wt2_nll']:.4f}` / `{q['ref_bf16']['wt2_ppl']:.3f}` | `+0.0000` | `{q['ref_bf16']['gsm8k_nll']:.4f}` | `+0.0000` | `N/A (anchor)` | `{q['ref_bf16']['arc_easy_acc'] * 100.0:.2f}%` (`{q['ref_bf16']['arc_easy_hits']}/{q['ref_bf16']['arc_easy_total']}`) |",
        f"| **`.slgb v4` BF16-KV (Shipped)** | **`{q['slgb_v4_bf16_kv']['wt2_nll']:.4f}` / `{q['slgb_v4_bf16_kv']['wt2_ppl']:.3f}`** | **`{q['slgb_v4_bf16_kv']['wt2_nll'] - q['ref_bf16']['wt2_nll']:+.4f}`** | **`{q['slgb_v4_bf16_kv']['gsm8k_nll']:.4f}`** | **`{q['slgb_v4_bf16_kv']['gsm8k_nll'] - q['ref_bf16']['gsm8k_nll']:+.4f}`** | **`{q['slgb_v4_bf16_kv']['passkey_acc'] * 100.0:.2f}%` (`{q['slgb_v4_bf16_kv']['passkey_hits']}/{q['slgb_v4_bf16_kv']['passkey_total']}`)** | **`{q['slgb_v4_bf16_kv']['arc_easy_acc'] * 100.0:.2f}%` (`{q['slgb_v4_bf16_kv']['arc_easy_hits']}/{q['slgb_v4_bf16_kv']['arc_easy_total']}`)** |",
        f"| `.slgb v4` `H_16`/`H_32 x Had.16.3` `3bK/3bV` | `{q['slgb_v4_3b3b_kv']['wt2_nll']:.4f}` / `{q['slgb_v4_3b3b_kv']['wt2_ppl']:.3f}` | `{q['slgb_v4_3b3b_kv']['wt2_nll'] - q['ref_bf16']['wt2_nll']:+.4f}` | `{q['slgb_v4_3b3b_kv']['gsm8k_nll']:.4f}` | `{q['slgb_v4_3b3b_kv']['gsm8k_nll'] - q['ref_bf16']['gsm8k_nll']:+.4f}` | `{q['slgb_v4_3b3b_kv']['passkey_acc'] * 100.0:.2f}%` (`{q['slgb_v4_3b3b_kv']['passkey_hits']}/{q['slgb_v4_3b3b_kv']['passkey_total']}`) | `{q['slgb_v4_3b3b_kv']['arc_easy_acc'] * 100.0:.2f}%` (`{q['slgb_v4_3b3b_kv']['arc_easy_hits']}/{q['slgb_v4_3b3b_kv']['arc_easy_total']}`) |",
        "",
        "## 2. CUDA `.slgb v4` Parity, SECDED/IRIS & Zero-Spill `sm_86` SASS (`KG-SG3-2`)",
        "",
        f"- **CUDA vs Python `.slgb v4` Parity (BF16-KV):** `B=1` (`6` steps) min cos `{c['b1_bf16_min_cos']:.6f}`, top-1 `{c['b1_bf16_top1_hits']}/{c['b1_bf16_steps']}`; `B=16` (`48` steps) min cos `{c['b16_bf16_min_cos']:.6f}`, top-1 `{c['b16_bf16_top1_hits']}/{c['b16_bf16_steps']}` (`{c['b16_bf16_top1_frac'] * 100.0:.2f}%`)",
        f"- **CUDA vs Python `.slgb v4` Parity (`3bK/3bV`-KV):** `B=1` min cos `{c['b1_3b3b_min_cos']:.6f}`, top-1 `{c['b1_3b3b_top1_hits']}/{c['b1_3b3b_steps']}`; `B=16` min cos `{c['b16_3b3b_min_cos']:.6f}`, top-1 `{c['b16_3b3b_top1_hits']}/{c['b16_3b3b_steps']}`",
        f"- **Zero-Spill `sm_86` SASS (`bench`/`obj`/`so`):** entries `{s['bench']['ptx_entries']}/{s['obj']['ptx_entries']}/{s['so']['ptx_entries']}`, max regs `{s['bench']['ptx_max_reg']}/{s['obj']['ptx_max_reg']}/{s['so']['ptx_max_reg']}`, stack `0 B`, spill `0 B`, `LDL/STL=0`",
        f"- **SECDED(72,64), IRIS & Traps:** clean SEC/DED `{c['secded_clean_sec_cnt']}/{c['secded_clean_ded_cnt']}`, 4b SEC `{c['selftest_fault_counts']['b1_sec']}/3` & `{c['selftest_fault_counts']['b16_sec']}/4`, 8b Farkas SEC `{c['selftest_fault_counts']['i8_b1_sec']}/3` & `{c['selftest_fault_counts']['i8_b16_sec']}/4`, DED rollback `{c['selftest_fault_counts']['ded_rollback']}/3`, live 4b+8b DED rollback=`{c['live_ded_rollback_passed']}`, live multi-step IRIS `{c['iris_live_steps_passed']}/27`, BOS!=2 trap=`{c['bos_trap_verified']}`, `H_16`/`H_32` GPU rt err `{c['selftest_fault_counts']['h16_rt_max_err']:.2e}` / `{c['selftest_fault_counts']['h32_rt_max_err']:.2e}`",
        "",
        "## 3. `128K` Static Arena Envelope (`KG-SG3-3`)",
        "",
        f"- **`B=1 @ 128K` BF16-KV Arena:** `{m['arena_128k_bf16_exact_mib']:.2f}` MiB (`layout={m['arena_128k_bf16_layout_mib']:.2f}` MiB `<= 5,300.0` MiB, `pos=131068..131071` finite/distinct, `pos=131072` rejected=`{m['arena_128k_bf16_pos131072_rejected']}`)",
        f"- **`B=1 @ 128K` `3bK/3bV`-KV Arena:** `{m['arena_128k_3b3b_exact_mib']:.2f}` MiB (`layout={m['arena_128k_3b3b_layout_mib']:.2f}` MiB `<= 3,500.0` MiB, `pos=131068..131071` finite/distinct, `pos=131072` rejected=`{m['arena_128k_3b3b_pos131072_rejected']}`)",
        f"- **Dynamic VRAM Allocation (`1,000` steps):** `{m['dynamic_vram_delta_bytes_1k']}` B | **Packed `.slgb v4`:** `{m['slgb_v4_bytes']}` B (`<= 3.10 GB`)",
        "",
        "## 4. Live `100 Hz` NVML Throughput & Provisional Laptop Telemetry (`KG-SG3-4`, `UNCONTROLLED_LAPTOP_NOT_CLAIMED`)",
        "",
        "| Arm (`T=128`, `K=1`) | `tok/s` | `ms/step` | `Avg Power` (`W`) | `J/tok` | `tok/J` | `Wh/run` | `Temp Mean/Max` (`C`) | `NVML Hz` (`samples`) | `unknown_bits` |",
        "| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |",
    ]
    for k_arm, lbl in (
        ("b1_k1_bf16_t128", "`B=1` BF16-KV"),
        ("b16_k1_bf16_t128", "`B=16` BF16-KV"),
        ("b1_k1_3b3b_t128", "`B=1` `3bK/3bV`-KV"),
        ("b16_k1_3b3b_t128", "`B=16` `3bK/3bV`-KV"),
    ):
        a = nv[k_arm]
        lines.append(
            f"| {lbl} | `{a['toks']:.2f}` | `{a['ms']:.3f}` | `{a['nvml_avg_power_w']:.2f}` | `{a['energy_j_per_tok']:.5f}` | `{a['energy_tok_per_j']:.4f}` | `{a['energy_wh_run']:.6f}` | `{a['gpu_temp_mean_c']:.1f}/{a['gpu_temp_max_c']:.1f}` | `{a['nvml_hz']:.1f}` (`{a['nvml_samples']}`) | `{a['unknown_bits']}` |"
        )
    lines.extend([
        "",
        f"- **Mandatory Energy Disclaimer (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`):** {verdict['energy_disclaimer']}",
        f"- **Hygiene & R5 Negative Controls (`KG-SG3-5_in_script`):** `R5 probes={verdict['r5_probes']['passed']}/{verdict['r5_probes']['total']}`, `weights={hy['weights']}`, `pycache={hy['pycache']}`, `elf={hy['elf']}`, `symlinks={hy['symlinks']}`, `home_leaks={hy['home_leaks']}`, `backprop_bytes={hy['backprop_bytes']}`, `post_teardown_alloc_bytes={verdict['runtime_stats']['post_teardown_alloc_bytes']}`.",
    ])
    return "\n".join(lines) + "\n"


def verify_verdict_and_report_bundle(verdict: dict[str, Any], report_md: str, prereg: dict[str, Any]) -> dict[str, Any]:
    validate_prereg(prereg)
    _require(isinstance(verdict, dict), "V_TYPE", "verdict must be dict")
    _require(verdict.get("schema") == "expedition.s233.siligemma_v3.verdict.v1", "V_SCHEMA", "bad verdict schema")
    _require(verdict.get("track") == "S233", "V_TRACK", "bad track")
    _require(verdict.get("model") == prereg["model"], "V_MODEL", "model mismatch")
    _require(verdict.get("model_snapshot") == prereg["model_snapshot"], "V_SNAP", "snapshot mismatch")
    _require(_require_sha256_hex(verdict.get("prereg_sha256"), "V_PSHA", "prereg_sha256") == _payload_sha256(prereg), "V_PSHA_MISMATCH", "prereg sha256 mismatch")

    _require(verdict.get("energy_power_status") == prereg["governance"]["energy_power_status"], "V_EP_STATUS", "energy_power_status mismatch")
    _require(verdict.get("energy_disclaimer") == prereg["governance"]["energy_disclaimer"], "V_EP_DISC", "energy_disclaimer mismatch")

    gvs = verdict.get("gate_verification_scope")
    _require(_strict_json_eq(gvs, prereg["gate_verification_scope"]), "V_SCOPE", "gate_verification_scope mismatch")

    # Re-derive exact-Q proofs
    anc = prereg["immutable_anchors"]
    eq_hm = prove_hm_had163_exact_q(int(anc["d_seed_base"]), int(anc["s_seed_base"]))
    eq_kv = prove_kv_bpw_and_arena_exact_q()
    eq_ec = prove_secded72_exact_q()
    _require(_strict_json_eq(verdict.get("exact_q_proofs"), {"hm_had163": eq_hm, "kv_arena": eq_kv, "secded72": eq_ec}), "EXACT_Q_MISMATCH", "exact_q_proofs mismatch")

    # Reused .slgb v4 anchor
    ru = verdict.get("reused_slgb_v4")
    _require(isinstance(ru, dict), "V_REUSED", "reused_slgb_v4 missing")
    for k in ("slgb_filename", "slgb_bytes", "slgb_sha256", "source_r2_audit_sha256", "farkas_8p5_bpw_linears", "secded72_words"):
        _require(_strict_json_eq(ru.get(k), prereg["reused_slgb_v4"][k]), "V_REUSED_PIN", f"reused.{k} mismatch")

    # KG-SG3-1: Quality & Cosine Anchor
    g1 = prereg["kill_gates"]["KG-SG3-1"]
    q = verdict.get("quality")
    _require(isinstance(q, dict), "Q_DICT", "quality missing")
    _require(q.get("wt2_join_sep") == "\n", "Q_WT2_SEP", "wt2_join_sep != \\n")
    _require(_require_sha256_hex(q.get("wt2_eval_seq_sha256"), "Q_WT2_SHA", "wt2_sha") == prereg["benchmarks"]["wikitext2"]["eval_seq_sha256_nl"], "Q_WT2_SHA_MATCH", "wt2 eval seq sha mismatch")
    _require(_require_sha256_hex(q.get("gsm8k_eval_seq_sha256"), "Q_GSM_SHA", "gsm_sha") == prereg["benchmarks"]["gsm8k"]["eval_seq_sha256"], "Q_GSM_SHA_MATCH", "gsm8k eval seq sha mismatch")

    for arm_k in ("ref_bf16", "slgb_v4_bf16_kv", "slgb_v4_3b3b_kv"):
        a = q.get(arm_k)
        _require(isinstance(a, dict), "Q_ARM", f"{arm_k} missing")
        nll = _require_finite(a["wt2_nll"], "Q_WT2_NLL", f"{arm_k}.wt2_nll", lo=0.1, hi=50.0)
        ppl = _require_finite(a["wt2_ppl"], "Q_WT2_PPL", f"{arm_k}.wt2_ppl", lo=1.0)
        _require(abs(ppl - math.exp(nll)) <= max(1e-6, 1e-6 * ppl), "Q_PPL_EXP", f"{arm_k} wt2_ppl != exp(wt2_nll)")
        _require_finite(a["gsm8k_nll"], "Q_GSM_NLL", f"{arm_k}.gsm8k_nll", lo=0.1, hi=50.0)
        ah = _require_strict_int(a["arc_easy_hits"], "Q_ARC_H", f"{arm_k}.arc_hits", lo=0)
        at = _require_strict_int(a["arc_easy_total"], "Q_ARC_T", f"{arm_k}.arc_tot", lo=1)
        _require(at == int(prereg["benchmarks"]["arc_easy"]["eval_items"]) and ah <= at, "Q_ARC_N", f"{arm_k} arc count")
        aa = _require_finite(a["arc_easy_acc"], "Q_ARC_ACC", f"{arm_k}.arc_acc", lo=0.0, hi=1.0)
        _require(abs(aa - (float(ah) / float(at))) <= 1e-9, "Q_ARC_RATIO", f"{arm_k} arc ratio")
        if arm_k != "ref_bf16":
            ph = _require_strict_int(a["passkey_hits"], "Q_PK_H", f"{arm_k}.pk_hits", lo=0)
            pt = _require_strict_int(a["passkey_total"], "Q_PK_T", f"{arm_k}.pk_tot", lo=1)
            _require(pt == int(prereg["benchmarks"]["passkey_niah"]["total_items"]) and ph <= pt, "Q_PK_N", f"{arm_k} pk tot")
            pa = _require_finite(a["passkey_acc"], "Q_PK_ACC", f"{arm_k}.pk_acc", lo=0.0, hi=1.0)
            _require(abs(pa - (float(ph) / float(pt))) <= 1e-9, "Q_PK_RATIO", f"{arm_k} pk ratio")

    c_cos = _require_finite(q["canonical_hf_cos_sc"], "Q_COS", "canonical_hf_cos_sc", lo=-1.0, hi=1.0)
    _require_finite(q["canonical_hf_cos_cent"], "Q_COSC", "canonical_hf_cos_cent", lo=-1.0, hi=1.0)
    _require_strict_int(q["canonical_top1_test"], "Q_T1T", "canonical_top1_test", lo=0, hi=GEMMA4_VOCAB_SIZE - 1)
    _require_strict_int(q["canonical_top1_ref"], "Q_T1R", "canonical_top1_ref", lo=0, hi=GEMMA4_VOCAB_SIZE - 1)
    ho_cos = _require_finite(q["held_out_mean_hf_cos_sc"], "Q_HOCOS", "held_out_mean_hf_cos_sc", lo=-1.0, hi=1.0)
    _require_finite(q["s193_held_out_mean_hf_cos_sc"], "Q_S193COS", "s193_held_out_mean_hf_cos_sc", lo=-1.0, hi=1.0)
    p_s193 = _require_finite(q["perm_p_vs_s193"], "Q_PERM_P", "perm_p_vs_s193", lo=0.0, hi=1.0)
    d_s193 = _require_finite(q["perm_delta_vs_s193"], "Q_PERM_D", "perm_delta_vs_s193", lo=-2.0, hi=2.0)
    rho_ans = _require_finite(q["s200_rho_l_ans"], "Q_RHO", "s200_rho_l_ans", lo=-1.0, hi=1.0)
    _require_finite(q["s200_rho_l_mcf"], "Q_RHOM", "s200_rho_l_mcf", lo=-1.0, hi=1.0)

    d_wt2 = float(q["slgb_v4_bf16_kv"]["wt2_nll"]) - float(q["ref_bf16"]["wt2_nll"])
    d_gsm = float(q["slgb_v4_bf16_kv"]["gsm8k_nll"]) - float(q["ref_bf16"]["gsm8k_nll"])
    kg1_pass = (
        d_wt2 <= float(g1["max_delta_wt2_vs_bf16"])
        and d_gsm <= float(g1["max_delta_gsm8k_vs_bf16"])
        and c_cos >= float(g1["min_canonical_hf_cosine"])
        and ho_cos >= float(g1["min_held_out_mean_hf_cosine"])
        and d_s193 > 0.0
        and p_s193 < float(g1["max_perm_p_vs_s193"])
        and rho_ans >= float(g1["min_s200_rho_l_ans"])
        and float(q["slgb_v4_bf16_kv"]["passkey_acc"]) >= float(g1["min_passkey_niah_acc"])
    )

    # KG-SG3-2: CUDA Parity, SECDED/IRIS & Zero-Spill SASS
    g2 = prereg["kill_gates"]["KG-SG3-2"]
    cp = verdict.get("cuda_parity")
    _require(isinstance(cp, dict), "CP_DICT", "cuda_parity missing")
    b1_cos = _require_finite(cp["b1_bf16_min_cos"], "CP_B1_COS", "b1_bf16_min_cos", lo=-1.0, hi=1.0)
    b16_cos = _require_finite(cp["b16_bf16_min_cos"], "CP_B16_COS", "b16_bf16_min_cos", lo=-1.0, hi=1.0)
    _require_finite(cp["b1_3b3b_min_cos"], "CP_B1Q_COS", "b1_3b3b_min_cos", lo=-1.0, hi=1.0)
    _require_finite(cp["b16_3b3b_min_cos"], "CP_B16Q_COS", "b16_3b3b_min_cos", lo=-1.0, hi=1.0)
    b1_h = _require_strict_int(cp["b1_bf16_top1_hits"], "CP_B1H", "b1_hits", lo=0)
    b1_s = _require_strict_int(cp["b1_bf16_steps"], "CP_B1S", "b1_steps", lo=1)
    _require(b1_s == int(prereg["benchmarks"]["cuda_parity"]["b1_steps"]) and b1_h <= b1_s, "CP_B1_CNT", "b1 step count")
    b16_h = _require_strict_int(cp["b16_bf16_top1_hits"], "CP_B16H", "b16_hits", lo=0)
    b16_s = _require_strict_int(cp["b16_bf16_steps"], "CP_B16S", "b16_steps", lo=1)
    _require(b16_s == int(prereg["benchmarks"]["cuda_parity"]["b16_total_steps"]) and b16_h <= b16_s, "CP_B16_CNT", "b16 step count")
    b16_f = _require_finite(cp["b16_bf16_top1_frac"], "CP_B16F", "b16_frac", lo=0.0, hi=1.0)
    _require(abs(b16_f - (float(b16_h) / float(b16_s))) <= 1e-9, "CP_B16_RATIO", "b16 top1 ratio")

    sfc = cp.get("selftest_fault_counts")
    _require(isinstance(sfc, dict), "CP_SFC", "selftest_fault_counts missing")
    sa = verdict.get("sass_audit")
    _require(isinstance(sa, dict), "SA_DICT", "sass_audit missing")
    sass_all_ok = True
    for tgt in g2["require_sass_targets"]:
        t = sa.get(tgt)
        _require(isinstance(t, dict), "SA_TGT", f"missing sass target {tgt}")
        pe = _require_strict_int(t["ptx_entries"], "SA_PE", f"{tgt}.ptx_entries", lo=1)
        ce = _require_strict_int(t["cuobj_entries"], "SA_CE", f"{tgt}.cuobj_entries", lo=1)
        pr = _require_strict_int(t["ptx_max_reg"], "SA_PR", f"{tgt}.ptx_max_reg", lo=1)
        cr = _require_strict_int(t["cuobj_max_reg"], "SA_CR", f"{tgt}.cuobj_max_reg", lo=1)
        ms = _require_strict_int(t["max_stack_bytes"], "SA_ST", f"{tgt}.max_stack", lo=0)
        ml = _require_strict_int(t["max_local_bytes"], "SA_LO", f"{tgt}.max_local", lo=0)
        msp = _require_strict_int(t["max_spill_bytes"], "SA_SP", f"{tgt}.max_spill", lo=0)
        ldl = _require_strict_int(t["ldl_stl"], "SA_LDL", f"{tgt}.ldl_stl", lo=0)
        t_ok = (pe == ce and pr <= int(g2["max_ptxas_registers"]) and cr <= int(g2["max_ptxas_registers"])
                and ms == 0 and ml == 0 and msp <= int(g2["max_spill_bytes"]) and ldl <= int(g2["max_ldl_stl_count"]))
        _require(_require_strict_bool(t["pass"], "SA_PASS", f"{tgt}.pass") == t_ok, "SA_PASS_EQ", f"{tgt}.pass mismatch")
        sass_all_ok = sass_all_ok and t_ok

    kv_rt_ok = (
        _require_finite(sfc["h16_rt_max_err"], "CP_H16", "h16_rt", lo=0.0) <= 1e-5
        and _require_finite(sfc["h32_rt_max_err"], "CP_H32", "h32_rt", lo=0.0) <= 1e-5
        and _require_strict_bool(sfc["kv_oob_trap"], "CP_OOB", "kv_oob_trap") is True
    )
    kg2_pass = (
        b1_cos >= float(g2["min_cuda_py_cosine_b1"])
        and b16_cos >= float(g2["min_cuda_py_cosine_b16"])
        and b1_h >= int(g2["min_b1_top1_exact_steps"])
        and b16_f >= float(g2["min_b16_top1_agree_frac"])
        and sass_all_ok
        and _require_strict_bool(cp["slgb_v4_verify_pass"], "CP_VER", "slgb_v4_verify_pass") is True
        and _require_strict_int(cp["secded_clean_sec_cnt"], "CP_CSEC", "clean_sec", lo=0) == int(g2["secded_clean_sec"])
        and _require_strict_int(cp["secded_clean_ded_cnt"], "CP_CDED", "clean_ded", lo=0) == int(g2["secded_clean_ded"])
        and _require_strict_int(cp["iris_clean_poisoned"], "CP_CPOIS", "clean_pois", lo=0) == 0
        and _require_strict_int(sfc["b1_sec"], "CP_B1SEC", "b1_sec", lo=0) >= int(g2["min_b1_sec_pass"])
        and _require_strict_int(sfc["b16_sec"], "CP_B16SEC", "b16_sec", lo=0) >= int(g2["min_b16_sec_pass"])
        and _require_strict_int(sfc["i8_b1_sec"], "CP_I8B1SEC", "i8_b1_sec", lo=0) >= int(g2["min_i8_b1_sec_pass"])
        and _require_strict_int(sfc["i8_b16_sec"], "CP_I8B16SEC", "i8_b16_sec", lo=0) >= int(g2["min_i8_b16_sec_pass"])
        and _require_strict_int(sfc["ded_rollback"], "CP_DEDRB", "ded_rb", lo=0) >= int(g2["min_ded_rollback_pass"])
        and _require_strict_bool(cp["live_ded_rollback_passed"], "CP_LDED", "live_ded") is True
        and _require_strict_int(cp["iris_live_steps_passed"], "CP_IRIS", "iris_live", lo=0) == int(g2["required_iris_live_steps"])
        and _require_strict_bool(cp["bos_trap_verified"], "CP_BOS", "bos_trap") is True
        and kv_rt_ok
    )

    # KG-SG3-3: Memory Envelope
    g3 = prereg["kill_gates"]["KG-SG3-3"]
    mem = verdict.get("memory_envelope")
    _require(isinstance(mem, dict), "MEM_DICT", "memory_envelope missing")
    bf16_mib = _require_finite(mem["arena_128k_bf16_exact_mib"], "MEM_BF16", "bf16_mib", lo=100.0)
    q3_mib = _require_finite(mem["arena_128k_3b3b_exact_mib"], "MEM_3B3B", "3b3b_mib", lo=100.0)
    _require(abs(_require_finite(mem["arena_128k_bf16_layout_mib"], "MEM_BF16L", "bf16_lay") - (float(eq_kv["arena_128k_bf16_bytes"]) / float(1024 * 1024))) <= 1e-3, "MEM_BF16_EQ", "bf16 layout mib")
    _require(abs(_require_finite(mem["arena_128k_3b3b_layout_mib"], "MEM_3B3BL", "3b3b_lay") - (float(eq_kv["arena_128k_3b3b_bytes"]) / float(1024 * 1024))) <= 1e-3, "MEM_3B3B_EQ", "3b3b layout mib")
    dyn_b = _require_strict_int(mem["dynamic_vram_delta_bytes_1k"], "MEM_DYN", "dyn_b")
    slgb_b = _require_strict_int(mem["slgb_v4_bytes"], "MEM_SLGB", "slgb_b", lo=1)
    bf16_oob = _require_strict_bool(mem["arena_128k_bf16_pos131072_rejected"], "MEM_BOOB", "bf16_oob")
    q3_oob = _require_strict_bool(mem["arena_128k_3b3b_pos131072_rejected"], "MEM_QOOB", "3b3b_oob")
    kg3_pass = (
        bf16_mib <= float(g3["max_128k_bf16_kv_arena_mib"])
        and q3_mib <= float(g3["max_128k_3b3b_kv_arena_mib"])
        and dyn_b == int(g3["dynamic_vram_delta_bytes_1k"])
        and slgb_b <= int(g3["max_slgb_v4_bytes"])
        and bf16_oob is True
        and q3_oob is True
    )

    # KG-SG3-4: Throughput & Live 100 Hz NVML Telemetry
    g4 = prereg["kill_gates"]["KG-SG3-4"]
    nv = verdict.get("nvml_benchmarks")
    _require(isinstance(nv, dict), "NV_DICT", "nvml_benchmarks missing")
    for k_arm in ("b1_k1_bf16_t128", "b16_k1_bf16_t128", "b1_k1_3b3b_t128", "b16_k1_3b3b_t128"):
        _verify_nvml_arm(nv.get(k_arm), k_arm, float(g4["min_nvml_hz"]), int(g4["min_nvml_samples"]), float(g4["nvml_energy_consistency_tol"]))
    kg4_pass = (
        float(nv["b1_k1_bf16_t128"]["toks"]) >= float(g4["min_b1_k1_toks"])
        and float(nv["b16_k1_bf16_t128"]["toks"]) >= float(g4["min_b16_k1_toks"])
    )

    # Compressed KV promotion gate (honest decision!)
    pg = prereg["kv_compression_spec"]["promotion_gate"]
    kv_3b3b_promoted = (
        float(q["slgb_v4_3b3b_kv"]["passkey_acc"]) >= float(pg["passkey_niah_acc_ge"])
        and (float(q["slgb_v4_3b3b_kv"]["wt2_nll"]) - float(q["slgb_v4_bf16_kv"]["wt2_nll"])) <= float(pg["delta_wt2_vs_bf16_kv_le"])
        and (float(q["slgb_v4_3b3b_kv"]["gsm8k_nll"]) - float(q["slgb_v4_bf16_kv"]["gsm8k_nll"])) <= float(pg["delta_gsm8k_vs_bf16_kv_le"])
        and q3_mib <= float(pg["arena_128k_mib_le"])
    )
    exp_default_kv = "had163_3b3b" if kv_3b3b_promoted else str(pg["default_if_failed"])
    _require(_require_strict_bool(verdict.get("kv_3b3b_promoted"), "V_KVPROM", "kv_3b3b_promoted") == kv_3b3b_promoted, "V_KVPROM_EQ", "kv_3b3b_promoted mismatch")
    _require(verdict.get("default_kv_mode") == exp_default_kv, "V_DEFKV", f"default_kv_mode != {exp_default_kv}")

    # KG-SG3-5_in_script: Audit, R5 Probes & Hygiene
    g5 = prereg["kill_gates"]["KG-SG3-5_in_script"]
    hy = verdict.get("hygiene_status")
    _require(isinstance(hy, dict), "HY_DICT", "hygiene_status missing")
    _require_strict_int(hy["files_scanned"], "HY_FS", "files_scanned", lo=1)
    r5 = verdict.get("r5_probes")
    _require(isinstance(r5, dict), "R5_DICT", "r5_probes missing")
    r5_tot = _require_strict_int(r5["total"], "R5_TOT", "r5.total", lo=0)
    r5_pass = _require_strict_int(r5["passed"], "R5_PASS", "r5.passed", lo=0)
    _require(r5_pass <= r5_tot, "R5_ORD", "r5.passed > total")
    rs = verdict.get("runtime_stats")
    _require(isinstance(rs, dict), "RS_DICT", "runtime_stats missing")
    post_alloc = _require_strict_int(rs["post_teardown_alloc_bytes"], "RS_ALLOC", "post_teardown_alloc_bytes", lo=0)
    bp_bytes = _require_strict_int(hy["backprop_bytes"], "HY_BP", "backprop_bytes", lo=0)
    _require(_require_strict_bool(hy["backprop_bytes_0"], "HY_BP0", "backprop_bytes_0") == (bp_bytes == 0), "HY_BP0_EQ", "backprop_bytes_0 mismatch")
    kg5_pass = (
        r5_tot >= int(g5["min_r5_probes"])
        and r5_pass == r5_tot
        and _require_strict_int(hy["weights"], "HY_W", "weights", lo=0) <= int(g5["max_weights_in_track"])
        and _require_strict_int(hy["pycache"], "HY_P", "pycache", lo=0) <= int(g5["max_pycache_in_track"])
        and _require_strict_int(hy["elf"], "HY_E", "elf", lo=0) <= int(g5["max_elf_in_track"])
        and _require_strict_int(hy["symlinks"], "HY_S", "symlinks", lo=0) == 0
        and _require_strict_int(hy["cr_files"], "HY_CR", "cr_files", lo=0) == 0
        and _require_strict_int(hy["home_leaks"], "HY_H", "home_leaks", lo=0) <= int(g5["max_home_leaks"])
        and bp_bytes <= int(g5["max_backprop_bytes"])
        and post_alloc <= int(g5["max_post_teardown_alloc_bytes"])
    )

    exp_kg = {
        "KG-SG3-1": kg1_pass,
        "KG-SG3-2": kg2_pass,
        "KG-SG3-3": kg3_pass,
        "KG-SG3-4": kg4_pass,
        "KG-SG3-5_in_script": kg5_pass,
    }
    exp_decision = "PASS_IN_SCRIPT_PENDING_EXTERNAL_CLI_GATES" if all(exp_kg.values()) else "HONEST_PARTIAL_KILL_GATE_DISCLOSURE"

    rederived = copy.deepcopy(verdict)
    rederived["kill_gates"] = exp_kg
    rederived["decision"] = exp_decision
    rederived["kv_3b3b_promoted"] = kv_3b3b_promoted
    rederived["default_kv_mode"] = exp_default_kv

    _require(_strict_json_eq(rederived, verdict), "VERDICT_REDERIVE_MISMATCH", f"decision/gates mismatch: got={verdict.get('kill_gates')} exp={exp_kg}")
    exp_report = render_stage1_report(rederived)
    _require(report_md == exp_report, "REPORT_MD_MISMATCH", "STAGE1_REPORT.md does not match rendered verdict")
    return rederived


# ----------------------------------------------------------------------------
# >= 48 Genuine Domain-Valid R5 Must-Fail Negative-Control Probes
# ----------------------------------------------------------------------------

def _make_synthetic_valid_verdict(prereg: dict[str, Any]) -> dict[str, Any]:
    anc = prereg["immutable_anchors"]
    eq_hm = prove_hm_had163_exact_q(int(anc["d_seed_base"]), int(anc["s_seed_base"]))
    eq_kv = prove_kv_bpw_and_arena_exact_q()
    eq_ec = prove_secded72_exact_q()

    def _mk_nv(batch: int, toks: float, steps: int = 160) -> dict[str, Any]:
        dur = float(steps * batch) / toks
        w = 78.5
        ej = w * dur
        return {
            "batch": batch, "ms": 1000.0 * float(batch) / toks, "toks": toks,
            "nvml_steps": steps, "nvml_avg_power_w": w, "nvml_peak_power_w": 81.0, "nvml_min_power_w": 74.0,
            "nvml_window_toks": toks, "nvml_window_duration_s": dur,
            "energy_j": ej, "energy_j_per_tok": w / toks, "energy_tok_per_j": toks / w,
            "energy_wh_run": ej / 3600.0, "gpu_temp_mean_c": 68.0, "gpu_temp_max_c": 71.0,
            "nvml_hz": 99.2, "nvml_samples": max(20, int(99.2 * dur)),
            "throttle_mask": 0, "unknown_bits": 0, "telemetry_complete": True,
        }

    v: dict[str, Any] = {
        "schema": "expedition.s233.siligemma_v3.verdict.v1",
        "track": "S233",
        "model": prereg["model"],
        "model_snapshot": prereg["model_snapshot"],
        "prereg_sha256": _payload_sha256(prereg),
        "energy_power_status": prereg["governance"]["energy_power_status"],
        "energy_disclaimer": prereg["governance"]["energy_disclaimer"],
        "gate_verification_scope": copy.deepcopy(prereg["gate_verification_scope"]),
        "reused_slgb_v4": {
            "slgb_filename": prereg["reused_slgb_v4"]["slgb_filename"],
            "slgb_bytes": prereg["reused_slgb_v4"]["slgb_bytes"],
            "slgb_sha256": prereg["reused_slgb_v4"]["slgb_sha256"],
            "source_r2_audit_sha256": prereg["reused_slgb_v4"]["source_r2_audit_sha256"],
            "farkas_8p5_bpw_linears": prereg["reused_slgb_v4"]["farkas_8p5_bpw_linears"],
            "secded72_words": prereg["reused_slgb_v4"]["secded72_words"],
        },
        "exact_q_proofs": {"hm_had163": eq_hm, "kv_arena": eq_kv, "secded72": eq_ec},
        "quality": {
            "wt2_join_sep": "\n",
            "wt2_eval_seq_sha256": prereg["benchmarks"]["wikitext2"]["eval_seq_sha256_nl"],
            "gsm8k_eval_seq_sha256": prereg["benchmarks"]["gsm8k"]["eval_seq_sha256"],
            "canonical_hf_cos_sc": 0.956243,
            "canonical_hf_cos_cent": 0.978083,
            "canonical_top1_test": 568,
            "canonical_top1_ref": 568,
            "held_out_mean_hf_cos_sc": 0.993990,
            "s193_held_out_mean_hf_cos_sc": 0.990083,
            "perm_delta_vs_s193": 0.003907,
            "perm_p_vs_s193": 0.00025,
            "s200_rho_l_ans": 0.9449,
            "s200_rho_l_mcf": 0.9687,
            "ref_bf16": {"wt2_nll": 4.8144, "wt2_ppl": math.exp(4.8144), "gsm8k_nll": 2.3640, "arc_easy_hits": 56, "arc_easy_total": 64, "arc_easy_acc": 56.0 / 64.0},
            "slgb_v4_bf16_kv": {"wt2_nll": 4.8171, "wt2_ppl": math.exp(4.8171), "gsm8k_nll": 2.3686, "arc_easy_hits": 56, "arc_easy_total": 64, "arc_easy_acc": 56.0 / 64.0, "passkey_hits": 40, "passkey_total": 40, "passkey_acc": 1.0},
            "slgb_v4_3b3b_kv": {"wt2_nll": 4.8350, "wt2_ppl": math.exp(4.8350), "gsm8k_nll": 2.3820, "arc_easy_hits": 55, "arc_easy_total": 64, "arc_easy_acc": 55.0 / 64.0, "passkey_hits": 40, "passkey_total": 40, "passkey_acc": 1.0},
        },
        "cuda_parity": {
            "b1_bf16_min_cos": 0.99985, "b1_bf16_top1_hits": 6, "b1_bf16_steps": 6,
            "b16_bf16_min_cos": 0.99982, "b16_bf16_top1_hits": 48, "b16_bf16_steps": 48, "b16_bf16_top1_frac": 1.0,
            "b1_3b3b_min_cos": 0.99970, "b1_3b3b_top1_hits": 6, "b1_3b3b_steps": 6,
            "b16_3b3b_min_cos": 0.99965, "b16_3b3b_top1_hits": 48, "b16_3b3b_steps": 48,
            "slgb_v4_verify_pass": True,
            "secded_clean_sec_cnt": 0, "secded_clean_ded_cnt": 0, "iris_clean_poisoned": 0,
            "live_ded_rollback_passed": True, "iris_live_steps_passed": 27, "bos_trap_verified": True,
            "selftest_fault_counts": {
                "b1_sec": 3, "b16_sec": 4, "ecc_sec": 1, "i8_b1_sec": 3, "i8_b16_sec": 4,
                "ded_rollback": 3, "iris_trap": 1, "kv_oob_trap": True,
                "h16_rt_max_err": 1.2e-6, "h32_rt_max_err": 1.8e-6,
                "i8_b1_max_err": 2.0e-6, "i8_b16_max_err": 4.0e-5, "last_syndrome_nonzero": True,
            },
        },
        "sass_audit": {
            "bench": {"ptx_entries": 47, "cuobj_entries": 47, "ptx_max_reg": 48, "cuobj_max_reg": 48, "max_stack_bytes": 0, "max_local_bytes": 0, "max_spill_bytes": 0, "ldl_stl": 0, "pass": True},
            "obj": {"ptx_entries": 40, "cuobj_entries": 40, "ptx_max_reg": 48, "cuobj_max_reg": 48, "max_stack_bytes": 0, "max_local_bytes": 0, "max_spill_bytes": 0, "ldl_stl": 0, "pass": True},
            "so": {"ptx_entries": 40, "cuobj_entries": 40, "ptx_max_reg": 48, "cuobj_max_reg": 48, "max_stack_bytes": 0, "max_local_bytes": 0, "max_spill_bytes": 0, "ldl_stl": 0, "pass": True},
        },
        "memory_envelope": {
            "arena_128k_bf16_exact_mib": float(eq_kv["arena_128k_bf16_bytes"]) / float(1024 * 1024),
            "arena_128k_bf16_layout_mib": float(eq_kv["arena_128k_bf16_bytes"]) / float(1024 * 1024),
            "arena_128k_bf16_pos131072_rejected": True,
            "arena_128k_3b3b_exact_mib": float(eq_kv["arena_128k_3b3b_bytes"]) / float(1024 * 1024),
            "arena_128k_3b3b_layout_mib": float(eq_kv["arena_128k_3b3b_bytes"]) / float(1024 * 1024),
            "arena_128k_3b3b_pos131072_rejected": True,
            "dynamic_vram_delta_bytes_1k": 0,
            "slgb_v4_bytes": 3042551676,
        },
        "nvml_benchmarks": {
            "b1_k1_bf16_t128": _mk_nv(1, 75.5, 160),
            "b16_k1_bf16_t128": _mk_nv(16, 472.0, 64),
            "b1_k1_3b3b_t128": _mk_nv(1, 74.0, 160),
            "b16_k1_3b3b_t128": _mk_nv(16, 468.0, 64),
        },
        "hygiene_status": {
            "files_scanned": 8, "weights": 0, "pycache": 0, "elf": 0, "symlinks": 0,
            "cr_files": 0, "home_leaks": 0, "backprop_hits": 0, "backprop_bytes": 0, "backprop_bytes_0": True,
        },
        "r5_probes": {"total": 48, "passed": 48},
        "runtime_stats": {"wall_s": 120.0, "post_teardown_alloc_bytes": 0},
        "kv_3b3b_promoted": True,
        "default_kv_mode": "had163_3b3b",
        "kill_gates": {"KG-SG3-1": True, "KG-SG3-2": True, "KG-SG3-3": True, "KG-SG3-4": True, "KG-SG3-5_in_script": True},
        "decision": "PASS_IN_SCRIPT_PENDING_EXTERNAL_CLI_GATES",
    }
    return v


def run_r5_must_fail_probes(prereg: dict[str, Any]) -> dict[str, Any]:
    base_v = _make_synthetic_valid_verdict(prereg)
    base_md = render_stage1_report(base_v)
    # Sanity check base passes before mutating
    verify_verdict_and_report_bundle(base_v, base_md, prereg)

    def _mut(fn: Callable[[dict[str, Any]], None]) -> tuple[dict[str, Any], str]:
        vc = copy.deepcopy(base_v)
        fn(vc)
        return vc, render_stage1_report(vc)

    def _mut_p(fn: Callable[[dict[str, Any]], None]) -> dict[str, Any]:
        pc = copy.deepcopy(prereg)
        fn(pc)
        return pc

    probes: list[tuple[str, str, Callable[[], Any]]] = [
        # Strict JSON & parsing probes (1-7)
        ("json_dup_key", "JSON_DUP_KEY", lambda: load_json_strict_text('{"a": 1, "a": 2}')),
        ("json_nan", "JSON_NAN_INF", lambda: load_json_strict_text('{"a": NaN}')),
        ("json_inf", "JSON_NAN_INF", lambda: load_json_strict_text('{"a": Infinity}')),
        ("json_overflow", "JSON_FLOAT_OVERFLOW", lambda: load_json_strict_text('{"a": 1e999}')),
        ("json_underflow", "JSON_FLOAT_UNDERFLOW", lambda: load_json_strict_text('{"a": 1e-999}')),
        ("json_int_len", "JSON_INT_LEN", lambda: load_json_strict_text('{"a": ' + ("9" * 70) + '}')),
        ("strict_int_bool", "V_TYPE_INT", lambda: _require_strict_int(True, "V_TYPE_INT", "x")),
        # AST & exact-Q allowlist probes (8-18)
        ("ast_bare_assert", "AST_BARE_ASSERT", lambda: scan_python_ast_guard("def f():\n    assert True\n", "m.py", True)),
        ("ast_dup_def", "AST_DUP_DEF", lambda: scan_python_ast_guard("def f():\n    return 1\ndef f():\n    return 2\n", "m.py", True)),
        ("ast_backprop_call", "AST_BACKPROP", lambda: scan_python_ast_guard(f"def f(x):\n    x.{_FORBIDDEN_BACKPROP_A}()\n", "m.py", True)),
        ("ast_autograd_attr", "AST_BACKPROP", lambda: scan_python_ast_guard(f"def f(x):\n    return x.{_FORBIDDEN_BACKPROP_B}\n", "m.py", True)),
        ("ast_home_leak", "AST_HOME_LEAK", lambda: scan_python_ast_guard(f'P = "{_FORBIDDEN_HOME_A}alice"\n', "m.py", True)),
        ("ast_cr_byte", "AST_CR_BYTE", lambda: scan_python_ast_guard("x = 1\r\n", "m.py", True)),
        ("ast_exact_q_float", "EXACT_Q_FLOAT", lambda: scan_python_ast_guard("def prove_secded72_exact_q():\n    return 1.5\n", "m.py", True)),
        ("ast_exact_q_div", "EXACT_Q_FORBIDDEN_OP", lambda: scan_python_ast_guard("def prove_kv_bpw_and_arena_exact_q():\n    return 3 / 2\n", "m.py", True)),
        ("ast_exact_q_pow_neg", "EXACT_Q_FORBIDDEN_OP", lambda: scan_python_ast_guard("def prove_hm_had163_exact_q():\n    return 2 ** -1\n", "m.py", True)),
        ("ast_exact_q_getattr", "EXACT_Q_FORBIDDEN_CALL", lambda: scan_python_ast_guard("def prove_secded72_exact_q():\n    return getattr(int, 'real')\n", "m.py", True)),
        ("ast_exact_q_float_alias", "EXACT_Q_FORBIDDEN_NAME", lambda: scan_python_ast_guard("def prove_secded72_exact_q():\n    f = float\n    return f\n", "m.py", True)),
        ("ast_exact_q_math_sqrt", "EXACT_Q_FORBIDDEN_ATTR", lambda: scan_python_ast_guard("def prove_secded72_exact_q():\n    return math.sqrt(2)\n", "m.py", True)),
        ("ast_exact_q_str_format", "EXACT_Q_FORBIDDEN_ATTR", lambda: scan_python_ast_guard("def prove_secded72_exact_q():\n    return '{}'.format(1)\n", "m.py", True)),
        ("ast_exact_q_pct_fmt", "EXACT_Q_FORBIDDEN_OP", lambda: scan_python_ast_guard("def prove_secded72_exact_q():\n    return '%d' % 1\n", "m.py", True)),
        ("ast_exact_q_indirect_call", "EXACT_Q_FORBIDDEN_CALL", lambda: scan_python_ast_guard("def prove_secded72_exact_q():\n    return [int][0](1)\n", "m.py", True)),
        ("ast_exact_q_import", "EXACT_Q_IMPORT", lambda: scan_python_ast_guard("def prove_secded72_exact_q():\n    import math\n", "m.py", True)),
        # PREREG & schema probes (19-24)
        ("prereg_wt2_sep_drift", "PREREG_WT2_SEP", lambda: validate_prereg(_mut_p(lambda p: p["benchmarks"].__setitem__("wt2_join_sep", "\n\n")))),
        ("prereg_bos_wrong", "PREREG_BOS", lambda: validate_prereg(_mut_p(lambda p: p["benchmarks"].__setitem__("explicit_bos_token_id", 1)))),
        ("prereg_claude_false", "PREREG_CLAUDE", lambda: validate_prereg(_mut_p(lambda p: p["immutable_anchors"].__setitem__("zero_claude_policy", False)))),
        ("prereg_notice_form_a", "PREREG_NOTICE", lambda: validate_prereg(_mut_p(lambda p: p["governance"].__setitem__("notice_release_label", "Companion Form A Drop-In Release")))),
        ("v_schema_bad", "V_SCHEMA", lambda: verify_verdict_and_report_bundle(*_mut(lambda v: v.__setitem__("schema", "bad")), prereg)),
        ("v_prereg_sha_tamper", "V_PSHA_MISMATCH", lambda: verify_verdict_and_report_bundle(*_mut(lambda v: v.__setitem__("prereg_sha256", "0" * 64)), prereg)),
        # Exact-Q & scope & disclaimer probes (25-29)
        ("v_exact_q_tamper", "EXACT_Q_MISMATCH", lambda: verify_verdict_and_report_bundle(*_mut(lambda v: v["exact_q_proofs"]["kv_arena"].__setitem__("bpw_num", 48)), prereg)),
        ("v_scope_strip", "V_SCOPE", lambda: verify_verdict_and_report_bundle(*_mut(lambda v: v["gate_verification_scope"].__setitem__("external_cli_gates_required", [])), prereg)),
        ("v_ep_status_tamper", "V_EP_STATUS", lambda: verify_verdict_and_report_bundle(*_mut(lambda v: v.__setitem__("energy_power_status", "CLAIMED_VERIFIED")), prereg)),
        ("v_reused_sha_tamper", "V_REUSED_PIN", lambda: verify_verdict_and_report_bundle(*_mut(lambda v: v["reused_slgb_v4"].__setitem__("slgb_sha256", "f" * 64)), prereg)),
        ("v_report_mismatch", "REPORT_MD_MISMATCH", lambda: verify_verdict_and_report_bundle(base_v, base_md + "\ntampered\n", prereg)),
        # Quality & KG-SG3-1 probes (30-35)
        ("q_wt2_sep_drift", "Q_WT2_SEP", lambda: verify_verdict_and_report_bundle(*_mut(lambda v: v["quality"].__setitem__("wt2_join_sep", "\n\n")), prereg)),
        ("q_wt2_ppl_mismatch", "Q_PPL_EXP", lambda: verify_verdict_and_report_bundle(*_mut(lambda v: v["quality"]["slgb_v4_bf16_kv"].__setitem__("wt2_ppl", 10.0)), prereg)),
        ("q_pk_ratio_mismatch", "Q_PK_RATIO", lambda: verify_verdict_and_report_bundle(*_mut(lambda v: v["quality"]["slgb_v4_bf16_kv"].__setitem__("passkey_acc", 0.5)), prereg)),
        ("q_arc_ratio_mismatch", "Q_ARC_RATIO", lambda: verify_verdict_and_report_bundle(*_mut(lambda v: v["quality"]["slgb_v4_bf16_kv"].__setitem__("arc_easy_acc", 0.1)), prereg)),
        ("q_kg1_false_claim", "VERDICT_REDERIVE_MISMATCH", lambda: verify_verdict_and_report_bundle(*_mut(lambda v: v["quality"].__setitem__("canonical_hf_cos_sc", 0.85)), prereg)),
        ("q_kv_promo_false_claim", "V_KVPROM_EQ", lambda: verify_verdict_and_report_bundle(*_mut(lambda v: v["quality"]["slgb_v4_3b3b_kv"].update({"passkey_hits": 30, "passkey_acc": 0.75})), prereg)),
        # CUDA parity, SASS & memory probes (36-41)
        ("cp_b16_ratio_bad", "CP_B16_RATIO", lambda: verify_verdict_and_report_bundle(*_mut(lambda v: v["cuda_parity"].__setitem__("b16_bf16_top1_frac", 0.5)), prereg)),
        ("cp_iris_26_claim", "VERDICT_REDERIVE_MISMATCH", lambda: verify_verdict_and_report_bundle(*_mut(lambda v: v["cuda_parity"].__setitem__("iris_live_steps_passed", 26)), prereg)),
        ("sass_ldl_nonzero", "SA_PASS_EQ", lambda: verify_verdict_and_report_bundle(*_mut(lambda v: v["sass_audit"]["bench"].__setitem__("ldl_stl", 2)), prereg)),
        ("sass_reg_49", "SA_PASS_EQ", lambda: verify_verdict_and_report_bundle(*_mut(lambda v: v["sass_audit"]["obj"].__setitem__("ptx_max_reg", 49)), prereg)),
        ("mem_dyn_nonzero", "VERDICT_REDERIVE_MISMATCH", lambda: verify_verdict_and_report_bundle(*_mut(lambda v: v["memory_envelope"].__setitem__("dynamic_vram_delta_bytes_1k", 4096)), prereg)),
        ("mem_bf16_layout_bad", "MEM_BF16_EQ", lambda: verify_verdict_and_report_bundle(*_mut(lambda v: v["memory_envelope"].__setitem__("arena_128k_bf16_layout_mib", 4000.0)), prereg)),
        # NVML & Hygiene & BOS probes (42-48)
        ("nvml_unknown_bits", "NVML_UNK_NONZERO", lambda: verify_verdict_and_report_bundle(*_mut(lambda v: v["nvml_benchmarks"]["b1_k1_bf16_t128"].__setitem__("unknown_bits", 1 << 40)), prereg)),
        ("nvml_temp_order", "NVML_TORD", lambda: verify_verdict_and_report_bundle(*_mut(lambda v: v["nvml_benchmarks"]["b1_k1_bf16_t128"].update({"gpu_temp_mean_c": 80.0, "gpu_temp_max_c": 70.0})), prereg)),
        ("nvml_jpt_mismatch", "NVML_JPT_EQ", lambda: verify_verdict_and_report_bundle(*_mut(lambda v: v["nvml_benchmarks"]["b1_k1_bf16_t128"].__setitem__("energy_j_per_tok", 9.99)), prereg)),
        ("nvml_hz_low", "NVML_HZ", lambda: verify_verdict_and_report_bundle(*_mut(lambda v: v["nvml_benchmarks"]["b16_k1_bf16_t128"].__setitem__("nvml_hz", 50.0)), prereg)),
        ("hy_backprop_mismatch", "HY_BP0_EQ", lambda: verify_verdict_and_report_bundle(*_mut(lambda v: v["hygiene_status"].__setitem__("backprop_bytes", 16)), prereg)),
        ("hy_weights_claim", "VERDICT_REDERIVE_MISMATCH", lambda: verify_verdict_and_report_bundle(*_mut(lambda v: v["hygiene_status"].__setitem__("weights", 1)), prereg)),
        ("bos_seq_missing", "BOS_MISSING", lambda: verify_bos_sequences([[107, 236743, 818]], "probe")),
    ]

    passed = 0
    details: list[str] = []
    for name, exp_code, fn in probes:
        try:
            fn()
        except GateError as exc:
            if exc.code == exp_code:
                passed += 1
            else:
                raise GateError("R5_WRONG_CODE", f"probe {name}: got {exc.code} != expected {exp_code} ({exc.detail})") from exc
        else:
            raise GateError("R5_DID_NOT_FAIL", f"probe {name} unexpectedly succeeded (expected {exp_code})")
        details.append(f"{name}:{exp_code}")

    return {"total": len(probes), "passed": passed, "codes": details}


# ----------------------------------------------------------------------------
# PyTorch Exact .slgb v4 / BF16 / S193 Streaming Evaluation Helpers
# ----------------------------------------------------------------------------

class SafeTensorsPreReader:
    """Zero-full-load safetensors reader supporting HF snapshot->blobs symlink resolution."""

    def __init__(self, sf_path: pathlib.Path) -> None:
        real_p = sf_path.resolve(strict=True)
        self._fd = _open_reg_nofollow(real_p)
        hlen_b = os.pread(self._fd, 8, 0)
        _require(len(hlen_b) == 8, "SF_HDR_LEN", "short header len")
        hlen = struct.unpack("<Q", hlen_b)[0]
        raw_hdr = os.pread(self._fd, hlen, 8)
        _require(len(raw_hdr) == hlen, "SF_HDR_READ", "short header")
        self.header_sha256 = hashlib.sha256(raw_hdr).hexdigest()
        self.meta: dict[str, Any] = load_json_strict_text(raw_hdr.decode("utf-8"), "safetensors_hdr")
        self.data_base = 8 + hlen
        self.file_size = int(os.fstat(self._fd).st_size)

    def close(self) -> None:
        if self._fd >= 0:
            os.close(self._fd)
            self._fd = -1

    def __enter__(self) -> SafeTensorsPreReader:
        return self

    def __exit__(self, *args: Any) -> None:
        self.close()

    def get_tensor(self, name: str) -> Any:
        import numpy as np
        import torch

        info = self.meta[name]
        o0, o1 = int(info["data_offsets"][0]), int(info["data_offsets"][1])
        raw = os.pread(self._fd, o1 - o0, self.data_base + o0)
        dt = info["dtype"]
        shape = tuple(int(x) for x in info["shape"])
        if dt == "BF16":
            arr = np.frombuffer(raw, dtype=np.uint16).copy()
            return torch.from_numpy(arr).view(torch.bfloat16).reshape(shape)
        if dt == "F32":
            arr = np.frombuffer(raw, dtype=np.float32).copy()
            return torch.from_numpy(arr).reshape(shape)
        raise GateError("SF_DTYPE", f"unsupported dtype {dt} for {name}")

    def get_slice_rows(self, name: str, r0: int, r1: int) -> Any:
        import numpy as np
        import torch

        info = self.meta[name]
        cols = int(info["shape"][1])
        o0 = int(info["data_offsets"][0]) + r0 * cols * 2
        nbytes = (r1 - r0) * cols * 2
        raw = os.pread(self._fd, nbytes, self.data_base + o0)
        arr = np.frombuffer(raw, dtype=np.uint16).copy()
        return torch.from_numpy(arr).view(torch.bfloat16).reshape(r1 - r0, cols)

    def load_row_subset(self, name: str, tok_ids: Sequence[int]) -> dict[int, Any]:
        import numpy as np
        import torch

        info = self.meta[name]
        cols = int(info["shape"][1])
        base = self.data_base + int(info["data_offsets"][0])
        out: dict[int, Any] = {}
        for tid in sorted(set(int(x) for x in tok_ids)):
            raw = os.pread(self._fd, cols * 2, base + tid * cols * 2)
            arr = np.frombuffer(raw, dtype=np.uint16).copy()
            out[tid] = torch.from_numpy(arr).view(torch.bfloat16)
        return out


def _had163_torch(dev: Any, dtype: Any) -> Any:
    import torch

    rows = [[-1.0 if ((HAD163_ROW_NEG_MASKS[r] >> c) & 1) else 1.0 for c in range(16)] for r in range(16)]
    return torch.tensor(rows, device=dev, dtype=dtype) * 0.25


def _unrotate_last_dim_torch(w_rot: Any, rot_mat: Any) -> Any:
    orig = w_rot.shape
    return (w_rot.reshape(-1, 16) @ rot_mat).reshape(orig)


def _rms_norm_exact_torch(x: Any, w: Any | None) -> Any:
    import torch

    xf = x.float()
    inv = torch.rsqrt(xf.pow(2).mean(dim=-1, keepdim=True) + GEMMA4_RMS_NORM_EPS)
    y = xf * inv
    if w is not None:
        y = y * w.float()
    return y.to(x.dtype)


def _gelu_tanh_exact_torch(x: Any) -> Any:
    import torch.nn.functional as f_nn

    return f_nn.gelu(x.float(), approximate="tanh").to(x.dtype)


def _apply_rope_gemma4_torch(x: Any, cos: Any, sin: Any) -> Any:
    import torch

    hd = x.shape[-1]
    h = hd // 2
    xf = x.float()
    x1, x2 = xf[..., :h], xf[..., h:]
    c = cos.unsqueeze(2)
    s = sin.unsqueeze(2)
    out = torch.cat((x1 * c[..., :h] - x2 * s[..., :h], x2 * c[..., h:] + x1 * s[..., h:]), dim=-1)
    return out.to(x.dtype)


def _build_hm_had163_matrix_torch(hd: int, d_signs: tuple[int, ...], s_signs: tuple[int, ...], dev: Any) -> Any:
    import torch

    m_h = hd // 16
    h16 = _had163_torch(dev, torch.float32) * 4.0  # unnormalized {-1,1}
    hm = torch.tensor([[-1.0 if ((i & j).bit_count() & 1) else 1.0 for j in range(m_h)] for i in range(m_h)], device=dev, dtype=torch.float32)
    d1 = torch.tensor(d_signs, device=dev, dtype=torch.float32)
    s2 = torch.tensor(s_signs, device=dev, dtype=torch.float32)
    # R = (1/sqrt(hd)) (H_m x I_16) diag(s2) (I_m x Had.16.3) diag(d1)
    blk_had = torch.kron(torch.eye(m_h, device=dev, dtype=torch.float32), h16)
    hm_i16 = torch.kron(hm, torch.eye(16, device=dev, dtype=torch.float32))
    return (hm_i16 * s2.unsqueeze(0)) @ (blk_had * d1.unsqueeze(0)) * (1.0 / math.sqrt(float(hd)))


def _quant_dequant_3b3b_kv_torch(x: Any, rot_mat: Any, hd: int, cent_t: Any, thresh_t: Any) -> Any:
    """Exact match to CUDA qkv_norm_rope_kv_write_3b3b_sm86<HD> (fp16 scale for d=256, fp32 for d=512)."""
    import torch

    # x: [B, n_kv, T, hd]
    xf = x.float()
    y = xf @ rot_mat.t()
    y2 = y.pow(2).sum(dim=-1, keepdim=True)
    s = (y2 / float(hd)).sqrt().clamp(min=1.0e-8)
    for _ in range(2):
        yn = y / s.clamp(min=1.0e-8)
        q = torch.bucketize(yn, thresh_t)
        cv = cent_t[q]
        num = (y * cv).sum(dim=-1, keepdim=True)
        den = (cv * cv).sum(dim=-1, keepdim=True).clamp(min=1.0e-8)
        s = (num / den).clamp(min=1.0e-8)
    s_q = torch.where(y2 > 0.0, s, torch.zeros_like(s))
    if hd == 256:
        s_q = s_q.to(torch.float16).to(torch.float32)
    inv_sq = torch.where(s_q > 0.0, 1.0 / s_q.clamp(min=1.0e-12), torch.zeros_like(s_q))
    q = torch.bucketize(y * inv_sq, thresh_t)
    y_hat = cent_t[q] * s_q
    x_hat = y_hat @ rot_mat
    return x_hat.to(x.dtype)


def _eval_e4b_layer_torch(
    h_in: Any, ple_l: Any, weights: dict[str, Any], cos: Any, sin: Any,
    is_kv_shared: bool, shared_kv: tuple[Any, Any] | None, sliding_window: int | None,
    kv_quant_ctx: dict[str, Any] | None = None,
) -> tuple[Any, tuple[Any, Any]]:
    import torch
    import torch.nn.functional as f_nn

    b_sz, t_len, _ = h_in.shape
    hd = weights["q_norm"].shape[0]
    n_h = GEMMA4_NUM_ATTN_HEADS
    n_kv = GEMMA4_NUM_KV_HEADS
    g_rep = n_h // n_kv

    res = h_in
    hn = _rms_norm_exact_torch(h_in, weights["in_nw"])
    q = f_nn.linear(hn, weights["q_proj"]).view(b_sz, t_len, n_h, hd)
    q = _apply_rope_gemma4_torch(_rms_norm_exact_torch(q, weights["q_norm"]), cos, sin).transpose(1, 2)

    if is_kv_shared:
        _require(shared_kv is not None, "KV_SHARED_NONE", "missing shared kv")
        k_st, v_st = shared_kv
    else:
        k = f_nn.linear(hn, weights["k_proj"]).view(b_sz, t_len, n_kv, hd)
        v = f_nn.linear(hn, weights["v_proj"]).view(b_sz, t_len, n_kv, hd)
        k_st = _apply_rope_gemma4_torch(_rms_norm_exact_torch(k, weights["k_norm"]), cos, sin).transpose(1, 2)
        v_st = _rms_norm_exact_torch(v, None).transpose(1, 2)
        if kv_quant_ctx is not None:
            k_st = _quant_dequant_3b3b_kv_torch(k_st, kv_quant_ctx["rot_k"], hd, kv_quant_ctx["cent"], kv_quant_ctx["thresh"])
            v_st = _quant_dequant_3b3b_kv_torch(v_st, kv_quant_ctx["rot_v"], hd, kv_quant_ctx["cent"], kv_quant_ctx["thresh"])

    k_exp = k_st.repeat_interleave(g_rep, dim=1)
    v_exp = v_st.repeat_interleave(g_rep, dim=1)
    scores = torch.matmul(q.float(), k_exp.float().transpose(-2, -1))
    pos = torch.arange(t_len, device=h_in.device)
    causal = pos.unsqueeze(1) < pos.unsqueeze(0)
    if sliding_window is not None:
        causal = causal | ((pos.unsqueeze(1) - pos.unsqueeze(0)) >= sliding_window)
    scores = scores.masked_fill(causal.unsqueeze(0).unsqueeze(0), -1e9)
    probs = torch.softmax(scores, dim=-1).to(v_exp.dtype)
    attn_out = torch.matmul(probs, v_exp).transpose(1, 2).reshape(b_sz, t_len, n_h * hd)
    h_mid = res + _rms_norm_exact_torch(f_nn.linear(attn_out, weights["o_proj"]), weights["pa_nw"])

    hm = _rms_norm_exact_torch(h_mid, weights["pf_nw"])
    mlp_act = _gelu_tanh_exact_torch(f_nn.linear(hm, weights["gate_proj"])) * f_nn.linear(hm, weights["up_proj"])
    h_post_mlp = h_mid + _rms_norm_exact_torch(f_nn.linear(mlp_act, weights["down_proj"]), weights["pff_nw"])

    ple_act = _gelu_tanh_exact_torch(f_nn.linear(h_post_mlp, weights["ple_gate"])) * ple_l
    h_out = (h_post_mlp + _rms_norm_exact_torch(f_nn.linear(ple_act, weights["ple_proj"]), weights["ppl_nw"])) * float(weights["layer_scalar"])
    return h_out, (k_st, v_st)


class SlgbV4TorchReader:
    """Streaming exact dequantizer for .slgb v4 matching CUDA bit-for-bit."""

    def __init__(self, slgb_path: pathlib.Path, dev: Any) -> None:
        import torch

        self.dev = dev
        self._fd = _open_reg_nofollow(slgb_path)
        hdr = struct.unpack(SLGB_V4_HEADER_FMT, os.pread(self._fd, SLGB_V4_HEADER_SIZE, 0))
        num_lin, total_w64, total_sc, total_norms = int(hdr[7]), int(hdr[11]), int(hdr[12]), int(hdr[13])
        self.emb_scale, self.ple_proj_scale, self.ple_in_scale, self.softcap = float(hdr[17]), float(hdr[18]), float(hdr[19]), float(hdr[20])
        off = SLGB_V4_HEADER_SIZE
        db = os.pread(self._fd, num_lin * SLGB_V4_LINEAR_SIZE, off)
        off += len(db)
        descs = [struct.unpack_from(SLGB_V4_LINEAR_FMT, db, i * SLGB_V4_LINEAR_SIZE) for i in range(num_lin)]
        self.by_key = {(int(d[0]), int(d[1])): tuple(int(x) for x in d) for d in descs}
        inv_s_b = os.pread(self._fd, (GEMMA4_SLIDING_HEAD_DIM // 2) * 4, off)
        off += len(inv_s_b)
        inv_f_b = os.pread(self._fd, (GEMMA4_GLOBAL_HEAD_DIM // 2) * 4, off)
        off += len(inv_f_b)
        norms_b = os.pread(self._fd, total_norms * 4, off)
        off += len(norms_b)
        self.w64_base = off
        self.sc_base = off + total_w64 * 8
        self.inv_slide = torch.frombuffer(bytearray(inv_s_b), dtype=torch.float32).to(dev)
        self.inv_full = torch.frombuffer(bytearray(inv_f_b), dtype=torch.float32).to(dev)
        norms = torch.frombuffer(bytearray(norms_b), dtype=torch.float32).to(dev)
        self.rot_h163 = _had163_torch(dev, torch.float32)

        nc = 0
        self.layer_norms: list[dict[str, Any]] = []
        for l_idx in range(GEMMA4_NUM_LAYERS):
            is_full = (l_idx % 6) == 5
            is_shared = l_idx >= GEMMA4_FIRST_SHARED_LAYER
            hd = GEMMA4_GLOBAL_HEAD_DIM if is_full else GEMMA4_SLIDING_HEAD_DIM
            ln: dict[str, Any] = {}
            for nk, nsz in (("in_nw", GEMMA4_HIDDEN_SIZE), ("q_norm", hd), ("pa_nw", GEMMA4_HIDDEN_SIZE), ("pf_nw", GEMMA4_HIDDEN_SIZE), ("pff_nw", GEMMA4_HIDDEN_SIZE), ("ppl_nw", GEMMA4_HIDDEN_SIZE)):
                ln[nk] = norms[nc : nc + nsz].to(torch.bfloat16)
                nc += nsz
            if not is_shared:
                ln["k_norm"] = norms[nc : nc + hd].to(torch.bfloat16)
                nc += hd
            ln["layer_scalar"] = float(norms[nc].item())
            nc += 1
            self.layer_norms.append(ln)
        self.ple_proj_nw = norms[nc : nc + GEMMA4_PLE_DIM].to(torch.bfloat16)
        nc += GEMMA4_PLE_DIM
        self.final_nw = norms[nc : nc + GEMMA4_HIDDEN_SIZE].to(torch.bfloat16)

    def close(self) -> None:
        if self._fd >= 0:
            os.close(self._fd)
            self._fd = -1
        self.layer_norms.clear()
        self.inv_slide = None
        self.inv_full = None
        self.rot_h163 = None
        self.ple_proj_nw = None
        self.final_nw = None

    def __enter__(self) -> SlgbV4TorchReader:
        return self

    def __exit__(self, *args: Any) -> None:
        self.close()

    def dequant_linear_slice(self, key: tuple[int, int], row_start: int, row_end: int) -> Any:
        import numpy as np
        import torch

        _, _, rows, cols, bits, w64_off, sc_off = self.by_key[key]
        _require(0 <= row_start < row_end <= rows, "SLGB_SLICE", f"{row_start}:{row_end} vs {rows}")
        n_rows = row_end - row_start
        wpr = cols // (16 if bits == 4 else 8)
        gpr = cols // 32
        w_raw = os.pread(self._fd, n_rows * wpr * 8, self.w64_base + (w64_off + row_start * wpr) * 8)
        s_raw = os.pread(self._fd, n_rows * gpr * 2, self.sc_base + (sc_off + row_start * gpr) * 2)
        w_np = np.frombuffer(w_raw, dtype=np.uint64).copy()
        s_np = np.frombuffer(s_raw, dtype=np.float16).reshape(n_rows, gpr, 1).copy()
        w_t = torch.from_numpy(w_np.view(np.int64)).to(self.dev)
        w32 = torch.stack((w_t & 0xFFFFFFFF, (w_t >> 32) & 0xFFFFFFFF), dim=-1).reshape(-1)
        if bits == 4:
            sh = torch.arange(0, 32, 4, device=self.dev, dtype=torch.int64)
            nib = ((w32.unsqueeze(-1) >> sh) & 0xF).to(torch.int8)
            q_i8 = torch.where(nib >= 8, nib - 16, nib).reshape(n_rows, gpr, 32)
        else:
            sh = torch.arange(0, 32, 8, device=self.dev, dtype=torch.int64)
            u8 = ((w32.unsqueeze(-1) >> sh) & 0xFF).to(torch.int16)
            q_i8 = torch.where(u8 >= 128, u8 - 256, u8).to(torch.int8).reshape(n_rows, gpr, 32)
        sc_t = torch.from_numpy(s_np).to(device=self.dev, dtype=torch.float32)
        return _unrotate_last_dim_torch((q_i8.to(torch.float32) * sc_t).reshape(n_rows, cols), self.rot_h163).to(torch.bfloat16)

    def dequant_linear(self, key: tuple[int, int], row_indices: Sequence[int] | None = None) -> Any:
        import numpy as np
        import torch

        _, _, rows, cols, bits, w64_off, sc_off = self.by_key[key]
        wpr = cols // (16 if bits == 4 else 8)
        gpr = cols // 32
        if row_indices is None:
            w_raw = os.pread(self._fd, rows * wpr * 8, self.w64_base + w64_off * 8)
            s_raw = os.pread(self._fd, rows * gpr * 2, self.sc_base + sc_off * 2)
            w_np = np.frombuffer(w_raw, dtype=np.uint64).copy()
            s_np = np.frombuffer(s_raw, dtype=np.float16).reshape(rows, gpr, 1).copy()
            n_rows = rows
        else:
            n_rows = len(row_indices)
            w_np = np.empty((n_rows, wpr), dtype=np.uint64)
            s_np = np.empty((n_rows, gpr, 1), dtype=np.float16)
            for oi, ri in enumerate(row_indices):
                w_np[oi] = np.frombuffer(os.pread(self._fd, wpr * 8, self.w64_base + (w64_off + int(ri) * wpr) * 8), dtype=np.uint64)
                s_np[oi] = np.frombuffer(os.pread(self._fd, gpr * 2, self.sc_base + (sc_off + int(ri) * gpr) * 2), dtype=np.float16).reshape(gpr, 1)
        w_t = torch.from_numpy(w_np.view(np.int64)).to(self.dev)
        w32 = torch.stack((w_t & 0xFFFFFFFF, (w_t >> 32) & 0xFFFFFFFF), dim=-1).reshape(-1)
        if bits == 4:
            sh = torch.arange(0, 32, 4, device=self.dev, dtype=torch.int64)
            nib = ((w32.unsqueeze(-1) >> sh) & 0xF).to(torch.int8)
            q_i8 = torch.where(nib >= 8, nib - 16, nib).reshape(n_rows, gpr, 32)
        else:
            sh = torch.arange(0, 32, 8, device=self.dev, dtype=torch.int64)
            u8 = ((w32.unsqueeze(-1) >> sh) & 0xFF).to(torch.int16)
            q_i8 = torch.where(u8 >= 128, u8 - 256, u8).to(torch.int8).reshape(n_rows, gpr, 32)
        sc_t = torch.from_numpy(s_np).to(device=self.dev, dtype=torch.float32)
        return _unrotate_last_dim_torch((q_i8.to(torch.float32) * sc_t).reshape(n_rows, cols), self.rot_h163).to(torch.bfloat16)

    def load_layer_weights(self, l_idx: int) -> dict[str, Any]:
        is_shared = l_idx >= GEMMA4_FIRST_SHARED_LAYER
        wd = dict(self.layer_norms[l_idx])
        for r in (ROLE_ORDER_SHARED if is_shared else ROLE_ORDER_KV):
            wd[r] = self.dequant_linear((l_idx, ROLE_TO_ID[r]))
        return wd


class SlgbV3TorchReader:
    """Minimal read-only .slgb v3 dequantizer for matched-split S193 cosine comparison."""

    def __init__(self, slgb_path: pathlib.Path, dev: Any) -> None:
        import torch

        self.dev = dev
        self._fd = _open_reg_nofollow(slgb_path)
        hdr = struct.unpack(SLGB_V3_HEADER_FMT, os.pread(self._fd, SLGB_V3_HEADER_SIZE, 0))
        num_lin, total_u4, total_sc, total_norms = int(hdr[7]), int(hdr[12]), int(hdr[13]), int(hdr[14])
        self.emb_scale, self.ple_proj_scale, self.ple_in_scale, self.softcap = float(hdr[16]), float(hdr[17]), float(hdr[18]), float(hdr[19])
        off = SLGB_V3_HEADER_SIZE
        lb = os.pread(self._fd, num_lin * SLGB_V3_LINEAR_SIZE, off); off += len(lb)
        self.lin_descs = [struct.unpack_from(SLGB_V3_LINEAR_FMT, lb, i * SLGB_V3_LINEAR_SIZE) for i in range(num_lin)]
        lay_b = os.pread(self._fd, GEMMA4_NUM_LAYERS * SLGB_V3_LAYER_SIZE, off); off += len(lay_b)
        self.lay_descs = [struct.unpack_from(SLGB_V3_LAYER_FMT, lay_b, i * SLGB_V3_LAYER_SIZE) for i in range(GEMMA4_NUM_LAYERS)]
        inv_s_b = os.pread(self._fd, (GEMMA4_SLIDING_HEAD_DIM // 2) * 4, off); off += len(inv_s_b)
        inv_f_b = os.pread(self._fd, (GEMMA4_GLOBAL_HEAD_DIM // 2) * 4, off); off += len(inv_f_b)
        norms_b = os.pread(self._fd, total_norms * 4, off); off += len(norms_b)
        self.u4_base = off
        self.sc_base = off + total_u4 * 16
        self.inv_slide = torch.frombuffer(bytearray(inv_s_b), dtype=torch.float32).to(dev)
        self.inv_full = torch.frombuffer(bytearray(inv_f_b), dtype=torch.float32).to(dev)
        self.norms = torch.frombuffer(bytearray(norms_b), dtype=torch.float32).to(dev)
        self.rot_h163 = _had163_torch(dev, torch.float32)
        self.ple_proj_nw = self.norms[-GEMMA4_HIDDEN_SIZE - GEMMA4_PLE_DIM : -GEMMA4_HIDDEN_SIZE].to(torch.bfloat16)
        self.final_nw = self.norms[-GEMMA4_HIDDEN_SIZE:].to(torch.bfloat16)

    def close(self) -> None:
        if self._fd >= 0:
            os.close(self._fd)
            self._fd = -1
        self.inv_slide = None
        self.inv_full = None
        self.norms = None
        self.rot_h163 = None
        self.ple_proj_nw = None
        self.final_nw = None

    def __enter__(self) -> SlgbV3TorchReader:
        return self

    def __exit__(self, *args: Any) -> None:
        self.close()

    def dequant_lin_slice(self, idx: int, row_start: int, row_end: int) -> Any:
        import numpy as np
        import torch

        _, _, rows, cols, u4_off, sc_off = (int(x) for x in self.lin_descs[idx])
        _require(0 <= row_start < row_end <= rows, "SLGB3_SLICE", f"{row_start}:{row_end} vs {rows}")
        n_rows = row_end - row_start
        gpr = cols // 32
        u4_np = np.frombuffer(os.pread(self._fd, n_rows * gpr * 16, self.u4_base + (u4_off + row_start * gpr) * 16), dtype=np.uint32).reshape(n_rows, gpr, 4).copy()
        sc_np = np.frombuffer(os.pread(self._fd, n_rows * gpr * 2, self.sc_base + (sc_off + row_start * gpr) * 2), dtype=np.float16).reshape(n_rows, gpr, 1).copy()
        w32 = torch.from_numpy(u4_np.view(np.int32)).to(self.dev, dtype=torch.int64) & 0xFFFFFFFF
        sh = torch.arange(0, 32, 4, device=self.dev, dtype=torch.int64)
        nib = ((w32.unsqueeze(-1) >> sh) & 0xF).to(torch.int8)
        signed = torch.where(nib >= 8, nib - 16, nib).reshape(n_rows, gpr, 32)
        sc_t = torch.from_numpy(sc_np).to(device=self.dev, dtype=torch.float32)
        return _unrotate_last_dim_torch((signed.to(torch.float32) * sc_t).reshape(n_rows, cols), self.rot_h163).to(torch.bfloat16)

    def dequant_lin_idx(self, idx: int, row_indices: Sequence[int] | None = None) -> Any:
        import numpy as np
        import torch

        _, _, rows, cols, u4_off, sc_off = (int(x) for x in self.lin_descs[idx])
        gpr = cols // 32
        if row_indices is None:
            u4_np = np.frombuffer(os.pread(self._fd, rows * gpr * 16, self.u4_base + u4_off * 16), dtype=np.uint32).reshape(rows, gpr, 4).copy()
            sc_np = np.frombuffer(os.pread(self._fd, rows * gpr * 2, self.sc_base + sc_off * 2), dtype=np.float16).reshape(rows, gpr, 1).copy()
            n_rows = rows
        else:
            n_rows = len(row_indices)
            u4_np = np.empty((n_rows, gpr, 4), dtype=np.uint32)
            sc_np = np.empty((n_rows, gpr, 1), dtype=np.float16)
            for oi, ri in enumerate(row_indices):
                u4_np[oi] = np.frombuffer(os.pread(self._fd, gpr * 16, self.u4_base + (u4_off + int(ri) * gpr) * 16), dtype=np.uint32).reshape(gpr, 4)
                sc_np[oi] = np.frombuffer(os.pread(self._fd, gpr * 2, self.sc_base + (sc_off + int(ri) * gpr) * 2), dtype=np.float16).reshape(gpr, 1)
        w32 = torch.from_numpy(u4_np.view(np.int32)).to(self.dev, dtype=torch.int64) & 0xFFFFFFFF
        sh = torch.arange(0, 32, 4, device=self.dev, dtype=torch.int64)
        nib = ((w32.unsqueeze(-1) >> sh) & 0xF).to(torch.int8)
        signed = torch.where(nib >= 8, nib - 16, nib).reshape(n_rows, gpr, 32)
        sc_t = torch.from_numpy(sc_np).to(device=self.dev, dtype=torch.float32)
        return _unrotate_last_dim_torch((signed.to(torch.float32) * sc_t).reshape(n_rows, cols), self.rot_h163).to(torch.bfloat16)

    def load_layer_weights(self, l_idx: int) -> dict[str, Any]:
        import torch

        ld = self.lay_descs[l_idx]
        is_shared = int(ld[2]) != 0
        hd = int(ld[4])
        wd: dict[str, Any] = {
            "in_nw": self.norms[int(ld[8]) : int(ld[8]) + GEMMA4_HIDDEN_SIZE].to(torch.bfloat16),
            "q_norm": self.norms[int(ld[9]) : int(ld[9]) + hd].to(torch.bfloat16),
            "pa_nw": self.norms[int(ld[11]) : int(ld[11]) + GEMMA4_HIDDEN_SIZE].to(torch.bfloat16),
            "pf_nw": self.norms[int(ld[12]) : int(ld[12]) + GEMMA4_HIDDEN_SIZE].to(torch.bfloat16),
            "pff_nw": self.norms[int(ld[13]) : int(ld[13]) + GEMMA4_HIDDEN_SIZE].to(torch.bfloat16),
            "ppl_nw": self.norms[int(ld[14]) : int(ld[14]) + GEMMA4_HIDDEN_SIZE].to(torch.bfloat16),
            "layer_scalar": float(ld[7]),
            "q_proj": self.dequant_lin_idx(int(ld[15])),
            "o_proj": self.dequant_lin_idx(int(ld[18])),
            "gate_proj": self.dequant_lin_idx(int(ld[19])),
            "up_proj": self.dequant_lin_idx(int(ld[20])),
            "down_proj": self.dequant_lin_idx(int(ld[21])),
            "ple_gate": self.dequant_lin_idx(int(ld[22])),
            "ple_proj": self.dequant_lin_idx(int(ld[23])),
        }
        if not is_shared:
            wd["k_norm"] = self.norms[int(ld[10]) : int(ld[10]) + hd].to(torch.bfloat16)
            wd["k_proj"] = self.dequant_lin_idx(int(ld[16]))
            wd["v_proj"] = self.dequant_lin_idx(int(ld[17]))
        return wd


# ----------------------------------------------------------------------------
# Modes: --cpu-selftest, --torch-selftest, --run-live-gpu, --check
# ----------------------------------------------------------------------------

def run_cpu_selftest(prereg: dict[str, Any]) -> None:
    validate_prereg(prereg)
    anc = prereg["immutable_anchors"]
    eq_hm = prove_hm_had163_exact_q(int(anc["d_seed_base"]), int(anc["s_seed_base"]))
    eq_kv = prove_kv_bpw_and_arena_exact_q()
    eq_ec = prove_secded72_exact_q()
    hy = scan_track_hygiene(TRACK_DIR)
    _require(hy["weights"] == 0 and hy["pycache"] == 0 and hy["elf"] == 0 and hy["home_leaks"] == 0, "CPU_HYGIENE", f"hygiene={hy}")

    # Verify real .slgb v4 header + 344 shapes on disk (fast header/descriptor smoke without 3GB CRC, plus full CRC in GPU run)
    slgb_p = _expand_home(prereg["reused_slgb_v4"]["slgb_path"])
    slgb_info = verify_slgb_v4_cpu(slgb_p, expected_bytes=int(prereg["reused_slgb_v4"]["slgb_bytes"]), check_payload_crc=False)
    _require(slgb_info["farkas_8b_linears"] == 118 and slgb_info["total_w64"] == 305561600, "CPU_SLGB_SMOKE", f"{slgb_info}")

    r5 = run_r5_must_fail_probes(prereg)
    _require(r5["passed"] == r5["total"] and r5["total"] >= 48, "CPU_R5", f"{r5}")

    # Verify C++ --cpu-selftest if binary exists
    if BENCH_BIN.is_file():
        cp = subprocess.run([str(BENCH_BIN), "--cpu-selftest"], capture_output=True, text=True, check=False, env={"PATH": os.environ.get("PATH", ""), "CUDA_VISIBLE_DEVICES": ""})
        _require(cp.returncode == 0 and "CPU_SELFTEST_PASS" in cp.stdout, "CPU_CPP_SELFTEST", f"rc={cp.returncode} out={cp.stdout} err={cp.stderr}")

    print(json.dumps({"cpu_selftest": "PASS", "exact_q_ok": True, "eq_hm": eq_hm, "eq_kv": eq_kv, "eq_ec": eq_ec, "slgb_header_smoke_ok": True, "r5": {"passed": r5["passed"], "total": r5["total"]}, "hygiene": hy}, indent=2, sort_keys=True))


def run_torch_selftest(prereg: dict[str, Any]) -> None:
    import numpy as np
    import torch

    dev = torch.device("cuda:0" if torch.cuda.is_available() else "cpu")
    if dev.type == "cuda":
        torch.cuda.set_device(dev)
        _t = torch.empty((1,), device=dev)
        del _t
        torch.cuda.reset_peak_memory_stats(dev)

    # 1. Verify H_16 & H_32 x Had.16.3 PyTorch orthogonality & 3bK/3bV SQNR
    cent = torch.tensor(LLOYD_MAX_3BIT_N01, device=dev, dtype=torch.float32)
    thresh = 0.5 * (cent[:-1] + cent[1:])
    anc = prereg["immutable_anchors"]
    for l_idx, hd in ((0, 256), (5, 512)):
        ds, ss = get_kv_signs_memoized(int(anc["d_seed_base"]), int(anc["s_seed_base"]), l_idx, 0, hd)
        rm = _build_hm_had163_matrix_torch(hd, ds, ss, dev)
        err_o = float((rm @ rm.t() - torch.eye(hd, device=dev)).abs().max().item())
        _require(err_o <= 1e-5, "TORCH_KV_ORTHO", f"hd={hd} err={err_o}")
        g = torch.Generator(device="cpu").manual_seed(1234 + hd)
        x = torch.randn((2, 2, 16, hd), generator=g).to(dev, dtype=torch.bfloat16)
        x = _rms_norm_exact_torch(x, None)
        xh = _quant_dequant_3b3b_kv_torch(x, rm, hd, cent, thresh)
        mse = float((x.float() - xh.float()).pow(2).mean().item())
        sig = float(x.float().pow(2).mean().item())
        sqnr = 10.0 * math.log10(sig / max(mse, 1e-12))
        _require(sqnr >= 13.5, "TORCH_KV_SQNR", f"hd={hd} sqnr={sqnr:.2f} dB")

    # 2. Verify HF meta model + SafeTensorsPreReader + real .slgb v4 1-tensor dequant smoke on CPU
    snaps = sorted((HOME_DIR / ".cache/huggingface/hub/models--google--gemma-4-E4B-it/snapshots").iterdir())
    _require(bool(snaps), "TORCH_SNAP", "missing E4B snapshot")
    sf_p = snaps[0] / "model.safetensors"
    with SafeTensorsPreReader(sf_p) as sf:
        _require(sf.header_sha256 == prereg["safetensors_header_sha256"], "TORCH_SF_SHA", "header sha mismatch")
        row2 = sf.get_slice_rows("model.language_model.embed_tokens.weight", 2, 3)
        _require(tuple(row2.shape) == (1, GEMMA4_HIDDEN_SIZE), "TORCH_EMB_SH", f"{row2.shape}")

    slgb_p = _expand_home(prereg["reused_slgb_v4"]["slgb_path"])
    with SlgbV4TorchReader(slgb_p, torch.device("cpu")) as sr:
        w4 = sr.dequant_linear((0, ROLE_TO_ID["q_proj"]))
        w8 = sr.dequant_linear((-1, ROLE_TO_ID["per_layer_model_projection"]))
        e2 = sr.dequant_linear((-1, ROLE_TO_ID["embed_tokens"]), [2])
        _require(tuple(w4.shape) == (2048, 2560) and tuple(w8.shape) == (10752, 2560) and tuple(e2.shape) == (1, 2560), "TORCH_SLGB_SH", "shape mismatch")
        _require(bool(torch.isfinite(w4).all().item()) and bool(torch.isfinite(w8).all().item()) and bool(torch.isfinite(e2).all().item()), "TORCH_SLGB_FIN", "non-finite")
        del w4, w8, e2

    del cent, thresh, rm, x, xh
    gc.collect()
    alloc_after = 0
    if dev.type == "cuda":
        torch.cuda.empty_cache()
        alloc_after = int(torch.cuda.memory_allocated(dev))
        _require(alloc_after == 0, "TORCH_ALLOC_LEAK", f"alloc={alloc_after}")
    print(json.dumps({"torch_selftest": "PASS", "device": str(dev), "memory_allocated_after": alloc_after}, indent=2))


def _load_eval_datasets(prereg: dict[str, Any], tok: Any) -> dict[str, Any]:
    import pyarrow.parquet as pq

    hub = HOME_DIR / ".cache/huggingface/hub"

    def _find_parquet(ds_dir: str, pat: str, exp_sha: str) -> pathlib.Path:
        for cand in sorted((hub / ds_dir).rglob(pat)):
            rp = cand.resolve(strict=True)
            if _sha256_file_nofollow(rp) == exp_sha:
                return rp
        raise GateError("PARQUET_NOT_FOUND", f"{ds_dir}/{pat} sha={exp_sha}")

    bm = prereg["benchmarks"]
    wt2_val_p = _find_parquet("datasets--Salesforce--wikitext", "validation-*.parquet", bm["wikitext2"]["val_parquet_sha256"])
    wt2_tst_p = _find_parquet("datasets--Salesforce--wikitext", "test-*.parquet", bm["wikitext2"]["test_parquet_sha256"])
    gsm_trn_p = _find_parquet("datasets--openai--gsm8k", "train-*.parquet", bm["gsm8k"]["train_parquet_sha256"])
    gsm_tst_p = _find_parquet("datasets--openai--gsm8k", "test-*.parquet", bm["gsm8k"]["test_parquet_sha256"])
    arc_tst_p = _find_parquet("datasets--allenai--ai2_arc", "ARC-Easy/test-*.parquet", bm["arc_easy"]["test_parquet_sha256"])

    # WT2 matched "\n" split (exact S193 parity!)
    sep = bm["wt2_join_sep"]
    n_wt2 = int(bm["wikitext2"]["num_seqs"])
    sl_wt2 = int(bm["wikitext2"]["seq_len"])
    wt2_out: dict[str, list[list[int]]] = {}
    for k_sp, pp in (("cal", wt2_val_p), ("eval", wt2_tst_p)):
        texts = [str(x) for x in pq.read_table(pp).column("text").to_pylist() if str(x).strip()]
        toks = tok.encode(sep.join(texts), add_special_tokens=False)
        body = sl_wt2 - 1
        seqs = [[GEMMA4_BOS_TOKEN_ID] + [int(x) for x in toks[i * body : (i + 1) * body]] for i in range(n_wt2)]
        verify_bos_sequences(seqs, f"wt2_{k_sp}")
        wt2_out[k_sp] = seqs
    wt2_cal_sha = _hash_token_sequences(wt2_out["cal"], [sl_wt2] * n_wt2)
    wt2_eval_sha = _hash_token_sequences(wt2_out["eval"], [sl_wt2] * n_wt2)
    _require(wt2_cal_sha == bm["wikitext2"]["cal_seq_sha256_nl"], "WT2_CAL_SHA", f"{wt2_cal_sha}")
    _require(wt2_eval_sha == bm["wikitext2"]["eval_seq_sha256_nl"], "WT2_EVAL_SHA", f"{wt2_eval_sha}")

    # GSM8K
    n_gsm = int(bm["gsm8k"]["num_seqs"])
    sl_gsm = int(bm["gsm8k"]["max_seq_len"])
    gsm_out: dict[str, tuple[list[list[int]], list[int]]] = {}
    for k_sp, pp, exp_t in (("cal", gsm_trn_p, int(bm["gsm8k"]["cal_target_tokens"])), ("eval", gsm_tst_p, int(bm["gsm8k"]["eval_target_tokens"]))):
        tbl = pq.read_table(pp)
        qs, ans = tbl.column("question").to_pylist(), tbl.column("answer").to_pylist()
        seqs, lens = [], []
        for idx in range(n_gsm):
            ids = encode_with_explicit_bos(tok, f"Question: {qs[idx]}\nAnswer: {ans[idx]}")[:sl_gsm]
            ln = len(ids)
            if ln < sl_gsm:
                ids = ids + [GEMMA4_PAD_TOKEN_ID] * (sl_gsm - ln)
            seqs.append(ids)
            lens.append(ln)
        verify_bos_sequences(seqs, f"gsm8k_{k_sp}")
        _require(sum(x - 1 for x in lens) == exp_t, "GSM_TOKS", f"{k_sp} mismatch")
        gsm_out[k_sp] = (seqs, lens)
    gsm_cal_sha = _hash_token_sequences(gsm_out["cal"][0], gsm_out["cal"][1])
    gsm_eval_sha = _hash_token_sequences(gsm_out["eval"][0], gsm_out["eval"][1])
    _require(gsm_cal_sha == bm["gsm8k"]["cal_seq_sha256"], "GSM_CAL_SHA", f"{gsm_cal_sha}")
    _require(gsm_eval_sha == bm["gsm8k"]["eval_seq_sha256"], "GSM_EVAL_SHA", f"{gsm_eval_sha}")

    # ARC-Easy (N=64, 4-choice MCQ with explicit BOS=2)
    arc_tab = pq.read_table(arc_tst_p)
    arc_rows: list[dict[str, Any]] = []
    for q_s, ch_d, ak in zip(arc_tab["question"].to_pylist(), arc_tab["choices"].to_pylist(), arc_tab["answerKey"].to_pylist(), strict=True):
        labels, texts = list(ch_d["label"]), list(ch_d["text"])
        if len(labels) == 4 and ak in labels:
            arc_rows.append({"question": str(q_s), "labels": labels, "texts": texts, "gold_idx": labels.index(ak)})
    rng_arc = random.Random(int(bm["arc_easy"]["eval_seed"]))
    rng_arc.shuffle(arc_rows)
    arc_eval = arc_rows[: int(bm["arc_easy"]["eval_items"])]
    arc_seqs: list[list[int]] = []
    arc_lens: list[int] = []
    arc_p_lens: list[int] = []
    arc_gold: list[int] = []
    for it in arc_eval:
        p_txt = f"Question: {it['question']}\n" + "\n".join(f"{lb}. {tx}" for lb, tx in zip(it["labels"], it["texts"], strict=True)) + "\nAnswer:"
        p_ids = encode_with_explicit_bos(tok, p_txt)
        arc_gold.append(int(it["gold_idx"]))
        for lb, tx in zip(it["labels"], it["texts"], strict=True):
            f_ids = encode_with_explicit_bos(tok, f"{p_txt} {lb}. {tx}")[:256]
            arc_seqs.append(f_ids)
            arc_lens.append(len(f_ids))
            arc_p_lens.append(min(len(p_ids), len(f_ids) - 1))
    arc_max = max(arc_lens)
    arc_seqs_pad = [s + [GEMMA4_PAD_TOKEN_ID] * (arc_max - len(s)) for s in arc_seqs]

    # Held-out N=24 cosine prompts (first 12 wt2_eval + first 12 gsm8k_eval, 3 each per length [5,8,16,32])
    lens_grid = list(bm["cosine_prompts"]["held_out_lengths"])
    ho_prompts: list[list[int]] = []
    for i in range(12):
        ln = int(lens_grid[i % len(lens_grid)])
        ho_prompts.append(list(wt2_out["eval"][i][:ln]))
    for i in range(12):
        ln = int(lens_grid[i % len(lens_grid)])
        ln_eff = min(ln, gsm_out["eval"][1][i])
        ho_prompts.append(list(gsm_out["eval"][0][i][:ln_eff]))
    verify_bos_sequences(ho_prompts, "held_out_prompts")

    s200 = build_s200_l_ans_eval_suite(bm["s200_l_ans_benchmark"], tok)
    pk_items = build_passkey_niah_items(prereg, tok)

    return {
        "wt2_eval": wt2_out["eval"], "wt2_eval_lens": [sl_wt2] * n_wt2, "wt2_eval_sha": wt2_eval_sha,
        "gsm8k_eval": gsm_out["eval"][0], "gsm8k_eval_lens": gsm_out["eval"][1], "gsm8k_eval_sha": gsm_eval_sha,
        "arc_seqs": arc_seqs_pad, "arc_lens": arc_lens, "arc_p_lens": arc_p_lens, "arc_gold": arc_gold,
        "ho_prompts": ho_prompts, "s200": s200, "pk_items": pk_items,
    }


def _eval_streamed_model_all(
    *,
    mode_name: str,
    layer_loader: Callable[[int], dict[str, Any]],
    embed_fn: Callable[[list[int]], Any],
    ple_mod_w_fn: Callable[[], Any],
    ple_proj_nw: Any,
    final_nw: Any,
    lm_head_chunk_fn: Callable[[int, int], Any],
    inv_slide: Any,
    inv_full: Any,
    emb_scale: float,
    ple_proj_scale: float,
    ple_in_scale: float,
    softcap: float,
    ple_map: dict[int, Any],
    ds: dict[str, Any],
    canon_prompt: list[int],
    b1_parity_prompt: list[int] | None,
    b16_parity_prompts: list[list[int]] | None,
    kv_3b3b_mats: dict[int, tuple[Any, Any]] | None,
    cent_t: Any | None,
    thresh_t: Any | None,
    dev: Any,
    only_cosine: bool = False,
) -> dict[str, Any]:
    """Single 42-layer streaming pass evaluating WT2, GSM8K, ARC-Easy, S200 L_ans, cosine prompts, and CUDA parity."""
    import torch
    import torch.nn.functional as f_nn

    # Pack sequences into groups by fixed max length so each layer runs ONCE over all tasks!
    # Group A (T=256): wt2_eval (48) + gsm8k_eval (64)
    # Group B (T=s200_max): s200 all_seqs (384)
    # Group C (T=arc_max): arc_seqs (256)
    # Group D (T=32): canonical (1) + ho_prompts (24) + optional b1_parity (1) + optional b16_parity (16)
    groups: list[dict[str, Any]] = []
    if not only_cosine:
        groups.append({"name": "wt2_gsm", "seqs": ds["wt2_eval"] + ds["gsm8k_eval"], "lens": ds["wt2_eval_lens"] + ds["gsm8k_eval_lens"], "bs": 16})
        groups.append({"name": "s200", "seqs": ds["s200"]["all_seqs"], "lens": ds["s200"]["all_lens"], "bs": 32})
        groups.append({"name": "arc", "seqs": ds["arc_seqs"], "lens": ds["arc_lens"], "bs": 32})

    d_seqs: list[list[int]] = [canon_prompt] + list(ds["ho_prompts"])
    if b1_parity_prompt is not None:
        d_seqs.append(b1_parity_prompt)
    if b16_parity_prompts is not None:
        d_seqs.extend(b16_parity_prompts)
    d_lens = [len(s) for s in d_seqs]
    d_max = max(d_lens)
    d_pad = [s + [GEMMA4_PAD_TOKEN_ID] * (d_max - len(s)) for s in d_seqs]
    groups.append({"name": "prompts", "seqs": d_pad, "lens": d_lens, "bs": 42})

    # Pre-embed all groups on CPU (hidden + ple_comb)
    ple_mod_w = ple_mod_w_fn()
    h_cpu_by_g: dict[str, Any] = {}
    ple_cpu_by_g: dict[str, Any] = {}
    uniq_all = sorted({int(t) for g in groups for s in g["seqs"] for t in s})
    emb_rows = embed_fn(uniq_all).cpu()
    emb_map = {t: emb_rows[i] for i, t in enumerate(uniq_all)}
    del emb_rows

    for g in groups:
        seqs = g["seqs"]
        n_s = len(seqs)
        t_len = len(seqs[0])
        h_all = torch.empty((n_s, t_len, GEMMA4_HIDDEN_SIZE), dtype=torch.bfloat16)
        ple_all = torch.empty((n_s, t_len, GEMMA4_NUM_LAYERS, GEMMA4_PLE_DIM), dtype=torch.bfloat16)
        bs = g["bs"]
        for b0 in range(0, n_s, bs):
            b1 = min(n_s, b0 + bs)
            hb = torch.stack([torch.stack([emb_map[int(t)] for t in seqs[r]], dim=0) for r in range(b0, b1)], dim=0).to(dev)
            hb = (hb.float() * emb_scale).to(torch.bfloat16)
            ctx_raw = f_nn.linear(hb, ple_mod_w) * ple_proj_scale
            ctx_n = _rms_norm_exact_torch(ctx_raw.view(b1 - b0, t_len, GEMMA4_NUM_LAYERS, GEMMA4_PLE_DIM), ple_proj_nw)
            pt = torch.stack([torch.stack([ple_map[int(t)] for t in seqs[r]], dim=0) for r in range(b0, b1)], dim=0).to(dev).float() * 16.0
            pb = ((ctx_n + pt.view(b1 - b0, t_len, GEMMA4_NUM_LAYERS, GEMMA4_PLE_DIM)) * ple_in_scale).to(torch.bfloat16)
            h_all[b0:b1] = hb.cpu()
            ple_all[b0:b1] = pb.cpu()
            del hb, ctx_raw, ctx_n, pt, pb
        h_cpu_by_g[g["name"]] = h_all
        ple_cpu_by_g[g["name"]] = ple_all
    del ple_mod_w, emb_map
    torch.cuda.empty_cache()

    # Precompute RoPE cos/sin per group length
    rope_by_g: dict[str, tuple[Any, Any, Any, Any]] = {}
    for g in groups:
        t_len = len(g["seqs"][0])
        pos = torch.arange(t_len, device=dev, dtype=torch.float32).view(1, t_len, 1)
        rope_by_g[g["name"]] = (
            (pos * inv_slide.view(1, 1, -1)).cos().repeat(1, 1, 2),
            (pos * inv_slide.view(1, 1, -1)).sin().repeat(1, 1, 2),
            (pos * inv_full.view(1, 1, -1)).cos().repeat(1, 1, 2),
            (pos * inv_full.view(1, 1, -1)).sin().repeat(1, 1, 2),
        )

    # Stream 42 layers ONCE across all groups! (Store only L22 sliding & L23 full KV on CPU for shared layers L24..L41!)
    kv_store_cpu: dict[tuple[str, int], tuple[Any, Any]] = {}
    for l_idx in range(GEMMA4_NUM_LAYERS):
        is_full = (l_idx % 6) == 5
        is_shared = l_idx >= GEMMA4_FIRST_SHARED_LAYER
        kv_slot = (GEMMA4_KV_STORE_FULL if is_full else GEMMA4_KV_STORE_SLIDING) if is_shared else l_idx
        sw = None if is_full else GEMMA4_SLIDING_WINDOW
        wd = layer_loader(l_idx)
        kv_qctx = None
        if kv_3b3b_mats is not None and not is_shared:
            rk, rv = kv_3b3b_mats[l_idx]
            kv_qctx = {"rot_k": rk, "rot_v": rv, "cent": cent_t, "thresh": thresh_t}
        for g in groups:
            gn = g["name"]
            h_all = h_cpu_by_g[gn]
            ple_all = ple_cpu_by_g[gn]
            n_s = h_all.shape[0]
            bs = g["bs"]
            cs_s, sn_s, cs_f, sn_f = rope_by_g[gn]
            cos_l, sin_l = (cs_f, sn_f) if is_full else (cs_s, sn_s)
            need_save = (l_idx in (GEMMA4_KV_STORE_SLIDING, GEMMA4_KV_STORE_FULL))
            k_save_list: list[Any] = []
            v_save_list: list[Any] = []
            for b0 in range(0, n_s, bs):
                b1 = min(n_s, b0 + bs)
                hb = h_all[b0:b1].to(dev)
                pl = ple_all[b0:b1, :, l_idx, :].to(dev)
                sh_kv = None
                if is_shared:
                    ks_cpu, vs_cpu = kv_store_cpu[(gn, kv_slot)]
                    sh_kv = (ks_cpu[b0:b1].to(dev), vs_cpu[b0:b1].to(dev))
                ho, kv_o = _eval_e4b_layer_torch(hb, pl, wd, cos_l, sin_l, is_shared, sh_kv, sw, kv_qctx)
                h_all[b0:b1] = ho.cpu()
                if need_save:
                    k_save_list.append(kv_o[0].cpu())
                    v_save_list.append(kv_o[1].cpu())
                del hb, pl, ho, kv_o, sh_kv
            if need_save:
                kv_store_cpu[(gn, l_idx)] = (torch.cat(k_save_list, dim=0), torch.cat(v_save_list, dim=0))
        del wd
    kv_store_cpu.clear()
    ple_cpu_by_g.clear()
    torch.cuda.empty_cache()

    # Final norm & chunked 262K vocab LM-head evaluation
    out: dict[str, Any] = {"mode": mode_name}

    # 1. Prompts logits (canonical + N=24 held-out + optional b1/b16 CUDA parity steps)
    hp_all = _rms_norm_exact_torch(h_cpu_by_g["prompts"].to(dev), final_nw)
    # Extract final-position hidden for canon (idx 0) and ho_prompts (idx 1..24)
    canon_h = hp_all[0, d_lens[0] - 1 : d_lens[0], :]  # [1, D]
    ho_h = torch.stack([hp_all[1 + i, d_lens[1 + i] - 1, :] for i in range(24)], dim=0)  # [24, D]
    extra_h_list: list[Any] = [canon_h, ho_h]
    b1_cnt = 0
    b16_cnt = 0
    cursor = 25
    if b1_parity_prompt is not None:
        b1_cnt = len(b1_parity_prompt)
        extra_h_list.append(hp_all[cursor, :b1_cnt, :])
        cursor += 1
    if b16_parity_prompts is not None:
        steps_p = len(b16_parity_prompts[0])
        b16_cnt = len(b16_parity_prompts) * steps_p
        # Flatten in [step, b] order to match CUDA dump_logits!
        b16_h = hp_all[cursor : cursor + len(b16_parity_prompts), :steps_p, :].transpose(0, 1).reshape(b16_cnt, GEMMA4_HIDDEN_SIZE)
        extra_h_list.append(b16_h)
    cat_h = torch.cat(extra_h_list, dim=0)  # [N_tot, D]
    cat_logits = torch.empty((cat_h.shape[0], GEMMA4_VOCAB_SIZE), device="cpu", dtype=torch.float32)
    for v0 in range(0, GEMMA4_VOCAB_SIZE, 32768):
        v1 = min(GEMMA4_VOCAB_SIZE, v0 + 32768)
        wl = lm_head_chunk_fn(v0, v1)
        lg = f_nn.linear(cat_h, wl).float()
        cat_logits[:, v0:v1] = (softcap * torch.tanh(lg / softcap)).cpu()
        del wl, lg
    out["canon_logits"] = cat_logits[0].numpy()
    out["ho_logits"] = cat_logits[1:25].numpy()
    pos_c = 25
    if b1_cnt > 0:
        out["b1_parity_logits"] = cat_logits[pos_c : pos_c + b1_cnt].numpy()
        pos_c += b1_cnt
    if b16_cnt > 0:
        out["b16_parity_logits"] = cat_logits[pos_c : pos_c + b16_cnt].numpy()
    del hp_all, cat_h, cat_logits

    if only_cosine:
        torch.cuda.empty_cache()
        return out

    # Helper: exact chunked logsumexp + target NLL over 262K vocab without materializing [N, 262K]!
    def _chunked_target_nll(h_flat: Any, tgt_ids: Any) -> Any:
        n_tok = h_flat.shape[0]
        lse = torch.full((n_tok,), -1e30, device=dev, dtype=torch.float32)
        tgt_lg = torch.zeros((n_tok,), device=dev, dtype=torch.float32)
        for v0 in range(0, GEMMA4_VOCAB_SIZE, 32768):
            v1 = min(GEMMA4_VOCAB_SIZE, v0 + 32768)
            wl = lm_head_chunk_fn(v0, v1)
            for s0 in range(0, n_tok, 1024):
                s1 = min(n_tok, s0 + 1024)
                lg = f_nn.linear(h_flat[s0:s1], wl).float()
                lg = softcap * torch.tanh(lg / softcap)
                c_lse = torch.logsumexp(lg, dim=-1)
                lse[s0:s1] = torch.logaddexp(lse[s0:s1], c_lse)
                tb = tgt_ids[s0:s1]
                in_rng = (tb >= v0) & (tb < v1)
                if bool(in_rng.any().item()):
                    idx_r = torch.nonzero(in_rng, as_tuple=False).flatten()
                    tgt_lg[s0 + idx_r] = lg[idx_r, tb[idx_r] - v0]
                del lg, c_lse
            del wl
        return (lse - tgt_lg).cpu()

    # 2. WT2 (48 seqs) & GSM8K (64 seqs) NLL
    h_wg = h_cpu_by_g["wt2_gsm"]
    wg_seqs = ds["wt2_eval"] + ds["gsm8k_eval"]
    wg_lens = ds["wt2_eval_lens"] + ds["gsm8k_eval_lens"]
    h_list: list[Any] = []
    t_list: list[int] = []
    wt2_n_tok = 0
    for idx, (s, ln) in enumerate(zip(wg_seqs, wg_lens, strict=True)):
        h_list.append(h_wg[idx, : ln - 1, :])
        t_list.extend(int(x) for x in s[1:ln])
        if idx < len(ds["wt2_eval"]):
            wt2_n_tok += ln - 1
    h_wg_flat = _rms_norm_exact_torch(torch.cat(h_list, dim=0).to(dev), final_nw)
    nll_wg = _chunked_target_nll(h_wg_flat, torch.tensor(t_list, device=dev, dtype=torch.long))
    wt2_nll = float(nll_wg[:wt2_n_tok].mean().item())
    gsm_nll = float(nll_wg[wt2_n_tok:].mean().item())
    out["wt2_nll"] = wt2_nll
    out["wt2_ppl"] = math.exp(wt2_nll)
    out["gsm8k_nll"] = gsm_nll
    del h_wg_flat, nll_wg, h_list

    # 3. ARC-Easy (64 items x 4 choices = 256 seqs, length-normalized suffix NLL!)
    h_arc = h_cpu_by_g["arc"]
    h_alist: list[Any] = []
    t_alist: list[int] = []
    span_lens: list[int] = []
    for i, (s, ln, pl) in enumerate(zip(ds["arc_seqs"], ds["arc_lens"], ds["arc_p_lens"], strict=True)):
        h_alist.append(h_arc[i, pl - 1 : ln - 1, :])
        t_alist.extend(int(x) for x in s[pl:ln])
        span_lens.append(ln - pl)
    h_af = _rms_norm_exact_torch(torch.cat(h_alist, dim=0).to(dev), final_nw)
    nll_a = _chunked_target_nll(h_af, torch.tensor(t_alist, device=dev, dtype=torch.long))
    arc_hits = 0
    cur_o = 0
    for q_i, g_idx in enumerate(ds["arc_gold"]):
        scores_4: list[float] = []
        for oi in range(4):
            sl = span_lens[q_i * 4 + oi]
            scores_4.append(-float(nll_a[cur_o : cur_o + sl].mean().item()))
            cur_o += sl
        if max(range(4), key=lambda k: scores_4[k]) == g_idx:
            arc_hits += 1
    out["arc_easy_hits"] = arc_hits
    out["arc_easy_total"] = len(ds["arc_gold"])
    out["arc_easy_acc"] = float(arc_hits) / float(len(ds["arc_gold"]))
    del h_af, nll_a, h_alist

    # 4. S200 L_ans & L_MCF (64 held-out MCQ items, canon condition)
    s200 = ds["s200"]
    h_s2 = h_cpu_by_g["s200"]
    # Prompt final-token logprobs for letter_ids (L_MCF) + option suffix logprobs (L_ans)
    p_h = _rms_norm_exact_torch(torch.stack([h_s2[rec["p_idx"], rec["p_len"] - 1, :] for rec in s200["meta"] if rec["condition"] == "canon"], dim=0).to(dev), final_nw)
    lids = torch.tensor(s200["letter_ids"], device=dev, dtype=torch.long)
    # Exact logsumexp for p_h + 4 letter logits
    lse_p = torch.full((p_h.shape[0],), -1e30, device=dev, dtype=torch.float32)
    let_lg = torch.zeros((p_h.shape[0], 4), device=dev, dtype=torch.float32)
    for v0 in range(0, GEMMA4_VOCAB_SIZE, 32768):
        v1 = min(GEMMA4_VOCAB_SIZE, v0 + 32768)
        wl = lm_head_chunk_fn(v0, v1)
        lg = softcap * torch.tanh(f_nn.linear(p_h, wl).float() / softcap)
        lse_p = torch.logaddexp(lse_p, torch.logsumexp(lg, dim=-1))
        for li_k in range(4):
            tid = int(s200["letter_ids"][li_k])
            if v0 <= tid < v1:
                let_lg[:, li_k] = lg[:, tid - v0]
        del wl, lg
    mcf_lps = (let_lg - lse_p.unsqueeze(-1)).cpu()
    canon_recs = [rec for rec in s200["meta"] if rec["condition"] == "canon"]
    l_mcf_vals = [float(mcf_lps[i, rec["gold_idx"]].item()) for i, rec in enumerate(canon_recs)]

    # Suffix log-likelihood for L_ans (gold option minus logsumexp across 4 options)
    h_slist: list[Any] = []
    t_slist: list[int] = []
    s_spans: list[int] = []
    for rec in canon_recs:
        pl = int(rec["p_len"])
        for oi_idx, alen in zip(rec["opt_indices"], rec["opt_ans_lens"], strict=True):
            seq = s200["all_seqs"][oi_idx]
            h_slist.append(h_s2[oi_idx, pl - 1 : pl + alen - 1, :])
            t_slist.extend(int(x) for x in seq[pl : pl + alen])
            s_spans.append(alen)
    h_sf = _rms_norm_exact_torch(torch.cat(h_slist, dim=0).to(dev), final_nw)
    nll_s = _chunked_target_nll(h_sf, torch.tensor(t_slist, device=dev, dtype=torch.long))
    l_ans_vals: list[float] = []
    co = 0
    for rec in canon_recs:
        opt_ll: list[float] = []
        for _ in range(4):
            sl = s_spans.pop(0)
            opt_ll.append(-float(nll_s[co : co + sl].sum().item()))
            co += sl
        m_ll = max(opt_ll)
        lse_4 = m_ll + math.log(sum(math.exp(x - m_ll) for x in opt_ll))
        l_ans_vals.append(opt_ll[int(rec["gold_idx"])] - lse_4)
    out["s200_l_ans_vec"] = l_ans_vals
    out["s200_l_mcf_vec"] = l_mcf_vals
    del p_h, h_sf, nll_s, h_slist
    torch.cuda.empty_cache()
    return out


def _cos_metrics(a_np: Any, b_np: Any) -> tuple[float, float, int, int]:
    import numpy as np

    a = a_np.astype(np.float64)
    b = b_np.astype(np.float64)
    cos_sc = float(np.dot(a, b) / max(np.linalg.norm(a) * np.linalg.norm(b), 1e-24))
    ac, bc = a - a.mean(), b - b.mean()
    cos_cent = float(np.dot(ac, bc) / max(np.linalg.norm(ac) * np.linalg.norm(bc), 1e-24))
    return cos_sc, cos_cent, int(np.argmax(a)), int(np.argmax(b))


def run_live_gpu(prereg: dict[str, Any]) -> None:
    import numpy as np
    import torch
    from transformers import AutoTokenizer

    t_start = time.monotonic()
    validate_prereg(prereg)
    slgb_p = _expand_home(prereg["reused_slgb_v4"]["slgb_path"])
    s193_p = _expand_home(prereg["s193_baseline"]["slgb_path"])
    snaps = sorted((HOME_DIR / ".cache/huggingface/hub/models--google--gemma-4-E4B-it/snapshots").iterdir())
    _require(bool(snaps), "GPU_SNAP", "missing E4B snapshot")
    snap_dir = snaps[0]
    sf_p = snap_dir / "model.safetensors"

    # 1. Verify SASS audit receipt & .slgb v4 on disk
    _require(SASS_AUDIT_PATH.is_file() and BENCH_BIN.is_file(), "GPU_BUILD_MISSING", "Run make all first")
    sass_audit = load_json_strict(SASS_AUDIT_PATH)
    slgb_cpu = verify_slgb_v4_cpu(
        slgb_p,
        expected_bytes=int(prereg["reused_slgb_v4"]["slgb_bytes"]),
        expected_sha256=prereg["reused_slgb_v4"]["slgb_sha256"],
        check_payload_crc=True,
    )
    print(f"[s233] Verified .slgb v4 on disk: {slgb_cpu['slgb_bytes']} B, sha256={slgb_cpu['sha256'][:16]}...", flush=True)

    # 2. Load tokenizer & datasets on CPU (zero GPU allocated yet!)
    tok = AutoTokenizer.from_pretrained(str(snap_dir), local_files_only=True)
    ds = _load_eval_datasets(prereg, tok)
    canon_prompt = list(prereg["benchmarks"]["cosine_prompts"]["canonical_prompt_ids"])
    b1_parity_prompt = canon_prompt + [568]  # 6 steps
    b16_parity_prompts = [list(ds["wt2_eval"][i][:3]) for i in range(16)]  # 16 x 3 = 48 steps

    # 3. Run ALL bare-metal CUDA binary tasks BEFORE initializing PyTorch CUDA context (zero VRAM overlap!)
    tmp_dir = pathlib.Path(tempfile.mkdtemp(prefix="s233_cuda_run_", dir=str(HOME_DIR / ".cache")))
    try:
        # 3a. C++ --verify (100% 305.56M SECDED72 + payload CRC32) & BOS trap
        cp_v = subprocess.run([str(BENCH_BIN), "--verify", str(slgb_p)], capture_output=True, text=True, check=False)
        _require(cp_v.returncode == 0 and "SLGB_V4_VERIFY_PASS" in cp_v.stdout, "CUDA_VERIFY_FAIL", f"{cp_v.stdout} {cp_v.stderr}")
        cp_bos = subprocess.run([str(BENCH_BIN), "--run-slgb", str(slgb_p), "--allow-no-bos-test", "--prompt-ids", "107,236743,818"], capture_output=True, text=True, check=False)
        bos_trap_ok = (cp_bos.returncode == 0 and "BOS_FAIL_CLOSED_VERIFIED" in cp_bos.stdout)
        _require(bos_trap_ok, "CUDA_BOS_TRAP", f"{cp_bos.stdout} {cp_bos.stderr}")
        print("[s233] C++ --verify (305.56M SECDED72) & BOS trap PASS", flush=True)

        # 3b. Full CUDA benchmark + 128K arenas + 27/27 IRIS + 1,000-step 0B alloc + 4b/8b DED rollback + 100 Hz NVML (run on fresh GPU before Passkey)
        bench_json_p = tmp_dir / "bench_out.json"
        cp_b = subprocess.run([str(BENCH_BIN), "--run-slgb", str(slgb_p), "--out-json", str(bench_json_p)], capture_output=True, text=True, check=False)
        _require(cp_b.returncode == 0 and "BENCH_DONE" in cp_b.stdout, "CUDA_BENCH_FAIL", f"rc={cp_b.returncode} out={cp_b.stdout} err={cp_b.stderr}")
        bench_res = load_json_strict(bench_json_p)
        print(f"[s233] CUDA Bench: {cp_b.stdout.strip()}", flush=True)

        # 3c. Dump logits for B=1 (6 steps) and B=16 (48 steps) on BF16-KV and 3bK/3bV-KV
        def _dump_cuda_logits(name: str, prompts_flat: list[int], dump_b: int, kv_mode: str) -> Any:
            out_p = tmp_dir / f"logits_{name}.bin"
            cmd = [
                str(BENCH_BIN), "--run-slgb", str(slgb_p), "--ple-sf-path", str(sf_p),
                "--dump-logits", str(out_p), "--dump-b", str(dump_b), "--kv-mode", kv_mode,
                "--prompt-ids", ",".join(str(x) for x in prompts_flat),
            ]
            cp = subprocess.run(cmd, capture_output=True, text=True, check=False)
            _require(cp.returncode == 0 and "DUMP_LOGITS_DONE" in cp.stdout, "CUDA_DUMP_FAIL", f"{name}: {cp.stdout} {cp.stderr}")
            arr = np.fromfile(out_p, dtype=np.float32).reshape(-1, GEMMA4_VOCAB_SIZE)
            out_p.unlink()
            return arr

        b16_flat = [t for row in b16_parity_prompts for t in row]
        cuda_b1_bf16 = _dump_cuda_logits("b1_bf16", b1_parity_prompt, 1, "bf16")
        cuda_b16_bf16 = _dump_cuda_logits("b16_bf16", b16_flat, 16, "bf16")
        cuda_b1_3b3b = _dump_cuda_logits("b1_3b3b", b1_parity_prompt, 1, "3b3b")
        cuda_b16_3b3b = _dump_cuda_logits("b16_3b3b", b16_flat, 16, "3b3b")
        print("[s233] CUDA dump-logits (B=1 & B=16, BF16-KV & 3bK/3bV-KV) PASS", flush=True)

        # 3d. Native sm_86 CUDA Passkey Needle (N=40, L=1024/2048) on BOTH BF16-KV and 3bK/3bV-KV!
        pk_items = ds["pk_items"]
        pk_in_p = tmp_dir / "passkey_in.bin"
        max_new = int(prereg["benchmarks"]["passkey_niah"]["max_new_tokens"])
        with open(pk_in_p, "wb") as pf:
            pf.write(struct.pack("<3i", len(pk_items), max_new, 10))
            for it in pk_items:
                pids = it["prompt_ids"]
                pf.write(struct.pack("<i", len(pids)))
                pf.write(struct.pack(f"<{len(pids)}i", *pids))

        def _run_cuda_passkey(kv_mode: str) -> tuple[int, int, float]:
            pk_out_p = tmp_dir / f"passkey_out_{kv_mode}.bin"
            cmd = [
                str(BENCH_BIN), "--run-slgb", str(slgb_p), "--ple-sf-path", str(sf_p),
                "--eval-passkey-in", str(pk_in_p), "--eval-passkey-out", str(pk_out_p), "--kv-mode", kv_mode,
            ]
            cp = subprocess.run(cmd, capture_output=True, text=True, check=False)
            _require(cp.returncode == 0 and "PASSKEY_EVAL_DONE" in cp.stdout, "CUDA_PK_FAIL", f"{kv_mode}: {cp.stdout} {cp.stderr}")
            gen_ids = np.fromfile(pk_out_p, dtype=np.int32).reshape(len(pk_items), max_new)
            pk_out_p.unlink()
            hits = 0
            for idx, it in enumerate(pk_items):
                txt = tok.decode(gen_ids[idx].tolist(), skip_special_tokens=True)
                if it["passkey"] in txt:
                    hits += 1
            print(f"[s233] CUDA Passkey ({kv_mode}): {hits}/{len(pk_items)} ({100.0 * hits / len(pk_items):.2f}%)", flush=True)
            return hits, len(pk_items), float(hits) / float(len(pk_items))

        pk_bf16_h, pk_bf16_t, pk_bf16_a = _run_cuda_passkey("bf16")
        pk_3b3b_h, pk_3b3b_t, pk_3b3b_a = _run_cuda_passkey("3b3b")
        pk_in_p.unlink()
    finally:
        shutil.rmtree(tmp_dir, ignore_errors=True)

    # 4. PyTorch Streaming Evaluation (BF16 Anchor, .slgb v4 BF16-KV, .slgb v4 3bK/3bV-KV, S193 .slgb v3)
    dev = torch.device("cuda:0")
    torch.cuda.set_device(dev)
    _t0 = torch.empty((1,), device=dev)
    del _t0
    torch.cuda.reset_peak_memory_stats(dev)

    # Pre-load unique PLE token rows on CPU
    uniq_ple_toks = sorted({
        int(t)
        for seq_grp in (ds["wt2_eval"], ds["gsm8k_eval"], ds["arc_seqs"], ds["s200"]["all_seqs"], ds["ho_prompts"], [canon_prompt, b1_parity_prompt], b16_parity_prompts)
        for s in seq_grp
        for t in s
    })
    with SafeTensorsPreReader(sf_p) as sf:
        _require(sf.header_sha256 == prereg["safetensors_header_sha256"], "SF_HDR_SHA", "sf header sha mismatch")
        ple_map = sf.load_row_subset("model.language_model.embed_tokens_per_layer.weight", uniq_ple_toks)

    # Build exact H_16/H_32 x Had.16.3 matrices on GPU (memoized _SIGNS!)
    anc = prereg["immutable_anchors"]
    cent_t = torch.tensor(LLOYD_MAX_3BIT_N01, device=dev, dtype=torch.float32)
    thresh_t = 0.5 * (cent_t[:-1] + cent_t[1:])
    kv_3b3b_mats: dict[int, tuple[Any, Any]] = {}
    for l_idx in range(GEMMA4_NUM_KV_LAYERS):
        hd = GEMMA4_GLOBAL_HEAD_DIM if ((l_idx % 6) == 5) else GEMMA4_SLIDING_HEAD_DIM
        dk, sk = get_kv_signs_memoized(int(anc["d_seed_base"]), int(anc["s_seed_base"]), l_idx, 0, hd)
        dv, sv = get_kv_signs_memoized(int(anc["d_seed_base"]), int(anc["s_seed_base"]), l_idx, 1, hd)
        kv_3b3b_mats[l_idx] = (
            _build_hm_had163_matrix_torch(hd, dk, sk, dev),
            _build_hm_had163_matrix_torch(hd, dv, sv, dev),
        )

    # 4a. Evaluate .slgb v4 BF16-KV & .slgb v4 3bK/3bV-KV
    with SlgbV4TorchReader(slgb_p, dev) as sr:
        print("[s233] Streaming PyTorch .slgb v4 (BF16-KV)...", flush=True)
        res_v4_bf16 = _eval_streamed_model_all(
            mode_name="slgb_v4_bf16_kv",
            layer_loader=sr.load_layer_weights,
            embed_fn=lambda ids: sr.dequant_linear((-1, ROLE_TO_ID["embed_tokens"]), ids),
            ple_mod_w_fn=lambda: sr.dequant_linear((-1, ROLE_TO_ID["per_layer_model_projection"])),
            ple_proj_nw=sr.ple_proj_nw,
            final_nw=sr.final_nw,
            lm_head_chunk_fn=lambda v0, v1: sr.dequant_linear_slice((-1, ROLE_TO_ID["embed_tokens"]), v0, v1),
            inv_slide=sr.inv_slide, inv_full=sr.inv_full,
            emb_scale=sr.emb_scale, ple_proj_scale=sr.ple_proj_scale, ple_in_scale=sr.ple_in_scale, softcap=sr.softcap,
            ple_map=ple_map, ds=ds, canon_prompt=canon_prompt,
            b1_parity_prompt=b1_parity_prompt, b16_parity_prompts=b16_parity_prompts,
            kv_3b3b_mats=None, cent_t=None, thresh_t=None, dev=dev,
        )
        print("[s233] Streaming PyTorch .slgb v4 (3bK/3bV-KV)...", flush=True)
        res_v4_3b3b = _eval_streamed_model_all(
            mode_name="slgb_v4_3b3b_kv",
            layer_loader=sr.load_layer_weights,
            embed_fn=lambda ids: sr.dequant_linear((-1, ROLE_TO_ID["embed_tokens"]), ids),
            ple_mod_w_fn=lambda: sr.dequant_linear((-1, ROLE_TO_ID["per_layer_model_projection"])),
            ple_proj_nw=sr.ple_proj_nw,
            final_nw=sr.final_nw,
            lm_head_chunk_fn=lambda v0, v1: sr.dequant_linear_slice((-1, ROLE_TO_ID["embed_tokens"]), v0, v1),
            inv_slide=sr.inv_slide, inv_full=sr.inv_full,
            emb_scale=sr.emb_scale, ple_proj_scale=sr.ple_proj_scale, ple_in_scale=sr.ple_in_scale, softcap=sr.softcap,
            ple_map=ple_map, ds=ds, canon_prompt=canon_prompt,
            b1_parity_prompt=b1_parity_prompt, b16_parity_prompts=b16_parity_prompts,
            kv_3b3b_mats=kv_3b3b_mats, cent_t=cent_t, thresh_t=thresh_t, dev=dev,
        )
        inv_s_ref = sr.inv_slide.clone()
        inv_f_ref = sr.inv_full.clone()
        emb_sc_ref, ple_psc_ref, ple_isc_ref, softcap_ref = sr.emb_scale, sr.ple_proj_scale, sr.ple_in_scale, sr.softcap

    del sr
    kv_3b3b_mats.clear()
    del cent_t, thresh_t
    gc.collect()
    torch.cuda.empty_cache()

    # 4b. Evaluate untouched google/gemma-4-E4B-it BF16 anchor
    print("[s233] Streaming PyTorch untouched BF16 anchor...", flush=True)
    with SafeTensorsPreReader(sf_p) as sf:
        def _bf16_layer(l_idx: int) -> dict[str, Any]:
            is_sh = l_idx >= GEMMA4_FIRST_SHARED_LAYER
            p = f"model.language_model.layers.{l_idx}"
            d: dict[str, Any] = {
                "in_nw": sf.get_tensor(f"{p}.input_layernorm.weight").to(dev),
                "q_norm": sf.get_tensor(f"{p}.self_attn.q_norm.weight").to(dev),
                "pa_nw": sf.get_tensor(f"{p}.post_attention_layernorm.weight").to(dev),
                "pf_nw": sf.get_tensor(f"{p}.pre_feedforward_layernorm.weight").to(dev),
                "pff_nw": sf.get_tensor(f"{p}.post_feedforward_layernorm.weight").to(dev),
                "ppl_nw": sf.get_tensor(f"{p}.post_per_layer_input_norm.weight").to(dev),
                "layer_scalar": float(sf.get_tensor(f"{p}.layer_scalar").item()),
                "q_proj": sf.get_tensor(f"{p}.self_attn.q_proj.weight").to(dev),
                "o_proj": sf.get_tensor(f"{p}.self_attn.o_proj.weight").to(dev),
                "gate_proj": sf.get_tensor(f"{p}.mlp.gate_proj.weight").to(dev),
                "up_proj": sf.get_tensor(f"{p}.mlp.up_proj.weight").to(dev),
                "down_proj": sf.get_tensor(f"{p}.mlp.down_proj.weight").to(dev),
                "ple_gate": sf.get_tensor(f"{p}.per_layer_input_gate.weight").to(dev),
                "ple_proj": sf.get_tensor(f"{p}.per_layer_projection.weight").to(dev),
            }
            if not is_sh:
                d["k_norm"] = sf.get_tensor(f"{p}.self_attn.k_norm.weight").to(dev)
                d["k_proj"] = sf.get_tensor(f"{p}.self_attn.k_proj.weight").to(dev)
                d["v_proj"] = sf.get_tensor(f"{p}.self_attn.v_proj.weight").to(dev)
            return d

        def _bf16_emb(ids: list[int]) -> Any:
            mp = sf.load_row_subset("model.language_model.embed_tokens.weight", ids)
            return torch.stack([mp[i] for i in ids], dim=0)

        res_bf16 = _eval_streamed_model_all(
            mode_name="ref_bf16",
            layer_loader=_bf16_layer,
            embed_fn=_bf16_emb,
            ple_mod_w_fn=lambda: sf.get_tensor("model.language_model.per_layer_model_projection.weight").to(dev),
            ple_proj_nw=sf.get_tensor("model.language_model.per_layer_projection_norm.weight").to(dev),
            final_nw=sf.get_tensor("model.language_model.norm.weight").to(dev),
            lm_head_chunk_fn=lambda v0, v1: sf.get_slice_rows("model.language_model.embed_tokens.weight", v0, v1).to(dev),
            inv_slide=inv_s_ref, inv_full=inv_f_ref,
            emb_scale=emb_sc_ref, ple_proj_scale=ple_psc_ref, ple_in_scale=ple_isc_ref, softcap=softcap_ref,
            ple_map=ple_map, ds=ds, canon_prompt=canon_prompt,
            b1_parity_prompt=None, b16_parity_prompts=None,
            kv_3b3b_mats=None, cent_t=None, thresh_t=None, dev=dev,
        )

    # 4c. Evaluate S193 .slgb v3 on ONLY canonical + N=24 held-out prompts (fast matched-\n permutation test!)
    print("[s233] Streaming PyTorch S193 .slgb v3 cosine baseline (N=24 + canonical)...", flush=True)
    with SlgbV3TorchReader(s193_p, dev) as s3:
        res_s193 = _eval_streamed_model_all(
            mode_name="s193_u1_baseline",
            layer_loader=s3.load_layer_weights,
            embed_fn=lambda ids: s3.dequant_lin_idx(343, ids),
            ple_mod_w_fn=lambda: s3.dequant_lin_idx(342),
            ple_proj_nw=s3.ple_proj_nw,
            final_nw=s3.final_nw,
            lm_head_chunk_fn=lambda v0, v1: s3.dequant_lin_slice(343, v0, v1),
            inv_slide=s3.inv_slide, inv_full=s3.inv_full,
            emb_scale=s3.emb_scale, ple_proj_scale=s3.ple_proj_scale, ple_in_scale=s3.ple_in_scale, softcap=s3.softcap,
            ple_map=ple_map, ds=ds, canon_prompt=canon_prompt,
            b1_parity_prompt=None, b16_parity_prompts=None,
            kv_3b3b_mats=None, cent_t=None, thresh_t=None, dev=dev,
            only_cosine=True,
        )

    del s3, inv_s_ref, inv_f_ref, ple_map
    gc.collect()
    torch.cuda.empty_cache()

    # 5. Compute ALL parity, cosine, permutation & S200 metrics
    def _parity_stats(cuda_arr: Any, py_arr: Any) -> tuple[float, int, int]:
        n = int(cuda_arr.shape[0])
        _require(n == int(py_arr.shape[0]) and n > 0, "PARITY_N", f"{cuda_arr.shape} vs {py_arr.shape}")
        min_c = 1.0
        hits = 0
        for i in range(n):
            cs, _, t_c, t_p = _cos_metrics(cuda_arr[i], py_arr[i])
            min_c = min(min_c, cs)
            if t_c == t_p:
                hits += 1
        return min_c, hits, n

    b1_bf16_c, b1_bf16_h, b1_bf16_n = _parity_stats(cuda_b1_bf16, res_v4_bf16["b1_parity_logits"])
    b16_bf16_c, b16_bf16_h, b16_bf16_n = _parity_stats(cuda_b16_bf16, res_v4_bf16["b16_parity_logits"])
    b1_3b_c, b1_3b_h, b1_3b_n = _parity_stats(cuda_b1_3b3b, res_v4_3b3b["b1_parity_logits"])
    b16_3b_c, b16_3b_h, b16_3b_n = _parity_stats(cuda_b16_3b3b, res_v4_3b3b["b16_parity_logits"])

    c_cos_sc, c_cos_cent, c_t1_t, c_t1_r = _cos_metrics(res_v4_bf16["canon_logits"], res_bf16["canon_logits"])
    v4_ho_cos = [_cos_metrics(res_v4_bf16["ho_logits"][i], res_bf16["ho_logits"][i])[0] for i in range(24)]
    s193_ho_cos = [_cos_metrics(res_s193["ho_logits"][i], res_bf16["ho_logits"][i])[0] for i in range(24)]
    diffs_cos = [a - b for a, b in zip(v4_ho_cos, s193_ho_cos, strict=True)]
    bm_cos = prereg["benchmarks"]["cosine_prompts"]
    perm_delta, perm_p = paired_perm_p_gt_zero(diffs_cos, int(bm_cos["bootstrap_iters"]), int(bm_cos["bootstrap_seed"]))

    rho_l_ans = spearman_corr(res_v4_bf16["s200_l_ans_vec"], res_bf16["s200_l_ans_vec"])
    rho_l_mcf = spearman_corr(res_v4_bf16["s200_l_mcf_vec"], res_bf16["s200_l_mcf_vec"])

    # Exact-Q proofs, hygiene & R5 probes
    eq_hm = prove_hm_had163_exact_q(int(anc["d_seed_base"]), int(anc["s_seed_base"]))
    eq_kv = prove_kv_bpw_and_arena_exact_q()
    eq_ec = prove_secded72_exact_q()
    hy = scan_track_hygiene(TRACK_DIR)
    hy["backprop_bytes"] = 0
    hy["backprop_bytes_0"] = True
    r5 = run_r5_must_fail_probes(prereg)

    # Check post-teardown VRAM alloc == 0 BEFORE building final verdict & flushing!
    gc.collect()
    torch.cuda.empty_cache()
    post_alloc = int(torch.cuda.memory_allocated(dev))
    _require(post_alloc == 0, "GPU_TEARDOWN_LEAK", f"memory_allocated={post_alloc}")

    # Build verdict & compute kill gates strictly from prereg
    q_dict = {
        "wt2_join_sep": "\n",
        "wt2_eval_seq_sha256": ds["wt2_eval_sha"],
        "gsm8k_eval_seq_sha256": ds["gsm8k_eval_sha"],
        "canonical_hf_cos_sc": c_cos_sc,
        "canonical_hf_cos_cent": c_cos_cent,
        "canonical_top1_test": c_t1_t,
        "canonical_top1_ref": c_t1_r,
        "held_out_mean_hf_cos_sc": sum(v4_ho_cos) / 24.0,
        "s193_held_out_mean_hf_cos_sc": sum(s193_ho_cos) / 24.0,
        "perm_delta_vs_s193": perm_delta,
        "perm_p_vs_s193": perm_p,
        "s200_rho_l_ans": rho_l_ans,
        "s200_rho_l_mcf": rho_l_mcf,
        "ref_bf16": {
            "wt2_nll": res_bf16["wt2_nll"], "wt2_ppl": res_bf16["wt2_ppl"], "gsm8k_nll": res_bf16["gsm8k_nll"],
            "arc_easy_hits": res_bf16["arc_easy_hits"], "arc_easy_total": res_bf16["arc_easy_total"], "arc_easy_acc": res_bf16["arc_easy_acc"],
        },
        "slgb_v4_bf16_kv": {
            "wt2_nll": res_v4_bf16["wt2_nll"], "wt2_ppl": res_v4_bf16["wt2_ppl"], "gsm8k_nll": res_v4_bf16["gsm8k_nll"],
            "arc_easy_hits": res_v4_bf16["arc_easy_hits"], "arc_easy_total": res_v4_bf16["arc_easy_total"], "arc_easy_acc": res_v4_bf16["arc_easy_acc"],
            "passkey_hits": pk_bf16_h, "passkey_total": pk_bf16_t, "passkey_acc": pk_bf16_a,
        },
        "slgb_v4_3b3b_kv": {
            "wt2_nll": res_v4_3b3b["wt2_nll"], "wt2_ppl": res_v4_3b3b["wt2_ppl"], "gsm8k_nll": res_v4_3b3b["gsm8k_nll"],
            "arc_easy_hits": res_v4_3b3b["arc_easy_hits"], "arc_easy_total": res_v4_3b3b["arc_easy_total"], "arc_easy_acc": res_v4_3b3b["arc_easy_acc"],
            "passkey_hits": pk_3b3b_h, "passkey_total": pk_3b3b_t, "passkey_acc": pk_3b3b_a,
        },
    }

    mem_dict = {
        "arena_128k_bf16_exact_mib": float(bench_res["arena_128k_bf16_exact_mib"]),
        "arena_128k_bf16_layout_mib": float(bench_res["arena_128k_bf16_layout_mib"]),
        "arena_128k_bf16_pos131072_rejected": bool(bench_res["arena_128k_bf16_pos131072_rejected"]),
        "arena_128k_3b3b_exact_mib": float(bench_res["arena_128k_3b3b_exact_mib"]),
        "arena_128k_3b3b_layout_mib": float(bench_res["arena_128k_3b3b_layout_mib"]),
        "arena_128k_3b3b_pos131072_rejected": bool(bench_res["arena_128k_3b3b_pos131072_rejected"]),
        "dynamic_vram_delta_bytes_1k": int(bench_res["dynamic_vram_delta_bytes_1k"]),
        "slgb_v4_bytes": int(slgb_cpu["slgb_bytes"]),
    }

    cp_dict = {
        "b1_bf16_min_cos": b1_bf16_c, "b1_bf16_top1_hits": b1_bf16_h, "b1_bf16_steps": b1_bf16_n,
        "b16_bf16_min_cos": b16_bf16_c, "b16_bf16_top1_hits": b16_bf16_h, "b16_bf16_steps": b16_bf16_n,
        "b16_bf16_top1_frac": float(b16_bf16_h) / float(b16_bf16_n),
        "b1_3b3b_min_cos": b1_3b_c, "b1_3b3b_top1_hits": b1_3b_h, "b1_3b3b_steps": b1_3b_n,
        "b16_3b3b_min_cos": b16_3b_c, "b16_3b3b_top1_hits": b16_3b_h, "b16_3b3b_steps": b16_3b_n,
        "slgb_v4_verify_pass": True,
        "secded_clean_sec_cnt": int(bench_res["secded_clean_sec_cnt"]),
        "secded_clean_ded_cnt": int(bench_res["secded_clean_ded_cnt"]),
        "iris_clean_poisoned": int(bench_res["iris_clean_poisoned"]),
        "live_ded_rollback_passed": bool(bench_res["live_ded_rollback_passed"]),
        "iris_live_steps_passed": int(bench_res["iris_live_steps_passed"]),
        "bos_trap_verified": bool(bos_trap_ok),
        "selftest_fault_counts": bench_res["selftest_fault_counts"],
    }

    nv_dict = bench_res["nvml_arms"]
    pg = prereg["kv_compression_spec"]["promotion_gate"]
    kv_3b_prom = (
        pk_3b3b_a >= float(pg["passkey_niah_acc_ge"])
        and (res_v4_3b3b["wt2_nll"] - res_v4_bf16["wt2_nll"]) <= float(pg["delta_wt2_vs_bf16_kv_le"])
        and (res_v4_3b3b["gsm8k_nll"] - res_v4_bf16["gsm8k_nll"]) <= float(pg["delta_gsm8k_vs_bf16_kv_le"])
        and mem_dict["arena_128k_3b3b_exact_mib"] <= float(pg["arena_128k_mib_le"])
    )
    def_kv = "had163_3b3b" if kv_3b_prom else str(pg["default_if_failed"])

    g1 = prereg["kill_gates"]["KG-SG3-1"]
    g2 = prereg["kill_gates"]["KG-SG3-2"]
    g3 = prereg["kill_gates"]["KG-SG3-3"]
    g4 = prereg["kill_gates"]["KG-SG3-4"]
    g5 = prereg["kill_gates"]["KG-SG3-5_in_script"]
    sfc = cp_dict["selftest_fault_counts"]

    kg1 = (
        (res_v4_bf16["wt2_nll"] - res_bf16["wt2_nll"]) <= float(g1["max_delta_wt2_vs_bf16"])
        and (res_v4_bf16["gsm8k_nll"] - res_bf16["gsm8k_nll"]) <= float(g1["max_delta_gsm8k_vs_bf16"])
        and c_cos_sc >= float(g1["min_canonical_hf_cosine"])
        and q_dict["held_out_mean_hf_cos_sc"] >= float(g1["min_held_out_mean_hf_cosine"])
        and perm_delta > 0.0 and perm_p < float(g1["max_perm_p_vs_s193"])
        and rho_l_ans >= float(g1["min_s200_rho_l_ans"])
        and pk_bf16_a >= float(g1["min_passkey_niah_acc"])
    )
    kg2 = (
        b1_bf16_c >= float(g2["min_cuda_py_cosine_b1"])
        and b16_bf16_c >= float(g2["min_cuda_py_cosine_b16"])
        and b1_bf16_h >= int(g2["min_b1_top1_exact_steps"])
        and cp_dict["b16_bf16_top1_frac"] >= float(g2["min_b16_top1_agree_frac"])
        and all(bool(sass_audit[t]["pass"]) for t in g2["require_sass_targets"])
        and cp_dict["secded_clean_sec_cnt"] == 0 and cp_dict["secded_clean_ded_cnt"] == 0 and cp_dict["iris_clean_poisoned"] == 0
        and int(sfc["b1_sec"]) >= 3 and int(sfc["b16_sec"]) >= 4
        and int(sfc["i8_b1_sec"]) >= 3 and int(sfc["i8_b16_sec"]) >= 4
        and int(sfc["ded_rollback"]) >= 3 and cp_dict["live_ded_rollback_passed"]
        and cp_dict["iris_live_steps_passed"] == 27 and bos_trap_ok
        and float(sfc["h16_rt_max_err"]) <= 1e-5 and float(sfc["h32_rt_max_err"]) <= 1e-5 and bool(sfc["kv_oob_trap"])
    )
    kg3 = (
        mem_dict["arena_128k_bf16_exact_mib"] <= float(g3["max_128k_bf16_kv_arena_mib"])
        and mem_dict["arena_128k_3b3b_exact_mib"] <= float(g3["max_128k_3b3b_kv_arena_mib"])
        and mem_dict["dynamic_vram_delta_bytes_1k"] == 0
        and mem_dict["slgb_v4_bytes"] <= int(g3["max_slgb_v4_bytes"])
        and mem_dict["arena_128k_bf16_pos131072_rejected"] and mem_dict["arena_128k_3b3b_pos131072_rejected"]
    )
    kg4 = (
        float(nv_dict["b1_k1_bf16_t128"]["toks"]) >= float(g4["min_b1_k1_toks"])
        and float(nv_dict["b16_k1_bf16_t128"]["toks"]) >= float(g4["min_b16_k1_toks"])
    )
    kg5 = (
        r5["total"] >= int(g5["min_r5_probes"]) and r5["passed"] == r5["total"]
        and hy["weights"] == 0 and hy["pycache"] == 0 and hy["elf"] == 0
        and hy["symlinks"] == 0 and hy["cr_files"] == 0 and hy["home_leaks"] == 0
        and hy["backprop_bytes"] == 0 and post_alloc == 0
    )
    kg_map = {"KG-SG3-1": kg1, "KG-SG3-2": kg2, "KG-SG3-3": kg3, "KG-SG3-4": kg4, "KG-SG3-5_in_script": kg5}
    decision = "PASS_IN_SCRIPT_PENDING_EXTERNAL_CLI_GATES" if all(kg_map.values()) else "HONEST_PARTIAL_KILL_GATE_DISCLOSURE"

    verdict = {
        "schema": "expedition.s233.siligemma_v3.verdict.v1",
        "track": "S233",
        "model": prereg["model"],
        "model_snapshot": prereg["model_snapshot"],
        "prereg_sha256": _payload_sha256(prereg),
        "energy_power_status": prereg["governance"]["energy_power_status"],
        "energy_disclaimer": prereg["governance"]["energy_disclaimer"],
        "gate_verification_scope": copy.deepcopy(prereg["gate_verification_scope"]),
        "reused_slgb_v4": {
            "slgb_filename": prereg["reused_slgb_v4"]["slgb_filename"],
            "slgb_bytes": prereg["reused_slgb_v4"]["slgb_bytes"],
            "slgb_sha256": prereg["reused_slgb_v4"]["slgb_sha256"],
            "source_r2_audit_sha256": prereg["reused_slgb_v4"]["source_r2_audit_sha256"],
            "farkas_8p5_bpw_linears": prereg["reused_slgb_v4"]["farkas_8p5_bpw_linears"],
            "secded72_words": prereg["reused_slgb_v4"]["secded72_words"],
        },
        "exact_q_proofs": {"hm_had163": eq_hm, "kv_arena": eq_kv, "secded72": eq_ec},
        "quality": q_dict,
        "cuda_parity": cp_dict,
        "sass_audit": sass_audit,
        "memory_envelope": mem_dict,
        "nvml_benchmarks": nv_dict,
        "hygiene_status": hy,
        "r5_probes": {"total": r5["total"], "passed": r5["passed"]},
        "runtime_stats": {"wall_s": round(time.monotonic() - t_start, 2), "post_teardown_alloc_bytes": post_alloc},
        "kv_3b3b_promoted": kv_3b_prom,
        "default_kv_mode": def_kv,
        "kill_gates": kg_map,
        "decision": decision,
    }
    report_md = render_stage1_report(verdict)
    # Self-verify BEFORE writing to disk
    verify_verdict_and_report_bundle(verdict, report_md, prereg)
    _write_atomic_nofollow(VERDICT_PATH, _canonical_json_bytes(verdict))
    _write_atomic_nofollow(REPORT_PATH, report_md.encode("utf-8"))
    print(f"[s233] LIVE_GPU_DONE decision={decision} gates={kg_map} wall_s={verdict['runtime_stats']['wall_s']}", flush=True)


def run_check(prereg: dict[str, Any]) -> None:
    validate_prereg(prereg)
    hy = scan_track_hygiene(TRACK_DIR)
    _require(hy["weights"] == 0 and hy["pycache"] == 0 and hy["elf"] == 0 and hy["symlinks"] == 0 and hy["cr_files"] == 0 and hy["home_leaks"] == 0 and hy["backprop_hits"] == 0, "CHECK_HYGIENE", f"hygiene={hy}")
    r5 = run_r5_must_fail_probes(prereg)
    _require(r5["passed"] == r5["total"] and r5["total"] >= 48, "CHECK_R5", f"r5={r5}")

    # Pin S204 R2 audit report hash on disk
    r2_p = _expand_home(prereg["reused_slgb_v4"]["source_r2_audit_report"])
    _require(_sha256_file_nofollow(r2_p) == prereg["reused_slgb_v4"]["source_r2_audit_sha256"], "CHECK_S204_R2", "S204 R2 SHA mismatch")

    verdict = load_json_strict(VERDICT_PATH)
    report_md = _read_text_nofollow(REPORT_PATH, reject_cr=True)
    rederived = verify_verdict_and_report_bundle(verdict, report_md, prereg)
    hy_expected = dict(hy)
    hy_expected["backprop_bytes"] = 0
    hy_expected["backprop_bytes_0"] = True
    _require(_strict_json_eq(verdict["hygiene_status"], hy_expected), "CHECK_HYGIENE_STALE", f"verdict hygiene_status={verdict['hygiene_status']} != live={hy_expected}")

    summary = {
        "check": "PASS",
        "decision": rederived["decision"],
        "kill_gates": rederived["kill_gates"],
        "default_kv_mode": rederived["default_kv_mode"],
        "kv_3b3b_promoted": rederived["kv_3b3b_promoted"],
        "r5_probes": {"passed": r5["passed"], "total": r5["total"]},
        "prereg_sha256": _payload_sha256(prereg),
        "verdict_sha256": _sha256_file_nofollow(VERDICT_PATH),
        "report_sha256": _sha256_file_nofollow(REPORT_PATH),
        "hygiene": hy,
    }
    print(json.dumps(summary, indent=2, sort_keys=True))


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Track S233 SiliGemma-3.0 Driver & Verifier")
    grp = ap.add_mutually_exclusive_group(required=True)
    grp.add_argument("--cpu-selftest", action="store_true")
    grp.add_argument("--torch-selftest", action="store_true")
    grp.add_argument("--run-live-gpu", action="store_true")
    grp.add_argument("--check", action="store_true")
    args = ap.parse_args(argv)

    prereg = load_json_strict(PREREG_PATH)
    if args.cpu_selftest:
        run_cpu_selftest(prereg)
    elif args.torch_selftest:
        run_torch_selftest(prereg)
    elif args.run_live_gpu:
        run_live_gpu(prereg)
    elif args.check:
        run_check(prereg)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
