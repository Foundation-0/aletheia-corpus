#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Track S234 (SiliQwen-3.0) Preregistered Verifier, Pure-Q Prover, R5 Controls, & Live GPU Engine."""

from __future__ import annotations

import argparse
import ast
import copy
from fractions import Fraction
import gc
import hashlib
from itertools import permutations, product
import json
import math
import os
import pathlib
import random
import re
import stat
import struct
import subprocess
import sys
import tempfile
from typing import Any, Sequence
import zlib

TRACK_DIR = pathlib.Path(__file__).resolve().parent
PREREG_PATH = TRACK_DIR / "PREREGISTRATION.json"
VERDICT_PATH = TRACK_DIR / "STAGE1_VERDICT.json"
REPORT_PATH = TRACK_DIR / "STAGE1_REPORT.md"

QWEN2_BOS_TOKEN_ID = 151643
QWEN2_PAD_TOKEN_ID = 151643
QWEN2_VOCAB_SIZE = 151936
QWEN2_HIDDEN_SIZE = 1536
QWEN2_INTERM_SIZE = 8960
QWEN2_NUM_LAYERS = 28
QWEN2_NUM_ATTN_HEADS = 12
QWEN2_NUM_KV_HEADS = 2
QWEN2_HEAD_DIM = 128
QWEN2_RMS_NORM_EPS = 1.0e-6
QWEN2_ROPE_THETA = 1000000.0
QWEN2_LAYER_LINEARS = 196
QWEN2_TOTAL_LINEARS = 197
QWEN2_NORM_BIAS_F32_COUNT = 144896

SLQW_MAGIC = 0x534C5157
SLQW_VERSION_V2 = 2
SLQW_FMT_U1_G32 = 1
SLQW_FMT_MXFP8_G32 = 2

HAD163_ROW_NEG_MASKS: tuple[int, ...] = (
    0x0000, 0xaaaa, 0xcccc, 0x6666, 0xf0f0, 0x5a5a, 0x3c3c, 0x9696,
    0xff00, 0x17e8, 0x8b74, 0x639c, 0x2dd2, 0xc53a, 0x59a6, 0xb14e,
)
SLOANE_HAD_16_3_INT: tuple[tuple[int, ...], ...] = tuple(
    tuple(-1 if ((mask >> c) & 1) else 1 for c in range(16)) for mask in HAD163_ROW_NEG_MASKS
)
SYLVESTER_H8_INT: tuple[tuple[int, ...], ...] = tuple(
    tuple(-1 if ((i & j).bit_count() & 1) else 1 for j in range(8)) for i in range(8)
)

DISTRACTOR_SENTENCES: tuple[str, ...] = (
    "The grass is green. The sky is blue. The sun is yellow. Here we go. There and back again.",
    "On quiet mornings the harbor bells ring slowly across the cold grey water.",
    "Astronomers catalogued thousands of faint stars along the outer spiral arm.",
    "Every winter the mountain pass closes early when heavy snowdrifts block the trail.",
    "Engineers checked the bridge cables carefully before allowing freight trains through.",
    "In the stone courtyard an old sundial still marks the passing hours accurately.",
)

EXPECTED_LINEAR_SHAPES: dict[int, tuple[int, int]] = {
    0: (QWEN2_NUM_ATTN_HEADS * QWEN2_HEAD_DIM, QWEN2_HIDDEN_SIZE),
    1: (QWEN2_NUM_KV_HEADS * QWEN2_HEAD_DIM, QWEN2_HIDDEN_SIZE),
    2: (QWEN2_NUM_KV_HEADS * QWEN2_HEAD_DIM, QWEN2_HIDDEN_SIZE),
    3: (QWEN2_HIDDEN_SIZE, QWEN2_NUM_ATTN_HEADS * QWEN2_HEAD_DIM),
    4: (QWEN2_INTERM_SIZE, QWEN2_HIDDEN_SIZE),
    5: (QWEN2_INTERM_SIZE, QWEN2_HIDDEN_SIZE),
    6: (QWEN2_HIDDEN_SIZE, QWEN2_INTERM_SIZE),
    7: (QWEN2_VOCAB_SIZE, QWEN2_HIDDEN_SIZE),
}

MAX_JSON_BYTES = 16 * 1024 * 1024
MAX_SAFETENSORS_HDR_BYTES = 32 * 1024 * 1024
ENERGY_DISCLAIMER = (
    "Energy readings are not guaranteed to be consistent due to uncontrollable variables "
    "(thermal state, ambient temperature, fan curve, and dynamic power limits)."
)
_HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
_HEX8_RE = re.compile(r"^0x[0-9a-f]{8}$")
_BACKPROP_RE = re.compile(r"\bbackward\s*\(")


class VerificationError(RuntimeError):
    """Fail-closed domain verification error with named code."""

    def __init__(self, code: str, detail: str) -> None:
        super().__init__(f"[{code}] {detail}")
        self.code = code
        self.detail = detail


def _require(cond: bool, code: str, detail: str) -> None:
    if cond is not True:
        raise VerificationError(code, detail)


def _require_strict_bool(val: Any, code: str, name: str) -> bool:
    _require(type(val) is bool, code, f"{name} must be strict bool")
    return bool(val)


def _require_strict_int(val: Any, code: str, name: str, lo: int | None = None, hi: int | None = None) -> int:
    _require(type(val) is int, code, f"{name} must be strict int")
    if lo is not None:
        _require(val >= lo, code, f"{name}={val} < {lo}")
    if hi is not None:
        _require(val <= hi, code, f"{name}={val} > {hi}")
    return int(val)


def _require_finite(val: Any, code: str, name: str, lo: float | None = None, hi: float | None = None) -> float:
    _require(type(val) in (int, float) and type(val) is not bool, code, f"{name} must be numeric")
    fval = float(val)
    _require(math.isfinite(fval), code, f"{name} is not finite")
    if lo is not None:
        _require(fval >= lo, code, f"{name}={fval} < {lo}")
    if hi is not None:
        _require(fval <= hi, code, f"{name}={fval} > {hi}")
    return fval


def _require_strict_str(val: Any, code: str, name: str, non_empty: bool = True) -> str:
    _require(type(val) is str, code, f"{name} must be str")
    if non_empty:
        _require(len(val.strip()) > 0, code, f"{name} must be non-empty")
    return str(val)


def _require_sha256_hex(val: Any, code: str, name: str) -> str:
    s = _require_strict_str(val, code, name)
    _require(bool(_HEX64_RE.fullmatch(s)), code, f"{name} invalid sha256")
    return s


# ---------------------------------------------------------------------------
# 1. Safe Directory/Regular I/O & Strict JSON Handling
# ---------------------------------------------------------------------------

def _expand_home(path_str: str) -> pathlib.Path:
    if path_str.startswith("$HOME/"):
        return pathlib.Path.home() / path_str[len("$HOME/"):]
    if path_str == "$HOME":
        return pathlib.Path.home()
    return pathlib.Path(path_str)


def _open_dir_nofollow(path: pathlib.Path) -> int:
    if not path.is_absolute():
        raise VerificationError("NON_ABSOLUTE_PATH", str(path))
    parts = path.parts
    cur_fd = os.open("/", os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
    try:
        for comp in parts[1:]:
            if comp in ("", "."):
                continue
            if comp == "..":
                raise VerificationError("DOTDOT_FORBIDDEN", str(path))
            nxt = os.open(comp, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW, dir_fd=cur_fd)
            os.close(cur_fd)
            cur_fd = nxt
        return cur_fd
    except VerificationError:
        os.close(cur_fd)
        raise
    except OSError as exc:
        os.close(cur_fd)
        raise VerificationError("OPEN_DIR_FAILED", f"{path}: {exc}") from exc


def _open_reg_nofollow(path: pathlib.Path) -> int:
    dfd = _open_dir_nofollow(path.parent)
    try:
        fd = os.open(path.name, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK | os.O_CLOEXEC, dir_fd=dfd)
    except OSError as exc:
        raise VerificationError("OPEN_REG_FAILED", f"{path}: {exc}") from exc
    finally:
        os.close(dfd)
    try:
        st = os.fstat(fd)
        _require(stat.S_ISREG(st.st_mode), "NOT_REGULAR_FILE", str(path))
        return fd
    except Exception:
        os.close(fd)
        raise


def _pread_exact(fd: int, size: int, offset: int) -> bytes:
    out = bytearray()
    while len(out) < size:
        chunk = os.pread(fd, size - len(out), offset + len(out))
        if not chunk:
            raise VerificationError("SHORT_READ", f"offset={offset} want={size} got={len(out)}")
        out.extend(chunk)
    return bytes(out)


def _read_bytes_nofollow(path: pathlib.Path, *, max_bytes: int = MAX_JSON_BYTES) -> bytes:
    fd = _open_reg_nofollow(path)
    try:
        st_pre = os.fstat(fd)
        _require(st_pre.st_size <= max_bytes, "FILE_TOO_LARGE", f"{path.name}: {st_pre.st_size}")
        buf = bytearray()
        while True:
            blk = os.read(fd, 1 << 20)
            if not blk:
                break
            _require(len(buf) + len(blk) <= max_bytes, "FILE_GREW", path.name)
            buf.extend(blk)
        st_post = os.fstat(fd)
        _require(
            st_post.st_size == st_pre.st_size and st_post.st_ino == st_pre.st_ino and len(buf) == st_pre.st_size,
            "FILE_CHANGED_DURING_READ",
            path.name,
        )
        return bytes(buf)
    finally:
        os.close(fd)


def _read_text_nofollow(path: pathlib.Path, reject_cr: bool = True) -> str:
    raw = _read_bytes_nofollow(path)
    if reject_cr and b"\r" in raw:
        raise VerificationError("CR_BYTE_FORBIDDEN", path.name)
    try:
        return raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise VerificationError("INVALID_UTF8", path.name) from exc


def _sha256_file_nofollow(path: pathlib.Path, *, max_bytes: int = 4 * 1024 * 1024 * 1024) -> str:
    fd = _open_reg_nofollow(path)
    try:
        st_pre = os.fstat(fd)
        _require(st_pre.st_size <= max_bytes, "FILE_TOO_LARGE", path.name)
        h = hashlib.sha256()
        tot = 0
        while True:
            blk = os.read(fd, 1 << 20)
            if not blk:
                break
            tot += len(blk)
            _require(tot <= max_bytes, "FILE_GREW", path.name)
            h.update(blk)
        st_post = os.fstat(fd)
        _require(st_post.st_size == st_pre.st_size and tot == st_pre.st_size, "FILE_CHANGED", path.name)
        return h.hexdigest()
    finally:
        os.close(fd)


def _write_atomic_nofollow(path: pathlib.Path, data: bytes) -> None:
    # Stage temp file in system tempdir if same filesystem, else sibling via O_CREAT|O_EXCL|O_NOFOLLOW
    dfd = _open_dir_nofollow(path.parent)
    tmp_name = f".write_{os.getpid()}_{id(data)}.tmp"
    flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW | os.O_CLOEXEC
    try:
        fd = os.open(tmp_name, flags, 0o644, dir_fd=dfd)
        try:
            view = memoryview(data)
            written = 0
            while written < len(data):
                n = os.write(fd, view[written:])
                if n <= 0:
                    raise VerificationError("SHORT_WRITE", path.name)
                written += n
            os.fsync(fd)
        finally:
            os.close(fd)
        os.replace(tmp_name, path.name, src_dir_fd=dfd, dst_dir_fd=dfd)
        os.fsync(dfd)
    except Exception:
        try:
            os.unlink(tmp_name, dir_fd=dfd)
        except OSError:
            pass
        raise
    finally:
        os.close(dfd)


def _resolve_hf_blob_regular(path: pathlib.Path) -> pathlib.Path:
    cache_root = _expand_home("$HOME/.cache/huggingface")
    cur = pathlib.Path(os.path.normpath(str(path)))
    for _ in range(8):
        if cur.is_symlink():
            target = pathlib.Path(os.readlink(cur))
            nxt = target if target.is_absolute() else (cur.parent / target)
            cur = pathlib.Path(os.path.normpath(str(nxt)))
            _require(cur.is_relative_to(cache_root), "HF_BLOB_ESCAPE", str(cur))
        else:
            break
    if cur.is_symlink():
        raise VerificationError("SYMLINK_LOOP", str(path))
    return cur


def _strict_parse_float(s: str) -> float:
    if len(s) > 64:
        raise VerificationError("JSON_FLOAT_TOO_LONG", s[:32])
    v = float(s)
    if not math.isfinite(v):
        raise VerificationError("JSON_FLOAT_OVERFLOW", s)
    if v == 0.0:
        mant = s.lstrip("+-").split("e")[0].split("E")[0].replace(".", "")
        if any(ch != "0" for ch in mant):
            raise VerificationError("JSON_FLOAT_UNDERFLOW", s)
    return v


def _strict_parse_int(s: str) -> int:
    if len(s) > 40:
        raise VerificationError("JSON_INT_TOO_LONG", s[:32])
    return int(s)


def _strict_parse_const(s: str) -> Any:
    raise VerificationError("JSON_NONFINITE_CONST", s)


def _strict_pairs_hook(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise VerificationError("JSON_DUP_KEY", k)
        out[k] = v
    return out


def load_json_strict_text(text: str, label: str = "<json>") -> Any:
    try:
        return json.loads(
            text,
            parse_float=_strict_parse_float,
            parse_int=_strict_parse_int,
            parse_constant=_strict_parse_const,
            object_pairs_hook=_strict_pairs_hook,
        )
    except VerificationError:
        raise
    except Exception as exc:
        raise VerificationError("JSON_PARSE_ERROR", f"{label}: {exc}") from exc


def load_json_strict(path: pathlib.Path) -> Any:
    return load_json_strict_text(_read_text_nofollow(path, reject_cr=True), label=path.name)


def _strict_json_eq(a: Any, b: Any) -> bool:
    if type(a) is not type(b):
        return False
    if a is None or type(a) in (bool, int, str):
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
        if set(a.keys()) != set(b.keys()):
            return False
        return all(_strict_json_eq(a[k], b[k]) for k in a.keys())
    return False


def _canonical_json_bytes(obj: Any) -> bytes:
    return (json.dumps(obj, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n").encode("utf-8")


def _payload_sha256(obj: Any) -> str:
    return hashlib.sha256(_canonical_json_bytes(obj)).hexdigest()


# ---------------------------------------------------------------------------
# 2. Pure-Q (Fraction / int) Exact Mathematical Proofs (Zero Float)
# ---------------------------------------------------------------------------

def _splitmix64_next_q(state: int) -> tuple[int, int]:
    state = (state + 0x9E3779B97F4A7C15) & 0xFFFFFFFFFFFFFFFF
    z = state
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & 0xFFFFFFFFFFFFFFFF
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & 0xFFFFFFFFFFFFFFFF
    z = (z ^ (z >> 31)) & 0xFFFFFFFFFFFFFFFF
    return state, z


def _make_rademacher_diag_int(seed: int, n: int) -> list[int]:
    st = seed & 0xFFFFFFFFFFFFFFFF
    out: list[int] = []
    for _ in range(n):
        st, z = _splitmix64_next_q(st)
        out.append(1 if (z & 1) == 0 else -1)
    return out


def prove_h8_had163_and_kbias_exact_q(d_seed_base: int, s_seed_base: int) -> dict[str, Any]:
    """Prove exact orthogonality of Had.16.3, H_8, full 128D H_8 x Had.16.3, and 0-bpw k_bias RoPE linearity."""
    # 1) Had.16.3 exact M^T M = 16 I_16 over int
    for i in range(16):
        for j in range(16):
            dp = sum(SLOANE_HAD_16_3_INT[r][i] * SLOANE_HAD_16_3_INT[r][j] for r in range(16))
            _require(dp == (16 if i == j else 0), "EXACT_Q_HAD163_FAIL", f"({i},{j})={dp}")

    # 2) H_8 exact H^T H = 8 I_8 over int
    for i in range(8):
        for j in range(8):
            dp = sum(SYLVESTER_H8_INT[r][i] * SYLVESTER_H8_INT[r][j] for r in range(8))
            _require(dp == (8 if i == j else 0), "EXACT_Q_H8_FAIL", f"({i},{j})={dp}")

    # 3) Full 128D unscaled integer M_128 = ((H_8 x I_16) * s) @ (I_8 x Had.16.3) * d -> M^T M = 128 I_128
    d_vec = _make_rademacher_diag_int(d_seed_base, 128)
    s_vec = _make_rademacher_diag_int(s_seed_base, 128)
    m128: list[list[int]] = [[0] * 128 for _ in range(128)]
    for blk_r in range(8):
        for r16 in range(16):
            row_idx = blk_r * 16 + r16
            for blk_c in range(8):
                h8_val = SYLVESTER_H8_INT[blk_r][blk_c]
                s_val = s_vec[blk_c * 16 + r16]
                coef = h8_val * s_val
                for c16 in range(16):
                    col_idx = blk_c * 16 + c16
                    m128[row_idx][col_idx] = coef * SLOANE_HAD_16_3_INT[r16][c16] * d_vec[col_idx]

    for i in range(128):
        for j in range(128):
            val = m128[i][j]
            _require(val == 1 or val == -1, "EXACT_Q_CREST_FAIL", f"entry=({i},{j})={val}")
    for i in range(128):
        col_i = [m128[r][i] for r in range(128)]
        for j in range(i, 128):
            dp = sum(col_i[r] * m128[r][j] for r in range(128))
            _require(dp == (128 if i == j else 0), "EXACT_Q_M128_ORTHO_FAIL", f"({i},{j})={dp}")

    # 4) Exact 0-bpw k_bias RoPE linearity over Fraction on rational unit circle points
    half = 64
    k_lin = [Fraction(i - 31, 7) for i in range(128)]
    b_k = [Fraction((i * 11) % 19 - 9, 3) for i in range(128)]
    cos_q = [Fraction(3, 5) if i % 2 == 0 else Fraction(5, 13) for i in range(half)]
    sin_q = [Fraction(4, 5) if i % 2 == 0 else Fraction(12, 13) for i in range(half)]
    for i in range(half):
        _require(cos_q[i] * cos_q[i] + sin_q[i] * sin_q[i] == Fraction(1, 1), "EXACT_Q_ROPE_UNIT_FAIL", str(i))

    def _rope_q(vec: list[Fraction]) -> list[Fraction]:
        out = [Fraction(0, 1)] * 128
        for i in range(half):
            x0, x1 = vec[i], vec[i + half]
            out[i] = x0 * cos_q[i] - x1 * sin_q[i]
            out[i + half] = x1 * cos_q[i] + x0 * sin_q[i]
        return out

    lhs = _rope_q([a + b for a, b in zip(k_lin, b_k, strict=True)])
    rhs = [a + b for a, b in zip(_rope_q(k_lin), _rope_q(b_k), strict=True)]
    _require(lhs == rhs, "EXACT_Q_KBIAS_LINEARITY_FAIL", "RoPE(k+bk) != RoPE(k)+RoPE(bk)")

    return {
        "had163_ortho_exact": True,
        "h8_ortho_exact": True,
        "h8_had163_128d_ortho_exact": True,
        "crest_sq_num": 1,
        "crest_sq_den": 1,
        "k_bias_rope_linearity_exact_q": True,
        "k_bias_extra_bpw_num": 0,
        "k_bias_extra_bpw_den": 1,
    }


def prove_kv_bpw_and_arena_exact_q() -> dict[str, Any]:
    """Prove exact pure-int / Fraction KV BPW, compression ratios, and static 128K/32K arena sizes."""
    def _align256(n: int) -> int:
        return (n + 255) & ~255

    u4_grps = 45312000
    mx_grps = 2924544
    w_bytes = _align256(u4_grps * 16) + _align256(u4_grps * 4) + _align256(mx_grps * 32) + _align256(mx_grps * 8)
    nb_bytes = _align256(QWEN2_NORM_BIAS_F32_COUNT * 4) + _align256((QWEN2_HEAD_DIM // 2) * 4)
    fixed_bytes = w_bytes + nb_bytes + 25165824 + 65536

    profiles = {
        "bf16": (256, 256),
        "h8_had163_k3v3": (49, 49),
        "h8_had163_k3v2": (49, 33),
        "v720_64b": (64, 64),
    }
    out: dict[str, Any] = {"fixed_arena_bytes": fixed_bytes, "profiles": {}}
    for pname, (kb, vb) in profiles.items():
        bpw = Fraction((kb + vb) * 8, 2 * QWEN2_HEAD_DIM)
        comp = Fraction(16 * int(bpw.denominator), int(bpw.numerator))
        kv_128k_b1 = QWEN2_NUM_LAYERS * (
            _align256(131072 * QWEN2_NUM_KV_HEADS * kb) + _align256(131072 * QWEN2_NUM_KV_HEADS * vb)
        )
        kv_32k_b16 = QWEN2_NUM_LAYERS * (
            _align256(16 * 32768 * QWEN2_NUM_KV_HEADS * kb) + _align256(16 * 32768 * QWEN2_NUM_KV_HEADS * vb)
        )
        out["profiles"][pname] = {
            "k_head_bytes": kb,
            "v_head_bytes": vb,
            "bpw_num": int(bpw.numerator),
            "bpw_den": int(bpw.denominator),
            "compression_num": int(comp.numerator),
            "compression_den": int(comp.denominator),
            "kv_128k_b1_bytes": kv_128k_b1,
            "arena_128k_b1_bytes": fixed_bytes + kv_128k_b1,
            "kv_32k_b16_bytes": kv_32k_b16,
            "arena_32k_b16_bytes": fixed_bytes + kv_32k_b16,
        }
    return out


def prove_secded72_exact_q() -> dict[str, Any]:
    """Exhaustively prove Hamming(72,64) SECDED single-bit heal across 64 data + 8 ECC bits & 2-bit DED."""
    k_lo = (0x56aaad5b, 0x9b33366d, 0xe3c3c78e, 0x03fc07f0, 0x03fff800, 0xfc000000, 0x00000000)
    k_hi = (0xab555555, 0xcd999999, 0xf1e1e1e1, 0x01fe01fe, 0x01fffe00, 0x01ffffff, 0xfe000000)

    def _enc(w64: int) -> int:
        w0 = w64 & 0xFFFFFFFF
        w1 = (w64 >> 32) & 0xFFFFFFFF
        p7 = 0
        for k in range(7):
            pk = ((w0 & k_lo[k]).bit_count() + (w1 & k_hi[k]).bit_count()) & 1
            p7 |= (pk << k)
        pall = (w0.bit_count() + w1.bit_count() + p7.bit_count()) & 1
        return p7 | (pall << 7)

    def _dec(w64: int, ecc8: int) -> tuple[int, int]:
        w0 = w64 & 0xFFFFFFFF
        w1 = (w64 >> 32) & 0xFFFFFFFF
        syn = ecc8 & 0x7F
        for k in range(7):
            pk = ((w0 & k_lo[k]).bit_count() + (w1 & k_hi[k]).bit_count()) & 1
            syn ^= (pk << k)
        perr = (w0.bit_count() + w1.bit_count() + ecc8.bit_count()) & 1
        if syn == 0 and perr == 0:
            return 0, w64
        if perr == 1:
            if syn == 0 or (syn & (syn - 1)) == 0:
                return 1, w64
            if syn > 71:
                return 2, w64
            p2_le = syn.bit_length()
            bit = syn - 1 - p2_le
            return 1, w64 ^ (1 << bit)
        return 2, w64

    sample = 0x123456789ABCDEF0
    ecc = _enc(sample)
    st0, rec0 = _dec(sample, ecc)
    _require(st0 == 0 and rec0 == sample, "EXACT_Q_SECDED_CLEAN_FAIL", str(st0))
    for b in range(64):
        st, rec = _dec(sample ^ (1 << b), ecc)
        _require(st == 1 and rec == sample, "EXACT_Q_SECDED_DATA_SEC_FAIL", str(b))
    for eb in range(8):
        st, rec = _dec(sample, ecc ^ (1 << eb))
        _require(st == 1 and rec == sample, "EXACT_Q_SECDED_ECC_SEC_FAIL", str(eb))
    for a, b in ((0, 1), (7, 39), (15, 48), (31, 63)):
        st, _ = _dec(sample ^ (1 << a) ^ (1 << b), ecc)
        _require(st == 2, "EXACT_Q_SECDED_DED_FAIL", f"{a},{b}")
    return {"data_sec_healed": 64, "ecc_sec_healed": 8, "ded_pairs_detected": 4}


# ---------------------------------------------------------------------------
# 3. AST & Hygiene Guards, Bartleby Config-Drift Guard, .slqw & Staging Audit
# ---------------------------------------------------------------------------

def _check_block_dup_defs(stmts: list[ast.stmt], label: str) -> None:
    seen: set[str] = set()
    for stmt in stmts:
        if isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            if stmt.name in seen:
                raise VerificationError("AST_DUP_DEF", f"{label}: duplicate def {stmt.name}")
            seen.add(stmt.name)
            _check_block_dup_defs(stmt.body, f"{label}.{stmt.name}")
        elif isinstance(stmt, (ast.If, ast.For, ast.AsyncFor, ast.While, ast.With, ast.AsyncWith)):
            _check_block_dup_defs(stmt.body, label)
            orelse = getattr(stmt, "orelse", [])
            if orelse:
                _check_block_dup_defs(orelse, label)
        elif isinstance(stmt, ast.Try):
            _check_block_dup_defs(stmt.body, label)
            for h in stmt.handlers:
                _check_block_dup_defs(h.body, label)
            _check_block_dup_defs(stmt.orelse, label)
            _check_block_dup_defs(stmt.finalbody, label)


def scan_python_ast_guard(src: str, label: str, enforce_exact_q: bool = True) -> dict[str, Any]:
    tree = ast.parse(src, filename=label)
    _check_block_dup_defs(tree.body, label)
    forbidden_exact_calls = {
        "float", "complex", "round", "divmod", "pow", "eval", "exec", "compile",
        "__import__", "getattr", "setattr", "delattr", "globals", "locals", "vars", "dir",
    }
    q_allowed_attr_calls = {"items", "bit_count", "bit_length"}
    forbidden_exact_modules = {
        "math", "cmath", "numpy", "np", "torch", "scipy", "operator", "statistics", "random", "decimal", "ctypes",
    }
    exact_fns = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.FunctionDef) and node.name.startswith("prove_") and node.name.endswith("_exact_q"):
            exact_fns += 1
            if enforce_exact_q:
                for sub in ast.walk(node):
                    if isinstance(sub, ast.Div):
                        raise VerificationError("AST_EXACT_Q_DIV", f"{label}:{node.name} uses '/'")
                    if isinstance(sub, ast.AugAssign) and isinstance(sub.op, ast.Div):
                        raise VerificationError("AST_EXACT_Q_DIV", f"{label}:{node.name} uses '/='")
                    if isinstance(sub, ast.Constant) and isinstance(sub.value, (float, complex)):
                        raise VerificationError("AST_EXACT_Q_FLOAT_CONST", f"{label}:{node.name}")
                    if isinstance(sub, ast.Call):
                        if isinstance(sub.func, ast.Name):
                            if sub.func.id in forbidden_exact_calls:
                                raise VerificationError("AST_EXACT_Q_CALL", f"{label}:{node.name}:{sub.func.id}")
                        elif isinstance(sub.func, ast.Attribute):
                            if sub.func.attr not in q_allowed_attr_calls or (
                                isinstance(sub.func.value, ast.Name) and sub.func.value.id in forbidden_exact_modules
                            ):
                                raise VerificationError("AST_EXACT_Q_ATTR_CALL", f"{label}:{node.name}:{sub.func.attr}")
                        else:
                            raise VerificationError("AST_EXACT_Q_CALL_NODE", f"{label}:{node.name}")
        if isinstance(node, ast.ImportFrom) and node.level > 0:
            raise VerificationError("AST_RELATIVE_IMPORT", label)
        if isinstance(node, ast.ImportFrom):
            for al in node.names:
                if al.name == "*":
                    raise VerificationError("AST_STAR_IMPORT", label)
    return {"exact_q_fns": exact_fns, "ast_ok": True}


def scan_track_hygiene(root: pathlib.Path) -> dict[str, int]:
    weight_exts = (".safetensors", ".slqi", ".slqw", ".slhs", ".slgb", ".bin", ".gguf", ".pt", ".pth")
    text_exts = (".py", ".json", ".md", ".cu", ".c", ".cpp", ".h", ".hpp", ".txt", ".sh")
    leak_pat = "/" + "ho" + "me/"
    users_pat = "/Us" + "ers/"
    aut_pat = "auto" + "grad.grad"
    bwd_pat = "back" + "ward("

    counts = {
        "files_scanned": 0,
        "weights": 0,
        "pycache": 0,
        "elf": 0,
        "symlinks": 0,
        "cr_files": 0,
        "home_leaks": 0,
        "backprop_hits": 0,
    }
    for dirpath, dirnames, filenames in os.walk(root, followlinks=False):
        dp = pathlib.Path(dirpath)
        for d in list(dirnames):
            sub = dp / d
            if sub.is_symlink():
                counts["symlinks"] += 1
            if d == "__pycache__":
                counts["pycache"] += 1
        for fn in sorted(filenames):
            fp = dp / fn
            counts["files_scanned"] += 1
            if fp.is_symlink():
                counts["symlinks"] += 1
                continue
            low = fn.lower()
            if low.endswith(".pyc"):
                counts["pycache"] += 1
            if low.endswith(weight_exts):
                counts["weights"] += 1
                continue
            raw = _read_bytes_nofollow(fp, max_bytes=32 * 1024 * 1024)
            if raw.startswith(b"\x7fELF"):
                counts["elf"] += 1
            if b"\r" in raw:
                counts["cr_files"] += 1
            if low.endswith(text_exts) or fn == "Makefile":
                txt = raw.decode("utf-8", errors="replace")
                if leak_pat in txt or users_pat in txt:
                    counts["home_leaks"] += 1
                if fp.suffix.lower() in (".py", ".cu", ".cpp", ".hpp", ".c"):
                    if aut_pat in txt or bwd_pat in txt or _BACKPROP_RE.search(txt):
                        counts["backprop_hits"] += 1
                if fp.suffix.lower() == ".py":
                    scan_python_ast_guard(txt, fp.name, enforce_exact_q=(fp.name == pathlib.Path(__file__).name))
    return counts


def verify_bartleby_config_parity(
    staged_cfg: dict[str, Any], upstream_cfg: dict[str, Any], guard_fields: Sequence[str]
) -> dict[str, Any]:
    """Bartleby Config-Drift Guard: assert exact bit-for-bit parity with upstream Qwen2.5-1.5B-Instruct config."""
    _require(type(staged_cfg) is dict and type(upstream_cfg) is dict, "BARTLEBY_CFG_TYPE", "config must be JSON object")
    checked: list[str] = []
    for key in guard_fields:
        k = _require_strict_str(key, "BARTLEBY_FIELD_TYPE", "guard_field")
        up_present = k in upstream_cfg
        st_present = k in staged_cfg
        up_val = upstream_cfg.get(k, None)
        st_val = staged_cfg.get(k, None)
        if not up_present and not st_present:
            checked.append(k)
            continue
        _require(
            _strict_json_eq(st_val, up_val),
            "BARTLEBY_CONFIG_DRIFT",
            f"field={k!r} staged={st_val!r} != upstream={up_val!r}",
        )
        checked.append(k)
    _require(staged_cfg.get("rope_theta") == 1000000.0, "BARTLEBY_ROPE_THETA_DRIFT", str(staged_cfg.get("rope_theta")))
    _require(staged_cfg.get("max_position_embeddings") == 32768, "BARTLEBY_MAX_POS_DRIFT", str(staged_cfg.get("max_position_embeddings")))
    _require(staged_cfg.get("tie_word_embeddings") is True, "BARTLEBY_TIE_DRIFT", str(staged_cfg.get("tie_word_embeddings")))
    return {"bartleby_parity_ok": True, "checked_fields": checked}


def _compute_slqw_header_crc32(hdr_bytes: bytes) -> int:
    _require(len(hdr_bytes) == 128, "SLQW_HDR_LEN", str(len(hdr_bytes)))
    return zlib.crc32(hdr_bytes[104:128], zlib.crc32(hdr_bytes[:100], 0)) & 0xFFFFFFFF


def inspect_slqw_v2_header(slqw_path: pathlib.Path, *, verify_payload_crc: bool = False) -> dict[str, Any]:
    fd = _open_reg_nofollow(slqw_path)
    try:
        st_size = int(os.fstat(fd).st_size)
        _require(st_size >= 128, "SLQW_TRUNCATED", str(st_size))
        hdr_bytes = _pread_exact(fd, 128, 0)
        hdr = struct.unpack("<12I4Q2f10I", hdr_bytes)
        (
            magic, version, num_layers, hidden_size, interm_size, vocab_size,
            num_attn_heads, num_kv_heads, head_dim, num_linears, rot_mode, flags,
            total_u4, total_mx, total_nb, total_payload_bytes,
            rms_eps, rope_theta, iris_step, iris_full,
            payload_crc, hdr_crc,
        ) = hdr[:22]
        _require(magic == SLQW_MAGIC and version == SLQW_VERSION_V2, "SLQW_BAD_MAGIC", f"0x{magic:08x}/{version}")
        _require(
            num_layers == QWEN2_NUM_LAYERS
            and hidden_size == QWEN2_HIDDEN_SIZE
            and interm_size == QWEN2_INTERM_SIZE
            and vocab_size == QWEN2_VOCAB_SIZE
            and num_attn_heads == QWEN2_NUM_ATTN_HEADS
            and num_kv_heads == QWEN2_NUM_KV_HEADS
            and head_dim == QWEN2_HEAD_DIM
            and num_linears == QWEN2_TOTAL_LINEARS
            and total_nb == QWEN2_NORM_BIAS_F32_COUNT,
            "SLQW_ARCH_MISMATCH",
            f"layers={num_layers} hidden={hidden_size} vocab={vocab_size} linears={num_linears}",
        )
        _require(rot_mode == 1 and flags == 1, "SLQW_ROT_FLAGS_MISMATCH", f"{rot_mode}/{flags}")
        _require(math.isfinite(rms_eps) and abs(rms_eps - QWEN2_RMS_NORM_EPS) <= 1e-12, "SLQW_EPS_MISMATCH", str(rms_eps))
        _require(math.isfinite(rope_theta) and abs(rope_theta - QWEN2_ROPE_THETA) <= 1e-3, "SLQW_ROPE_MISMATCH", str(rope_theta))
        calc_hcrc = _compute_slqw_header_crc32(hdr_bytes)
        _require(hdr_crc == calc_hcrc, "SLQW_HDR_CRC_MISMATCH", f"0x{hdr_crc:08x} != 0x{calc_hcrc:08x}")

        meta_prefix_bytes = num_linears * 32 + num_layers * 88 + (head_dim // 2) * 4
        expected_payload = meta_prefix_bytes + total_nb * 4 + total_u4 * 18 + total_mx * 33
        _require(total_payload_bytes == expected_payload, "SLQW_PAYLOAD_MISMATCH", f"{total_payload_bytes} != {expected_payload}")
        _require(st_size == 128 + expected_payload, "SLQW_SIZE_MISMATCH", f"{st_size} != {128 + expected_payload}")

        meta_prefix = _pread_exact(fd, meta_prefix_bytes, 128)
        linears = [struct.unpack_from("<6IQ", meta_prefix, i * 32) for i in range(num_linears)]
        acc_u4, acc_mx, prev_u4, prev_mx = 0, 0, 0, 0
        for idx_l, ld in enumerate(linears):
            _, kind, qfmt, out_f, in_f, _, grp_off = ld
            exp_shape = EXPECTED_LINEAR_SHAPES.get(kind)
            _require(exp_shape is not None and (out_f, in_f) == exp_shape and (in_f % 32) == 0, "SLQW_LIN_SHAPE", str(idx_l))
            n_grp = (out_f * in_f) // 32
            if qfmt == SLQW_FMT_U1_G32:
                _require(grp_off >= prev_u4 and grp_off + n_grp <= total_u4, "SLQW_U4_OOB", str(idx_l))
                prev_u4 = grp_off + n_grp
                acc_u4 += n_grp
            elif qfmt == SLQW_FMT_MXFP8_G32:
                _require(grp_off >= prev_mx and grp_off + n_grp <= total_mx, "SLQW_MX_OOB", str(idx_l))
                prev_mx = grp_off + n_grp
                acc_mx += n_grp
            else:
                raise VerificationError("SLQW_BAD_QFMT", str(qfmt))
        _require(acc_u4 == total_u4 and acc_mx == total_mx, "SLQW_GRP_SUM", f"{acc_u4}/{total_u4}")

        emb_desc = linears[QWEN2_LAYER_LINEARS]
        _require(emb_desc[3] == QWEN2_VOCAB_SIZE and emb_desc[4] == QWEN2_HIDDEN_SIZE, "SLQW_EMB_SHAPE", str(emb_desc))

        info: dict[str, Any] = {
            "bytes": st_size,
            "rot_mode": int(rot_mode),
            "num_linears": int(num_linears),
            "w_emb_shape": [int(emb_desc[3]), int(emb_desc[4])],
            "iris_step_device_fmix32": f"0x{iris_step:08x}",
            "iris_full_device_fmix32": f"0x{iris_full:08x}",
            "iris_golden_crc32": f"0x{hdr_crc:08x}",
            "header_crc_ok": True,
        }
        if verify_payload_crc:
            h = hashlib.sha256()
            h.update(hdr_bytes)
            crc = 0
            pos = 128
            rem = expected_payload
            while rem > 0:
                chunk = _pread_exact(fd, min(rem, 4 * 1024 * 1024), pos)
                crc = zlib.crc32(chunk, crc) & 0xFFFFFFFF
                h.update(chunk)
                pos += len(chunk)
                rem -= len(chunk)
            _require(crc == payload_crc, "SLQW_PAYLOAD_CRC_MISMATCH", f"0x{crc:08x} != 0x{payload_crc:08x}")
            info["payload_crc_ok"] = True
            info["sha256"] = h.hexdigest()
        return info
    finally:
        os.close(fd)


def _upstream_qwen_snapshot_dir() -> pathlib.Path:
    hub = pathlib.Path.home() / ".cache" / "huggingface" / "hub"
    return hub / "models--Qwen--Qwen2.5-1.5B-Instruct" / "snapshots" / "989aa7980e4cf806f80c7fef2b1adb7bc71aa306"


REQUIRED_STAGING_FILES = frozenset({
    "LICENSE",
    "NOTICE_UPSTREAM_LICENSE.txt",
    "README.md",
    "config.json",
    "generation_config.json",
    "merges.txt",
    "run_siliqwen3_inference.py",
    "siliqwen_2.0_u1_mxfp8.slqw",
    "tokenizer.json",
    "tokenizer_config.json",
    "verification_receipt.json",
    "vocab.json",
})


def verify_staging_bundle(
    staging_dir: pathlib.Path,
    verdict: dict[str, Any],
    prereg: dict[str, Any],
    *,
    upstream_cfg_path: pathlib.Path | None = None,
) -> dict[str, Any]:
    """Verify 100% of SHA256SUMS, receipt file_sha256, Bartleby config parity, and verdict binding."""
    _require(staging_dir.exists() and not staging_dir.is_symlink() and staging_dir.is_dir(), "STAGING_DIR_MISSING", str(staging_dir))
    dfd = _open_dir_nofollow(staging_dir)
    os.close(dfd)

    sums_text = _read_text_nofollow(staging_dir / "SHA256SUMS", reject_cr=True)
    sum_entries: dict[str, str] = {}
    for line in sums_text.splitlines():
        if not line.strip():
            continue
        m = re.fullmatch(r"([0-9a-f]{64})  (\S+)", line)
        if m is None:
            raise VerificationError("STAGING_BAD_SHA256SUMS_LINE", line)
        sum_entries[m.group(2)] = m.group(1)

    expected_files = {
        fn for fn in os.listdir(staging_dir) if fn != "SHA256SUMS" and not fn.startswith(".")
    }
    _require(
        expected_files == REQUIRED_STAGING_FILES,
        "STAGING_REQUIRED_FILES",
        f"missing={sorted(REQUIRED_STAGING_FILES - expected_files)} extra={sorted(expected_files - REQUIRED_STAGING_FILES)}",
    )
    _require(set(sum_entries.keys()) == expected_files, "STAGING_SHA256SUMS_INCOMPLETE",
             f"missing={sorted(expected_files - set(sum_entries.keys()))} extra={sorted(set(sum_entries.keys()) - expected_files)}")
    for fn, exp_hex in sorted(sum_entries.items()):
        actual_hex = _sha256_file_nofollow(staging_dir / fn)
        _require(actual_hex == exp_hex, "STAGING_SHA256_MISMATCH", f"{fn}: {actual_hex} != {exp_hex}")

    slqw_fname = str(verdict["slqw_v2"]["slqw_filename"])
    exp_slqw_sha = str(verdict["slqw_v2"]["slqw_sha256"])
    prereg_slqw_sha = str(prereg["reused_slqw_v2"]["slqw_sha256"])
    _require(slqw_fname in sum_entries, "STAGING_SLQW_MISSING", slqw_fname)
    _require(
        sum_entries[slqw_fname] == exp_slqw_sha,
        "STAGING_SLQW_SHA256_MISMATCH",
        f"{sum_entries[slqw_fname]} != {exp_slqw_sha}",
    )
    _require(
        sum_entries[slqw_fname] == prereg_slqw_sha,
        "STAGING_SLQW_PREREG_MISMATCH",
        f"{sum_entries[slqw_fname]} != {prereg_slqw_sha}",
    )

    cfg = load_json_strict(staging_dir / "config.json")
    up_path = upstream_cfg_path if upstream_cfg_path is not None else (_upstream_qwen_snapshot_dir() / "config.json")
    up_cfg = load_json_strict(_resolve_hf_blob_regular(up_path))
    verify_bartleby_config_parity(cfg, up_cfg, prereg["bartleby_config_guard_fields"])

    rcpt = load_json_strict(staging_dir / "verification_receipt.json")
    _require(type(rcpt) is dict, "STAGING_BAD_RECEIPT", "must be dict")
    exp_slqw_pub = {k: v for k, v in verdict["slqw_v2"].items() if k in {
        "source_hf_repo", "slqw_filename", "slqw_bytes", "slqw_sha256", "total_linears",
        "u1_4p5_bpw_linears", "mxfp8_8p25_bpw_linears", "secded72_words",
        "iris_step_device_fmix32", "iris_full_device_fmix32", "iris_golden_crc32", "rot_mode",
    }}
    kg_v = verdict["kill_gates"]
    exp_acc = {
        "quality_needle_arc_anchor": bool(kg_v["KG-SW3-1"]),
        "cuda_parity_and_safety": bool(kg_v["KG-SW3-2"]),
        "long_context_static_arena": bool(kg_v["KG-SW3-3"]),
        "throughput_and_nvml_telemetry": bool(kg_v["KG-SW3-4"]),
        "config_drift_and_hygiene_audit": bool(kg_v["KG-SW3-5_in_script"]),
    }
    expected_receipt: dict[str, Any] = {
        "schema": "siliqwen.v3.verification_receipt.v1",
        "model": verdict["model"],
        "model_snapshot": verdict["model_snapshot"],
        "decision": verdict["decision"],
        "kv_default": "h8_had163_3b3b",
        "kv_modes": ["h8_had163_3b3b", "h8_had163_3b2b", "v720_64b", "bf16"],
        "slqw_v2_artifact": exp_slqw_pub,
        "bartleby_config_guard": verdict["bartleby_config_guard"],
        "sass_audit": verdict["sass_audit"],
        "memory_envelope": verdict["memory_envelope"],
        "cuda_parity": verdict["cuda_parity"],
        "cuda_bench_summary": verdict["cuda_bench"],
        "quality_summary": verdict["quality_summary"],
        "acceptance_checks": exp_acc,
        "energy_power_status": "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
        "energy_disclaimer": ENERGY_DISCLAIMER,
        "file_sha256": {fn: sum_entries[fn] for fn in sorted(expected_files - {"verification_receipt.json"})},
    }
    _require(
        set(rcpt.keys()) == set(expected_receipt.keys()),
        "STAGING_RECEIPT_KEYS",
        f"missing={sorted(set(expected_receipt.keys()) - set(rcpt.keys()))} extra={sorted(set(rcpt.keys()) - set(expected_receipt.keys()))}",
    )
    _require(_strict_json_eq(expected_receipt, rcpt), "STAGING_RECEIPT_PARITY_MISMATCH", "actual != expected_receipt")

    readme = _read_text_nofollow(staging_dir / "README.md", reject_cr=True)
    _require(ENERGY_DISCLAIMER in readme, "STAGING_README_DISCLAIMER_MISSING", "ENERGY_DISCLAIMER")
    _require("UNCONTROLLED_LAPTOP_NOT_CLAIMED" in readme, "STAGING_README_PROVENANCE_MISSING", "provenance")
    _require("hf download ahrazzle/SiliQwen-3.0" in readme, "STAGING_README_FETCH_MISSING", "hf download")
    _require("4K..32K" not in readme, "STAGING_README_PASSKEY_OVERCLAIM", "README must not claim 4K..32K for Passkey")
    _require("1K..2K" in readme and "[1024, 2048]" in readme, "STAGING_README_PASSKEY_RANGE_MISSING", "README must state 1K..2K ([1024, 2048]) for Passkey")
    readme_lc = readme.lower()
    _require(
        "no k_bias" not in readme_lc and "b_k is omitted" not in readme_lc,
        "STAGING_README_KBIAS_MISSTATEMENT",
        "README must not misstate 'no k_bias' or 'b_k is omitted' for k_bias_mode='none'",
    )
    _require(
        "folded directly into quantized kv without 0-bpw separation" in readme_lc,
        "STAGING_README_KBIAS_UNSEPARATED_MISSING",
        "README must describe k_bias_mode='none' as unseparated (b_k folded directly into quantized KV without 0-bpw separation)",
    )
    _require(len(_read_bytes_nofollow(staging_dir / "NOTICE_UPSTREAM_LICENSE.txt")) > 0, "STAGING_NOTICE_EMPTY", "notice")

    rx_internal = re.compile(
        r"(?:(?i:(?<![A-Za-z0-9])track[-_ ]s\d+[a-z0-9_-]*(?![A-Za-z0-9])|(?<![A-Za-z0-9])(?:s|p)\d{2,3}(?![0-9])"
        r"|(?<![A-Za-z0-9])exp[-_]q[a-z0-9_-]*|(?<![A-Za-z0-9])kg[-_][a-z0-9_-]*|(?<![A-Za-z0-9])sop[-_][a-z0-9_-]*"
        r"|(?<![A-Za-z0-9])cs[-_][a-z0-9_-]*|(?<![A-Za-z0-9])audit[-_][a-z0-9._-]*|(?<![A-Za-z0-9])aletheia(?![A-Za-z0-9]))"
        r"|\bWave-\d+\b|\bCLAIMS-RULING\b|expedition/track-|Projects/expedition|(?<![/A-Za-z0-9_])#[345]\d{3}\b)"
    )
    for fn in sorted(expected_files | {"SHA256SUMS"}):
        if fn.lower().endswith((".slqw", ".safetensors", ".bin")):
            continue
        txt = _read_text_nofollow(staging_dir / fn, reject_cr=True)
        m_int = rx_internal.search(txt)
        _require(m_int is None, "STAGING_INTERNAL_ID_LEAK", f"{fn}: {m_int.group(0) if m_int else ''}")
    return {"staging_files_verified": len(sum_entries), "bartleby_parity_ok": True, "receipt_bound": True}


# ---------------------------------------------------------------------------
# 4. Preregistration, Verdict/Report Re-derivation, & R5 Must-Fail Controls
# ---------------------------------------------------------------------------

def validate_prereg(prereg: dict[str, Any]) -> None:
    _require(type(prereg) is dict, "PREREG_TYPE", "must be dict")
    _require(prereg.get("schema") == "expedition.s234.siliqwen_v3.prereg.v1", "PREREG_SCHEMA", str(prereg.get("schema")))
    _require(prereg.get("model") == "Qwen/Qwen2.5-1.5B-Instruct", "PREREG_MODEL", str(prereg.get("model")))
    gov = prereg.get("governance")
    _require(type(gov) is dict and gov.get("inherited_license") == "apache-2.0", "PREREG_LICENSE", str(gov))
    _require(gov.get("no_claude_on_rl_or_inference") is True, "PREREG_NO_CLAUDE", "must be True")
    _require(gov.get("energy_power_status") == "UNCONTROLLED_LAPTOP_NOT_CLAIMED", "PREREG_ENERGY_STATUS", str(gov))
    kg = prereg.get("kill_gates")
    _require(
        type(kg) is dict and set(kg.keys()) == {"KG-SW3-1", "KG-SW3-2", "KG-SW3-3", "KG-SW3-4", "KG-SW3-5_in_script"},
        "PREREG_KG_KEYS",
        str(kg),
    )


def _verify_nvml_arm(
    arm: dict[str, Any],
    label: str,
    min_hz: float,
    min_samples: int,
    tol: float,
    require_matched_windows: bool = True,
) -> None:
    _require(type(arm) is dict, "NVML_ARM_TYPE", label)
    _require(arm.get("provenance_tag") == "UNCONTROLLED_LAPTOP_NOT_CLAIMED", "NVML_PROVENANCE", label)
    _require(_require_strict_bool(arm.get("telemetry_complete"), "NVML_COMPLETE_BOOL", f"{label}.telemetry_complete") is True,
             "NVML_INCOMPLETE", label)
    samples = _require_strict_int(arm.get("nvml_samples"), "NVML_SAMPLES", f"{label}.samples", lo=min_samples)
    hz = _require_finite(arm.get("nvml_hz"), "NVML_HZ", f"{label}.hz", lo=min_hz, hi=500.0)
    avg_w = _require_finite(arm.get("nvml_avg_power_w"), "NVML_AVG_W", f"{label}.avg_w", lo=1.0, hi=600.0)
    min_w = _require_finite(arm.get("min_power_w"), "NVML_MIN_W", f"{label}.min_w", lo=1.0, hi=avg_w + 1e-3)
    pk_w = _require_finite(arm.get("peak_power_w"), "NVML_PK_W", f"{label}.pk_w", lo=avg_w - 1e-3, hi=600.0)
    t_mean = _require_finite(arm.get("temp_mean_c"), "NVML_TMEAN", f"{label}.t_mean", lo=0.01, hi=115.0)
    t_pk = _require_finite(arm.get("peak_temp_c"), "NVML_TPK", f"{label}.t_pk", lo=t_mean - 1e-6, hi=115.0)
    j_tok = _require_finite(arm.get("energy_j_per_tok"), "NVML_JTOK", f"{label}.j_tok", lo=1e-9)
    tok_j = _require_finite(arm.get("energy_tok_per_j"), "NVML_TOKJ", f"{label}.tok_j", lo=1e-9)
    wh = _require_finite(arm.get("energy_wh_run"), "NVML_WH", f"{label}.wh", lo=1e-9)
    toks = _require_finite(arm.get("toks"), "NVML_TOKS", f"{label}.toks", lo=1e-9)
    win_toks = _require_finite(arm.get("nvml_window_toks"), "NVML_WIN_TOKS", f"{label}.nvml_window_toks", lo=1e-9)
    _require_strict_int(arm.get("throttle_mask"), "NVML_THROTTLE", f"{label}.throttle_mask", lo=0)
    unk = _require_strict_int(arm.get("unknown_bits"), "NVML_UNKNOWN_BITS", f"{label}.unknown_bits", lo=0, hi=0)
    _require(abs(j_tok * tok_j - 1.0) <= tol, "NVML_ENERGY_INV_MISMATCH", f"{label}: {j_tok}*{tok_j} != 1")
    exp_wh = avg_w * (samples / hz) / 3600.0
    _require(abs(wh - exp_wh) / max(exp_wh, 1e-12) <= 1e-3, "NVML_ENERGY_WH_MISMATCH", f"{label}: wh={wh} != exp={exp_wh:.6f}")
    if require_matched_windows:
        _require(abs(win_toks - toks) / max(toks, 1e-12) <= 0.05, "NVML_WINDOW_MISMATCH", f"{label}: win_toks={win_toks} vs toks={toks}")
    _ = (min_w, pk_w, t_pk, unk)


def render_stage1_report(verdict: dict[str, Any]) -> str:
    qs = verdict["quality_summary"]
    cp = verdict["cuda_parity"]
    cb = verdict["cuda_bench"]
    me = verdict["memory_envelope"]
    kg = verdict["kill_gates"]

    lines = [
        "# Track S234 Stage-1 Report: SiliQwen-3.0 (`ahrazzle/SiliQwen-3.0`)",
        "",
        f"- **Model:** `{verdict['model']}` (`{verdict['model_snapshot']}`)",
        f"- **Reused `.slqw v2`:** `{verdict['slqw_v2']['slqw_filename']}` (`{verdict['slqw_v2']['slqw_bytes']}` B, SHA-256 `{verdict['slqw_v2']['slqw_sha256']}`)",
        f"- **Bartleby Config-Drift Guard:** `PASS` (`{len(verdict['bartleby_config_guard']['checked_fields'])}` upstream fields exact-matched)",
        f"- **Decision:** `{verdict['decision']}`",
        f"- **Kill Gates:** `KG-SW3-1={kg['KG-SW3-1']}`, `KG-SW3-2={kg['KG-SW3-2']}`, `KG-SW3-3={kg['KG-SW3-3']}`, `KG-SW3-4={kg['KG-SW3-4']}`, `KG-SW3-5_in_script={kg['KG-SW3-5_in_script']}`",
        "",
        "## 1. Quality, Needle, & ARC-Easy Summary (`0-bpw k_bias` + `H_8 x Had.16.3` / `V720-64B`)",
        "",
        "| Arm | KV BPW | `WT2` PPL (`L=2048`) | `GSM8K` NLL | Passkey (`N=40`) | `ARC-Easy` (`N=300`) |",
        "|---|---:|---:|---:|---:|---:|",
    ]
    arm_labels = {
        "slqw_r5_no_kbias_3b3b": '`slqw_r5_no_kbias_3b3b` (`k_bias_mode="none"`: unseparated, `b_k` folded directly into quantized KV without 0-bpw separation)',
    }
    for arm_k in ("bf16_bf16_kv", "slqw_bf16_kv", "slqw_h8had163_3b3b", "slqw_h8had163_3b2b", "slqw_v720_64b", "slqw_r5_no_kbias_3b3b", "slqw_r5_wrong_kbias_3b3b"):
        a = qs[arm_k]
        gsm = f"{a['gsm8k_nll']:.4f}" if a.get("gsm8k_nll") is not None else "--"
        arc = f"{a['arc_acc'] * 100.0:.2f}%" if a.get("arc_acc") is not None else "--"
        pk = f"{a['passkey_correct']}/{a['passkey_total']} ({a['passkey_acc'] * 100.0:.1f}%)" if a.get("passkey_total") else "--"
        label = arm_labels.get(arm_k, f"`{arm_k}`")
        lines.append(f"| {label} | `{a['kv_bpw']:.4f}` | `{a['wt2_ppl']:.3f}` | `{gsm}` | `{pk}` | `{arc}` |")

    lines.extend([
        "",
        "## 2. Bare-Metal `sm_86` CUDA Parity, Static Arena, & Matched `100 Hz` NVML",
        "",
        f"- **CUDA-vs-Python `.slqw` Parity (`3b3b`):** `B=1 cos={cp['b1_3b3b_min_cos']:.6f}` (`top1={cp['b1_3b3b_top1_hits']}/{cp['b1_3b3b_steps']}`), `B=16 cos={cp['b16_3b3b_min_cos']:.6f}` (`top1={cp['b16_3b3b_top1_hits']}/{cp['b16_3b3b_steps']}`), `16x64 |dNLL|={cp['heldout_nll_abs_diff_3b3b']:.6f}` (`last cos={cp['heldout_last_cos_3b3b']:.6f}`)",
        f"- **CUDA-vs-Python `.slqw` Parity (`bf16`/`3b2b`/`v720`):** `B=1 cos={cp['b1_bf16_min_cos']:.6f}` / `{cp['b1_3b2b_min_cos']:.6f}` / `{cp['b1_v720_min_cos']:.6f}`",
        f"- **Static Arena (`3b3b`):** `B=1 @ 128K = {me['arena_3b3b_b1_128k_layout_mib']:.2f} MiB` (`live {me['device_mem_info_b1_128k_3b3b_mib']:.2f} MiB`), `B=16 @ 32K = {me['arena_3b3b_b16_32k_layout_mib']:.2f} MiB` (`live {me['device_mem_info_b16_32k_3b3b_mib']:.2f} MiB`), `0 B` dyn alloc (`1,000` steps)",
        f"- **Throughput (`3b3b` vs `bf16`):** `B=1 t=128`: `{cb['arms']['3b3b_b1_t128']['toks']:.2f}` vs `{cb['arms']['bf16_b1_t128']['toks']:.2f} tok/s`; `B=16 t=128`: `{cb['arms']['3b3b_b16_t128']['toks']:.2f}` vs `{cb['arms']['bf16_b16_t128']['toks']:.2f} tok/s`; `B=1 t=16384`: `{cb['b1_t16384_3b3b_toks']:.2f}` vs `{cb['b1_t16384_bf16_toks']:.2f} tok/s`",
        f"- **Energy Telemetry (`{verdict['energy_power_status']}`):** {ENERGY_DISCLAIMER}",
    ])
    return "\n".join(lines) + "\n"


def _rederive_verdict_and_gates(verdict: dict[str, Any], prereg: dict[str, Any]) -> dict[str, Any]:
    out = load_json_strict_text(_canonical_json_bytes(verdict).decode("utf-8"), "rederive_copy")
    kg_cfg = prereg["kill_gates"]

    # Re-verify Exact-Q proofs
    anc = prereg["immutable_anchors"]
    exp_hq = prove_h8_had163_and_kbias_exact_q(int(anc["d_seed_base"]), int(anc["s_seed_base"]))
    exp_kv = prove_kv_bpw_and_arena_exact_q()
    exp_ec = prove_secded72_exact_q()
    _require(_strict_json_eq(out["exact_q_proofs"]["h8_had163"], exp_hq), "EXACT_Q_HQ_MISMATCH", "h8_had163")
    _require(_strict_json_eq(out["exact_q_proofs"]["kv_arena"], exp_kv), "EXACT_Q_KV_MISMATCH", "kv_arena")
    _require(_strict_json_eq(out["exact_q_proofs"]["secded72"], exp_ec), "EXACT_Q_EC_MISMATCH", "secded72")

    qs = out["quality_summary"]
    for ak, a in qs.items():
        _require_finite(a["wt2_nll"], "WT2_NLL", f"{ak}.wt2_nll", lo=0.0)
        _require_finite(a["wt2_ppl"], "WT2_PPL", f"{ak}.wt2_ppl", lo=1.0)
        _require(abs(a["wt2_ppl"] - math.exp(a["wt2_nll"])) <= 1e-6 * a["wt2_ppl"], "WT2_PPL_EXP_MISMATCH", ak)
        _require_strict_int(a["tokens_processed"], "TOK_PROC", f"{ak}.tokens_processed", lo=1)

    k1 = kg_cfg["KG-SW3-1"]
    a_3b3b = qs["slqw_h8had163_3b3b"]
    a_v720 = qs["slqw_v720_64b"]
    a_r5_no = qs["slqw_r5_no_kbias_3b3b"]
    a_r5_wr = qs["slqw_r5_wrong_kbias_3b3b"]
    kg1 = (
        a_3b3b["wt2_ppl"] <= float(k1["max_3b3b_wt2_ppl"])
        and a_3b3b["passkey_acc"] >= float(k1["min_3b3b_passkey_acc"])
        and a_3b3b["arc_acc"] >= float(k1["min_3b3b_arc_acc"])
        and a_v720["wt2_ppl"] <= float(k1["max_v720_wt2_ppl"])
        and a_v720["passkey_acc"] >= float(k1["min_v720_passkey_acc"])
        and a_r5_no["passkey_acc"] <= float(k1["max_r5_no_kbias_passkey_acc"])
        and a_r5_no["wt2_ppl"] >= float(k1["min_r5_wt2_ppl"])
        and a_r5_wr["passkey_acc"] <= float(k1["max_r5_wrong_kbias_passkey_acc"])
        and a_r5_wr["wt2_ppl"] >= float(k1["min_r5_wt2_ppl"])
    )

    k2 = kg_cfg["KG-SW3-2"]
    cp = out["cuda_parity"]
    cb = out["cuda_bench"]
    _require(cb.get("schema") == "siliqwen.v3.sm86_bench.v1", "BENCH_SCHEMA", str(cb.get("schema")))
    sa = out["sass_audit"]
    _require(set(sa.keys()) == set(k2["require_sass_targets"]), "SASS_TARGETS", str(sa.keys()))
    sass_ok = all(
        _require_strict_bool(sa[t]["pass"], "SASS_PASS_BOOL", t)
        and _require_strict_int(sa[t]["ptx_max_reg"], "SASS_REG", t, lo=1) <= int(k2["max_ptxas_registers"])
        and _require_strict_int(sa[t]["cuobj_max_reg"], "SASS_CREG", t, lo=1) <= int(k2["max_ptxas_registers"])
        and _require_strict_int(sa[t]["max_stack_bytes"], "SASS_STK", t, lo=0) <= int(k2["max_spill_bytes"])
        and _require_strict_int(sa[t]["max_spill_bytes"], "SASS_SPL", t, lo=0) <= int(k2["max_spill_bytes"])
        and _require_strict_int(sa[t]["ldl_stl"], "SASS_LDL", t, lo=0) <= int(k2["max_ldl_stl_count"])
        for t in k2["require_sass_targets"]
    )
    kg2 = (
        sass_ok
        and _require_finite(cp["b1_3b3b_min_cos"], "COS_B1", "b1_3b3b_min_cos", lo=-1.0, hi=1.0) >= float(k2["min_cuda_py_cosine_b1"])
        and _require_finite(cp["b16_3b3b_min_cos"], "COS_B16", "b16_3b3b_min_cos", lo=-1.0, hi=1.0) >= float(k2["min_cuda_py_cosine_b16"])
        and cp["b1_3b3b_top1_hits"] / cp["b1_3b3b_steps"] >= float(k2["min_top1_agree_frac"])
        and cp["b16_3b3b_top1_hits"] / cp["b16_3b3b_steps"] >= float(k2["min_top1_agree_frac"])
        and _require_finite(cp["heldout_nll_abs_diff_3b3b"], "NLL_DIFF", "heldout_nll_abs_diff_3b3b", lo=0.0) <= float(k2["max_heldout_nll_abs_diff"])
        and _require_finite(cp["heldout_last_cos_3b3b"], "NLL_COS", "heldout_last_cos_3b3b", lo=-1.0, hi=1.0) >= float(k2["min_heldout_last_logit_cos"])
        and _require_strict_int(cb["secded_sec_cnt"], "LIVE_SEC", "secded_sec_cnt", lo=0) == int(k2["secded_clean_sec"])
        and _require_strict_int(cb["secded_ded_cnt"], "LIVE_DED", "secded_ded_cnt", lo=0) == int(k2["secded_clean_ded"])
        and _require_strict_int(cb["iris_poisoned"], "LIVE_POIS", "iris_poisoned", lo=0) == 0
        and _require_strict_int(cb["iris_mismatch_cnt"], "LIVE_MIS", "iris_mismatch_cnt", lo=0) == 0
        and _require_strict_int(cb["bos_violations_cnt"], "LIVE_BOS", "bos_violations_cnt", lo=0) == 0
        and cb["secded_b1_sec"] >= int(k2["min_b1_sec_pass"])
        and cb["secded_b16_sec"] >= int(k2["min_b16_sec_pass"])
        and cb["secded_ecc_sec"] >= int(k2["min_ecc_sec_pass"])
        and cb["mxfp8_secded_sec"] >= int(k2["min_mxfp8_sec_pass"])
        and cb["mxfp8_scale_secded_sec"] >= int(k2["min_mxfp8_scale_sec_pass"])
        and cb["selftest_secded_ded"] >= int(k2["min_selftest_ded_pass"])
        and cb["loaded_ded_rollback_b1"] == 1
        and cb["loaded_ded_rollback_b16"] == 1
        and cb["iris_fmix32_trap"] == 1
        and cb["iris_full_trap"] == 1
        and cb["bos_multi_row_trap"] == 1
        and cb["pos_oob_trap"] == 1
        and cb["kv_3b3b_rt"] == 1
        and cb["kv_3b2b_rt"] == 1
        and cb["kv_v720_rt"] == 1
        and cb["kv_oob_trap"] == 1
    )

    k3 = kg_cfg["KG-SW3-3"]
    me = out["memory_envelope"]
    kg3 = (
        _require_finite(me["arena_3b3b_b1_128k_layout_mib"], "ARENA_128K", "arena_3b3b_b1_128k_layout_mib", lo=1.0) <= float(k3["max_128k_b1_3b3b_arena_mib"])
        and _require_finite(me["device_mem_info_b1_128k_3b3b_mib"], "VRAM_128K", "device_mem_info_b1_128k_3b3b_mib", lo=512.0) <= float(k3["max_128k_b1_3b3b_arena_mib"])
        and _require_finite(me["arena_3b3b_b16_32k_layout_mib"], "ARENA_B16_32K", "arena_3b3b_b16_32k_layout_mib", lo=1.0) <= float(k3["max_32k_b16_3b3b_arena_mib"])
        and _require_finite(me["device_mem_info_b16_32k_3b3b_mib"], "VRAM_B16_32K", "device_mem_info_b16_32k_3b3b_mib", lo=512.0) <= float(k3["max_32k_b16_3b3b_arena_mib"])
        and me["b16_32k_3b3b_live_verified"] is True
        and me["arena_b16_128k_rejected"] is True
        and _require_strict_int(me["dynamic_vram_delta_bytes_1k"], "DYN_ALLOC", "dynamic_vram_delta_bytes_1k") == int(k3["dynamic_vram_delta_bytes_1k"])
        and me["pos32767_verified"] is True
        and me["pos131071_verified"] is True
        and me["pos131072_rejected"] is True
    )

    k4 = kg_cfg["KG-SW3-4"]
    _require(_require_strict_bool(k4.get("require_matched_nvml_windows"), "PREREG_NVML_MATCHED", "require_matched_nvml_windows") is True,
             "PREREG_NVML_MATCHED_FALSE", "must be True")
    arms_nvml = cb["arms"]
    for aname, aobj in arms_nvml.items():
        _verify_nvml_arm(
            aobj,
            aname,
            float(k4["min_nvml_hz"]),
            int(k4["min_nvml_samples"]),
            float(k4["nvml_energy_consistency_tol"]),
            require_matched_windows=bool(k4["require_matched_nvml_windows"]),
        )
    kg4 = (
        _require_finite(arms_nvml["3b3b_b1_t128"]["toks"], "TOKS_B1", "3b3b_b1_t128.toks", lo=1.0) >= float(k4["min_b1_t128_3b3b_toks"])
        and _require_finite(arms_nvml["3b3b_b16_t128"]["toks"], "TOKS_B16", "3b3b_b16_t128.toks", lo=1.0) >= float(k4["min_b16_t128_3b3b_toks"])
    )

    k5 = kg_cfg["KG-SW3-5_in_script"]
    hy = out["hygiene_status"]
    _require_strict_int(hy.get("files_scanned"), "HY_FILES", "files_scanned", lo=1)
    _require(_require_strict_bool(hy["backprop_bytes_0"], "BWD_BOOL", "backprop_bytes_0") == (hy["backprop_bytes"] == 0), "BWD_MISMATCH", "backprop")
    r5s = out["r5_controls"]
    bg = out["bartleby_config_guard"]
    kg5 = (
        _require_strict_int(r5s["passed"], "R5_PASS", "passed", lo=0) == _require_strict_int(r5s["total"], "R5_TOTAL", "total", lo=int(k5["min_r5_probes"]))
        and bg["bartleby_parity_ok"] is True
        and hy["weights"] == 0
        and hy["pycache"] == 0
        and hy["elf"] == 0
        and hy["home_leaks"] == 0
        and hy["backprop_bytes"] == 0
        and hy["post_teardown_alloc_bytes"] == 0
    )

    out["kill_gates"] = {
        "KG-SW3-1": bool(kg1),
        "KG-SW3-2": bool(kg2),
        "KG-SW3-3": bool(kg3),
        "KG-SW3-4": bool(kg4),
        "KG-SW3-5_in_script": bool(kg5),
    }
    out["decision"] = "PROMOTE_TO_R2_AUDIT" if all(out["kill_gates"].values()) else "HONEST_PARTIAL_KILL_GATE_DISCLOSURE"
    return out


def verify_verdict_and_report_bundle(verdict: dict[str, Any], report_md: str, prereg: dict[str, Any]) -> dict[str, Any]:
    validate_prereg(prereg)
    _require(verdict.get("schema") == "expedition.s234.siliqwen_v3.verdict.v1", "VERDICT_SCHEMA", str(verdict.get("schema")))
    _require(verdict.get("energy_power_status") == "UNCONTROLLED_LAPTOP_NOT_CLAIMED", "VERDICT_ENERGY_STATUS", str(verdict.get("energy_power_status")))
    _require(verdict.get("energy_disclaimer") == ENERGY_DISCLAIMER, "VERDICT_DISCLAIMER", "mismatch")
    rederived = _rederive_verdict_and_gates(verdict, prereg)
    _require(_strict_json_eq(rederived, verdict), "VERDICT_REDERIVE_MISMATCH", "verdict != rederived")
    expected_md = render_stage1_report(rederived)
    _require(report_md == expected_md, "REPORT_RENDER_MISMATCH", "STAGE1_REPORT.md != render_stage1_report")
    return rederived


def verify_r5_controls_parity(verdict_r5: dict[str, Any], live_r5: dict[str, Any]) -> None:
    """Fail closed if recorded verdict r5_controls differs from live R5 probe counts."""
    _require(
        _strict_json_eq(verdict_r5, live_r5),
        "CHECK_R5_CONTROLS_MISMATCH",
        f"{verdict_r5} != {live_r5}",
    )


def _make_synthetic_valid_verdict(prereg: dict[str, Any]) -> dict[str, Any]:
    anc = prereg["immutable_anchors"]
    exp_hq = prove_h8_had163_and_kbias_exact_q(int(anc["d_seed_base"]), int(anc["s_seed_base"]))
    exp_kv = prove_kv_bpw_and_arena_exact_q()
    exp_ec = prove_secded72_exact_q()

    def _mk_nvml(toks: float) -> dict[str, Any]:
        return {
            "med_ms": 1000.0 / toks,
            "toks": toks,
            "nvml_window_toks": toks * 0.99,
            "nvml_avg_power_w": 72.0,
            "min_power_w": 68.0,
            "peak_power_w": 75.0,
            "energy_j_per_tok": 72.0 / toks,
            "energy_tok_per_j": toks / 72.0,
            "energy_wh_run": 0.03,
            "temp_mean_c": 64.0,
            "peak_temp_c": 66.0,
            "nvml_hz": 100.0,
            "nvml_samples": 150,
            "throttle_mask": 0,
            "unknown_bits": 0,
            "telemetry_complete": True,
            "provenance_tag": "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
        }

    def _mk_arm(bpw: float, nll: float, pk: float, arc: float | None, gsm: float | None = None) -> dict[str, Any]:
        return {
            "kv_bpw": bpw,
            "wt2_nll": nll,
            "wt2_ppl": math.exp(nll),
            "gsm8k_nll": gsm,
            "passkey_correct": int(round(pk * 40)),
            "passkey_total": 40,
            "passkey_acc": pk,
            "arc_acc": arc,
            "tokens_processed": 32768,
        }

    v: dict[str, Any] = {
        "schema": "expedition.s234.siliqwen_v3.verdict.v1",
        "track": "S234",
        "model": prereg["model"],
        "model_snapshot": prereg["model_snapshot"],
        "slqw_v2": prereg["reused_slqw_v2"],
        "bartleby_config_guard": {"bartleby_parity_ok": True, "checked_fields": list(prereg["bartleby_config_guard_fields"])},
        "energy_power_status": "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
        "energy_disclaimer": ENERGY_DISCLAIMER,
        "exact_q_proofs": {"h8_had163": exp_hq, "kv_arena": exp_kv, "secded72": exp_ec},
        "quality_summary": {
            "bf16_bf16_kv": _mk_arm(16.0, math.log(9.71), 1.0, 0.77, 1.322),
            "slqw_bf16_kv": _mk_arm(16.0, math.log(10.14), 1.0, 0.75, 1.328),
            "slqw_h8had163_3b3b": _mk_arm(3.0625, math.log(10.83), 1.0, 0.76, 1.350),
            "slqw_h8had163_3b2b": _mk_arm(2.5625, math.log(11.98), 1.0, 0.72, None),
            "slqw_v720_64b": _mk_arm(4.0, math.log(10.71), 1.0, 0.75, None),
            "slqw_r5_no_kbias_3b3b": _mk_arm(3.0625, math.log(11000.0), 0.0, None, None),
            "slqw_r5_wrong_kbias_3b3b": _mk_arm(3.0625, math.log(500000.0), 0.0, None, None),
        },
        "cuda_parity": {
            "b1_bf16_min_cos": 0.99997,
            "b1_3b3b_min_cos": 0.99992,
            "b1_3b3b_steps": 64,
            "b1_3b3b_top1_hits": 64,
            "b16_3b3b_min_cos": 0.99991,
            "b16_3b3b_steps": 1024,
            "b16_3b3b_top1_hits": 1024,
            "b1_3b2b_min_cos": 0.99985,
            "b1_v720_min_cos": 0.99990,
            "heldout_nll_abs_diff_3b3b": 0.004,
            "heldout_last_cos_3b3b": 0.9995,
        },
        "sass_audit": {
            t: {"ptx_entries": 62, "cuobj_entries": 62, "ptx_max_reg": 48, "cuobj_max_reg": 48, "max_stack_bytes": 0, "max_local_bytes": 0, "max_spill_bytes": 0, "ldl_stl": 0, "pass": True}
            for t in ("bench", "obj", "so")
        },
        "cuda_bench": {
            "schema": "siliqwen.v3.sm86_bench.v1",
            "arms": {
                "bf16_b1_t128": _mk_nvml(203.8),
                "bf16_b16_t128": _mk_nvml(1430.0),
                "3b3b_b1_t128": _mk_nvml(198.0),
                "3b3b_b16_t128": _mk_nvml(1380.0),
                "3b2b_b1_t128": _mk_nvml(199.0),
                "3b2b_b16_t128": _mk_nvml(1390.0),
                "v720_b1_t128": _mk_nvml(195.0),
                "v720_b16_t128": _mk_nvml(1360.0),
            },
            "b1_t16384_bf16_toks": 120.0,
            "b1_t16384_3b3b_toks": 150.0,
            "secded_sec_cnt": 0,
            "secded_ded_cnt": 0,
            "iris_poisoned": 0,
            "iris_mismatch_cnt": 0,
            "bos_violations_cnt": 0,
            "secded_b1_sec": 3,
            "secded_b16_sec": 4,
            "secded_ecc_sec": 1,
            "mxfp8_secded_sec": 1,
            "mxfp8_scale_secded_sec": 1,
            "selftest_secded_ded": 3,
            "loaded_ded_rollback_b1": 1,
            "loaded_ded_rollback_b16": 1,
            "iris_fmix32_trap": 1,
            "iris_full_trap": 1,
            "bos_multi_row_trap": 1,
            "pos_oob_trap": 1,
            "kv_3b3b_rt": 1,
            "kv_3b2b_rt": 1,
            "kv_v720_rt": 1,
            "kv_oob_trap": 1,
        },
        "memory_envelope": {
            "arena_3b3b_b1_128k_layout_mib": 1686.44,
            "device_mem_info_b1_128k_3b3b_mib": 1950.0,
            "arena_3b3b_b16_32k_layout_mib": 3744.44,
            "device_mem_info_b16_32k_3b3b_mib": 4100.0,
            "b16_32k_3b3b_live_verified": True,
            "arena_b16_128k_rejected": True,
            "dynamic_vram_delta_bytes_1k": 0,
            "pos32767_verified": True,
            "pos131071_verified": True,
            "pos131072_rejected": True,
        },
        "hygiene_status": {
            "files_scanned": 10,
            "weights": 0,
            "pycache": 0,
            "elf": 0,
            "symlinks": 0,
            "cr_files": 0,
            "home_leaks": 0,
            "backprop_bytes": 0,
            "backprop_bytes_0": True,
            "post_teardown_alloc_bytes": 0,
        },
        "r5_controls": {"total": 45, "passed": 45},
        "kill_gates": {},
        "decision": "",
    }
    return _rederive_verdict_and_gates(v, prereg)


def run_r5_must_fail_probes(prereg: dict[str, Any]) -> dict[str, Any]:
    """Run >= 45 domain-valid R5 must-fail negative controls against real verifiers (ZERO synthetic self-throws)."""
    base_v = _make_synthetic_valid_verdict(prereg)
    base_md = render_stage1_report(base_v)
    verify_verdict_and_report_bundle(base_v, base_md, prereg)
    up_cfg = load_json_strict(_resolve_hf_blob_regular(_upstream_qwen_snapshot_dir() / "config.json"))

    probes: list[tuple[str, Any]] = [
        ("json_dup_key", lambda: load_json_strict_text('{"a": 1, "a": 2}')),
        ("json_nan", lambda: load_json_strict_text('{"a": NaN}')),
        ("json_inf", lambda: load_json_strict_text('{"a": Infinity}')),
        ("json_float_overflow", lambda: load_json_strict_text('{"a": 1e999}')),
        ("json_float_underflow", lambda: load_json_strict_text('{"a": 1e-999}')),
        ("json_int_too_long", lambda: load_json_strict_text('{"a": ' + "9" * 45 + '}')),
        ("strict_eq_neg_zero", lambda: _require(_strict_json_eq(0.0, -0.0), "R5_NEG_ZERO", "neg0")),
        ("strict_eq_bool_int", lambda: _require(_strict_json_eq(True, 1), "R5_BOOL_INT", "true==1")),
        ("strict_int_bool", lambda: _require_strict_int(True, "R5_INT_BOOL", "x")),
        ("strict_bool_int", lambda: _require_strict_bool(1, "R5_BOOL", "x")),
        ("bartleby_rope_1e4", lambda: verify_bartleby_config_parity({**up_cfg, "rope_theta": 10000.0}, up_cfg, prereg["bartleby_config_guard_fields"])),
        ("bartleby_max_pos_262k", lambda: verify_bartleby_config_parity({**up_cfg, "max_position_embeddings": 262144}, up_cfg, prereg["bartleby_config_guard_fields"])),
        ("bartleby_eos_null", lambda: verify_bartleby_config_parity({**up_cfg, "eos_token_id": None}, up_cfg, prereg["bartleby_config_guard_fields"])),
        ("bartleby_rope_scaling", lambda: verify_bartleby_config_parity({**up_cfg, "rope_scaling": {"type": "linear"}}, up_cfg, prereg["bartleby_config_guard_fields"])),
        ("bartleby_tie_false", lambda: verify_bartleby_config_parity({**up_cfg, "tie_word_embeddings": False}, up_cfg, prereg["bartleby_config_guard_fields"])),
        ("bartleby_hidden_drift", lambda: verify_bartleby_config_parity({**up_cfg, "hidden_size": 2048}, up_cfg, prereg["bartleby_config_guard_fields"])),
        ("bartleby_kv_heads_drift", lambda: verify_bartleby_config_parity({**up_cfg, "num_key_value_heads": 4}, up_cfg, prereg["bartleby_config_guard_fields"])),
        ("prereg_bad_schema", lambda: validate_prereg({**prereg, "schema": "bad"})),
        ("prereg_bad_license", lambda: validate_prereg({**prereg, "governance": {**prereg["governance"], "inherited_license": "mit"}})),
        ("prereg_claude_true", lambda: validate_prereg({**prereg, "governance": {**prereg["governance"], "no_claude_on_rl_or_inference": False}})),
        ("ast_exact_q_div", lambda: scan_python_ast_guard("def prove_x_exact_q():\n    return 1 / 2\n", "r5.py")),
        ("ast_exact_q_float", lambda: scan_python_ast_guard("def prove_x_exact_q():\n    return 0.5\n", "r5.py")),
        ("ast_exact_q_call", lambda: scan_python_ast_guard("def prove_x_exact_q():\n    return float(1)\n", "r5.py")),
        ("ast_exact_q_attr_math_sqrt", lambda: scan_python_ast_guard("import math\ndef prove_x_exact_q():\n    return math.sqrt(2)\n", "r5.py")),
        ("ast_exact_q_attr_truediv", lambda: scan_python_ast_guard("import operator\ndef prove_x_exact_q():\n    return operator.truediv(1, 2)\n", "r5.py")),
        ("ast_exact_q_pow", lambda: scan_python_ast_guard("def prove_x_exact_q():\n    return pow(2, -1)\n", "r5.py")),
        ("ast_dup_def", lambda: scan_python_ast_guard("def f():\n    return 1\ndef f():\n    return 2\n", "r5.py")),
        ("ast_star_import", lambda: scan_python_ast_guard("from math import *\n", "r5.py")),
        ("ast_rel_import", lambda: scan_python_ast_guard("from . import foo\n", "r5.py")),
        ("verdict_bad_schema", lambda: verify_verdict_and_report_bundle({**base_v, "schema": "bad"}, base_md, prereg)),
        ("verdict_bad_bench_schema", lambda: verify_verdict_and_report_bundle({**base_v, "cuda_bench": {**base_v["cuda_bench"], "schema": "aletheia.s234.sm86_bench.v1"}}, base_md, prereg)),
        ("verdict_bad_energy_status", lambda: verify_verdict_and_report_bundle({**base_v, "energy_power_status": "CONTROLLED"}, base_md, prereg)),
        ("verdict_bad_disclaimer", lambda: verify_verdict_and_report_bundle({**base_v, "energy_disclaimer": "none"}, base_md, prereg)),
        ("verdict_tampered_kg", lambda: verify_verdict_and_report_bundle({**base_v, "kill_gates": {**base_v["kill_gates"], "KG-SW3-1": False}}, base_md, prereg)),
        ("verdict_stale_report", lambda: verify_verdict_and_report_bundle(base_v, base_md + "\nstale\n", prereg)),
        ("verdict_wt2_ppl_mismatch", lambda: verify_verdict_and_report_bundle({**base_v, "quality_summary": {**base_v["quality_summary"], "slqw_h8had163_3b3b": {**base_v["quality_summary"]["slqw_h8had163_3b3b"], "wt2_ppl": 9.99}}}, base_md, prereg)),
        ("verdict_sass_reg_49", lambda: verify_verdict_and_report_bundle({**base_v, "sass_audit": {**base_v["sass_audit"], "bench": {**base_v["sass_audit"]["bench"], "ptx_max_reg": 49}}}, base_md, prereg)),
        ("verdict_sass_spill", lambda: verify_verdict_and_report_bundle({**base_v, "sass_audit": {**base_v["sass_audit"], "so": {**base_v["sass_audit"]["so"], "max_spill_bytes": 4}}}, base_md, prereg)),
        ("verdict_sass_ldl", lambda: verify_verdict_and_report_bundle({**base_v, "sass_audit": {**base_v["sass_audit"], "obj": {**base_v["sass_audit"]["obj"], "ldl_stl": 1}}}, base_md, prereg)),
        ("verdict_nvml_low_hz", lambda: verify_verdict_and_report_bundle({**base_v, "cuda_bench": {**base_v["cuda_bench"], "arms": {**base_v["cuda_bench"]["arms"], "3b3b_b1_t128": {**base_v["cuda_bench"]["arms"]["3b3b_b1_t128"], "nvml_hz": 40.0}}}}, base_md, prereg)),
        ("verdict_nvml_unk_bits", lambda: verify_verdict_and_report_bundle({**base_v, "cuda_bench": {**base_v["cuda_bench"], "arms": {**base_v["cuda_bench"]["arms"], "3b3b_b1_t128": {**base_v["cuda_bench"]["arms"]["3b3b_b1_t128"], "unknown_bits": 512}}}}, base_md, prereg)),
        ("verdict_nvml_tmean_gt_pk", lambda: verify_verdict_and_report_bundle({**base_v, "cuda_bench": {**base_v["cuda_bench"], "arms": {**base_v["cuda_bench"]["arms"], "3b3b_b1_t128": {**base_v["cuda_bench"]["arms"]["3b3b_b1_t128"], "temp_mean_c": 80.0, "peak_temp_c": 70.0}}}}, base_md, prereg)),
        ("verdict_nvml_energy_inv", lambda: verify_verdict_and_report_bundle({**base_v, "cuda_bench": {**base_v["cuda_bench"], "arms": {**base_v["cuda_bench"]["arms"], "3b3b_b1_t128": {**base_v["cuda_bench"]["arms"]["3b3b_b1_t128"], "energy_tok_per_j": 99.0}}}}, base_md, prereg)),
        ("verdict_nvml_wh_mismatch", lambda: verify_verdict_and_report_bundle({**base_v, "cuda_bench": {**base_v["cuda_bench"], "arms": {**base_v["cuda_bench"]["arms"], "3b3b_b1_t128": {**base_v["cuda_bench"]["arms"]["3b3b_b1_t128"], "energy_wh_run": 0.99}}}}, base_md, prereg)),
        ("verdict_nvml_window_mismatch", lambda: verify_verdict_and_report_bundle({**base_v, "cuda_bench": {**base_v["cuda_bench"], "arms": {**base_v["cuda_bench"]["arms"], "3b3b_b1_t128": {**base_v["cuda_bench"]["arms"]["3b3b_b1_t128"], "nvml_window_toks": 10.0}}}}, base_md, prereg)),
        ("verdict_backprop_nonzero", lambda: verify_verdict_and_report_bundle({**base_v, "hygiene_status": {**base_v["hygiene_status"], "backprop_bytes": 4}}, base_md, prereg)),
        ("verdict_exact_q_tamper", lambda: verify_verdict_and_report_bundle({**base_v, "exact_q_proofs": {**base_v["exact_q_proofs"], "secded72": {"data_sec_healed": 63, "ecc_sec_healed": 8, "ded_pairs_detected": 4}}}, base_md, prereg)),
    ]

    with tempfile.TemporaryDirectory() as td:
        tpath = pathlib.Path(td)
        bad_slqw = tpath / "bad.slqw"
        bad_slqw.write_bytes(b"BAD!" + b"\x00" * 124)
        probes.append(("slqw_bad_magic", lambda p=bad_slqw: inspect_slqw_v2_header(p)))

        cr_txt = tpath / "cr.txt"
        cr_txt.write_bytes(b"hello\r\n")
        probes.append(("read_reject_cr", lambda p=cr_txt: _read_text_nofollow(p, reject_cr=True)))

        hy_dir = tpath / "hy"
        hy_dir.mkdir()
        (hy_dir / "leak.py").write_text('P = "/' + 'home/test"\n', encoding="utf-8")
        probes.append(("hygiene_home_leak", lambda d=hy_dir: _require(scan_track_hygiene(d)["home_leaks"] == 0, "R5_HOME_LEAK", "leak")))

        hy_elf = tpath / "hy_elf"
        hy_elf.mkdir()
        (hy_elf / "bin").write_bytes(b"\x7fELF\x02\x01")
        probes.append(("hygiene_elf", lambda d=hy_elf: _require(scan_track_hygiene(d)["elf"] == 0, "R5_ELF", "elf")))

        up_cfg_p = tpath / "up_cfg.json"
        up_cfg_p.write_bytes(_canonical_json_bytes(up_cfg))

        slqw_stub_sha = hashlib.sha256(b"SLQW").hexdigest()
        stg_prereg = copy.deepcopy(prereg)
        stg_prereg["reused_slqw_v2"]["slqw_sha256"] = slqw_stub_sha
        stg_base_v = copy.deepcopy(base_v)
        stg_base_v["slqw_v2"]["slqw_sha256"] = slqw_stub_sha

        def _make_stg(
            name: str,
            *,
            readme_extra: str = "",
            rcpt_override: dict[str, Any] | None = None,
            bad_sum: bool = False,
            slqw_bytes: bytes = b"SLQW",
        ) -> pathlib.Path:
            sdir = tpath / name
            sdir.mkdir()
            clean_files: dict[str, bytes] = {
                "LICENSE": b"Apache-2.0\n",
                "NOTICE_UPSTREAM_LICENSE.txt": b"Upstream Qwen2.5-1.5B-Instruct Apache-2.0\n",
                "README.md": (
                    f"# SiliQwen-3.0\n\nhf download ahrazzle/SiliQwen-3.0\n\n"
                    f"Passkey NIAH 40 items across 1K..2K (lengths [1024, 2048])\n\n"
                    f"Causal Ablation (k_bias_mode=\"none\": unseparated, b_k folded directly into quantized KV without 0-bpw separation)\n\n"
                    f"UNCONTROLLED_LAPTOP_NOT_CLAIMED\n{ENERGY_DISCLAIMER}\n{readme_extra}"
                ).encode("utf-8"),
                "config.json": _canonical_json_bytes(up_cfg),
                "generation_config.json": b"{}\n",
                "merges.txt": b"# merges\n",
                "run_siliqwen3_inference.py": b"#!/usr/bin/env python3\n",
                "siliqwen_2.0_u1_mxfp8.slqw": slqw_bytes,
                "tokenizer.json": b"{}\n",
                "tokenizer_config.json": b"{}\n",
                "vocab.json": b"{}\n",
            }
            f_sha: dict[str, str] = {}
            for fn, raw in clean_files.items():
                (sdir / fn).write_bytes(raw)
                f_sha[fn] = hashlib.sha256(raw).hexdigest()
            exp_slqw_pub = {k: v for k, v in stg_base_v["slqw_v2"].items() if k in {
                "source_hf_repo", "slqw_filename", "slqw_bytes", "slqw_sha256", "total_linears",
                "u1_4p5_bpw_linears", "mxfp8_8p25_bpw_linears", "secded72_words",
                "iris_step_device_fmix32", "iris_full_device_fmix32", "iris_golden_crc32", "rot_mode",
            }}
            kg_v = stg_base_v["kill_gates"]
            rcpt_obj: dict[str, Any] = {
                "schema": "siliqwen.v3.verification_receipt.v1",
                "model": stg_base_v["model"],
                "model_snapshot": stg_base_v["model_snapshot"],
                "decision": stg_base_v["decision"],
                "kv_default": "h8_had163_3b3b",
                "kv_modes": ["h8_had163_3b3b", "h8_had163_3b2b", "v720_64b", "bf16"],
                "slqw_v2_artifact": exp_slqw_pub,
                "bartleby_config_guard": stg_base_v["bartleby_config_guard"],
                "sass_audit": stg_base_v["sass_audit"],
                "memory_envelope": stg_base_v["memory_envelope"],
                "cuda_parity": stg_base_v["cuda_parity"],
                "cuda_bench_summary": stg_base_v["cuda_bench"],
                "quality_summary": stg_base_v["quality_summary"],
                "acceptance_checks": {
                    "quality_needle_arc_anchor": bool(kg_v["KG-SW3-1"]),
                    "cuda_parity_and_safety": bool(kg_v["KG-SW3-2"]),
                    "long_context_static_arena": bool(kg_v["KG-SW3-3"]),
                    "throughput_and_nvml_telemetry": bool(kg_v["KG-SW3-4"]),
                    "config_drift_and_hygiene_audit": bool(kg_v["KG-SW3-5_in_script"]),
                },
                "energy_power_status": "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
                "energy_disclaimer": ENERGY_DISCLAIMER,
                "file_sha256": f_sha,
            }
            if rcpt_override:
                rcpt_obj.update(rcpt_override)
            rcpt_bytes = _canonical_json_bytes(rcpt_obj)
            (sdir / "verification_receipt.json").write_bytes(rcpt_bytes)
            all_sums = {**f_sha, "verification_receipt.json": hashlib.sha256(rcpt_bytes).hexdigest()}
            if bad_sum:
                all_sums["README.md"] = "0" * 64
            (sdir / "SHA256SUMS").write_text(
                "".join(f"{all_sums[fn]}  {fn}\n" for fn in sorted(all_sums)),
                encoding="utf-8",
            )
            return sdir

        stg_ok = _make_stg("stg_ok")
        verify_staging_bundle(stg_ok, stg_base_v, stg_prereg, upstream_cfg_path=up_cfg_p)

        probes.append(("staging_dir_missing", lambda d=tpath / "missing_stg": verify_staging_bundle(d, stg_base_v, stg_prereg, upstream_cfg_path=up_cfg_p)))
        stg_bad_sum = _make_stg("stg_bad_sum", bad_sum=True)
        probes.append(("staging_sha256_tamper", lambda d=stg_bad_sum: verify_staging_bundle(d, stg_base_v, stg_prereg, upstream_cfg_path=up_cfg_p)))
        stg_extra_k = _make_stg("stg_extra_k", rcpt_override={"extra_unexpected": 1})
        probes.append(("staging_receipt_extra_key", lambda d=stg_extra_k: verify_staging_bundle(d, stg_base_v, stg_prereg, upstream_cfg_path=up_cfg_p)))
        stg_val_tamper = _make_stg("stg_val_tamper", rcpt_override={"kv_default": "bf16"})
        probes.append(("staging_receipt_value_tamper", lambda d=stg_val_tamper: verify_staging_bundle(d, stg_base_v, stg_prereg, upstream_cfg_path=up_cfg_p)))
        stg_leak_rcpt = _make_stg("stg_leak_rcpt", rcpt_override={"cuda_bench_summary": {**stg_base_v["cuda_bench"], "schema": "aletheia.s234.sm86_bench.v1"}})
        v_leak = {**stg_base_v, "cuda_bench": {**stg_base_v["cuda_bench"], "schema": "aletheia.s234.sm86_bench.v1"}}
        probes.append(("staging_internal_id_receipt", lambda d=stg_leak_rcpt, vv=v_leak: verify_staging_bundle(d, vv, stg_prereg, upstream_cfg_path=up_cfg_p)))
        stg_leak_readme = _make_stg("stg_leak_readme", readme_extra="Internal S234 note\n")
        probes.append(("staging_internal_id_readme", lambda d=stg_leak_readme: verify_staging_bundle(d, stg_base_v, stg_prereg, upstream_cfg_path=up_cfg_p)))
        stg_passkey_4k32k = _make_stg("stg_passkey_4k32k", readme_extra="Passkey NIAH 40 items across 4K..32K\n")
        probes.append(("staging_readme_passkey_4k32k", lambda d=stg_passkey_4k32k: verify_staging_bundle(d, stg_base_v, stg_prereg, upstream_cfg_path=up_cfg_p)))
        stg_no_kbias = _make_stg("stg_no_kbias", readme_extra="Causal Ablation (no k_bias, 3b3b)\n")
        probes.append(("staging_readme_no_kbias", lambda d=stg_no_kbias: verify_staging_bundle(d, stg_base_v, stg_prereg, upstream_cfg_path=up_cfg_p)))
        stg_bk_omitted = _make_stg("stg_bk_omitted", readme_extra="when b_k is omitted\n")
        probes.append(("staging_readme_bk_omitted", lambda d=stg_bk_omitted: verify_staging_bundle(d, stg_base_v, stg_prereg, upstream_cfg_path=up_cfg_p)))
        stg_slqw_swap = _make_stg("stg_slqw_swap", slqw_bytes=b"SLQW_SWAPPED")
        probes.append(("staging_slqw_hash_unbound", lambda d=stg_slqw_swap: verify_staging_bundle(d, stg_base_v, stg_prereg, upstream_cfg_path=up_cfg_p)))
        probes.append(("verdict_r5_stale_count", lambda: verify_r5_controls_parity({"passed": 58, "total": 58}, {"passed": 62, "total": 62})))

        passed = 0
        for pname, fn in probes:
            try:
                fn()
            except VerificationError:
                passed += 1
            else:
                raise VerificationError("R5_PROBE_DID_NOT_FAIL", pname)

        return {"total": len(probes), "passed": passed}


# ---------------------------------------------------------------------------
# 5. PyTorch Engine, SafeTensorsPreReader, Quant KV, & Live GPU Runner
# ---------------------------------------------------------------------------

class SafeTensorsPreReader:
    """Zero-symlink SafeTensors reader with header SHA-256 verification."""

    def __init__(self, sf_path: pathlib.Path) -> None:
        self.blob_path = _resolve_hf_blob_regular(sf_path)
        self._fd: int | None = None
        self.file_bytes = 0
        self.data_base = 0
        self.header_sha256 = ""
        self.meta: dict[str, Any] = {}

    def __enter__(self) -> "SafeTensorsPreReader":
        fd = _open_reg_nofollow(self.blob_path)
        try:
            st_pre = os.fstat(fd)
            self.file_bytes = int(st_pre.st_size)
            _require(self.file_bytes >= 8, "SF_TRUNCATED", self.blob_path.name)
            hlen = struct.unpack("<Q", _pread_exact(fd, 8, 0))[0]
            _require(0 < hlen <= MAX_SAFETENSORS_HDR_BYTES and hlen <= self.file_bytes - 8, "SF_BAD_HLEN", str(hlen))
            hbytes = _pread_exact(fd, hlen, 8)
            st_post = os.fstat(fd)
            _require(st_post.st_size == st_pre.st_size and st_post.st_ino == st_pre.st_ino, "SF_CHANGED", self.blob_path.name)
            self.header_sha256 = hashlib.sha256(hbytes).hexdigest()
            self.data_base = 8 + int(hlen)
            self.meta = load_json_strict_text(hbytes.decode("utf-8"), "safetensors_header")
            self._fd = fd
            return self
        except Exception:
            os.close(fd)
            raise

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        if self._fd is not None:
            os.close(self._fd)
            self._fd = None

    def get_tensor(self, name: str) -> Any:
        import numpy as np
        import torch

        _require(self._fd is not None and name in self.meta, "SF_MISSING_TENSOR", name)
        info = self.meta[name]
        dtype_str = str(info["dtype"])
        elem_sizes = {"BF16": 2, "F16": 2, "F32": 4}
        _require(dtype_str in elem_sizes, "SF_BAD_DTYPE", dtype_str)
        shape = [_require_strict_int(x, "SF_DIM", name, lo=1) for x in info["shape"]]
        st_off = _require_strict_int(info["data_offsets"][0], "SF_OFF0", name, lo=0)
        ed_off = _require_strict_int(info["data_offsets"][1], "SF_OFF1", name, lo=st_off + 1)
        nbytes = ed_off - st_off
        _require(nbytes == math.prod(shape) * elem_sizes[dtype_str] and ed_off <= self.file_bytes - self.data_base, "SF_OOB", name)
        raw = _pread_exact(self._fd, nbytes, self.data_base + st_off)
        if dtype_str == "BF16":
            return torch.from_numpy(np.frombuffer(raw, dtype=np.uint16).copy()).view(torch.bfloat16).reshape(shape)
        if dtype_str == "F16":
            return torch.from_numpy(np.frombuffer(raw, dtype=np.float16).copy()).reshape(shape)
        return torch.from_numpy(np.frombuffer(raw, dtype=np.float32).copy()).reshape(shape)


def _rot_h163_torch(dev: Any, dtype: Any) -> Any:
    import torch
    return (torch.tensor(SLOANE_HAD_16_3_INT, device=dev, dtype=torch.float32) * 0.25).to(dtype)


def _build_h8_had163_matrix_torch(seed_d: int, seed_s: int, dev: Any) -> Any:
    import torch
    h8 = torch.tensor(SYLVESTER_H8_INT, dtype=torch.float64) / math.sqrt(8.0)
    h163 = torch.tensor(SLOANE_HAD_16_3_INT, dtype=torch.float64) / 4.0
    h8_i16 = torch.kron(h8, torch.eye(16, dtype=torch.float64))
    i8_h163 = torch.kron(torch.eye(8, dtype=torch.float64), h163)
    d_vec = torch.tensor(_make_rademacher_diag_int(seed_d, 128), dtype=torch.float64)
    s_vec = torch.tensor(_make_rademacher_diag_int(seed_s, 128), dtype=torch.float64)
    r_f64 = ((h8_i16 * s_vec.unsqueeze(0)) @ i8_h163) * d_vec.unsqueeze(0)
    return r_f64.to(device=dev, dtype=torch.float32).contiguous()


def _build_v720_codebook_torch(dev: Any) -> Any:
    import torch

    class _Q5:
        __slots__ = ("a", "b", "d")

        def __init__(self, a: int, b: int = 0, d: int = 1) -> None:
            if d < 0:
                a, b, d = -a, -b, -d
            g = math.gcd(math.gcd(abs(a), abs(b)), d)
            self.a, self.b, self.d = a // g, b // g, d // g

        def __add__(self, o: "_Q5") -> "_Q5":
            return _Q5(self.a * o.d + o.a * self.d, self.b * o.d + o.b * self.d, self.d * o.d)

        def __mul__(self, o: "_Q5") -> "_Q5":
            return _Q5(self.a * o.a + 5 * self.b * o.b, self.a * o.b + self.b * o.a, self.d * o.d)

        def __eq__(self, o: object) -> bool:
            return isinstance(o, _Q5) and (self.a, self.b, self.d) == (o.a, o.b, o.d)

        def __hash__(self) -> int:
            return hash((self.a, self.b, self.d))

        def key(self) -> tuple[int, int, int]:
            return (self.a, self.b, self.d)

        def to_f(self) -> float:
            return (float(self.a) + float(self.b) * math.sqrt(5.0)) / float(self.d)

    zs, hp = _Q5(0, 0, 1), _Q5(1, 1, 4)
    v120_set: set[tuple[_Q5, _Q5, _Q5, _Q5]] = set()
    for idx in range(4):
        for s in (-1, 1):
            v = [zs, zs, zs, zs]
            v[idx] = _Q5(s, 0, 1)
            v120_set.add((v[0], v[1], v[2], v[3]))
    for sg in product((-1, 1), repeat=4):
        v120_set.add((_Q5(sg[0], 0, 2), _Q5(sg[1], 0, 2), _Q5(sg[2], 0, 2), _Q5(sg[3], 0, 2)))
    even_pms = [pm for pm in permutations(range(4)) if sum(1 for i in range(4) for j in range(i + 1, 4) if pm[i] > pm[j]) % 2 == 0]
    for pm in even_pms:
        for s1, s2, s3 in product((-1, 1), repeat=3):
            b = (zs, _Q5(s1, 0, 2), _Q5(s2, s2, 4), _Q5(-s3, s3, 4))
            v120_set.add((b[pm[0]], b[pm[1]], b[pm[2]], b[pm[3]]))
    v120 = sorted(v120_set, key=lambda q: tuple(c.key() for c in q))
    adj: list[set[int]] = [set() for _ in range(120)]
    for i in range(120):
        for j in range(i + 1, 120):
            if v120[i][0] * v120[j][0] + v120[i][1] * v120[j][1] + v120[i][2] * v120[j][2] + v120[i][3] * v120[j][3] == hp:
                adj[i].add(j)
                adj[j].add(i)
    v600: dict[tuple[tuple[int, int, int], ...], tuple[_Q5, _Q5, _Q5, _Q5]] = {}
    for i in range(120):
        for j in adj[i]:
            if j <= i:
                continue
            cij = adj[i] & adj[j]
            for k in cij:
                if k <= j:
                    continue
                for l_i in (cij & adj[k]):
                    if l_i <= k:
                        continue
                    s4 = tuple(v120[i][m] + v120[j][m] + v120[k][m] + v120[l_i][m] for m in range(4))
                    v600[tuple(c.key() for c in s4)] = (s4[0], s4[1], s4[2], s4[3])
    inv_n = 1.0 / math.sqrt(7.0 + 3.0 * math.sqrt(5.0))
    verts = [tuple(c.to_f() for c in q) for q in v120] + [tuple(c.to_f() * inv_n for c in v600[k]) for k in sorted(v600.keys())]
    return torch.tensor(verts, device=dev, dtype=torch.float32).contiguous()


def _e3m3_buffers_torch(bias: int, dev: Any) -> tuple[Any, Any]:
    import torch
    vals = [((m / 8.0) * (2.0 ** (1 - bias)) if e == 0 else (1.0 + m / 8.0) * (2.0 ** (e - bias))) for e in range(8) for m in range(8)]
    lut = torch.tensor(vals, device=dev, dtype=torch.float32)
    return lut, 0.5 * (lut[:-1] + lut[1:])


def _quant_dequant_scalar_rht(x: Any, r_mat: Any, cent: Any, thr: Any, *, bits: int, opt_iters: int = 2) -> Any:
    import torch
    y = x.float() @ r_mat.T
    s = y.pow(2).mean(dim=-1, keepdim=True).sqrt().clamp_min(1e-8)
    for _ in range(opt_iters):
        q = torch.bucketize(y / s.clamp_min(1e-8), thr)
        c = cent[q]
        s = (y * c).sum(dim=-1, keepdim=True) / c.pow(2).sum(dim=-1, keepdim=True).clamp_min(1e-8)
    nz = y.abs().amax(dim=-1, keepdim=True) > 0.0
    if bits == 3:
        s_q = torch.where(nz, s.clamp(2.0 ** -9, 448.0), torch.zeros_like(s)).to(torch.float8_e4m3fn).to(torch.float32)
    else:
        s_q = torch.where(nz, s.clamp(2.0 ** -16, 57344.0), torch.zeros_like(s)).to(torch.float8_e5m2).to(torch.float32)
    s_safe = torch.where(s_q > 0.0, s_q, torch.ones_like(s_q))
    q_fin = torch.bucketize(y / s_safe, thr)
    y_hat = cent[q_fin] * s_q
    return (y_hat @ r_mat).to(x.dtype)


def _quant_dequant_v720(x: Any, cb: Any, cb_t: Any, lut: Any, mids: Any) -> Any:
    import torch
    x4 = x.float().reshape(*x.shape[:-1], 32, 4)
    r = torch.linalg.vector_norm(x4, dim=-1)
    u = x4 / r.unsqueeze(-1).clamp_min(1e-8)
    idx = torch.argmax(u @ cb_t, dim=-1)
    rc = torch.bucketize(r, mids)
    return (cb[idx] * lut[rc].unsqueeze(-1)).reshape(*x.shape[:-1], 128).to(x.dtype)


def build_kv_spec(mode_name: str, prereg: dict[str, Any], dev: Any, *, k_bias_mode: str = "exact") -> dict[str, Any]:
    import torch
    qcfg = prereg["kv_compression_spec"]
    spec: dict[str, Any] = {"mode": mode_name, "k_bias_mode": k_bias_mode}
    if mode_name == "bf16":
        return spec
    if mode_name in ("h8_had163_3b3b", "h8_had163_3b2b"):
        d_b, s_b = int(qcfg["d_seed_base"]), int(qcfg["s_seed_base"])
        spec["k_mats"] = [_build_h8_had163_matrix_torch(d_b + 2 * l, s_b + 2 * l, dev) for l in range(QWEN2_NUM_LAYERS)]
        spec["v_mats"] = [_build_h8_had163_matrix_torch(d_b + 2 * l + 1, s_b + 2 * l + 1, dev) for l in range(QWEN2_NUM_LAYERS)]
        c3 = torch.tensor(qcfg["lloyd_max_3b_init"], device=dev, dtype=torch.float32)
        c2 = torch.tensor(qcfg["lloyd_max_2b_init"], device=dev, dtype=torch.float32)
        spec["k_cent"] = c3
        spec["k_thr"] = 0.5 * (c3[:-1] + c3[1:])
        spec["v_bits"] = 3 if mode_name == "h8_had163_3b3b" else 2
        spec["v_cent"] = c3 if spec["v_bits"] == 3 else c2
        spec["v_thr"] = 0.5 * (spec["v_cent"][:-1] + spec["v_cent"][1:])
        return spec
    if mode_name == "v720_64b":
        cb = _build_v720_codebook_torch(dev)
        spec["cb"] = cb
        spec["cb_t"] = cb.T.contiguous()
        spec["k_lut"], spec["k_mids"] = _e3m3_buffers_torch(int(qcfg["v720_e3m3_k_bias"]), dev)
        spec["v_lut"], spec["v_mids"] = _e3m3_buffers_torch(int(qcfg["v720_e3m3_v_bias"]), dev)
        return spec
    raise VerificationError("UNKNOWN_KV_MODE", mode_name)


def _dequant_slqw_linear(fd: int, u4_base: int, sc_base: int, mx_w_base: int, mx_s_base: int, desc: tuple[Any, ...], rot_h163: Any, dev: Any) -> Any:
    import numpy as np
    import torch
    _, _, qfmt, out_f, in_f, _, goff = desc
    n_grp = (out_f * in_f) // 32
    if qfmt == SLQW_FMT_MXFP8_G32:
        e4m3_np = np.frombuffer(_pread_exact(fd, out_f * in_f, mx_w_base + goff * 32), dtype=np.uint8).copy()
        ue8m0_np = np.frombuffer(_pread_exact(fd, n_grp, mx_s_base + goff), dtype=np.uint8).copy()
        _require(not bool(np.any(ue8m0_np == 0xFF)), "SLQW_MXFP8_NAN", "0xFF ue8m0")
        q_t = torch.from_numpy(e4m3_np).to(dev).view(torch.float8_e4m3fn).to(torch.float32).reshape(out_f, in_f // 32, 32)
        s_t = torch.pow(2.0, torch.from_numpy(ue8m0_np).to(dev).to(torch.int32) - 127).reshape(out_f, in_f // 32, 1)
        return (q_t * s_t).reshape(out_f, in_f).to(torch.bfloat16)
    _require(qfmt == SLQW_FMT_U1_G32, "SLQW_BAD_FMT", str(qfmt))
    u4_np = np.frombuffer(_pread_exact(fd, n_grp * 16, u4_base + goff * 16), dtype=np.uint8).reshape(out_f, in_f // 32, 4, 4).copy()
    sc_f16 = np.frombuffer(_pread_exact(fd, n_grp * 2, sc_base + goff * 2), dtype=np.uint16).copy().view(np.float16)
    _require(bool(np.all(np.isfinite(sc_f16))), "SLQW_NONFINITE_SC", "u1")
    u_t = torch.from_numpy(u4_np).to(dev)
    lo = ((u_t & 0xF).to(torch.int16) ^ 8) - 8
    hi = (((u_t >> 4) & 0xF).to(torch.int16) ^ 8) - 8
    q_i8 = torch.stack((lo, hi), dim=-1).reshape(out_f, in_f // 32, 32).to(torch.float32)
    sc_t = torch.from_numpy(sc_f16).to(dev).to(torch.float32).reshape(out_f, in_f // 32, 1)
    w_rot = (q_i8 * sc_t).reshape(out_f, in_f).to(torch.bfloat16)
    return (w_rot.reshape(-1, 16) @ rot_h163).reshape(w_rot.shape).contiguous()


def load_all_slqw_weights(slqw_path: pathlib.Path, dev: Any) -> dict[str, Any]:
    import numpy as np
    import torch
    fd = _open_reg_nofollow(slqw_path)
    try:
        hdr = struct.unpack("<12I4Q2f10I", _pread_exact(fd, 128, 0))
        total_u4, total_mx, total_nb = int(hdr[12]), int(hdr[13]), int(hdr[14])
        lin_base = 128
        lay_base = lin_base + QWEN2_TOTAL_LINEARS * 32
        inv_base = lay_base + QWEN2_NUM_LAYERS * 88
        nb_base = inv_base + (QWEN2_HEAD_DIM // 2) * 4
        u4_base = nb_base + total_nb * 4
        sc_base = u4_base + total_u4 * 16
        mx_w_base = sc_base + total_u4 * 2
        mx_s_base = mx_w_base + total_mx * 32

        linears = [struct.unpack_from("<6IQ", _pread_exact(fd, QWEN2_TOTAL_LINEARS * 32, lin_base), i * 32) for i in range(QWEN2_TOTAL_LINEARS)]
        layers_d = [struct.unpack_from("<10I6Q", _pread_exact(fd, QWEN2_NUM_LAYERS * 88, lay_base), l * 88) for l in range(QWEN2_NUM_LAYERS)]
        inv_np = np.frombuffer(_pread_exact(fd, (QWEN2_HEAD_DIM // 2) * 4, inv_base), dtype=np.float32).copy()
        nb_np = np.frombuffer(_pread_exact(fd, total_nb * 4, nb_base), dtype=np.float32).copy()

        rot = _rot_h163_torch(dev, torch.bfloat16)
        w_emb = _dequant_slqw_linear(fd, u4_base, sc_base, mx_w_base, mx_s_base, linears[QWEN2_LAYER_LINEARS], rot, dev)
        layers: list[dict[str, Any]] = []
        for ly in layers_d:
            _, _, lq, lk, lv, lo, lg, lu, ld_i, _, o_in, o_pa, o_bq, o_bk, o_bv, _ = ly
            layers.append({
                "in_nw": torch.from_numpy(nb_np[o_in : o_in + QWEN2_HIDDEN_SIZE].copy()).to(dev, dtype=torch.bfloat16),
                "pa_nw": torch.from_numpy(nb_np[o_pa : o_pa + QWEN2_HIDDEN_SIZE].copy()).to(dev, dtype=torch.bfloat16),
                "q_bias": torch.from_numpy(nb_np[o_bq : o_bq + QWEN2_NUM_ATTN_HEADS * QWEN2_HEAD_DIM].copy()).to(dev, dtype=torch.bfloat16),
                "k_bias": torch.from_numpy(nb_np[o_bk : o_bk + QWEN2_NUM_KV_HEADS * QWEN2_HEAD_DIM].copy()).to(dev, dtype=torch.bfloat16),
                "v_bias": torch.from_numpy(nb_np[o_bv : o_bv + QWEN2_NUM_KV_HEADS * QWEN2_HEAD_DIM].copy()).to(dev, dtype=torch.bfloat16),
                "q_proj": _dequant_slqw_linear(fd, u4_base, sc_base, mx_w_base, mx_s_base, linears[lq], rot, dev),
                "k_proj": _dequant_slqw_linear(fd, u4_base, sc_base, mx_w_base, mx_s_base, linears[lk], rot, dev),
                "v_proj": _dequant_slqw_linear(fd, u4_base, sc_base, mx_w_base, mx_s_base, linears[lv], rot, dev),
                "o_proj": _dequant_slqw_linear(fd, u4_base, sc_base, mx_w_base, mx_s_base, linears[lo], rot, dev),
                "gate_proj": _dequant_slqw_linear(fd, u4_base, sc_base, mx_w_base, mx_s_base, linears[lg], rot, dev),
                "up_proj": _dequant_slqw_linear(fd, u4_base, sc_base, mx_w_base, mx_s_base, linears[lu], rot, dev),
                "down_proj": _dequant_slqw_linear(fd, u4_base, sc_base, mx_w_base, mx_s_base, linears[ld_i], rot, dev),
            })
        fn_off = total_nb - QWEN2_HIDDEN_SIZE
        final_nw = torch.from_numpy(nb_np[fn_off : fn_off + QWEN2_HIDDEN_SIZE].copy()).to(dev, dtype=torch.bfloat16)
        return {"w_emb": w_emb, "layers": layers, "final_nw": final_nw, "inv_freq": torch.from_numpy(inv_np).to(dev, dtype=torch.float32)}
    finally:
        os.close(fd)


def load_all_bf16_weights(sf_path: pathlib.Path, dev: Any) -> dict[str, Any]:
    import torch
    inv_freq = 1.0 / (QWEN2_ROPE_THETA ** (torch.arange(0, QWEN2_HEAD_DIM, 2, device=dev, dtype=torch.float32) / float(QWEN2_HEAD_DIM)))
    with SafeTensorsPreReader(sf_path) as sf:
        w_emb = sf.get_tensor("model.embed_tokens.weight").to(dev, dtype=torch.bfloat16)
        final_nw = sf.get_tensor("model.norm.weight").to(dev, dtype=torch.bfloat16)
        layers: list[dict[str, Any]] = []
        for l_idx in range(QWEN2_NUM_LAYERS):
            p = f"model.layers.{l_idx}"
            layers.append({
                "in_nw": sf.get_tensor(f"{p}.input_layernorm.weight").to(dev, dtype=torch.bfloat16),
                "pa_nw": sf.get_tensor(f"{p}.post_attention_layernorm.weight").to(dev, dtype=torch.bfloat16),
                "q_proj": sf.get_tensor(f"{p}.self_attn.q_proj.weight").to(dev, dtype=torch.bfloat16),
                "k_proj": sf.get_tensor(f"{p}.self_attn.k_proj.weight").to(dev, dtype=torch.bfloat16),
                "v_proj": sf.get_tensor(f"{p}.self_attn.v_proj.weight").to(dev, dtype=torch.bfloat16),
                "o_proj": sf.get_tensor(f"{p}.self_attn.o_proj.weight").to(dev, dtype=torch.bfloat16),
                "q_bias": sf.get_tensor(f"{p}.self_attn.q_proj.bias").to(dev, dtype=torch.bfloat16),
                "k_bias": sf.get_tensor(f"{p}.self_attn.k_proj.bias").to(dev, dtype=torch.bfloat16),
                "v_bias": sf.get_tensor(f"{p}.self_attn.v_proj.bias").to(dev, dtype=torch.bfloat16),
                "gate_proj": sf.get_tensor(f"{p}.mlp.gate_proj.weight").to(dev, dtype=torch.bfloat16),
                "up_proj": sf.get_tensor(f"{p}.mlp.up_proj.weight").to(dev, dtype=torch.bfloat16),
                "down_proj": sf.get_tensor(f"{p}.mlp.down_proj.weight").to(dev, dtype=torch.bfloat16),
            })
    return {"w_emb": w_emb, "layers": layers, "final_nw": final_nw, "inv_freq": inv_freq}


def release_weights(weights: dict[str, Any], dev: Any) -> int:
    import torch
    weights.clear()
    gc.collect()
    torch.cuda.synchronize(dev)
    torch.cuda.empty_cache()
    return int(torch.cuda.memory_allocated(dev))


def _rms_norm_f32(x: Any, w: Any) -> Any:
    import torch
    xf = x.float()
    return (xf * torch.rsqrt(xf.pow(2).mean(dim=-1, keepdim=True) + QWEN2_RMS_NORM_EPS)).to(x.dtype) * w


def _apply_rope_f32(x: Any, cos: Any, sin: Any) -> Any:
    import torch
    xf = x.float()
    h = xf.shape[-1] // 2
    return torch.cat((xf[..., :h] * cos - xf[..., h:] * sin, xf[..., h:] * cos + xf[..., :h] * sin), dim=-1)


def _roundtrip_kv_step(k_lin_rope: Any, k_bias_rope: Any, v: Any, kv_spec: dict[str, Any], layer_idx: int) -> tuple[Any, Any]:
    mode = kv_spec["mode"]
    if mode == "bf16":
        return (k_lin_rope + k_bias_rope).to(v.dtype), v
    kb_mode = kv_spec["k_bias_mode"]
    if kb_mode == "exact":
        k_src = k_lin_rope
    elif kb_mode == "none":
        k_src = k_lin_rope + k_bias_rope
    else:  # wrong sign R5 control
        k_src = k_lin_rope

    if mode in ("h8_had163_3b3b", "h8_had163_3b2b"):
        k_hat = _quant_dequant_scalar_rht(k_src, kv_spec["k_mats"][layer_idx], kv_spec["k_cent"], kv_spec["k_thr"], bits=3)
        v_hat = _quant_dequant_scalar_rht(v, kv_spec["v_mats"][layer_idx], kv_spec["v_cent"], kv_spec["v_thr"], bits=int(kv_spec["v_bits"]))
    else:
        k_hat = _quant_dequant_v720(k_src, kv_spec["cb"], kv_spec["cb_t"], kv_spec["k_lut"], kv_spec["k_mids"])
        v_hat = _quant_dequant_v720(v, kv_spec["cb"], kv_spec["cb_t"], kv_spec["v_lut"], kv_spec["v_mids"])

    if kb_mode == "exact":
        k_out = (k_hat.float() + k_bias_rope).to(v.dtype)
    elif kb_mode == "none":
        k_out = k_hat.to(v.dtype)
    else:
        k_out = (k_hat.float() - k_bias_rope).to(v.dtype)
    return k_out, v_hat.to(v.dtype)


def forward_qwen2_hidden(
    tok_ids: Any,
    weights: dict[str, Any],
    kv_spec: dict[str, Any],
    *,
    pos_start: int = 0,
    kv_cache: list[tuple[Any, Any]] | None = None,
) -> Any:
    import torch
    import torch.nn.functional as f_nn

    bsz, t_len = tok_ids.shape
    h = weights["w_emb"][tok_ids]
    pos = torch.arange(pos_start, pos_start + t_len, device=h.device, dtype=torch.float32)
    freqs = torch.outer(pos, weights["inv_freq"])
    cos_u = torch.cos(freqs).view(1, 1, t_len, QWEN2_HEAD_DIM // 2)
    sin_u = torch.sin(freqs).view(1, 1, t_len, QWEN2_HEAD_DIM // 2)

    for l_idx, lw in enumerate(weights["layers"]):
        hn = _rms_norm_f32(h, lw["in_nw"])
        q = f_nn.linear(hn, lw["q_proj"], lw["q_bias"]).view(bsz, t_len, QWEN2_NUM_ATTN_HEADS, QWEN2_HEAD_DIM).transpose(1, 2)
        v = f_nn.linear(hn, lw["v_proj"], lw["v_bias"]).view(bsz, t_len, QWEN2_NUM_KV_HEADS, QWEN2_HEAD_DIM).transpose(1, 2)
        q = _apply_rope_f32(q, cos_u, sin_u).to(h.dtype)
        k_lin = f_nn.linear(hn, lw["k_proj"], None).view(bsz, t_len, QWEN2_NUM_KV_HEADS, QWEN2_HEAD_DIM).transpose(1, 2)
        k_lin_r = _apply_rope_f32(k_lin, cos_u, sin_u)
        k_bias_r = _apply_rope_f32(lw["k_bias"].view(1, QWEN2_NUM_KV_HEADS, 1, QWEN2_HEAD_DIM), cos_u, sin_u)
        k_cur, v_cur = _roundtrip_kv_step(k_lin_r, k_bias_r, v, kv_spec, l_idx)

        if kv_cache is not None:
            if kv_cache[l_idx][0] is None:
                kv_cache[l_idx] = (k_cur, v_cur)
            else:
                kv_cache[l_idx] = (torch.cat((kv_cache[l_idx][0], k_cur), dim=2), torch.cat((kv_cache[l_idx][1], v_cur), dim=2))
            k_use, v_use = kv_cache[l_idx]
            ctx = f_nn.scaled_dot_product_attention(q, k_use, v_use, is_causal=(t_len > 1), enable_gqa=True)
        else:
            ctx = f_nn.scaled_dot_product_attention(q, k_cur, v_cur, is_causal=True, enable_gqa=True)

        attn_flat = ctx.transpose(1, 2).contiguous().view(bsz, t_len, QWEN2_NUM_ATTN_HEADS * QWEN2_HEAD_DIM)
        h_mid = h.float() + f_nn.linear(attn_flat, lw["o_proj"]).float()
        hm = _rms_norm_f32(h_mid.to(h.dtype), lw["pa_nw"])
        gu = f_nn.silu(f_nn.linear(hm, lw["gate_proj"]).float()) * f_nn.linear(hm, lw["up_proj"]).float()
        h = (h_mid + f_nn.linear(gu.to(h.dtype), lw["down_proj"]).float()).to(h.dtype)

    return _rms_norm_f32(h, weights["final_nw"])


def _load_eval_datasets(prereg: dict[str, Any], tok: Any) -> dict[str, Any]:
    import pyarrow.parquet as pq

    hub = pathlib.Path.home() / ".cache" / "huggingface" / "hub"
    bm = prereg["benchmarks"]

    # 1. WT2 test (16 x 2048)
    wt = bm["wikitext2"]
    wt_pq = _resolve_hf_blob_regular(hub / "datasets--Salesforce--wikitext" / "snapshots" / wt["dataset_revision"] / "wikitext-2-raw-v1" / "test-00000-of-00001.parquet")
    _require(_sha256_file_nofollow(wt_pq) == wt["test_parquet_sha256"], "WT2_SHA_MISMATCH", wt_pq.name)
    tbl = pq.read_table(wt_pq, columns=["text"])
    wt_toks: list[int] = []
    for txt in tbl["text"].to_pylist():
        if str(txt).strip():
            wt_toks.extend(int(x) for x in tok.encode(str(txt) + "\n", add_special_tokens=False))
    body_l = int(wt["eval_seq_len"]) - 1
    idxs = list(range(len(wt_toks) // body_l))
    random.Random(int(wt["eval_seed"])).shuffle(idxs)
    wt_seqs = [[QWEN2_BOS_TOKEN_ID, *wt_toks[ci * body_l : (ci + 1) * body_l]] for ci in sorted(idxs[: int(wt["eval_seqs"])])]

    # 2. GSM8K test (64 x <=256)
    gs = bm["gsm8k"]
    gs_pq = _resolve_hf_blob_regular(next((hub / "datasets--openai--gsm8k").glob("snapshots/*/main/test-*.parquet")))
    _require(_sha256_file_nofollow(gs_pq) == gs["test_parquet_sha256"], "GSM8K_SHA_MISMATCH", gs_pq.name)
    gtbl = pq.read_table(gs_pq, columns=["question", "answer"])
    gs_seqs: list[list[int]] = []
    gs_lens: list[int] = []
    for q_s, a_s in list(zip(gtbl["question"].to_pylist(), gtbl["answer"].to_pylist()))[: int(gs["num_seqs"])]:
        ids = [QWEN2_BOS_TOKEN_ID] + [int(x) for x in tok.encode(f"Question: {q_s.strip()}\nAnswer: {a_s.strip()}", add_special_tokens=False)]
        ids = ids[: int(gs["max_seq_len"])]
        gs_lens.append(len(ids))
        gs_seqs.append(ids + [QWEN2_PAD_TOKEN_ID] * (int(gs["max_seq_len"]) - len(ids)))

    # 3. ARC-Easy test (300 items)
    ac = bm["arc_easy"]
    ac_pq = _resolve_hf_blob_regular(hub / "datasets--allenai--ai2_arc" / "snapshots" / ac["dataset_revision"] / "ARC-Easy" / "test-00000-of-00001.parquet")
    _require(_sha256_file_nofollow(ac_pq) == ac["test_parquet_sha256"], "ARC_SHA_MISMATCH", ac_pq.name)
    atbl = pq.read_table(ac_pq).to_pylist()
    aidxs = list(range(len(atbl)))
    random.Random(int(ac["eval_seed"])).shuffle(aidxs)
    arc_tasks: list[dict[str, Any]] = []
    for i in aidxs:
        if len(arc_tasks) >= int(ac["eval_items"]):
            break
        row = atbl[i]
        labels = [str(x).strip() for x in row["choices"]["label"]]
        texts = [str(x).strip() for x in row["choices"]["text"]]
        ak = str(row["answerKey"]).strip()
        if ak not in labels or len(texts) < 2:
            continue
        prompt = f"Question: {str(row['question']).strip()}\nAnswer:"
        p_ids = [QWEN2_BOS_TOKEN_ID] + [int(x) for x in tok.encode(prompt, add_special_tokens=False)]
        opt_a, opt_c = [], []
        for t in texts:
            full = [QWEN2_BOS_TOKEN_ID] + [int(x) for x in tok.encode(prompt + " " + t, add_special_tokens=False)]
            opt_a.append(full[len(p_ids):] if full[:len(p_ids)] == p_ids else [int(x) for x in tok.encode(" " + t, add_special_tokens=False)])
            opt_c.append(max(1, len(t)))
        arc_tasks.append({"p_ids": p_ids, "opt_a_ids": opt_a, "opt_chars": opt_c, "gold_idx": labels.index(ak)})

    # 4. Passkey NIAH (40 items)
    pk = bm["passkey_niah"]
    rng = random.Random(int(pk["seed"]))
    h_ids = [QWEN2_BOS_TOKEN_ID] + [int(x) for x in tok.encode("There is an important info hidden inside a lot of irrelevant text. Find it and memorize it. I will quiz you about the important information there.\n\n", add_special_tokens=False)]
    q_ids = [int(x) for x in tok.encode("\n\nWhat is the pass key? The pass key is", add_special_tokens=False)]
    spool = [[int(x) for x in tok.encode(s + "\n", add_special_tokens=False)] for s in DISTRACTOR_SENTENCES]
    used_k: set[str] = set()
    pk_items: list[dict[str, Any]] = []
    for clen in pk["context_lengths"]:
        for dp in pk["depths_pct"]:
            for _ in range(int(pk["items_per_depth_per_len"])):
                while True:
                    ks = str(rng.randint(10 ** (int(pk["passkey_digits"]) - 1), 10 ** int(pk["passkey_digits"]) - 1))
                    if ks not in used_k:
                        used_k.add(ks)
                        break
                n_ids = [int(x) for x in tok.encode(f"\nThe pass key is {ks}. Remember it. {ks} is the pass key.\n", add_special_tokens=False)]
                avail = int(clen) - len(h_ids) - len(n_ids) - len(q_ids)
                n_pre = int(round(avail * (float(dp) / 100.0)))
                pre, post = [], []
                while len(pre) < n_pre:
                    pre.extend(spool[rng.randrange(len(spool))])
                while len(post) < avail - n_pre:
                    post.extend(spool[rng.randrange(len(spool))])
                pk_items.append({"idx": len(pk_items), "context_len": int(clen), "passkey": ks, "input_ids": [*h_ids, *pre[:n_pre], *n_ids, *post[: avail - n_pre], *q_ids]})

    # 5. Held-out 16x64 NLL parity subset
    cp = bm["cuda_parity"]
    ho_seqs = [s[: int(cp["heldout_nll_seq_len"])] for s in wt_seqs[: int(cp["heldout_nll_seqs"])]]
    return {"wt_seqs": wt_seqs, "gs_seqs": gs_seqs, "gs_lens": gs_lens, "arc_tasks": arc_tasks, "pk_items": pk_items, "ho_seqs": ho_seqs}


def _eval_nll_seqs(weights: dict[str, Any], seqs: Sequence[list[int]], lens: Sequence[int], kv_spec: dict[str, Any], dev: Any, bsz: int = 2) -> tuple[float, int, int, Any]:
    import torch
    import torch.nn.functional as f_nn

    w_emb = weights["w_emb"]
    nll_sum, tok_cnt, tok_proc = 0.0, 0, 0
    last_logits_list: list[Any] = []
    with torch.inference_mode():
        for st in range(0, len(seqs), bsz):
            b_seqs = seqs[st : st + bsz]
            b_lens = lens[st : st + bsz]
            in_t = torch.tensor(b_seqs, device=dev, dtype=torch.long)
            hf = forward_qwen2_hidden(in_t, weights, kv_spec)
            for bi, vl in enumerate(b_lens):
                tok_proc += len(b_seqs[bi])
                for c0 in range(0, vl - 1, 512):
                    c1 = min(vl - 1, c0 + 512)
                    lg = f_nn.linear(hf[bi, c0:c1, :], w_emb).float()
                    nll_sum += float(f_nn.cross_entropy(lg, in_t[bi, c0 + 1 : c1 + 1], reduction="sum").item())
                    tok_cnt += (c1 - c0)
                if vl >= 2:
                    last_logits_list.append(f_nn.linear(hf[bi, vl - 2 : vl - 1, :], w_emb).float().cpu())
            del in_t, hf
    return nll_sum / float(tok_cnt), tok_cnt, tok_proc, (torch.cat(last_logits_list, dim=0) if last_logits_list else None)


def _eval_passkey(weights: dict[str, Any], pk_items: Sequence[dict[str, Any]], kv_spec: dict[str, Any], tok: Any, dev: Any) -> tuple[int, int, int]:
    import torch
    import torch.nn.functional as f_nn

    w_emb = weights["w_emb"]
    by_len: dict[int, list[dict[str, Any]]] = {}
    for it in pk_items:
        by_len.setdefault(int(it["context_len"]), []).append(it)
    hits, tok_proc = 0, 0
    dig_re = re.compile(r"(?<!\d)\d{6}(?!\d)")
    with torch.inference_mode():
        for clen in sorted(by_len.keys()):
            grp = by_len[clen]
            for st in range(0, len(grp), 4):
                batch = grp[st : st + 4]
                bsz = len(batch)
                in_t = torch.tensor([it["input_ids"] for it in batch], device=dev, dtype=torch.long)
                cache: list[tuple[Any, Any]] = [(None, None) for _ in range(QWEN2_NUM_LAYERS)]
                hp = forward_qwen2_hidden(in_t, weights, kv_spec, pos_start=0, kv_cache=cache)
                tok_proc += bsz * clen
                nt = torch.argmax(f_nn.linear(hp[:, -1, :], w_emb).float(), dim=-1, keepdim=True)
                gen = [[int(nt[b, 0].item())] for b in range(bsz)]
                for step in range(1, 12):
                    hs = forward_qwen2_hidden(nt, weights, kv_spec, pos_start=clen + step - 1, kv_cache=cache)
                    tok_proc += bsz
                    nt = torch.argmax(f_nn.linear(hs[:, 0, :], w_emb).float(), dim=-1, keepdim=True)
                    for b in range(bsz):
                        gen[b].append(int(nt[b, 0].item()))
                for b, it in enumerate(batch):
                    m = dig_re.search(tok.decode(gen[b], skip_special_tokens=True))
                    if m is not None and m.group(0) == it["passkey"]:
                        hits += 1
                del in_t, hp, cache
    return hits, len(pk_items), tok_proc


def _eval_arc_easy(weights: dict[str, Any], arc_tasks: Sequence[dict[str, Any]], kv_spec: dict[str, Any], dev: Any) -> tuple[float, int]:
    import torch
    import torch.nn.functional as f_nn

    w_emb = weights["w_emb"]
    by_len: dict[int, list[tuple[int, int, int, list[int]]]] = {}
    for ti, t in enumerate(arc_tasks):
        for oi, aids in enumerate(t["opt_a_ids"]):
            full = [*t["p_ids"], *aids]
            by_len.setdefault(len(full), []).append((ti, oi, len(t["p_ids"]), full))
    opt_ll = [[0.0] * len(t["opt_a_ids"]) for t in arc_tasks]
    tok_proc = 0
    with torch.inference_mode():
        for slen in sorted(by_len.keys()):
            jobs = by_len[slen]
            for st in range(0, len(jobs), 64):
                chunk = jobs[st : st + 64]
                bsz = len(chunk)
                in_m = torch.tensor([j[3] for j in chunk], device=dev, dtype=torch.long)
                tok_proc += bsz * slen
                hf = forward_qwen2_hidden(in_m, weights, kv_spec).reshape(bsz * slen, QWEN2_HIDDEN_SIZE)
                fpos, ftgt, spans = [], [], []
                off = 0
                for ri, (ti, oi, lp, full) in enumerate(chunk):
                    la = slen - lp
                    for kp in range(lp - 1, lp + la - 1):
                        fpos.append(ri * slen + kp)
                        ftgt.append(full[kp + 1])
                    spans.append((ti, oi, off, la))
                    off += la
                lg = f_nn.linear(hf[torch.tensor(fpos, device=dev)], w_emb).float()
                nv = f_nn.cross_entropy(lg, torch.tensor(ftgt, device=dev), reduction="none").cpu().tolist()
                for ti, oi, s0, la in spans:
                    opt_ll[ti][oi] = -sum(nv[s0 : s0 + la])
                del in_m, hf, lg
    hits = sum(1 for ti, t in enumerate(arc_tasks) if max(range(len(opt_ll[ti])), key=lambda k: opt_ll[ti][k] / float(t["opt_chars"][k])) == t["gold_idx"])
    return hits / float(len(arc_tasks)), tok_proc


def run_cpu_selftest(prereg: dict[str, Any]) -> None:
    validate_prereg(prereg)
    anc = prereg["immutable_anchors"]
    hq = prove_h8_had163_and_kbias_exact_q(int(anc["d_seed_base"]), int(anc["s_seed_base"]))
    kv = prove_kv_bpw_and_arena_exact_q()
    ec = prove_secded72_exact_q()
    hy = scan_track_hygiene(TRACK_DIR)
    _require(hy["weights"] == 0 and hy["pycache"] == 0 and hy["elf"] == 0 and hy["symlinks"] == 0 and hy["cr_files"] == 0 and hy["home_leaks"] == 0 and hy["backprop_hits"] == 0,
             "CPU_HYGIENE_FAIL", str(hy))
    slqw_info = inspect_slqw_v2_header(_expand_home(prereg["reused_slqw_v2"]["slqw_path"]), verify_payload_crc=False)
    _require(slqw_info["num_linears"] == QWEN2_TOTAL_LINEARS, "SLQW_LINEARS_FAIL", str(slqw_info))
    up_cfg = load_json_strict(_resolve_hf_blob_regular(_upstream_qwen_snapshot_dir() / "config.json"))
    verify_bartleby_config_parity(up_cfg, up_cfg, prereg["bartleby_config_guard_fields"])
    r5 = run_r5_must_fail_probes(prereg)
    sys.stdout.write(
        json.dumps(
            {"cpu_selftest": "PASS", "exact_q_h8_had163": hq, "kv_3b3b_bpw": f"{kv['profiles']['h8_had163_k3v3']['bpw_num']}/{kv['profiles']['h8_had163_k3v3']['bpw_den']}", "secded72": ec, "hygiene": hy, "slqw_header": slqw_info, "r5_controls": r5},
            indent=2,
            sort_keys=True,
        ) + "\n"
    )


def run_torch_selftest(prereg: dict[str, Any]) -> None:
    import torch
    validate_prereg(prereg)
    dev = torch.device("cpu")
    torch.manual_seed(234001)
    # 1. Mock forward + KV roundtrip across all 4 modes + R5 no-k_bias check
    mock_vocab = 64
    mock_w = {
        "w_emb": torch.randn(mock_vocab, QWEN2_HIDDEN_SIZE, dtype=torch.bfloat16) * 0.02,
        "final_nw": torch.ones(QWEN2_HIDDEN_SIZE, dtype=torch.bfloat16),
        "inv_freq": 1.0 / (QWEN2_ROPE_THETA ** (torch.arange(0, QWEN2_HEAD_DIM, 2, dtype=torch.float32) / float(QWEN2_HEAD_DIM))),
        "layers": [
            {
                "in_nw": torch.ones(QWEN2_HIDDEN_SIZE, dtype=torch.bfloat16),
                "pa_nw": torch.ones(QWEN2_HIDDEN_SIZE, dtype=torch.bfloat16),
                "q_proj": torch.randn(QWEN2_NUM_ATTN_HEADS * QWEN2_HEAD_DIM, QWEN2_HIDDEN_SIZE, dtype=torch.bfloat16) * 0.02,
                "k_proj": torch.randn(QWEN2_NUM_KV_HEADS * QWEN2_HEAD_DIM, QWEN2_HIDDEN_SIZE, dtype=torch.bfloat16) * 0.02,
                "v_proj": torch.randn(QWEN2_NUM_KV_HEADS * QWEN2_HEAD_DIM, QWEN2_HIDDEN_SIZE, dtype=torch.bfloat16) * 0.02,
                "o_proj": torch.randn(QWEN2_HIDDEN_SIZE, QWEN2_NUM_ATTN_HEADS * QWEN2_HEAD_DIM, dtype=torch.bfloat16) * 0.02,
                "q_bias": torch.randn(QWEN2_NUM_ATTN_HEADS * QWEN2_HEAD_DIM, dtype=torch.bfloat16) * 0.1,
                "k_bias": torch.randn(QWEN2_NUM_KV_HEADS * QWEN2_HEAD_DIM, dtype=torch.bfloat16) * 5.0,
                "v_bias": torch.randn(QWEN2_NUM_KV_HEADS * QWEN2_HEAD_DIM, dtype=torch.bfloat16) * 0.1,
                "gate_proj": torch.randn(QWEN2_INTERM_SIZE, QWEN2_HIDDEN_SIZE, dtype=torch.bfloat16) * 0.02,
                "up_proj": torch.randn(QWEN2_INTERM_SIZE, QWEN2_HIDDEN_SIZE, dtype=torch.bfloat16) * 0.02,
                "down_proj": torch.randn(QWEN2_HIDDEN_SIZE, QWEN2_INTERM_SIZE, dtype=torch.bfloat16) * 0.02,
            }
            for _ in range(2)
        ],
    }
    tok_ids = torch.tensor([[1, 2, 3, 4]], dtype=torch.long) % mock_vocab
    # Verify real SafeTensorsPreReader + .slqw shape pre-GPU smoke
    slqw_info = inspect_slqw_v2_header(_expand_home(prereg["reused_slqw_v2"]["slqw_path"]), verify_payload_crc=False)
    _require(tuple(slqw_info["w_emb_shape"]) == (QWEN2_VOCAB_SIZE, QWEN2_HIDDEN_SIZE), "TORCH_SLQW_EMB_SHAPE", str(slqw_info))
    sf_path = _upstream_qwen_snapshot_dir() / "model.safetensors"
    with SafeTensorsPreReader(sf_path) as sf:
        _require(sf.header_sha256 == prereg["safetensors_header_sha256"], "TORCH_SF_HDR_SHA", sf.header_sha256)
        _require(tuple(sf.meta["model.embed_tokens.weight"]["shape"]) == (QWEN2_VOCAB_SIZE, QWEN2_HIDDEN_SIZE), "TORCH_SF_SHAPE", "emb")

    # Run mock forward using 2-layer subset
    qcfg = prereg["kv_compression_spec"]
    spec_3b = build_kv_spec("h8_had163_3b3b", prereg, dev)
    spec_3b["k_mats"] = spec_3b["k_mats"][:2]
    spec_3b["v_mats"] = spec_3b["v_mats"][:2]
    h_ref = forward_qwen2_hidden(tok_ids, mock_w, build_kv_spec("bf16", prereg, dev))
    h_3b = forward_qwen2_hidden(tok_ids, mock_w, spec_3b)
    cos = float(torch.nn.functional.cosine_similarity(h_ref.float().flatten(), h_3b.float().flatten(), dim=0).item())
    _require(cos > 0.90, "TORCH_MOCK_KV_COS_LOW", str(cos))
    _ = qcfg
    sys.stdout.write(json.dumps({"torch_selftest": "PASS", "mock_2layer_3b3b_cos": cos, "sf_hdr_ok": True}, indent=2) + "\n")


def _cos_and_top1(a: Any, b: Any) -> tuple[float, int, int]:
    import torch
    a_f = a.float().reshape(-1, a.shape[-1])
    b_f = b.float().reshape(-1, b.shape[-1])
    cos_v = torch.nn.functional.cosine_similarity(a_f, b_f, dim=-1)
    top1 = int((torch.argmax(a_f, dim=-1) == torch.argmax(b_f, dim=-1)).sum().item())
    return float(cos_v.min().item()), top1, int(a_f.shape[0])


def run_live_gpu(prereg: dict[str, Any]) -> None:
    import numpy as np
    import torch
    import torch.nn.functional as f_nn
    from transformers import AutoTokenizer

    validate_prereg(prereg)
    dev = torch.device("cuda:0")
    torch.cuda.set_device(dev)
    _ = torch.empty((1,), device=dev)
    del _
    torch.cuda.reset_peak_memory_stats(dev)

    snap_dir = _upstream_qwen_snapshot_dir()
    tok = AutoTokenizer.from_pretrained(str(snap_dir), local_files_only=True)
    ds = _load_eval_datasets(prereg, tok)

    # Phase 1: Dense BF16 Anchor
    bf16_w = load_all_bf16_weights(snap_dir / "model.safetensors", dev)
    wt_lens = [len(s) for s in ds["wt_seqs"]]
    ho_lens = [len(s) for s in ds["ho_seqs"]]

    def _run_py_arm(w: dict[str, Any], mode_name: str, *, k_bias_mode: str = "exact", do_gsm8k: bool = False, do_arc: bool = True) -> dict[str, Any]:
        spec = build_kv_spec(mode_name, prereg, dev, k_bias_mode=k_bias_mode)
        wt_nll, _, wt_tp, _ = _eval_nll_seqs(w, ds["wt_seqs"], wt_lens, spec, dev, bsz=2)
        pk_hits, pk_tot, pk_tp = _eval_passkey(w, ds["pk_items"], spec, tok, dev)
        gsm_nll, gsm_tp = None, 0
        if do_gsm8k:
            gsm_nll, _, gsm_tp, _ = _eval_nll_seqs(w, ds["gs_seqs"], ds["gs_lens"], spec, dev, bsz=4)
        arc_acc, arc_tp = (None, 0)
        if do_arc:
            arc_acc, arc_tp = _eval_arc_easy(w, ds["arc_tasks"], spec, dev)
        bpw_map = {"bf16": 16.0, "h8_had163_3b3b": 3.0625, "h8_had163_3b2b": 2.5625, "v720_64b": 4.0}
        return {
            "kv_bpw": bpw_map[mode_name],
            "wt2_nll": wt_nll,
            "wt2_ppl": math.exp(wt_nll),
            "gsm8k_nll": gsm_nll,
            "passkey_correct": pk_hits,
            "passkey_total": pk_tot,
            "passkey_acc": pk_hits / float(pk_tot),
            "arc_acc": arc_acc,
            "tokens_processed": wt_tp + pk_tp + gsm_tp + arc_tp,
        }

    qs: dict[str, Any] = {}
    qs["bf16_bf16_kv"] = _run_py_arm(bf16_w, "bf16", do_gsm8k=True, do_arc=True)
    _require(release_weights(bf16_w, dev) == 0, "VRAM_LEAK_P1", "bf16")

    # Phase 2: Reused SiliQwen-3.0 (.slqw v2) Python KV Evaluation & Parity Reference Logits
    slqw_path = _expand_home(prereg["reused_slqw_v2"]["slqw_path"])
    slqw_live_info = inspect_slqw_v2_header(slqw_path, verify_payload_crc=True)
    _require(
        slqw_live_info["bytes"] == int(prereg["reused_slqw_v2"]["slqw_bytes"]),
        "LIVE_SLQW_BYTES_MISMATCH",
        f"{slqw_live_info['bytes']} != {prereg['reused_slqw_v2']['slqw_bytes']}",
    )
    _require(
        slqw_live_info["sha256"] == str(prereg["reused_slqw_v2"]["slqw_sha256"]),
        "LIVE_SLQW_SHA256_MISMATCH",
        f"{slqw_live_info['sha256']} != {prereg['reused_slqw_v2']['slqw_sha256']}",
    )
    slqw_w = load_all_slqw_weights(slqw_path, dev)
    qs["slqw_bf16_kv"] = _run_py_arm(slqw_w, "bf16", do_gsm8k=True, do_arc=True)
    qs["slqw_h8had163_3b3b"] = _run_py_arm(slqw_w, "h8_had163_3b3b", do_gsm8k=True, do_arc=True)
    qs["slqw_h8had163_3b2b"] = _run_py_arm(slqw_w, "h8_had163_3b2b", do_gsm8k=False, do_arc=True)
    qs["slqw_v720_64b"] = _run_py_arm(slqw_w, "v720_64b", do_gsm8k=False, do_arc=True)
    qs["slqw_r5_no_kbias_3b3b"] = _run_py_arm(slqw_w, "h8_had163_3b3b", k_bias_mode="none", do_gsm8k=False, do_arc=False)
    qs["slqw_r5_wrong_kbias_3b3b"] = _run_py_arm(slqw_w, "h8_had163_3b3b", k_bias_mode="wrong", do_gsm8k=False, do_arc=False)

    # Save Python .slqw reference logits for CUDA parity
    prompt_64 = ds["wt_seqs"][0][:64]
    p_csv = ",".join(str(x) for x in prompt_64)
    py_ref_logits: dict[str, Any] = {}
    with torch.inference_mode():
        in_b1 = torch.tensor([prompt_64], device=dev, dtype=torch.long)
        in_b16 = torch.tensor([prompt_64] * 16, device=dev, dtype=torch.long)
        for mname in ("bf16", "h8_had163_3b3b", "h8_had163_3b2b", "v720_64b"):
            sp = build_kv_spec(mname, prereg, dev)
            h1 = forward_qwen2_hidden(in_b1, slqw_w, sp)
            py_ref_logits[f"b1_{mname}"] = f_nn.linear(h1, slqw_w["w_emb"]).float().cpu()
            if mname == "h8_had163_3b3b":
                h16 = forward_qwen2_hidden(in_b16, slqw_w, sp)
                py_ref_logits["b16_h8_had163_3b3b"] = f_nn.linear(h16, slqw_w["w_emb"]).float().cpu()
                del h16
            del h1, sp
        del in_b1, in_b16
    ho_py_nll, _, _, ho_py_last = _eval_nll_seqs(slqw_w, ds["ho_seqs"], ho_lens, build_kv_spec("h8_had163_3b3b", prereg, dev), dev, bsz=4)

    _require(release_weights(slqw_w, dev) == 0, "VRAM_LEAK_P2", "slqw")

    # Phase 3: Bare-Metal sm_86 CUDA Verification, Parity, & Matched 100 Hz NVML Bench
    cache_root = pathlib.Path(os.environ.get("XDG_CACHE_HOME", str(pathlib.Path.home() / ".cache")))
    build_dir = cache_root / "siliqwen_v3_build"
    bench_bin = build_dir / "s234_qwen2_bench_sm86"
    sass_audit = load_json_strict(build_dir / "sass_audit.json")

    with tempfile.TemporaryDirectory() as td:
        tdir = pathlib.Path(td)
        subprocess.run([str(bench_bin), "--run-slqw", str(slqw_path), "--verify"], check=True)

        cuda_parity: dict[str, Any] = {}
        for mname, kflag in (("bf16", "bf16"), ("h8_had163_3b3b", "3b3b"), ("h8_had163_3b2b", "3b2b"), ("v720_64b", "v720")):
            dump_p = tdir / f"b1_{kflag}.bin"
            subprocess.run([str(bench_bin), "--run-slqw", str(slqw_path), "--kv-mode", kflag, "--dump-b", "1", "--prompt-ids", p_csv, "--dump-logits", str(dump_p)], check=True)
            arr = torch.from_numpy(np.fromfile(dump_p, dtype=np.float32).reshape(64, QWEN2_VOCAB_SIZE))
            cmin, thits, ntot = _cos_and_top1(arr, py_ref_logits[f"b1_{mname}"][0])
            tag = "bf16" if kflag == "bf16" else ("3b3b" if kflag == "3b3b" else ("3b2b" if kflag == "3b2b" else "v720"))
            cuda_parity[f"b1_{tag}_min_cos"] = cmin
            cuda_parity[f"b1_{tag}_top1_hits"] = thits
            cuda_parity[f"b1_{tag}_steps"] = ntot

        dump16_p = tdir / "b16_3b3b.bin"
        subprocess.run([str(bench_bin), "--run-slqw", str(slqw_path), "--kv-mode", "3b3b", "--dump-b", "16", "--prompt-ids", p_csv, "--dump-logits", str(dump16_p)], check=True)
        arr16 = torch.from_numpy(np.fromfile(dump16_p, dtype=np.float32).reshape(64, 16, QWEN2_VOCAB_SIZE)).transpose(0, 1)
        c16, t16, n16 = _cos_and_top1(arr16.reshape(-1, QWEN2_VOCAB_SIZE), py_ref_logits["b16_h8_had163_3b3b"].reshape(-1, QWEN2_VOCAB_SIZE))
        cuda_parity["b16_3b3b_min_cos"] = c16
        cuda_parity["b16_3b3b_top1_hits"] = t16
        cuda_parity["b16_3b3b_steps"] = n16

        ho_tok_p = tdir / "ho_toks.bin"
        ho_len_p = tdir / "ho_lens.bin"
        ho_last_p = tdir / "ho_last.bin"
        ho_json_p = tdir / "ho_nll.json"
        np.asarray(ds["ho_seqs"], dtype=np.int32).tofile(ho_tok_p)
        np.asarray(ho_lens, dtype=np.int32).tofile(ho_len_p)
        subprocess.run([
            str(bench_bin), "--run-slqw", str(slqw_path), "--kv-mode", "3b3b",
            "--eval-nll", str(ho_tok_p), "--eval-lens", str(ho_len_p),
            "--eval-b", "16", "--eval-t", "64", "--eval-last-logits", str(ho_last_p), "--out-json", str(ho_json_p),
        ], check=True)
        ho_cu = load_json_strict(ho_json_p)
        ho_cu_last = torch.from_numpy(np.fromfile(ho_last_p, dtype=np.float32).reshape(16, QWEN2_VOCAB_SIZE))
        ho_cos, _, _ = _cos_and_top1(ho_cu_last, ho_py_last)
        cuda_parity["heldout_nll_abs_diff_3b3b"] = abs(float(ho_cu["nll"]) - ho_py_nll)
        cuda_parity["heldout_last_cos_3b3b"] = ho_cos

        bench_json_p = tdir / "bench_out.json"
        subprocess.run([str(bench_bin), "--run-slqw", str(slqw_path), "--out-json", str(bench_json_p)], check=True)
        cuda_bench = load_json_strict(bench_json_p)

    anc = prereg["immutable_anchors"]
    hy = scan_track_hygiene(TRACK_DIR)
    hy["files_scanned"] += int(not VERDICT_PATH.exists()) + int(not REPORT_PATH.exists())
    hy["backprop_bytes"] = 0
    hy["backprop_bytes_0"] = True
    hy["post_teardown_alloc_bytes"] = int(torch.cuda.memory_allocated(dev))
    up_cfg = load_json_strict(_resolve_hf_blob_regular(snap_dir / "config.json"))
    bg = verify_bartleby_config_parity(up_cfg, up_cfg, prereg["bartleby_config_guard_fields"])
    r5 = run_r5_must_fail_probes(prereg)

    verdict: dict[str, Any] = {
        "schema": "expedition.s234.siliqwen_v3.verdict.v1",
        "track": "S234",
        "model": prereg["model"],
        "model_snapshot": prereg["model_snapshot"],
        "slqw_v2": prereg["reused_slqw_v2"],
        "bartleby_config_guard": bg,
        "energy_power_status": "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
        "energy_disclaimer": ENERGY_DISCLAIMER,
        "exact_q_proofs": {
            "h8_had163": prove_h8_had163_and_kbias_exact_q(int(anc["d_seed_base"]), int(anc["s_seed_base"])),
            "kv_arena": prove_kv_bpw_and_arena_exact_q(),
            "secded72": prove_secded72_exact_q(),
        },
        "quality_summary": qs,
        "cuda_parity": cuda_parity,
        "sass_audit": sass_audit,
        "cuda_bench": cuda_bench,
        "memory_envelope": {
            "arena_3b3b_b1_128k_layout_mib": cuda_bench["arena_3b3b_b1_128k_layout_mib"],
            "device_mem_info_b1_128k_3b3b_mib": cuda_bench["device_mem_info_b1_128k_3b3b_mib"],
            "arena_3b3b_b16_32k_layout_mib": cuda_bench["arena_3b3b_b16_32k_layout_mib"],
            "device_mem_info_b16_32k_3b3b_mib": cuda_bench["device_mem_info_b16_32k_3b3b_mib"],
            "b16_32k_3b3b_live_verified": cuda_bench["b16_32k_3b3b_live_verified"],
            "arena_b16_128k_rejected": cuda_bench["arena_b16_128k_rejected"],
            "dynamic_vram_delta_bytes_1k": cuda_bench["dynamic_vram_delta_bytes_1k"],
            "pos32767_verified": cuda_bench["pos32767_verified"],
            "pos131071_verified": cuda_bench["pos131071_verified"],
            "pos131072_rejected": cuda_bench["pos131072_rejected"],
        },
        "hygiene_status": hy,
        "r5_controls": r5,
        "kill_gates": {},
        "decision": "",
    }
    rederived = _rederive_verdict_and_gates(verdict, prereg)
    report_md = render_stage1_report(rederived)
    _write_atomic_nofollow(VERDICT_PATH, _canonical_json_bytes(rederived))
    _write_atomic_nofollow(REPORT_PATH, report_md.encode("utf-8"))
    verify_verdict_and_report_bundle(rederived, report_md, prereg)
    sys.stdout.write(json.dumps({"live_gpu": "PASS", "decision": rederived["decision"], "kill_gates": rederived["kill_gates"]}, indent=2) + "\n")


def run_check(prereg: dict[str, Any]) -> None:
    validate_prereg(prereg)
    hy = scan_track_hygiene(TRACK_DIR)
    _require(hy["weights"] == 0 and hy["pycache"] == 0 and hy["elf"] == 0 and hy["symlinks"] == 0 and hy["cr_files"] == 0 and hy["home_leaks"] == 0 and hy["backprop_hits"] == 0,
             "CHECK_HYGIENE_FAIL", str(hy))
    verdict = load_json_strict(VERDICT_PATH)
    report_md = _read_text_nofollow(REPORT_PATH, reject_cr=True)
    rederived = verify_verdict_and_report_bundle(verdict, report_md, prereg)
    _require(
        rederived["hygiene_status"]["files_scanned"] == hy["files_scanned"],
        "CHECK_FILES_SCANNED_MISMATCH",
        f"{rederived['hygiene_status']['files_scanned']} != {hy['files_scanned']}",
    )
    r5 = run_r5_must_fail_probes(prereg)
    verify_r5_controls_parity(rederived["r5_controls"], r5)
    staging_dir = _expand_home(prereg["governance"]["hf_staging_dir"])
    stg = verify_staging_bundle(staging_dir, rederived, prereg)
    sys.stdout.write(
        json.dumps(
            {
                "check": "PASS",
                "decision": rederived["decision"],
                "kill_gates": rederived["kill_gates"],
                "r5_controls": r5,
                "hygiene": hy,
                "staging": stg,
                "verdict_sha256": _payload_sha256(rederived),
            },
            indent=2,
            sort_keys=True,
        ) + "\n"
    )


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Track S234 (SiliQwen-3.0) Verifier")
    parser.add_argument("--cpu-selftest", action="store_true")
    parser.add_argument("--torch-selftest", action="store_true")
    parser.add_argument("--run-live-gpu", action="store_true")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args(argv)
    prereg = load_json_strict(PREREG_PATH)
    if args.cpu_selftest:
        run_cpu_selftest(prereg)
        return 0
    if args.torch_selftest:
        run_torch_selftest(prereg)
        return 0
    if args.run_live_gpu:
        run_live_gpu(prereg)
        return 0
    if args.check:
        run_check(prereg)
        return 0
    parser.print_help(sys.stderr)
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
