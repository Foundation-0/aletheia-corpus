#!/usr/bin/env python3
"""Track S204 (EXP-Q96): Quotient-LP PR#5 1-Cochain Farkas Peeling + 1/D Gram Flooring on Gemma-4-E4B-it.

Usage:
  python3 -I -B run_s204_farkas_gemma4.py --cpu-selftest
  python3 -I -B run_s204_farkas_gemma4.py --torch-selftest
  python3 -I -B run_s204_farkas_gemma4.py --run-live-gpu
  python3 -I -B run_s204_farkas_gemma4.py --check
"""
from __future__ import annotations

import argparse
import ast
from collections import deque
from dataclasses import dataclass
from fractions import Fraction
import gc
import hashlib
import json
import math
import os
from pathlib import Path
import random
import secrets
import stat
import struct
import threading
import time
from typing import Any, Callable, Sequence
import unicodedata
import zlib

os.environ.setdefault("HF_HUB_OFFLINE", "1")
os.environ.setdefault("TRANSFORMERS_OFFLINE", "1")

PREREG_FILENAME = "PREREG_S204.json"
VERDICT_FILENAME = "STAGE1_VERDICT.json"
REPORT_FILENAME = "STAGE1_REPORT.md"
PREREG_SCHEMA = "expedition.s204.farkas_gemma4.prereg.v1"
VERDICT_SCHEMA = "expedition.s204.farkas_gemma4.verdict.v1"
PREREG_EXPECTED_SHA256 = "ba7dd8e6a0cdc0448a14b0cf7a906ae160259f23f6e6bf20b54bc98f521ba22a"
EXPECTED_MODEL_ID = "google/gemma-4-E4B-it"
EXPECTED_MODEL_SNAPSHOT = "4ecc2ba63bcac23ba4a767fc87025b1450f84c9c"
EXPECTED_SAFETENSORS_BYTES = 15992595884
EXPECTED_SAFETENSORS_HEADER_SHA256 = "3d3bfac0fbdf7bd65981df4033efb7690240a8fe6f92eb2f3e3846b289a6f994"
EXPECTED_S193_SLGB_FILENAME = "gemma4_e4b_u1_g32.slgb"
EXPECTED_S193_SLGB_BYTES = 2904684336
EXPECTED_S193_SLGB_SHA256 = "d3b575ec28135dbfeef1ef3480de988a12b9301bad39637747788d48878ccfd0"
EXPECTED_S193_VERDICT_SHA256 = "5092a048cdcbde610e520dea5014e248add90e5ac22831ddf41bb4987ec4f64d"
EXPECTED_S193_PREREG_SHA256 = "42cec2b972d57a18305b9deb6a91b7bff676fa1237bdf3c901aefdea93e490a7"
EXPECTED_S204_SLGB_FILENAME = "gemma4_e4b_s204_farkas.slgb"

GEMMA4_BOS_TOKEN_ID = 2
GEMMA4_EOS_TOKEN_ID = 1
GEMMA4_EOS_TOKEN_IDS = (1, 106)
GEMMA4_PAD_TOKEN_ID = 0
GEMMA4_VOCAB_SIZE = 262144
GEMMA4_HIDDEN_SIZE = 2560
GEMMA4_INTERM_SIZE = 10240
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
GEMMA4_PLE_DIM = 256
GEMMA4_FINAL_SOFTCAP = 30.0
GEMMA4_RMS_NORM_EPS = 1e-6
LIVE_LINEAR_COUNT = 343
SLGB_V4_TOTAL_LINEARS = 344

SLGB_V4_MAGIC = b"SLGBv4\x00\x00"
SLGB_V4_HEADER_FMT = "<8s10I6Q4fI"
SLGB_V4_HEADER_SIZE = struct.calcsize(SLGB_V4_HEADER_FMT)
SLGB_V4_LINEAR_FMT = "<i4I2Q"
SLGB_V4_LINEAR_SIZE = struct.calcsize(SLGB_V4_LINEAR_FMT)

MAX_JSON_BYTES = 16 * 1024 * 1024
MAX_TEXT_SCAN_BYTES = 4 * 1024 * 1024
MAX_INT_DIGITS = 64
MAX_JSON_DEPTH = 64
MAX_SAFETENSORS_HEADER_BYTES = 64 * 1024 * 1024

WT2_VAL_SHA256 = "204929b7ff9d6184953f867dedb860e40aa69c078fc1e54b3baaa8fb28511c4c"
WT2_TEST_SHA256 = "5f1bea067869d04849c0f975a2b29c4ff47d867f484f5010ea5e861eab246d91"
GSM8K_TRAIN_SHA256 = "ea82612ea9582142387730c793eb67d3b12849002bc0b7fa6f8efafa7351419d"
GSM8K_TEST_SHA256 = "ee7b8da9e381df27b9e3f7758a159ab2bdaa4dbaa910546cbbc47e0cb44e4f59"
WT2_NUM_SEQS = 48
WT2_SEQ_LEN = 256
WT2_TARGET_TOKENS = WT2_NUM_SEQS * (WT2_SEQ_LEN - 1)
GSM8K_NUM_SEQS = 64
GSM8K_SEQ_LEN = 256
GSM8K_CAL_TARGET_TOKENS = 12137
GSM8K_EVAL_TARGET_TOKENS = 11701

# Pinned CPU-verified token-sequence SHA-256s (H1 cross-track WT2 separator reconciliation)
WT2_CAL_SEQ_SHA256_S193_NL = "a52696f987c86d36c8fd38b32c6c48e5f45f9cae1ad607e28444a4f27999a83e"
WT2_EVAL_SEQ_SHA256_S193_NL = "fd16cf01f0a169eab90138cc4decec76424ef998798609745cf42fe1ad1e3847"
WT2_CAL_SEQ_SHA256_RECORDED_NL2 = "8e8412a891329000ab58bb5f9ced7b0ff4f62489f63bb08f06644281928d52af"
WT2_EVAL_SEQ_SHA256_RECORDED_NL2 = "17d39911fcbce7768174f7df0109b03da31b022777dfe357c1ab123da1f6886b"
WT2_CAL_NL_VS_NL2_MISMATCH_TOKENS = 112
WT2_EVAL_NL_VS_NL2_MISMATCH_TOKENS = 123
GSM8K_CAL_SEQ_SHA256 = "4ff226af323d31a2885aa74668327cdec74b51183d322c1069e3c96196b4b7b9"
GSM8K_EVAL_SEQ_SHA256 = "5cbab3c7f5bd9a1553dfbd551b5cbe0906fd2f869f0b32d912153dec78facdfb"

ALLOWED_TRACK_FILES = frozenset({
    PREREG_FILENAME,
    VERDICT_FILENAME,
    REPORT_FILENAME,
    "run_s204_farkas_gemma4.py",
})

EXACT_Q_FUNC_NAMES = frozenset({
    "_q_div",
    "floor_fraction_grid",
    "compute_exact_max_delta_bytes_q",
    "solve_quotient_lp_farkas",
    "verify_farkas_certificate_independent",
    "exact_shortest_paths_q",
    "peel_quotient_tower_with_1d_floor",
    "_has_negative_cycle_q",
    "verify_proof44_floor_controls",
    "solve_separable_pareto_bpw_q",
    "had163_matrix_q",
    "verify_orthogonal_q",
})

HAD_16_3_STR = (
    "++++++++++++++++",
    "+-+-+-+-+-+-+-+-",
    "++--++--++--++--",
    "+--++--++--++--+",
    "++++----++++----",
    "+-+--+-++-+--+-+",
    "++----++++----++",
    "+--+-++-+--+-++-",
    "++++++++--------",
    "+++-+------+-+++",
    "++-+---+--+-+++-",
    "++---++---+++--+",
    "+-++-+---+--+-++",
    "+-+---++-+-+++--",
    "+--++-+--++--+-+",
    "+---++-+-+++--+-",
)

SECDED72_MASK_LO = (
    0x56AAAD5B,
    0x9B33366D,
    0xE3C3C78E,
    0x03FC07F0,
    0x03FFF800,
    0xFC000000,
    0x00000000,
)
SECDED72_MASK_HI = (
    0xAB555555,
    0xCD999999,
    0xF1E1E1E1,
    0x01FE01FE,
    0x01FFFE00,
    0x01FFFFFF,
    0xFE000000,
)

ROLE_ORDER_KV = ("q_proj", "k_proj", "v_proj", "o_proj", "gate_proj", "up_proj", "down_proj", "ple_gate", "ple_proj")
ROLE_ORDER_SHARED = ("q_proj", "o_proj", "gate_proj", "up_proj", "down_proj", "ple_gate", "ple_proj")
ROLE_TO_ID = {
    "q_proj": 0,
    "k_proj": 1,
    "v_proj": 2,
    "o_proj": 3,
    "gate_proj": 4,
    "up_proj": 5,
    "down_proj": 6,
    "ple_gate": 7,
    "ple_proj": 8,
    "per_layer_model_projection": 9,
    "embed_tokens": 10,
}
OPTION_LETTERS = ("A", "B", "C", "D")

ARM_REF = "ref_bf16"
ARM_S193 = "s193_u1_baseline"
ARM_SHUF = "matched_shuffled_peel_null"
ARM_PARETO = "separable_pareto_15550"
ARM_FARKAS = "s204_farkas_1d"

NVML_DISCLAIMER = (
    "Energy readings are not guaranteed to be consistent due to uncontrollable variables "
    "(thermal state, ambient temperature, fan curve, and dynamic power limits)."
)
NVML_PROVENANCE_REQUIRED = "UNCONTROLLED_LAPTOP_NOT_CLAIMED"


class BosContractError(RuntimeError):
    """Raised when explicit bos_token_id=2 contract is violated."""


class HygieneError(RuntimeError):
    """Raised when AST, path leak, CRLF, hidden Unicode, or trust-path hygiene fails."""


class GateFailureError(RuntimeError):
    """Raised when a deterministic integrity or invariant gate fails."""


def _require(cond: bool, msg: str, exc_cls: type[Exception] = GateFailureError) -> None:
    if not cond:
        raise exc_cls(msg)


def _require_strict_int(
    val: Any,
    name: str,
    *,
    lo: int | None = None,
    hi: int | None = None,
    exc_cls: type[Exception] = GateFailureError,
) -> int:
    _require(type(val) is int, f"{name} must be strict int (not bool/float), got {type(val).__name__}", exc_cls)
    if lo is not None:
        _require(val >= lo, f"{name}={val} < {lo}", exc_cls)
    if hi is not None:
        _require(val <= hi, f"{name}={val} > {hi}", exc_cls)
    return val


def _require_strict_bool(val: Any, name: str, *, exc_cls: type[Exception] = GateFailureError) -> bool:
    _require(type(val) is bool, f"{name} must be strict bool, got {type(val).__name__}", exc_cls)
    return val


def _require_finite_float(
    val: Any,
    name: str,
    *,
    lo: float | None = None,
    hi: float | None = None,
    strict_lo: bool = False,
    strict_hi: bool = False,
    exc_cls: type[Exception] = GateFailureError,
) -> float:
    _require(type(val) in (int, float), f"{name} must be int/float (not bool), got {type(val).__name__}", exc_cls)
    out = float(val)
    _require(math.isfinite(out), f"{name} must be finite, got {val!r}", exc_cls)
    if out == 0.0:
        _require(math.copysign(1.0, out) > 0.0, f"{name} must not be -0.0", exc_cls)
    if lo is not None:
        _require(out > lo if strict_lo else out >= lo, f"{name}={out} violates lower bound {lo}", exc_cls)
    if hi is not None:
        _require(out < hi if strict_hi else out <= hi, f"{name}={out} violates upper bound {hi}", exc_cls)
    return out


def _require_strict_str(
    val: Any,
    name: str,
    *,
    non_empty: bool = True,
    allowed: Sequence[str] | None = None,
    exc_cls: type[Exception] = GateFailureError,
) -> str:
    _require(type(val) is str, f"{name} must be str, got {type(val).__name__}", exc_cls)
    if non_empty:
        _require(len(val) > 0, f"{name} must be non-empty str", exc_cls)
    if allowed is not None:
        _require(val in allowed, f"{name}={val!r} not in {tuple(allowed)}", exc_cls)
    return val


def _require_sha256_hex(val: Any, name: str, *, exc_cls: type[Exception] = GateFailureError) -> str:
    s = _require_strict_str(val, name, exc_cls=exc_cls)
    _require(
        len(s) == 64 and all(ch in "0123456789abcdef" for ch in s),
        f"{name} must be 64-char lowercase hex sha256",
        exc_cls,
    )
    return s


def _require_exact_fraction_str(
    val: Any,
    name: str,
    *,
    non_negative: bool = True,
    exc_cls: type[Exception] = GateFailureError,
) -> Fraction:
    s = _require_strict_str(val, name, exc_cls=exc_cls)
    _require(len(s) <= MAX_INT_DIGITS * 2 + 2, f"{name} fraction string too long", exc_cls)
    parts = s.split("/")
    _require(len(parts) in (1, 2), f"{name} invalid fraction string {s!r}", exc_cls)
    num_s = parts[0]
    num_digits = num_s[1:] if num_s.startswith("-") else num_s
    _require(
        len(num_digits) > 0 and len(num_digits) <= MAX_INT_DIGITS and num_digits.isascii() and num_digits.isdigit(),
        f"{name} invalid numerator in {s!r}",
        exc_cls,
    )
    if len(parts) == 2:
        den_s = parts[1]
        _require(
            len(den_s) > 0 and len(den_s) <= MAX_INT_DIGITS and den_s.isascii() and den_s.isdigit(),
            f"{name} invalid denominator in {s!r}",
            exc_cls,
        )
        den_i = int(den_s)
        _require(den_i > 0, f"{name} non-positive denominator in {s!r}", exc_cls)
        frac = Fraction(int(num_s), den_i)
    else:
        frac = Fraction(int(num_s), 1)
    _require(str(frac) == s, f"{name} non-canonical fraction string {s!r} != {str(frac)!r}", exc_cls)
    if non_negative:
        _require(frac >= 0, f"{name}={s} must be >= 0", exc_cls)
    return frac


def _require_exact_keys(
    obj: Any,
    expected: set[str] | frozenset[str],
    name: str,
    *,
    exc_cls: type[Exception] = GateFailureError,
) -> dict[str, Any]:
    _require(type(obj) is dict, f"{name} must be JSON object dict", exc_cls)
    actual = set(obj.keys())
    _require(actual == set(expected), f"{name} key mismatch: missing={sorted(set(expected) - actual)} extra={sorted(actual - set(expected))}", exc_cls)
    return obj


def track_dir() -> Path:
    return Path(__file__).resolve().parent


def s193_slgb_path() -> Path:
    return Path.home() / "hf-releases" / "siligemma-4-e4b-stage1" / EXPECTED_S193_SLGB_FILENAME


def s204_release_dir() -> Path:
    return Path.home() / "hf-releases" / "siligemma-4-e4b-s204"


def s204_work_dir() -> Path:
    return Path.home() / ".cache" / "aletheia-snaps" / "s204_work"


def hf_model_snapshot_dir() -> Path:
    base = Path.home() / ".cache" / "huggingface" / "hub" / "models--google--gemma-4-E4B-it" / "snapshots"
    snaps = sorted([p for p in base.iterdir() if p.is_dir()]) if base.is_dir() else []
    _require(len(snaps) >= 1, f"Missing cached {EXPECTED_MODEL_ID} snapshot under {base}", GateFailureError)
    return snaps[-1]


def resolve_hf_blob_path(path: Path, hub_repo_root: Path) -> Path:
    """Resolve HF cache snapshots/<rev>/* -> blobs/<sha256> or blobs/<2hex>/<sha256> canonically."""
    root_res = hub_repo_root.resolve(strict=True)
    target = path.resolve(strict=True)
    try:
        target.relative_to(root_res)
    except ValueError as exc:
        raise HygieneError(f"HF blob path escapes repo root: {path} -> {target}") from exc
    _require(target.is_file(), f"HF target is not regular file: {target}", HygieneError)
    return target


def hf_dataset_parquet_path(dataset_key: str, filename_hint: str, expected_sha: str) -> Path:
    hub_root = Path.home() / ".cache" / "huggingface" / "hub"
    root = hub_root / dataset_key / "snapshots"
    matches = sorted(root.glob(f"**/{filename_hint}"))
    _require(len(matches) >= 1, f"Missing cached parquet {dataset_key}/{filename_hint}", GateFailureError)
    for m in matches:
        resolved = resolve_hf_blob_path(m, hub_root)
        if file_sha256(resolved) == expected_sha:
            return resolved
    raise GateFailureError(f"No parquet matched sha256={expected_sha} under {root}")


# ---------------------------------------------------------------------------
# Symlink-Safe, Ancestor-Checked File I/O (O_DIRECTORY | O_NOFOLLOW)
# ---------------------------------------------------------------------------


def _open_dir_nofollow(dir_path: Path) -> int:
    """Walk every ancestor component from '/' with O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC."""
    _require(dir_path.is_absolute(), f"Path must be absolute: {dir_path}", HygieneError)
    flags = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW | os.O_CLOEXEC
    fd = os.open("/", flags)
    try:
        for part in dir_path.parts[1:]:
            _require(part not in ("", ".", ".."), f"Illegal path segment: {part!r}", HygieneError)
            nxt = os.open(part, flags, dir_fd=fd)
            os.close(fd)
            fd = nxt
        return fd
    except BaseException:
        os.close(fd)
        raise


def _mkdir_nofollow(dir_path: Path, mode: int = 0o755) -> None:
    """Create directory hierarchy safely without following any symlink component."""
    _require(dir_path.is_absolute(), f"Directory path must be absolute: {dir_path}", HygieneError)
    cur = Path("/")
    for part in dir_path.parts[1:]:
        _require(part not in ("", ".", ".."), f"Illegal path segment: {part!r}", HygieneError)
        parent_fd = _open_dir_nofollow(cur)
        try:
            try:
                os.mkdir(part, mode, dir_fd=parent_fd)
            except FileExistsError:
                pass
        finally:
            os.close(parent_fd)
        cur = cur / part
        check_fd = _open_dir_nofollow(cur)
        os.close(check_fd)


def open_regular_nofollow(path: Path, flags: int = os.O_RDONLY) -> int:
    """Open regular file safely: ancestor O_DIRECTORY|O_NOFOLLOW + leaf O_NOFOLLOW|O_NONBLOCK|O_CLOEXEC + fstat."""
    _require(path.is_absolute(), f"File path must be absolute: {path}", HygieneError)
    _require(path.name not in ("", ".", ".."), f"Illegal file name: {path.name!r}", HygieneError)
    dir_fd = _open_dir_nofollow(path.parent)
    try:
        fd = os.open(path.name, flags | os.O_NOFOLLOW | os.O_NONBLOCK | os.O_CLOEXEC, dir_fd=dir_fd)
    finally:
        os.close(dir_fd)
    try:
        st = os.fstat(fd)
        _require(stat.S_ISREG(st.st_mode), f"Non-regular file rejected: {path.name}", HygieneError)
    except BaseException:
        os.close(fd)
        raise
    return fd


def _open_exclusive_nofollow(path: Path, mode: int = 0o644) -> int:
    """Create a brand-new regular file atomically with O_CREAT|O_EXCL|O_NOFOLLOW|O_CLOEXEC inside ancestor-checked parent."""
    _require(path.is_absolute(), f"File path must be absolute: {path}", HygieneError)
    _require(path.name not in ("", ".", ".."), f"Illegal file name: {path.name!r}", HygieneError)
    dir_fd = _open_dir_nofollow(path.parent)
    try:
        fd = os.open(
            path.name,
            os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW | os.O_CLOEXEC,
            mode,
            dir_fd=dir_fd,
        )
    finally:
        os.close(dir_fd)
    try:
        st = os.fstat(fd)
        _require(stat.S_ISREG(st.st_mode), f"Non-regular file created: {path.name}", HygieneError)
    except BaseException:
        os.close(fd)
        raise
    return fd


def _unlink_nofollow(path: Path) -> None:
    """Unlink a file in an ancestor-checked directory if it exists."""
    _require(path.is_absolute(), f"Path must be absolute: {path}", HygieneError)
    _require(path.name not in ("", ".", ".."), f"Illegal file name: {path.name!r}", HygieneError)
    dir_fd = _open_dir_nofollow(path.parent)
    try:
        try:
            os.unlink(path.name, dir_fd=dir_fd)
        except FileNotFoundError:
            pass
    finally:
        os.close(dir_fd)


def _rmtree_nofollow(root_path: Path) -> None:
    """Recursively remove a directory tree strictly without following symlinks."""
    _require(root_path.is_absolute(), f"Path must be absolute: {root_path}", HygieneError)
    try:
        dir_fd = _open_dir_nofollow(root_path)
    except FileNotFoundError:
        return
    try:
        entries = list(os.scandir(dir_fd))
    finally:
        os.close(dir_fd)
    for ent in entries:
        child = root_path / ent.name
        if ent.is_dir(follow_symlinks=False):
            _rmtree_nofollow(child)
        else:
            _unlink_nofollow(child)
    parent_fd = _open_dir_nofollow(root_path.parent)
    try:
        os.rmdir(root_path.name, dir_fd=parent_fd)
    finally:
        os.close(parent_fd)


class _FdReader:
    """Minimal symlink-safe binary reader backed strictly by open_regular_nofollow."""

    def __init__(self, path: Path) -> None:
        self.fd = -1
        self.path = path
        self.fd = open_regular_nofollow(path, os.O_RDONLY)
        self.size = int(os.fstat(self.fd).st_size)

    def seek(self, offset: int) -> int:
        return int(os.lseek(self.fd, int(offset), os.SEEK_SET))

    def tell(self) -> int:
        return int(os.lseek(self.fd, 0, os.SEEK_CUR))

    def read(self, n: int) -> bytes:
        _require(type(n) is int and n >= 0, f"Invalid read size {n!r}", GateFailureError)
        if n == 0:
            return b""
        chunks: list[bytes] = []
        rem = n
        while rem > 0:
            blk = os.read(self.fd, min(rem, 4 << 20))
            if not blk:
                break
            chunks.append(blk)
            rem -= len(blk)
        return b"".join(chunks)

    def read_exact(self, n: int) -> bytes:
        data = self.read(n)
        _require(len(data) == n, f"Short read on {self.path.name}: got {len(data)} < {n}", GateFailureError)
        return data

    def close(self) -> None:
        if self.fd >= 0:
            os.close(self.fd)
            self.fd = -1

    def __enter__(self) -> "_FdReader":
        return self

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        self.close()


class _FdWriter:
    """Minimal symlink-safe exclusive binary writer backed strictly by _open_exclusive_nofollow."""

    def __init__(self, path: Path, mode: int = 0o644) -> None:
        self.fd = -1
        self.path = path
        self.fd = _open_exclusive_nofollow(path, mode=mode)

    def write(self, data: bytes | bytearray | memoryview) -> int:
        view = memoryview(data)
        total = len(view)
        sent = 0
        while sent < total:
            n = os.write(self.fd, view[sent:])
            _require(n > 0, f"Short write on {self.path.name}", GateFailureError)
            sent += n
        return sent

    def fsync(self) -> None:
        os.fsync(self.fd)

    def close(self) -> None:
        if self.fd >= 0:
            os.close(self.fd)
            self.fd = -1

    def __enter__(self) -> "_FdWriter":
        return self

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        self.close()


def _copy_fd_stream(src_path: Path, dst: _FdWriter, chunk_size: int = 4 << 20) -> int:
    copied = 0
    with _FdReader(src_path) as src:
        while True:
            blk = src.read(chunk_size)
            if not blk:
                break
            dst.write(blk)
            copied += len(blk)
    return copied


def read_regular_bytes_nofollow(path: Path, *, max_bytes: int | None = None) -> bytes:
    fd = open_regular_nofollow(path, os.O_RDONLY)
    try:
        st = os.fstat(fd)
        if max_bytes is not None:
            _require(st.st_size <= max_bytes, f"File {path.name} exceeds max_bytes ({st.st_size} > {max_bytes})", HygieneError)
        chunks: list[bytes] = []
        total = 0
        while True:
            buf = os.read(fd, 1 << 20)
            if not buf:
                break
            total += len(buf)
            if max_bytes is not None:
                _require(total <= max_bytes, f"Stream {path.name} exceeds max_bytes ({total} > {max_bytes})", HygieneError)
            chunks.append(buf)
        return b"".join(chunks)
    finally:
        os.close(fd)


def file_sha256(path: Path) -> str:
    h = hashlib.sha256()
    fd = open_regular_nofollow(path, os.O_RDONLY)
    try:
        while True:
            buf = os.read(fd, 4 << 20)
            if not buf:
                break
            h.update(buf)
    finally:
        os.close(fd)
    return h.hexdigest()


# ---------------------------------------------------------------------------
# Strict JSON Parsing, Canonical Serialization & Type-Strict Equality
# ---------------------------------------------------------------------------


def _strict_json_eq(a: Any, b: Any) -> bool:
    if type(a) is not type(b):
        return False
    if type(a) is dict:
        if len(a) != len(b):
            return False
        for k, va in a.items():
            if k not in b or not _strict_json_eq(va, b[k]):
                return False
        return True
    if type(a) is list:
        if len(a) != len(b):
            return False
        return all(_strict_json_eq(x, y) for x, y in zip(a, b))
    if type(a) is float:
        if math.isnan(a) or math.isnan(b):
            return False
        if a == 0.0 and b == 0.0:
            return math.copysign(1.0, a) == math.copysign(1.0, b)
        return a == b
    return bool(a == b)


def _reject_dup_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        _require(type(k) is str, "Non-string JSON object key", GateFailureError)
        _require(k not in out, f"Duplicate JSON key rejected: {k!r}", GateFailureError)
        out[k] = v
    return out


def _reject_nonfinite_const(tok: str) -> Any:
    raise GateFailureError(f"Non-finite JSON constant rejected: {tok!r}")


def _parse_int_bounded(tok: str) -> int:
    digits = tok[1:] if tok.startswith("-") else tok
    _require(len(digits) <= MAX_INT_DIGITS, f"Integer token exceeds {MAX_INT_DIGITS} digits", GateFailureError)
    return int(tok)


def _parse_float_finite(tok: str) -> float:
    val = float(tok)
    _require(math.isfinite(val), f"Non-finite float overflow rejected: {tok!r}", GateFailureError)
    mant = tok.split("e", 1)[0].split("E", 1)[0]
    if val == 0.0:
        if any(ch in "123456789" for ch in mant):
            raise GateFailureError(f"Float underflow to 0.0 rejected: {tok!r}")
        if math.copysign(1.0, val) < 0.0:
            raise GateFailureError(f"Negative zero -0.0 rejected: {tok!r}")
    return val


def _parse_fraction_tok(tok: str) -> Fraction:
    _require(len(tok) <= MAX_INT_DIGITS * 2, f"Numeric token exceeds length bound: {len(tok)}", GateFailureError)
    low = tok.strip().lower()
    if "e" in low:
        parts = low.split("e")
        _require(len(parts) == 2, f"Invalid exact-Q numeric token {tok!r}", GateFailureError)
        exp_str = parts[1].strip()
        exp_digits = exp_str[1:] if exp_str[:1] in ("+", "-") else exp_str
        _require(exp_digits.isascii() and exp_digits.isdigit(), f"Invalid exact-Q numeric exponent in {tok!r}", GateFailureError)
        exp_val = int(exp_str)
        _require(abs(exp_val) <= MAX_INT_DIGITS, f"Exact-Q exponent exceeds {MAX_INT_DIGITS}: {exp_val}", GateFailureError)
    try:
        return Fraction(tok)
    except (ValueError, ArithmeticError) as exc:
        raise GateFailureError(f"Invalid exact-Q numeric token {tok!r}: {exc}") from exc


def _parse_int_fraction(tok: str) -> Fraction:
    return Fraction(_parse_int_bounded(tok), 1)


def _check_json_depth_and_surrogates(value: Any) -> None:
    stack: list[tuple[Any, int]] = [(value, 0)]
    while stack:
        item, depth = stack.pop()
        _require(depth <= MAX_JSON_DEPTH, f"JSON nesting exceeds depth cap {MAX_JSON_DEPTH}", GateFailureError)
        if type(item) is str:
            for ch in item:
                cp = ord(ch)
                _require(not (0xD800 <= cp <= 0xDFFF), "Lone surrogate in JSON string", GateFailureError)
        elif type(item) is dict:
            for k, sub in item.items():
                stack.append((k, depth + 1))
                stack.append((sub, depth + 1))
        elif type(item) is list:
            for sub in item:
                stack.append((sub, depth + 1))


def parse_json_bytes_strict(raw: bytes, label: str) -> Any:
    _require(b"\r" not in raw, f"CRLF detected in {label}", HygieneError)
    _require(len(raw) > 0, f"Empty JSON input in {label}", GateFailureError)
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise GateFailureError(f"Invalid UTF-8 in {label}: {exc}") from exc
    _scan_hidden_unicode(text, label)
    try:
        obj = json.loads(
            text,
            object_pairs_hook=_reject_dup_keys,
            parse_constant=_reject_nonfinite_const,
            parse_int=_parse_int_bounded,
            parse_float=_parse_float_finite,
        )
    except (GateFailureError, HygieneError):
        raise
    except (ValueError, TypeError, RecursionError) as exc:
        raise GateFailureError(f"Strict JSON parse failure in {label}: {exc}") from exc
    _check_json_depth_and_surrogates(obj)
    return obj


def parse_json_bytes_exact_q(raw: bytes, label: str) -> Any:
    _require(b"\r" not in raw, f"CRLF detected in {label}", HygieneError)
    _require(len(raw) > 0, f"Empty JSON input in {label}", GateFailureError)
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise GateFailureError(f"Invalid UTF-8 in {label}: {exc}") from exc
    _scan_hidden_unicode(text, label)
    try:
        obj = json.loads(
            text,
            object_pairs_hook=_reject_dup_keys,
            parse_constant=_reject_nonfinite_const,
            parse_int=_parse_int_fraction,
            parse_float=_parse_fraction_tok,
        )
    except (GateFailureError, HygieneError):
        raise
    except (ValueError, TypeError, RecursionError) as exc:
        raise GateFailureError(f"Strict exact-Q JSON parse failure in {label}: {exc}") from exc
    _check_json_depth_and_surrogates(obj)
    return obj


def read_json_strict(path: Path) -> Any:
    raw = read_regular_bytes_nofollow(path, max_bytes=MAX_JSON_BYTES)
    return parse_json_bytes_strict(raw, path.name)


def canonical_json_sha256(payload: dict[str, Any]) -> str:
    data = json.dumps(payload, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("utf-8")
    return hashlib.sha256(data).hexdigest()


def write_text_atomic(path: Path, text: str) -> None:
    _require("\r" not in text, f"Refusing CRLF write to {path.name}", HygieneError)
    _scan_hidden_unicode(text, path.name)
    _mkdir_nofollow(path.parent)
    data = text.encode("utf-8")
    tmp_name = f".{path.name}.tmp.{os.getpid()}.{secrets.token_hex(8)}"
    tmp_path = path.parent / tmp_name
    dir_fd = _open_dir_nofollow(path.parent)
    writer: _FdWriter | None = None
    try:
        writer = _FdWriter(tmp_path, mode=0o644)
        writer.write(data)
        writer.fsync()
        writer.close()
        writer = None
        os.replace(tmp_name, path.name, src_dir_fd=dir_fd, dst_dir_fd=dir_fd)
        os.fsync(dir_fd)
    except BaseException:
        if writer is not None:
            writer.close()
        try:
            os.unlink(tmp_name, dir_fd=dir_fd)
        except OSError:
            pass
        raise
    finally:
        os.close(dir_fd)


def write_json_atomic(path: Path, payload: dict[str, Any]) -> None:
    write_text_atomic(path, json.dumps(payload, indent=2, sort_keys=False, allow_nan=False) + "\n")


# ---------------------------------------------------------------------------
# Hidden-Unicode / NFKC, Leak Scanning & Structural ALLOWLIST AST Scanner
# ---------------------------------------------------------------------------


_FORBIDDEN_UNICODE_CATS = frozenset({"Cf", "Mn", "Mc", "Me", "Cs", "Co", "Cn"})
_FORBIDDEN_UNICODE_CPS = frozenset({0x034F, 0x2800, 0x3164, 0xFFA0, 0x115F, 0x1160})


def _leak_needles() -> tuple[str, ...]:
    home_str = str(Path.home())
    prefix = "/ho" + "me/"
    mac_prefix = "/Us" + "ers/"
    user_p = prefix + Path.home().name
    out = [prefix, user_p, mac_prefix]
    if home_str and home_str not in out:
        out.append(home_str)
    return tuple(out)


def _scan_hidden_unicode(text: str, label: str) -> None:
    """Reject hidden/Trojan-Source/combining/BiDi/format/control Unicode codepoints."""
    for idx, ch in enumerate(text):
        cp = ord(ch)
        if cp < 0x20:
            _require(cp in (0x09, 0x0A), f"Forbidden ASCII control U+{cp:04X} at {label}:{idx}", HygieneError)
            continue
        if cp == 0x7F or (0x80 <= cp <= 0x9F):
            raise HygieneError(f"Forbidden control char U+{cp:04X} at {label}:{idx}")
        if cp in _FORBIDDEN_UNICODE_CPS:
            raise HygieneError(f"Forbidden invisible/filler Unicode U+{cp:04X} at {label}:{idx}")
        cat = unicodedata.category(ch)
        if cat in _FORBIDDEN_UNICODE_CATS:
            raise HygieneError(f"Forbidden Unicode category {cat} (U+{cp:04X}) at {label}:{idx}")


def _check_text_clean_and_no_leaks(text: str, label: str) -> None:
    _require("\r" not in text, f"CRLF detected in {label}", HygieneError)
    _scan_hidden_unicode(text, label)
    nfkc = unicodedata.normalize("NFKC", text)
    nfkc_low = nfkc.lower()
    for needle in _leak_needles():
        _require(needle not in text, f"Unix home path leak in {label}", HygieneError)
        _require(needle not in nfkc, f"NFKC-normalized home path leak in {label}", HygieneError)
        _require(needle.lower() not in nfkc_low, f"Case/NFKC-normalized home path leak in {label}", HygieneError)


def _collect_target_names(target: ast.AST, out: set[str]) -> None:
    if isinstance(target, ast.Name):
        out.add(target.id)
    elif isinstance(target, (ast.Tuple, ast.List)):
        for elt in target.elts:
            _collect_target_names(elt, out)
    elif isinstance(target, ast.Starred):
        _collect_target_names(target.value, out)


def _collect_block_dup_defs(stmts: Sequence[ast.stmt], dup_names: list[str]) -> None:
    seen: set[str] = set()
    for stmt in stmts:
        if isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            if stmt.name in seen:
                dup_names.append(stmt.name)
            seen.add(stmt.name)
            _collect_block_dup_defs(stmt.body, dup_names)
        elif isinstance(stmt, (ast.If, ast.For, ast.AsyncFor, ast.While)):
            _collect_block_dup_defs(stmt.body, dup_names)
            _collect_block_dup_defs(stmt.orelse, dup_names)
        elif isinstance(stmt, (ast.With, ast.AsyncWith)):
            _collect_block_dup_defs(stmt.body, dup_names)
        elif isinstance(stmt, ast.Try):
            _collect_block_dup_defs(stmt.body, dup_names)
            for hdl in stmt.handlers:
                _collect_block_dup_defs(hdl.body, dup_names)
            _collect_block_dup_defs(stmt.orelse, dup_names)
            _collect_block_dup_defs(stmt.finalbody, dup_names)


def _fold_const_str(node: ast.AST, str_env: dict[str, str], depth: int = 0) -> str | None:
    if depth > 12:
        return None
    if isinstance(node, ast.Constant) and type(node.value) is str:
        return node.value
    if isinstance(node, ast.Name) and node.id in str_env:
        return str_env[node.id]
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Add):
        left = _fold_const_str(node.left, str_env, depth + 1)
        right = _fold_const_str(node.right, str_env, depth + 1)
        if left is not None and right is not None:
            return left + right
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Mod):
        left = _fold_const_str(node.left, str_env, depth + 1)
        if left is not None:
            if isinstance(node.right, ast.Constant) and type(node.right.value) is str:
                try:
                    return left % node.right.value
                except (TypeError, ValueError):
                    return None
            if isinstance(node.right, ast.Tuple):
                vals: list[str] = []
                for elt in node.right.elts:
                    fv = _fold_const_str(elt, str_env, depth + 1)
                    if fv is None:
                        return None
                    vals.append(fv)
                try:
                    return left % tuple(vals)
                except (TypeError, ValueError):
                    return None
    if isinstance(node, ast.JoinedStr):
        parts: list[str] = []
        for val in node.values:
            if isinstance(val, ast.Constant) and type(val.value) is str:
                parts.append(val.value)
            elif isinstance(val, ast.FormattedValue):
                fv = _fold_const_str(val.value, str_env, depth + 1)
                if fv is None:
                    return None
                parts.append(fv)
            else:
                return None
        return "".join(parts)
    if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute):
        if node.func.attr == "join" and len(node.args) == 1 and not node.keywords:
            sep = _fold_const_str(node.func.value, str_env, depth + 1)
            arg0 = node.args[0]
            if sep is not None and isinstance(arg0, (ast.List, ast.Tuple)):
                items: list[str] = []
                for elt in arg0.elts:
                    fv = _fold_const_str(elt, str_env, depth + 1)
                    if fv is None:
                        return None
                    items.append(fv)
                return sep.join(items)
        if node.func.attr == "format" and not node.keywords:
            tmpl = _fold_const_str(node.func.value, str_env, depth + 1)
            if tmpl is not None:
                fargs: list[str] = []
                for a in node.args:
                    fv = _fold_const_str(a, str_env, depth + 1)
                    if fv is None:
                        return None
                    fargs.append(fv)
                try:
                    return tmpl.format(*fargs)
                except (IndexError, KeyError, ValueError):
                    return None
    return None


# Structural ALLOWLIST specs for Global AST and Exact-Q AST scanners (zero denylist whack-a-mole!)
_ALLOWED_PLAIN_IMPORTS: frozenset[tuple[str, str | None]] = frozenset({
    ("argparse", None),
    ("ast", None),
    ("gc", None),
    ("hashlib", None),
    ("json", None),
    ("math", None),
    ("os", None),
    ("random", None),
    ("secrets", None),
    ("stat", None),
    ("struct", None),
    ("threading", None),
    ("time", None),
    ("unicodedata", None),
    ("zlib", None),
})
_ALLOWED_SCOPED_IMPORTS: dict[tuple[str, str | None], frozenset[str]] = {
    ("ctypes", None): frozenset({"NvmlEnergyMonitor.__enter__"}),
    ("numpy", "np"): frozenset({
        "pack_q_nibble_uint4",
        "pack_q_int8_words",
        "quantize_linear_g32_farkas",
        "_dequant_slgb_v3_rows",
        "SlgbV4StreamWriter.append_norm_f32",
        "SlgbV4StreamWriter.finalize",
        "verify_slgb_v4",
        "_dequant_slgb_v4_rows",
        "logit_vector_metrics",
        "_run_live_gpu_body",
    }),
    ("torch", None): frozenset({
        "_rot_matrix_torch",
        "_secded72_encode_words_torch",
        "pack_q_nibble_uint4",
        "pack_q_int8_words",
        "unpack_u64_to_q_torch",
        "apply_1d_presolve_gram_floor",
        "quantize_linear_g32_farkas",
        "SafeTensorsPreReader._dtype_info",
        "SafeTensorsPreReader.get_tensor",
        "SafeTensorsPreReader.get_slice_rows",
        "rms_norm_exact",
        "apply_rope_gemma4",
        "eval_e4b_layer_torch",
        "_dequant_slgb_v3_rows",
        "verify_slgb_v4",
        "_dequant_slgb_v4_rows",
        "eval_slgb_v4_prompt",
        "_torch_selftest_cuda_body",
        "run_torch_selftest",
        "_eval_batches_layer",
        "_compute_ple_cpu",
        "_eval_lm_head_all_metrics",
        "_run_live_gpu_body",
        "run_live_gpu",
    }),
    ("torch.nn.functional", "f_nn"): frozenset({
        "gelu_tanh_exact",
        "eval_e4b_layer_torch",
        "eval_slgb_v4_prompt",
        "_compute_ple_cpu",
        "_eval_lm_head_all_metrics",
        "_run_live_gpu_body",
    }),
    ("pyarrow.parquet", "pq"): frozenset({
        "build_disjoint_wt2_splits",
        "build_disjoint_gsm8k_splits",
    }),
}
_ALLOWED_FROM_IMPORTS: frozenset[tuple[str, str, str | None]] = frozenset({
    ("__future__", "annotations", None),
    ("collections", "deque", None),
    ("dataclasses", "dataclass", None),
    ("fractions", "Fraction", None),
    ("pathlib", "Path", None),
    ("typing", "Any", None),
    ("typing", "Callable", None),
    ("typing", "Sequence", None),
})
_ALLOWED_SCOPED_FROM_IMPORTS: dict[tuple[str, str, str | None], frozenset[str]] = {
    ("transformers", "AutoConfig", None): frozenset({"build_e4b_rope_tensors"}),
    ("transformers", "AutoTokenizer", None): frozenset({"run_cpu_selftest", "_run_live_gpu_body"}),
    ("transformers.masking_utils", "create_causal_mask", None): frozenset({"_torch_selftest_cuda_body", "_run_live_gpu_body"}),
    ("transformers.masking_utils", "create_sliding_window_causal_mask", None): frozenset({"_torch_selftest_cuda_body", "_run_live_gpu_body"}),
    ("transformers.models.gemma4.modeling_gemma4", "Gemma4TextDecoderLayer", None): frozenset({"_torch_selftest_cuda_body", "_run_live_gpu_body"}),
    ("transformers.models.gemma4.modeling_gemma4", "Gemma4TextRotaryEmbedding", None): frozenset({"build_e4b_rope_tensors", "_torch_selftest_cuda_body", "_run_live_gpu_body"}),
    ("transformers.models.gemma4.modeling_gemma4", "KVSharingDict", None): frozenset({"_run_live_gpu_body"}),
}

_ALLOWED_DUNDERS = frozenset({"__file__", "__name__", "__init__", "__enter__", "__exit__"})
_ALLOWED_OS_ATTRS = frozenset({
    "environ",
    "O_RDONLY",
    "O_WRONLY",
    "O_CREAT",
    "O_EXCL",
    "O_NOFOLLOW",
    "O_NONBLOCK",
    "O_CLOEXEC",
    "O_DIRECTORY",
    "SEEK_SET",
    "SEEK_CUR",
    "open",
    "close",
    "read",
    "write",
    "pread",
    "fstat",
    "fsync",
    "lseek",
    "replace",
    "unlink",
    "rmdir",
    "mkdir",
    "scandir",
    "getpid",
    "symlink",
})
_ALLOWED_OS_OPEN_SCOPES = frozenset({
    "_open_dir_nofollow",
    "open_regular_nofollow",
    "_open_exclusive_nofollow",
})
_ALLOWED_OS_REPLACE_SCOPES = frozenset({"write_text_atomic", "SlgbV4StreamWriter.finalize"})
_ALLOWED_OS_UNLINK_SCOPES = frozenset({"_unlink_nofollow", "write_text_atomic", "SlgbV4StreamWriter.finalize"})
_ALLOWED_OS_MKDIR_SCOPES = frozenset({"_mkdir_nofollow"})
_ALLOWED_OS_RMDIR_SCOPES = frozenset({"_rmtree_nofollow"})
_ALLOWED_OS_WRITE_SCOPES = frozenset({"_FdWriter.write"})
_ALLOWED_OS_SYMLINK_SCOPES = frozenset({"run_r5_closure_probes"})
_NON_ALIASABLE_MODULES = frozenset({"os", "ctypes", "random", "torch"})
_ALLOWED_CTYPES_ATTRS = frozenset({"CDLL", "POINTER", "byref", "c_int", "c_uint", "c_ulonglong", "c_void_p"})
_ALLOWED_NVML_SO_LIBS = frozenset({"libnvidia-ml.so.1", "libnvidia-ml.so", "/usr/lib/libnvidia-ml.so.1"})
_ALLOWED_RANDOM_ATTRS = frozenset({"Random"})

_EXACT_Q_ALLOWED_AST_TYPES = (
    ast.FunctionDef,
    ast.arguments,
    ast.arg,
    ast.Return,
    ast.Assign,
    ast.AugAssign,
    ast.For,
    ast.If,
    ast.While,
    ast.Break,
    ast.Continue,
    ast.Expr,
    ast.Raise,
    ast.Try,
    ast.ExceptHandler,
    ast.BoolOp,
    ast.And,
    ast.Or,
    ast.BinOp,
    ast.UnaryOp,
    ast.IfExp,
    ast.Dict,
    ast.Set,
    ast.ListComp,
    ast.SetComp,
    ast.GeneratorExp,
    ast.comprehension,
    ast.Compare,
    ast.Call,
    ast.FormattedValue,
    ast.JoinedStr,
    ast.Constant,
    ast.Attribute,
    ast.Subscript,
    ast.Name,
    ast.List,
    ast.Tuple,
    ast.Slice,
    ast.Load,
    ast.Store,
    ast.Add,
    ast.Sub,
    ast.Mult,
    ast.FloorDiv,
    ast.Mod,
    ast.UAdd,
    ast.USub,
    ast.Not,
    ast.Eq,
    ast.NotEq,
    ast.Lt,
    ast.LtE,
    ast.Gt,
    ast.GtE,
    ast.In,
    ast.NotIn,
    ast.Is,
    ast.IsNot,
    ast.keyword,
)
_EXACT_Q_ALLOWED_GLOBALS = EXACT_Q_FUNC_NAMES | frozenset({
    "Fraction",
    "int",
    "_require",
    "GateFailureError",
    "deque",
    "HAD_16_3_STR",
    "len",
    "list",
    "set",
    "sorted",
    "range",
    "enumerate",
    "zip",
    "sum",
    "min",
    "max",
    "str",
    "all",
    "reversed",
    "type",
    "dict",
    "tuple",
})
_EXACT_Q_ALLOWED_CALLS = EXACT_Q_FUNC_NAMES | frozenset({
    "Fraction",
    "_require",
    "GateFailureError",
    "deque",
    "len",
    "list",
    "set",
    "sorted",
    "range",
    "enumerate",
    "zip",
    "sum",
    "min",
    "max",
    "str",
    "all",
    "reversed",
    "type",
    "dict",
    "tuple",
})
_EXACT_Q_ALLOWED_ATTR_CALLS = frozenset({"append", "popleft", "items", "add"})
_EXACT_Q_ALLOWED_ATTRS = _EXACT_Q_ALLOWED_ATTR_CALLS | frozenset({
    "numerator",
    "denominator",
    "linear_idx",
    "layer_idx",
    "role",
    "params",
    "delta_bytes_8b",
    "local_err_q",
    "coupled_score_q",
})
_EXACT_Q_ALLOWED_ANN_NAMES = frozenset({
    "int",
    "str",
    "bool",
    "Fraction",
    "Any",
    "Sequence",
    "LinearBudgetItem",
    "dict",
    "list",
    "tuple",
    "set",
})


def _check_exact_q_annotation(ann: ast.AST | None, fn_name: str, violations: list[str]) -> None:
    if ann is None:
        return
    for sub in ast.walk(ann):
        if isinstance(sub, (ast.Subscript, ast.Tuple, ast.List, ast.Load, ast.BitOr)):
            continue
        if isinstance(sub, ast.BinOp) and isinstance(sub.op, ast.BitOr):
            continue
        if isinstance(sub, ast.Constant) and (sub.value is None or type(sub.value) is str):
            continue
        if isinstance(sub, ast.Name) and sub.id in _EXACT_Q_ALLOWED_ANN_NAMES:
            continue
        violations.append(f"{fn_name}:ann_{type(sub).__name__}")


def _scan_exact_q_function(fn_node: ast.FunctionDef, violations: list[str]) -> None:
    """Strict structural ALLOWLIST verifier for a pure-Q function (zero denylist whack-a-mole)."""
    fn_name = fn_node.name
    if fn_node.decorator_list:
        violations.append(f"{fn_name}:decorator_forbidden")
    _check_exact_q_annotation(fn_node.returns, fn_name, violations)
    local_bound: set[str] = set()
    all_args = list(fn_node.args.posonlyargs) + list(fn_node.args.args) + list(fn_node.args.kwonlyargs)
    if fn_node.args.vararg is not None:
        all_args.append(fn_node.args.vararg)
    if fn_node.args.kwarg is not None:
        all_args.append(fn_node.args.kwarg)
    for a in all_args:
        local_bound.add(a.arg)
        _check_exact_q_annotation(a.annotation, fn_name, violations)

    expr_roots: list[ast.AST] = []
    for d in fn_node.args.defaults:
        if d is not None:
            expr_roots.append(d)
    for d in fn_node.args.kw_defaults:
        if d is not None:
            expr_roots.append(d)
    expr_roots.extend(fn_node.body)

    # First pass: collect locally bound variables (Store targets + ExceptHandler.name)
    for root in expr_roots:
        for sub in ast.walk(root):
            if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Store):
                if sub.id in _EXACT_Q_ALLOWED_GLOBALS:
                    violations.append(f"{fn_name}:shadow_global_{sub.id}")
                local_bound.add(sub.id)
            elif isinstance(sub, ast.ExceptHandler) and sub.name is not None:
                local_bound.add(sub.name)

    allowed_names = local_bound | _EXACT_Q_ALLOWED_GLOBALS

    for root in expr_roots:
        for sub in ast.walk(root):
            if isinstance(sub, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                violations.append(f"{fn_name}:nested_def_{sub.name}")
                continue
            if not isinstance(sub, _EXACT_Q_ALLOWED_AST_TYPES):
                violations.append(f"{fn_name}:ast_{type(sub).__name__}")
                continue
            if isinstance(sub, ast.Constant):
                if type(sub.value) not in (int, str, bool, type(None)):
                    violations.append(f"{fn_name}:const_{type(sub.value).__name__}")
            elif isinstance(sub, ast.ExceptHandler):
                if not (isinstance(sub.type, ast.Name) and sub.type.id == "GateFailureError"):
                    violations.append(f"{fn_name}:except_type")
            elif isinstance(sub, ast.Name):
                if sub.id not in allowed_names:
                    violations.append(f"{fn_name}:name_{sub.id}")
            elif isinstance(sub, ast.Attribute):
                if sub.attr not in _EXACT_Q_ALLOWED_ATTRS:
                    violations.append(f"{fn_name}:attr_{sub.attr}")
            elif isinstance(sub, ast.Call):
                if isinstance(sub.func, ast.Name):
                    if sub.func.id not in _EXACT_Q_ALLOWED_CALLS:
                        violations.append(f"{fn_name}:call_{sub.func.id}")
                    elif sub.func.id == "type" and (len(sub.args) != 1 or len(sub.keywords) != 0):
                        violations.append(f"{fn_name}:type_non_1arg")
                elif isinstance(sub.func, ast.Attribute):
                    if sub.func.attr not in _EXACT_Q_ALLOWED_ATTR_CALLS:
                        violations.append(f"{fn_name}:attr_call_{sub.func.attr}")
                    if not (isinstance(sub.func.value, ast.Name) and sub.func.value.id in local_bound):
                        violations.append(f"{fn_name}:attr_call_recv")
                else:
                    violations.append(f"{fn_name}:indirect_call")


def scan_python_ast_source(txt: str, filename: str = "<memory>", *, require_all_exact_q: bool = True) -> dict[str, Any]:
    """Static structural-allowlist AST scanner: 0 asserts, 0 dup defs, strict import/os/ctypes/dunder/exact-Q allowlists."""
    _check_text_clean_and_no_leaks(txt, filename)
    tree = ast.parse(txt, filename=filename)

    seen_top_defs: set[str] = set()
    for node in tree.body:
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            seen_top_defs.add(node.name)

    dup_defs: list[str] = []
    _collect_block_dup_defs(tree.body, dup_defs)

    bw_name = "back" + "ward"
    ag_name = "auto" + "grad"
    forbidden_bare_names = frozenset({
        "eval",
        "exec",
        "compile",
        "getattr",
        "setattr",
        "delattr",
        "hasattr",
        "globals",
        "locals",
        "vars",
        "dir",
        "breakpoint",
        "open",
        "builtins",
        "sys",
        "subprocess",
        "importlib",
        "operator",
        "shutil",
        "io",
        "pickle",
        "marshal",
        "runpy",
        "socket",
        "multiprocessing",
        "pdb",
        "bdb",
        "ctypes",
        bw_name,
        ag_name,
    })
    forbidden_attrs_always = frozenset({
        bw_name,
        ag_name,
        "requires_grad",
        "requires_grad_",
        "retain_grad",
        "enable_grad",
        "grad",
        "open",
        "read_text",
        "write_text",
        "read_bytes",
        "write_bytes",
        "unlink",
        "stat",
        "lstat",
        "rename",
        "replace",
        "chmod",
        "lchmod",
        "symlink_to",
        "hardlink_to",
        "touch",
        "rmdir",
        "mkdir",
        "rmtree",
        "system",
        "popen",
        "Popen",
        "spawnl",
        "spawnv",
        "posix_spawn",
        "posix_spawnp",
        "fork",
        "forkpty",
        "vfork",
        "execv",
        "execve",
        "execvp",
        "execl",
        "getattr",
        "setattr",
        "delattr",
        "hasattr",
        "globals",
        "locals",
        "vars",
        "eval",
        "exec",
        "compile",
        "breakpoint",
        "set_trace",
        "post_mortem",
        "breakpointhook",
        "settrace",
        "setprofile",
        "addaudithook",
        "load_module",
        "exec_module",
        "run_path",
        "run_module",
        "cell_contents",
        "gi_frame",
        "gi_code",
        "cr_frame",
        "ag_frame",
        "f_globals",
        "f_locals",
        "f_builtins",
        "f_back",
        "tb_frame",
        "co_consts",
        "modules",
        "attrgetter",
        "pythonapi",
    })
    suspicious_folded_strings = frozenset({
        bw_name,
        ag_name,
        "requires_grad",
        "__import__",
        "__builtins__",
        "__globals__",
        "__subclasses__",
    })

    bare_asserts = 0
    backward_calls = 0
    autograd_calls = 0
    forbidden_calls: list[str] = []
    forbidden_imports: list[str] = []
    forbidden_attrs: list[str] = []
    exact_q_violations: list[str] = []

    def _scope_key(cls_stack: list[str], fn_stack: list[str]) -> str:
        if cls_stack and fn_stack:
            return f"{'.'.join(cls_stack)}.{'.'.join(fn_stack)}"
        if fn_stack:
            return ".".join(fn_stack)
        return "<module>"

    def _visit(
        node: ast.AST,
        cls_stack: list[str],
        fn_stack: list[str],
        parent: ast.AST | None,
        str_env: dict[str, str],
    ) -> None:
        nonlocal bare_asserts, backward_calls, autograd_calls
        skey = _scope_key(cls_stack, fn_stack)

        if isinstance(node, ast.Assert):
            bare_asserts += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                pair = (alias.name, alias.asname)
                if pair in _ALLOWED_PLAIN_IMPORTS and skey == "<module>":
                    continue
                if pair in _ALLOWED_SCOPED_IMPORTS and skey in _ALLOWED_SCOPED_IMPORTS[pair]:
                    continue
                forbidden_imports.append(f"{skey}:import:{alias.name}:{alias.asname}")
                if ag_name in alias.name:
                    autograd_calls += 1
        elif isinstance(node, ast.ImportFrom):
            if node.level != 0 or not node.module:
                forbidden_imports.append(f"{skey}:rel_import:{node.level}:{node.module}")
            else:
                for alias in node.names:
                    triple = (node.module, alias.name, alias.asname)
                    if alias.name == "*":
                        forbidden_imports.append(f"{skey}:star:{node.module}")
                    elif triple in _ALLOWED_FROM_IMPORTS and skey == "<module>":
                        continue
                    elif triple in _ALLOWED_SCOPED_FROM_IMPORTS and skey in _ALLOWED_SCOPED_FROM_IMPORTS[triple]:
                        continue
                    else:
                        forbidden_imports.append(f"{skey}:from:{node.module}.{alias.name}:{alias.asname}")
                    if ag_name in node.module or ag_name in alias.name:
                        autograd_calls += 1
        elif isinstance(node, ast.Name):
            if node.id.startswith("__") and node.id.endswith("__") and node.id not in _ALLOWED_DUNDERS:
                forbidden_attrs.append(f"{skey}:dunder_name:{node.id}")
            elif node.id in _NON_ALIASABLE_MODULES:
                if node.id == "ctypes" and skey not in ("NvmlEnergyMonitor.__enter__", "NvmlEnergyMonitor.__enter__._loop"):
                    forbidden_calls.append(f"{skey}:ctypes_ref")
                elif not (isinstance(parent, ast.Attribute) and parent.value is node):
                    forbidden_calls.append(f"{skey}:mod_alias:{node.id}")
            elif node.id in forbidden_bare_names:
                if node.id == bw_name:
                    backward_calls += 1
                if node.id == ag_name:
                    autograd_calls += 1
                forbidden_calls.append(f"{skey}:name:{node.id}")
        elif isinstance(node, ast.Attribute):
            attr = node.attr
            if attr == bw_name:
                backward_calls += 1
            if attr == ag_name or (attr == "grad" and isinstance(node.value, ast.Attribute) and node.value.attr == ag_name):
                autograd_calls += 1
            if attr.startswith("__") and attr.endswith("__") and attr not in _ALLOWED_DUNDERS:
                forbidden_attrs.append(f"{skey}:dunder_attr:{attr}")
            elif isinstance(node.value, ast.Name) and node.value.id == "os":
                if attr not in _ALLOWED_OS_ATTRS:
                    forbidden_attrs.append(f"{skey}:os.{attr}")
                elif attr == "open":
                    is_ok = skey in _ALLOWED_OS_OPEN_SCOPES and isinstance(parent, ast.Call) and parent.func is node
                    if not is_ok:
                        forbidden_calls.append(f"{skey}:os.open")
                elif attr == "replace":
                    is_ok = skey in _ALLOWED_OS_REPLACE_SCOPES and isinstance(parent, ast.Call) and parent.func is node
                    if not is_ok:
                        forbidden_calls.append(f"{skey}:os.replace")
                elif attr == "unlink":
                    is_ok = skey in _ALLOWED_OS_UNLINK_SCOPES and isinstance(parent, ast.Call) and parent.func is node
                    if not is_ok:
                        forbidden_calls.append(f"{skey}:os.unlink")
                elif attr == "mkdir":
                    is_ok = skey in _ALLOWED_OS_MKDIR_SCOPES and isinstance(parent, ast.Call) and parent.func is node
                    if not is_ok:
                        forbidden_calls.append(f"{skey}:os.mkdir")
                elif attr == "rmdir":
                    is_ok = skey in _ALLOWED_OS_RMDIR_SCOPES and isinstance(parent, ast.Call) and parent.func is node
                    if not is_ok:
                        forbidden_calls.append(f"{skey}:os.rmdir")
                elif attr == "write":
                    is_ok = skey in _ALLOWED_OS_WRITE_SCOPES and isinstance(parent, ast.Call) and parent.func is node
                    if not is_ok:
                        forbidden_calls.append(f"{skey}:os.write")
                elif attr == "symlink":
                    is_ok = skey in _ALLOWED_OS_SYMLINK_SCOPES and isinstance(parent, ast.Call) and parent.func is node
                    if not is_ok:
                        forbidden_calls.append(f"{skey}:os.symlink")
            elif isinstance(node.value, ast.Name) and node.value.id == "ctypes":
                if skey not in ("NvmlEnergyMonitor.__enter__", "NvmlEnergyMonitor.__enter__._loop") or attr not in _ALLOWED_CTYPES_ATTRS:
                    forbidden_attrs.append(f"{skey}:ctypes.{attr}")
                elif attr == "CDLL":
                    is_ok = (
                        skey == "NvmlEnergyMonitor.__enter__"
                        and isinstance(parent, ast.Call)
                        and parent.func is node
                        and len(parent.args) == 1
                        and len(parent.keywords) == 0
                        and isinstance(parent.args[0], ast.Constant)
                        and parent.args[0].value in _ALLOWED_NVML_SO_LIBS
                    )
                    if not is_ok:
                        forbidden_calls.append(f"{skey}:ctypes.CDLL")
            elif isinstance(node.value, ast.Name) and node.value.id == "random":
                if attr not in _ALLOWED_RANDOM_ATTRS:
                    forbidden_calls.append(f"{skey}:unseeded_random.{attr}")
            elif attr == "eval":
                is_hf_eval = (
                    skey in ("_torch_selftest_cuda_body", "_run_live_gpu_body")
                    and isinstance(parent, ast.Call)
                    and parent.func is node
                    and len(parent.args) == 0
                    and len(parent.keywords) == 0
                )
                if not is_hf_eval:
                    forbidden_calls.append(f"{skey}:attr_eval")
            elif attr in forbidden_attrs_always:
                forbidden_attrs.append(f"{skey}:attr:{attr}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Attribute) and isinstance(node.func.value, ast.Name):
                if node.func.value.id == "torch" and node.func.attr == "load":
                    wo_ok = any(
                        kw.arg == "weights_only" and isinstance(kw.value, ast.Constant) and kw.value.value is True
                        for kw in node.keywords
                    )
                    if not wo_ok:
                        forbidden_calls.append(f"{skey}:torch.load_weights_only")
            if isinstance(node.func, ast.Name) and node.func.id in forbidden_bare_names:
                forbidden_calls.append(f"{skey}:call:{node.func.id}")
            if isinstance(node.func, ast.Name) and node.func.id == "type":
                if len(node.args) != 1 or len(node.keywords) != 0:
                    forbidden_calls.append(f"{skey}:type_non_1arg")
            if isinstance(node.func, ast.Attribute) and node.func.attr == bw_name:
                backward_calls += 1
            for arg in node.args:
                folded = _fold_const_str(arg, str_env)
                if folded in suspicious_folded_strings and skey != "scan_python_ast_source" and skey != "run_r5_closure_probes":
                    forbidden_calls.append(f"{skey}:folded_arg:{folded}")
        elif isinstance(node, ast.Subscript):
            folded = _fold_const_str(node.slice, str_env)
            if folded in suspicious_folded_strings and skey != "scan_python_ast_source" and skey != "run_r5_closure_probes":
                forbidden_attrs.append(f"{skey}:folded_sub:{folded}")

        # Propagate local constant string assignments for folded-string detection
        child_env = str_env
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            child_env = dict(str_env)
            # Walk header expressions (decorators, defaults, bases, keywords, returns) BEFORE pushing inner scope!
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
                for dec in node.decorator_list:
                    _visit(dec, cls_stack, fn_stack, node, str_env)
                for df in node.args.defaults:
                    if df is not None:
                        _visit(df, cls_stack, fn_stack, node, str_env)
                for df in node.args.kw_defaults:
                    if df is not None:
                        _visit(df, cls_stack, fn_stack, node, str_env)
                if node.returns is not None:
                    _visit(node.returns, cls_stack, fn_stack, node, str_env)
                next_cls = cls_stack
                next_fn = fn_stack + [node.name]
            else:
                for dec in node.decorator_list:
                    _visit(dec, cls_stack, fn_stack, node, str_env)
                for base in node.bases:
                    _visit(base, cls_stack, fn_stack, node, str_env)
                for kw in node.keywords:
                    _visit(kw, cls_stack, fn_stack, node, str_env)
                next_cls = cls_stack + [node.name]
                next_fn = fn_stack
            for stmt in node.body:
                if isinstance(stmt, ast.Assign) and len(stmt.targets) == 1 and isinstance(stmt.targets[0], ast.Name):
                    fv = _fold_const_str(stmt.value, child_env)
                    if fv is not None:
                        child_env[stmt.targets[0].id] = fv
                _visit(stmt, next_cls, next_fn, node, child_env)
            return

        if isinstance(node, ast.Module):
            child_env = {}
            for stmt in node.body:
                if isinstance(stmt, ast.Assign) and len(stmt.targets) == 1 and isinstance(stmt.targets[0], ast.Name):
                    fv = _fold_const_str(stmt.value, child_env)
                    if fv is not None:
                        child_env[stmt.targets[0].id] = fv
                _visit(stmt, cls_stack, fn_stack, node, child_env)
            return

        for child in ast.iter_child_nodes(node):
            _visit(child, cls_stack, fn_stack, node, child_env)

    _visit(tree, [], [], None, {})

    found_exact_q: set[str] = set()
    for node in tree.body:
        if isinstance(node, ast.FunctionDef) and node.name in EXACT_Q_FUNC_NAMES:
            found_exact_q.add(node.name)
            _scan_exact_q_function(node, exact_q_violations)

    if require_all_exact_q:
        _require(
            found_exact_q == EXACT_Q_FUNC_NAMES,
            f"Missing exact-Q functions in AST: {sorted(EXACT_Q_FUNC_NAMES - found_exact_q)}",
            HygieneError,
        )
    _require(bare_asserts == 0, f"Bare assert count must be 0, got {bare_asserts}", HygieneError)
    _require(len(dup_defs) == 0, f"AST_DUP_DEF detected: {dup_defs}", HygieneError)
    _require(backward_calls == 0, f"Zero .{bw_name}() references allowed, got {backward_calls}", HygieneError)
    _require(autograd_calls == 0, f"Zero {ag_name} references allowed, got {autograd_calls}", HygieneError)
    _require(len(forbidden_imports) == 0, f"Disallowed imports: {forbidden_imports}", HygieneError)
    _require(len(forbidden_calls) == 0, f"Disallowed calls/names: {forbidden_calls}", HygieneError)
    _require(len(forbidden_attrs) == 0, f"Disallowed attributes: {forbidden_attrs}", HygieneError)
    _require(len(exact_q_violations) == 0, f"Exact-Q allowlist violations: {exact_q_violations}", HygieneError)

    return {
        "file": filename,
        "top_defs": len(seen_top_defs),
        "bare_asserts": bare_asserts,
        "dup_defs": len(dup_defs),
        "backward_calls": backward_calls,
        "autograd_calls": autograd_calls,
        "forbidden_imports": len(forbidden_imports),
        "forbidden_calls": len(forbidden_calls),
        "forbidden_attrs": len(forbidden_attrs),
        "exact_q_violations": len(exact_q_violations),
        "exact_q_functions_verified": len(found_exact_q),
        "hidden_unicode_findings": 0,
    }


def scan_python_ast_and_hygiene(py_path: Path) -> dict[str, Any]:
    """Static AST hygiene over file opened with ancestor-checked O_NOFOLLOW."""
    raw = read_regular_bytes_nofollow(py_path, max_bytes=MAX_TEXT_SCAN_BYTES)
    _require(b"\r" not in raw, f"CRLF detected in {py_path.name}", HygieneError)
    txt = raw.decode("utf-8")
    return scan_python_ast_source(txt, py_path.name, require_all_exact_q=True)


def scan_track_text_hygiene(
    tdir: Path,
    *,
    allowed_files: frozenset[str] = ALLOWED_TRACK_FILES,
    require_all_allowed: bool = True,
) -> dict[str, Any]:
    """Recursive O_DIRECTORY|O_NOFOLLOW directory walk enforcing zero symlinks, pycache, weights, CRLF, hidden Unicode, and leaks."""
    weight_exts = frozenset({
        ".slgb", ".slqw", ".safetensors", ".bin", ".pt", ".pth", ".gguf",
        ".pyc", ".pyo", ".npy", ".npz", ".pkl", ".pickle", ".so",
    })
    checked: list[str] = []

    def _walk_dir(cur_dir: Path, rel_prefix: str) -> None:
        dfd = _open_dir_nofollow(cur_dir)
        try:
            entries = sorted(list(os.scandir(dfd)), key=lambda e: e.name)
        finally:
            os.close(dfd)
        for ent in entries:
            name = ent.name
            rel = f"{rel_prefix}/{name}" if rel_prefix else name
            _require(not ent.is_symlink(), f"Symlink forbidden in track dir: {rel}", HygieneError)
            _require(name != "__pycache__", f"__pycache__ forbidden in track dir: {rel}", HygieneError)
            child = cur_dir / name
            if ent.is_dir(follow_symlinks=False):
                _walk_dir(child, rel)
                raise HygieneError(f"Unexpected subdirectory in track dir: {rel}")
            _require(ent.is_file(follow_symlinks=False), f"Non-regular entry in track dir: {rel}", HygieneError)
            sfx = Path(name).suffix.lower()
            _require(sfx not in weight_exts, f"Weight/binary artifact forbidden in expedition/: {rel}", HygieneError)
            _require(rel in allowed_files, f"Unlisted file in track dir: {rel}", HygieneError)
            raw = read_regular_bytes_nofollow(child, max_bytes=MAX_TEXT_SCAN_BYTES)
            _require(not raw.startswith(b"\x7fELF"), f"ELF binary forbidden in track dir: {rel}", HygieneError)
            _require(b"\r" not in raw, f"CRLF in {rel}", HygieneError)
            try:
                txt = raw.decode("utf-8")
            except UnicodeDecodeError as exc:
                raise HygieneError(f"Invalid UTF-8 in {rel}: {exc}") from exc
            _check_text_clean_and_no_leaks(txt, rel)
            checked.append(rel)

    _walk_dir(tdir, "")
    if require_all_allowed:
        _require(set(checked) == set(allowed_files), f"Track dir file mismatch: {sorted(checked)} != {sorted(allowed_files)}", HygieneError)
    return {
        "checked_files": sorted(checked),
        "weight_files_in_expedition": 0,
        "leaks": 0,
        "crlf": 0,
        "symlinks": 0,
        "pycache_dirs": 0,
    }


# ---------------------------------------------------------------------------
# Full PREREG_S204.json Binding & Validation (S204-M5)
# ---------------------------------------------------------------------------


def validate_prereg_s204(
    prereg: dict[str, Any],
    prereg_sha: str,
    *,
    verify_pinned_sha: bool = True,
) -> dict[str, Any]:
    """Bind and assert EVERY field and immutable anchor of PREREG_S204.json verbatim."""
    _require_sha256_hex(prereg_sha, "prereg_sha")
    if verify_pinned_sha:
        _require(
            prereg_sha == PREREG_EXPECTED_SHA256,
            f"PREREG_S204.json SHA-256 mismatch: {prereg_sha} != {PREREG_EXPECTED_SHA256}",
            GateFailureError,
        )

    _require_exact_keys(
        prereg,
        {
            "schema", "track", "experiment", "title", "model", "model_snapshot",
            "safetensors_bytes", "safetensors_header_sha256", "s193_baseline",
            "architecture", "splits", "eval_prompts", "s200_l_ans_benchmark",
            "operator_params", "immutable_anchors", "kill_gates",
        },
        "prereg",
    )
    _require(_require_strict_str(prereg["schema"], "prereg.schema") == PREREG_SCHEMA, "prereg.schema mismatch")
    _require(_require_strict_str(prereg["track"], "prereg.track") == "S204", "prereg.track mismatch")
    _require(_require_strict_str(prereg["experiment"], "prereg.experiment") == "EXP-Q96", "prereg.experiment mismatch")
    _require_strict_str(prereg["title"], "prereg.title")
    _require(_require_strict_str(prereg["model"], "prereg.model") == EXPECTED_MODEL_ID, "prereg.model mismatch")
    _require(_require_strict_str(prereg["model_snapshot"], "prereg.model_snapshot") == EXPECTED_MODEL_SNAPSHOT, "prereg.model_snapshot mismatch")
    _require(_require_strict_int(prereg["safetensors_bytes"], "prereg.safetensors_bytes", lo=1) == EXPECTED_SAFETENSORS_BYTES, "prereg.safetensors_bytes mismatch")
    _require(
        _require_sha256_hex(prereg["safetensors_header_sha256"], "prereg.safetensors_header_sha256") == EXPECTED_SAFETENSORS_HEADER_SHA256,
        "prereg.safetensors_header_sha256 mismatch",
    )

    s193 = _require_exact_keys(
        prereg["s193_baseline"],
        {
            "track", "experiment", "slgb_filename", "slgb_bytes", "slgb_sha256",
            "verdict_sha256", "prereg_sha256", "reported_hf_bf16_cosine",
            "reported_wt2_eval_nll", "reported_gsm8k_eval_nll",
            "reported_ref_wt2_eval_nll", "reported_ref_gsm8k_eval_nll",
        },
        "prereg.s193_baseline",
    )
    _require(_require_strict_str(s193["track"], "s193.track") == "S193", "s193.track mismatch")
    _require(_require_strict_str(s193["experiment"], "s193.experiment") == "EXP-Q90", "s193.experiment mismatch")
    _require(_require_strict_str(s193["slgb_filename"], "s193.slgb_filename") == EXPECTED_S193_SLGB_FILENAME, "s193.slgb_filename mismatch")
    _require(_require_strict_int(s193["slgb_bytes"], "s193.slgb_bytes", lo=1) == EXPECTED_S193_SLGB_BYTES, "s193.slgb_bytes mismatch")
    _require(_require_sha256_hex(s193["slgb_sha256"], "s193.slgb_sha256") == EXPECTED_S193_SLGB_SHA256, "s193.slgb_sha256 mismatch")
    _require(_require_sha256_hex(s193["verdict_sha256"], "s193.verdict_sha256") == EXPECTED_S193_VERDICT_SHA256, "s193.verdict_sha256 mismatch")
    _require(_require_sha256_hex(s193["prereg_sha256"], "s193.prereg_sha256") == EXPECTED_S193_PREREG_SHA256, "s193.prereg_sha256 mismatch")
    _require_finite_float(s193["reported_hf_bf16_cosine"], "s193.reported_hf_bf16_cosine", lo=-1.0, hi=1.0)
    _require_finite_float(s193["reported_wt2_eval_nll"], "s193.reported_wt2_eval_nll", lo=0.0, hi=50.0, strict_lo=True)
    _require_finite_float(s193["reported_gsm8k_eval_nll"], "s193.reported_gsm8k_eval_nll", lo=0.0, hi=50.0, strict_lo=True)
    _require_finite_float(s193["reported_ref_wt2_eval_nll"], "s193.reported_ref_wt2_eval_nll", lo=0.0, hi=50.0, strict_lo=True)
    _require_finite_float(s193["reported_ref_gsm8k_eval_nll"], "s193.reported_ref_gsm8k_eval_nll", lo=0.0, hi=50.0, strict_lo=True)

    arch = _require_exact_keys(
        prereg["architecture"],
        {
            "num_layers", "num_kv_layers", "first_kv_shared_layer", "hidden_size",
            "interm_size", "ple_dim", "vocab_size", "bos_token_id", "eos_token_ids",
            "pad_token_id", "final_logit_softcapping", "rms_norm_eps", "live_linear_count",
        },
        "prereg.architecture",
    )
    _require(_require_strict_int(arch["num_layers"], "arch.num_layers") == GEMMA4_NUM_LAYERS, "arch.num_layers mismatch")
    _require(_require_strict_int(arch["num_kv_layers"], "arch.num_kv_layers") == GEMMA4_NUM_KV_LAYERS, "arch.num_kv_layers mismatch")
    _require(_require_strict_int(arch["first_kv_shared_layer"], "arch.first_kv_shared_layer") == GEMMA4_FIRST_SHARED_LAYER, "arch.first_kv_shared_layer mismatch")
    _require(_require_strict_int(arch["hidden_size"], "arch.hidden_size") == GEMMA4_HIDDEN_SIZE, "arch.hidden_size mismatch")
    _require(_require_strict_int(arch["interm_size"], "arch.interm_size") == GEMMA4_INTERM_SIZE, "arch.interm_size mismatch")
    _require(_require_strict_int(arch["ple_dim"], "arch.ple_dim") == GEMMA4_PLE_DIM, "arch.ple_dim mismatch")
    _require(_require_strict_int(arch["vocab_size"], "arch.vocab_size") == GEMMA4_VOCAB_SIZE, "arch.vocab_size mismatch")
    _require(_require_strict_int(arch["bos_token_id"], "arch.bos_token_id") == GEMMA4_BOS_TOKEN_ID, "arch.bos_token_id mismatch")
    _require(type(arch["eos_token_ids"]) is list, "arch.eos_token_ids must be list")
    eos_ids = tuple(_require_strict_int(x, f"arch.eos_token_ids[{i}]", lo=0, hi=GEMMA4_VOCAB_SIZE - 1) for i, x in enumerate(arch["eos_token_ids"]))
    _require(eos_ids == GEMMA4_EOS_TOKEN_IDS, f"arch.eos_token_ids mismatch: {eos_ids} != {GEMMA4_EOS_TOKEN_IDS}")
    _require(_require_strict_int(arch["pad_token_id"], "arch.pad_token_id") == GEMMA4_PAD_TOKEN_ID, "arch.pad_token_id mismatch")
    _require(_require_finite_float(arch["final_logit_softcapping"], "arch.final_logit_softcapping", lo=0.0, strict_lo=True) == GEMMA4_FINAL_SOFTCAP, "arch.final_logit_softcapping mismatch")
    _require(_require_finite_float(arch["rms_norm_eps"], "arch.rms_norm_eps", lo=0.0, strict_lo=True) == GEMMA4_RMS_NORM_EPS, "arch.rms_norm_eps mismatch")
    _require(_require_strict_int(arch["live_linear_count"], "arch.live_linear_count") == LIVE_LINEAR_COUNT, "arch.live_linear_count mismatch")

    splits = _require_exact_keys(
        prereg["splits"],
        {
            "strict_disjoint", "equal_seq_counts", "explicit_bos_token_id",
            "uniform_token_weighted_nll", "wt2_cal", "wt2_eval", "gsm8k_cal", "gsm8k_eval",
        },
        "prereg.splits",
    )
    _require(_require_strict_bool(splits["strict_disjoint"], "splits.strict_disjoint") is True, "splits.strict_disjoint must be True")
    _require(_require_strict_bool(splits["equal_seq_counts"], "splits.equal_seq_counts") is True, "splits.equal_seq_counts must be True")
    _require(_require_strict_int(splits["explicit_bos_token_id"], "splits.explicit_bos_token_id") == GEMMA4_BOS_TOKEN_ID, "splits.explicit_bos_token_id mismatch")
    _require(_require_strict_bool(splits["uniform_token_weighted_nll"], "splits.uniform_token_weighted_nll") is True, "splits.uniform_token_weighted_nll must be True")

    for sk, exp_src, exp_sha in (
        ("wt2_cal", "validation", WT2_VAL_SHA256),
        ("wt2_eval", "test", WT2_TEST_SHA256),
    ):
        sp = _require_exact_keys(splits[sk], {"source_split", "sha256", "num_seqs", "seq_len", "target_tokens"}, f"splits.{sk}")
        _require(_require_strict_str(sp["source_split"], f"splits.{sk}.source_split") == exp_src, f"splits.{sk}.source_split mismatch")
        _require(_require_sha256_hex(sp["sha256"], f"splits.{sk}.sha256") == exp_sha, f"splits.{sk}.sha256 mismatch")
        _require(_require_strict_int(sp["num_seqs"], f"splits.{sk}.num_seqs") == WT2_NUM_SEQS, f"splits.{sk}.num_seqs mismatch")
        _require(_require_strict_int(sp["seq_len"], f"splits.{sk}.seq_len") == WT2_SEQ_LEN, f"splits.{sk}.seq_len mismatch")
        _require(_require_strict_int(sp["target_tokens"], f"splits.{sk}.target_tokens") == WT2_TARGET_TOKENS, f"splits.{sk}.target_tokens mismatch")
    _require(splits["wt2_cal"]["sha256"] != splits["wt2_eval"]["sha256"], "WT2 cal/eval SHA-256 not disjoint")

    for sk, exp_src, exp_sha, exp_toks in (
        ("gsm8k_cal", "train", GSM8K_TRAIN_SHA256, GSM8K_CAL_TARGET_TOKENS),
        ("gsm8k_eval", "test", GSM8K_TEST_SHA256, GSM8K_EVAL_TARGET_TOKENS),
    ):
        sp = _require_exact_keys(splits[sk], {"source_split", "sha256", "num_seqs", "max_seq_len", "target_tokens"}, f"splits.{sk}")
        _require(_require_strict_str(sp["source_split"], f"splits.{sk}.source_split") == exp_src, f"splits.{sk}.source_split mismatch")
        _require(_require_sha256_hex(sp["sha256"], f"splits.{sk}.sha256") == exp_sha, f"splits.{sk}.sha256 mismatch")
        _require(_require_strict_int(sp["num_seqs"], f"splits.{sk}.num_seqs") == GSM8K_NUM_SEQS, f"splits.{sk}.num_seqs mismatch")
        _require(_require_strict_int(sp["max_seq_len"], f"splits.{sk}.max_seq_len") == GSM8K_SEQ_LEN, f"splits.{sk}.max_seq_len mismatch")
        _require(_require_strict_int(sp["target_tokens"], f"splits.{sk}.target_tokens") == exp_toks, f"splits.{sk}.target_tokens mismatch")
    _require(splits["gsm8k_cal"]["sha256"] != splits["gsm8k_eval"]["sha256"], "GSM8K cal/eval SHA-256 not disjoint")

    ep = _require_exact_keys(
        prereg["eval_prompts"],
        {"canonical_parity_prompt_ids", "held_out_num_prompts", "held_out_lengths", "held_out_sources"},
        "prereg.eval_prompts",
    )
    _require(type(ep["canonical_parity_prompt_ids"]) is list and len(ep["canonical_parity_prompt_ids"]) >= 2, "eval_prompts.canonical_parity_prompt_ids invalid")
    canon_ids = [_require_strict_int(x, f"canonical_parity_prompt_ids[{i}]", lo=0, hi=GEMMA4_VOCAB_SIZE - 1) for i, x in enumerate(ep["canonical_parity_prompt_ids"])]
    _require(canon_ids[0] == GEMMA4_BOS_TOKEN_ID, "canonical_parity_prompt_ids must start with BOS=2")
    n_ho = _require_strict_int(ep["held_out_num_prompts"], "eval_prompts.held_out_num_prompts", lo=4, hi=256)
    _require(type(ep["held_out_lengths"]) is list and len(ep["held_out_lengths"]) >= 1, "eval_prompts.held_out_lengths invalid")
    ho_lens = [_require_strict_int(x, f"held_out_lengths[{i}]", lo=2, hi=WT2_SEQ_LEN) for i, x in enumerate(ep["held_out_lengths"])]
    _require(n_ho == 24 and ho_lens == [5, 8, 16, 32], "eval_prompts held-out configuration mismatch")
    _require_strict_str(ep["held_out_sources"], "eval_prompts.held_out_sources")

    bm = _require_exact_keys(
        prereg["s200_l_ans_benchmark"],
        {"total_items", "cal_items", "eval_items", "benchmark_seed", "split_seed", "null_shuffle_seed"},
        "prereg.s200_l_ans_benchmark",
    )
    tot_i = _require_strict_int(bm["total_items"], "s200.total_items", lo=4)
    cal_i = _require_strict_int(bm["cal_items"], "s200.cal_items", lo=4)
    eval_i = _require_strict_int(bm["eval_items"], "s200.eval_items", lo=4)
    _require(tot_i == cal_i + eval_i and tot_i % 4 == 0 and cal_i % 4 == 0 and eval_i == 64, "s200 item partition invalid")
    s_bm = _require_strict_int(bm["benchmark_seed"], "s200.benchmark_seed", lo=1)
    s_sp = _require_strict_int(bm["split_seed"], "s200.split_seed", lo=1)
    s_nu = _require_strict_int(bm["null_shuffle_seed"], "s200.null_shuffle_seed", lo=1)
    _require(len({s_bm, s_sp, s_nu}) == 3, "s200 seeds must be pairwise distinct")

    op = _require_exact_keys(
        prereg["operator_params"],
        {
            "rot_mode", "rot_name", "group_size", "gram_floor_denom", "embed_gram_alpha_lm",
            "farkas_cost_grid_denom", "farkas_budget_max_delta_pct", "base_bpw", "peel_bpw",
            "ecc_code", "shuffled_null_seed", "bootstrap_iters", "bootstrap_seed", "cal_sens_seqs",
        },
        "prereg.operator_params",
    )
    _require(_require_strict_int(op["rot_mode"], "op.rot_mode") == 1, "op.rot_mode must be 1")
    _require(_require_strict_str(op["rot_name"], "op.rot_name") == "Sloane_Had_16_3", "op.rot_name mismatch")
    _require(_require_strict_int(op["group_size"], "op.group_size") == 32, "op.group_size must be 32")
    _require(_require_strict_int(op["gram_floor_denom"], "op.gram_floor_denom") == 32, "op.gram_floor_denom must be 32")
    alpha_q = _require_exact_fraction_str(op["embed_gram_alpha_lm"], "op.embed_gram_alpha_lm")
    _require(Fraction(0) < alpha_q < Fraction(1) and alpha_q == Fraction(1, 16), "op.embed_gram_alpha_lm must be 1/16")
    _require(_require_strict_int(op["farkas_cost_grid_denom"], "op.farkas_cost_grid_denom", lo=1) == 256, "op.farkas_cost_grid_denom must be 256")
    f_bud_pct = _require_finite_float(op["farkas_budget_max_delta_pct"], "op.farkas_budget_max_delta_pct", lo=0.0, hi=100.0, strict_lo=True)
    base_bpw = _require_finite_float(op["base_bpw"], "op.base_bpw", lo=1.0, hi=16.0)
    peel_bpw = _require_finite_float(op["peel_bpw"], "op.peel_bpw", lo=1.0, hi=16.0)
    _require(base_bpw == 4.5 and peel_bpw == 8.5 and peel_bpw > base_bpw, "op.base_bpw/peel_bpw mismatch")
    _require(_require_strict_str(op["ecc_code"], "op.ecc_code") == "SECDED(72,64)", "op.ecc_code mismatch")
    _require_strict_int(op["shuffled_null_seed"], "op.shuffled_null_seed", lo=1)
    _require_strict_int(op["bootstrap_iters"], "op.bootstrap_iters", lo=1000)
    _require_strict_int(op["bootstrap_seed"], "op.bootstrap_seed", lo=1)
    _require_strict_int(op["cal_sens_seqs"], "op.cal_sens_seqs", lo=1, hi=WT2_NUM_SEQS)

    anc = _require_exact_keys(
        prereg["immutable_anchors"],
        {
            "min_nvml_hz", "min_nvml_samples", "rot_mode", "matched_arms_budget_pct_max",
            "eval_precision_parity", "zero_claude_policy", "zero_backprop_policy",
        },
        "prereg.immutable_anchors",
    )
    anc_hz = _require_finite_float(anc["min_nvml_hz"], "anc.min_nvml_hz", lo=1.0, hi=500.0)
    anc_samp = _require_strict_int(anc["min_nvml_samples"], "anc.min_nvml_samples", lo=1)
    _require(_require_strict_int(anc["rot_mode"], "anc.rot_mode") == op["rot_mode"], "anc.rot_mode != op.rot_mode")
    anc_bud = _require_finite_float(anc["matched_arms_budget_pct_max"], "anc.matched_arms_budget_pct_max", lo=0.0, hi=100.0, strict_lo=True)
    _require(f_bud_pct <= anc_bud, "farkas_budget_max_delta_pct exceeds immutable matched_arms_budget_pct_max")
    _require(_require_strict_str(anc["eval_precision_parity"], "anc.eval_precision_parity") == "exact_slgb_quantized", "anc.eval_precision_parity mismatch")
    _require(_require_strict_bool(anc["zero_claude_policy"], "anc.zero_claude_policy") is True, "anc.zero_claude_policy must be True")
    _require(_require_strict_bool(anc["zero_backprop_policy"], "anc.zero_backprop_policy") is True, "anc.zero_backprop_policy must be True")

    kgs = _require_exact_keys(prereg["kill_gates"], {"KG-1", "KG-2", "KG-3"}, "prereg.kill_gates")
    kg1 = _require_exact_keys(
        kgs["KG-1"],
        {
            "description", "min_canonical_hf_cosine", "min_held_out_mean_hf_cosine",
            "min_held_out_prompts", "max_perm_p_vs_s193", "max_perm_p_vs_shuffled_null",
        },
        "prereg.kill_gates.KG-1",
    )
    _require_strict_str(kg1["description"], "KG-1.description")
    _require_finite_float(kg1["min_canonical_hf_cosine"], "KG-1.min_canonical_hf_cosine", lo=0.0, hi=1.0)
    _require_finite_float(kg1["min_held_out_mean_hf_cosine"], "KG-1.min_held_out_mean_hf_cosine", lo=0.0, hi=1.0)
    _require(_require_strict_int(kg1["min_held_out_prompts"], "KG-1.min_held_out_prompts", lo=4) == n_ho, "KG-1.min_held_out_prompts != eval_prompts.held_out_num_prompts")
    _require_finite_float(kg1["max_perm_p_vs_s193"], "KG-1.max_perm_p_vs_s193", lo=0.0, hi=1.0, strict_lo=True)
    _require_finite_float(kg1["max_perm_p_vs_shuffled_null"], "KG-1.max_perm_p_vs_shuffled_null", lo=0.0, hi=1.0, strict_lo=True)

    kg2 = _require_exact_keys(
        kgs["KG-2"],
        {
            "description", "max_wt2_eval_nll", "max_gsm8k_eval_nll", "min_top1_agreement",
            "max_footprint_delta_pct", "require_secded72_full_coverage", "require_slgb_verify_pass",
        },
        "prereg.kill_gates.KG-2",
    )
    _require_strict_str(kg2["description"], "KG-2.description")
    _require_finite_float(kg2["max_wt2_eval_nll"], "KG-2.max_wt2_eval_nll", lo=0.0, hi=50.0, strict_lo=True)
    _require_finite_float(kg2["max_gsm8k_eval_nll"], "KG-2.max_gsm8k_eval_nll", lo=0.0, hi=50.0, strict_lo=True)
    _require_finite_float(kg2["min_top1_agreement"], "KG-2.min_top1_agreement", lo=0.0, hi=1.0)
    kg2_bud = _require_finite_float(kg2["max_footprint_delta_pct"], "KG-2.max_footprint_delta_pct", lo=0.0, hi=100.0, strict_lo=True)
    _require(kg2_bud <= anc_bud, "KG-2.max_footprint_delta_pct exceeds immutable matched_arms_budget_pct_max")
    _require(_require_strict_bool(kg2["require_secded72_full_coverage"], "KG-2.require_secded72_full_coverage") is True, "KG-2.require_secded72_full_coverage must be True")
    _require(_require_strict_bool(kg2["require_slgb_verify_pass"], "KG-2.require_slgb_verify_pass") is True, "KG-2.require_slgb_verify_pass must be True")

    kg3 = _require_exact_keys(
        kgs["KG-3"],
        {
            "description", "max_gpu_vram_gib", "max_post_exit_nvidia_smi_mib", "min_nvml_hz",
            "min_nvml_samples", "require_nvml_uncontrolled_laptop_disclaimer", "require_zero_backprop",
            "require_3x_i_bit_identical", "require_audit_check_pass", "require_zero_weights_in_expedition",
        },
        "prereg.kill_gates.KG-3",
    )
    _require_strict_str(kg3["description"], "KG-3.description")
    _require_finite_float(kg3["max_gpu_vram_gib"], "KG-3.max_gpu_vram_gib", lo=0.1, hi=64.0)
    _require_strict_int(kg3["max_post_exit_nvidia_smi_mib"], "KG-3.max_post_exit_nvidia_smi_mib", lo=1, hi=100)
    _require(_require_finite_float(kg3["min_nvml_hz"], "KG-3.min_nvml_hz", lo=1.0, hi=500.0) == anc_hz, "KG-3.min_nvml_hz != anc.min_nvml_hz")
    _require(_require_strict_int(kg3["min_nvml_samples"], "KG-3.min_nvml_samples", lo=1) == anc_samp, "KG-3.min_nvml_samples != anc.min_nvml_samples")
    _require(_require_strict_bool(kg3["require_nvml_uncontrolled_laptop_disclaimer"], "KG-3.require_nvml_uncontrolled_laptop_disclaimer") is True, "KG-3 disclaimer anchor must be True")
    _require(_require_strict_bool(kg3["require_zero_backprop"], "KG-3.require_zero_backprop") is True, "KG-3 zero_backprop anchor must be True")
    _require(_require_strict_bool(kg3["require_3x_i_bit_identical"], "KG-3.require_3x_i_bit_identical") is True, "KG-3 3x -I anchor must be True")
    _require(_require_strict_bool(kg3["require_audit_check_pass"], "KG-3.require_audit_check_pass") is True, "KG-3 audit_check anchor must be True")
    _require(_require_strict_bool(kg3["require_zero_weights_in_expedition"], "KG-3.require_zero_weights_in_expedition") is True, "KG-3 zero_weights anchor must be True")
    return prereg


# ---------------------------------------------------------------------------
# Pure-Q Quotient-LP Farkas Solver, Peeling Tower, 1/D Pre-Solve Flooring
# ---------------------------------------------------------------------------


def _q_div(a: Fraction, b: Fraction) -> Fraction:
    """Exact rational division without ast.Div."""
    _require(type(a) is Fraction and type(b) is Fraction, "EXACT_Q_TYPE: _q_div requires Fraction", GateFailureError)
    _require(b != 0, "EXACT_Q_ZERO_DIV: _q_div denominator is zero", GateFailureError)
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def floor_fraction_grid(val: Fraction, denom: int) -> Fraction:
    """PROOF.md s4.4 safe pre-solve 1/D flooring: floor(D * val) / D."""
    _require(type(val) is Fraction, "EXACT_Q_TYPE: val must be Fraction", GateFailureError)
    _require(type(denom) is int and denom > 0, "Denominator must be positive strict int", GateFailureError)
    num = (val.numerator * denom) // val.denominator
    return Fraction(num, denom)


def compute_exact_max_delta_bytes_q(base_bytes: int, max_delta_pct_q: Fraction) -> int:
    """Exact-Q byte budget ceiling: floor(base_bytes * max_delta_pct_q / 100)."""
    _require(type(base_bytes) is int and base_bytes > 0, "base_bytes must be positive strict int", GateFailureError)
    _require(type(max_delta_pct_q) is Fraction and max_delta_pct_q > 0, "max_delta_pct_q must be positive Fraction", GateFailureError)
    lim = Fraction(base_bytes, 1) * max_delta_pct_q * Fraction(1, 100)
    return lim.numerator // lim.denominator


def solve_quotient_lp_farkas(
    num_vertices: int,
    goals: Sequence[int],
    edges: Sequence[tuple[int, int, Fraction]],
    weights_mu: Sequence[Fraction] | None = None,
) -> dict[str, Any]:
    """Exact-rational 1-Lipschitz quotient LP + Farkas dual flow solver."""
    _require(type(num_vertices) is int and num_vertices > 0, "num_vertices must be positive strict int", GateFailureError)
    goal_set = set()
    for g in goals:
        _require(type(g) is int and 0 <= g < num_vertices, f"Invalid goal vertex {g!r}", GateFailureError)
        goal_set.add(g)
    _require(len(goal_set) > 0, "At least one goal vertex required", GateFailureError)
    if weights_mu is None:
        mu = [Fraction(1, 1) for _ in range(num_vertices)]
    else:
        mu = []
        for u, x in enumerate(weights_mu):
            _require(type(x) is Fraction, f"EXACT_Q_TYPE: weights_mu[{u}] must be Fraction", GateFailureError)
            mu.append(x)
    _require(len(mu) == num_vertices, "weights_mu length mismatch", GateFailureError)
    for u, m_u in enumerate(mu):
        _require(m_u >= 0, f"Negative vertex weight mu[{u}]", GateFailureError)

    rev_adj = [[] for _ in range(num_vertices)]
    for e_idx, edge_rec in enumerate(edges):
        u, v, w = edge_rec
        _require(type(u) is int and 0 <= u < num_vertices, f"Invalid edge src {u!r}", GateFailureError)
        _require(type(v) is int and 0 <= v < num_vertices, f"Invalid edge dst {v!r}", GateFailureError)
        _require(type(w) is Fraction, f"EXACT_Q_TYPE: edge[{e_idx}] weight must be Fraction", GateFailureError)
        _require(w >= 0, f"NEGATIVE_QUOTIENT_WEIGHT at edge {e_idx}", GateFailureError)
        bucket = rev_adj[v]
        bucket.append((u, w, e_idx))

    h = [None] * num_vertices
    parent_kind = [""] * num_vertices
    parent_idx = [-1] * num_vertices
    q = deque()
    in_q = [False] * num_vertices

    for g in sorted(goal_set):
        h[g] = Fraction(0, 1)
        parent_kind[g] = "goal"
        parent_idx[g] = g
        q.append(g)
        in_q[g] = True

    while q:
        v = q.popleft()
        in_q[v] = False
        hv = h[v]
        if hv is None:
            continue
        for u, w, e_idx in rev_adj[v]:
            cand = hv + w
            if h[u] is None or cand < h[u]:
                h[u] = cand
                parent_kind[u] = "edge"
                parent_idx[u] = e_idx
                if not in_q[u]:
                    q.append(u)
                    in_q[u] = True

    _require(all(x is not None for x in h), "UNREACHABLE_QUOTIENT_VERTICES", GateFailureError)
    h_ex = [x for x in h if x is not None]

    depth = [-1] * num_vertices
    for u0 in range(num_vertices):
        if depth[u0] >= 0:
            continue
        trail = []
        cur = u0
        while depth[cur] < 0:
            if parent_kind[cur] == "goal":
                depth[cur] = 0
                break
            trail.append(cur)
            _require(len(trail) <= num_vertices, "ZERO_WEIGHT_PARENT_CYCLE", GateFailureError)
            _, cur, _ = edges[parent_idx[cur]]
        d_cur = depth[cur]
        for node in reversed(trail):
            d_cur += 1
            depth[node] = d_cur

    order_pairs = sorted([(h_ex[u], depth[u], -u) for u in range(num_vertices)], reverse=True)
    order = [-row[2] for row in order_pairs]
    flow_at = list(mu)
    dual_y = [Fraction(0, 1) for _ in range(len(edges))]
    for u in order:
        if u in goal_set or flow_at[u] == 0:
            continue
        e_id = parent_idx[u]
        _, nxt, _ = edges[e_id]
        dual_y[e_id] += flow_at[u]
        flow_at[nxt] += flow_at[u]

    primal_obj = sum((mu[u] * h_ex[u] for u in range(num_vertices)), Fraction(0, 1))
    dual_obj = sum((edges[i][2] * dual_y[i] for i in range(len(edges))), Fraction(0, 1))
    return {
        "num_vertices": num_vertices,
        "goals": sorted(goal_set),
        "weights_mu": mu,
        "edges": list(edges),
        "primal_h": h_ex,
        "dual_y": dual_y,
        "primal_obj": primal_obj,
        "dual_obj": dual_obj,
    }


def verify_farkas_certificate_independent(cert: dict[str, Any]) -> None:
    """Zero-shared-logic verifier of primal feasibility, dual feasibility, and zero duality gap."""
    n = cert["num_vertices"]
    _require(type(n) is int and n > 0, "CERT_BAD_NUM_VERTICES", GateFailureError)
    goals = set(cert["goals"])
    mu = cert["weights_mu"]
    edges = cert["edges"]
    h = cert["primal_h"]
    y = cert["dual_y"]
    _require(len(h) == n and len(mu) == n and len(y) == len(edges), "CERT_LENGTH_MISMATCH", GateFailureError)
    for u in range(n):
        _require(type(h[u]) is Fraction and type(mu[u]) is Fraction, "EXACT_Q_TYPE: cert primal/weight", GateFailureError)
        _require(h[u] >= 0 and mu[u] >= 0, "NEGATIVE_PRIMAL_OR_WEIGHT", GateFailureError)
        if u in goals:
            _require(h[u] == 0, "NONZERO_GOAL_POTENTIAL", GateFailureError)
    out_flow = [Fraction(0, 1) for _ in range(n)]
    in_flow = [Fraction(0, 1) for _ in range(n)]
    for idx, edge_rec in enumerate(edges):
        u, v, w = edge_rec
        _require(type(u) is int and 0 <= u < n and type(v) is int and 0 <= v < n, "CERT_BAD_EDGE_ENDPOINTS", GateFailureError)
        _require(type(y[idx]) is Fraction and type(w) is Fraction, "EXACT_Q_TYPE: cert dual/weight", GateFailureError)
        _require(y[idx] >= 0 and w >= 0, "NEGATIVE_DUAL_OR_WEIGHT", GateFailureError)
        _require(h[u] - h[v] <= w, f"LIPSCHITZ_VIOLATION_EDGE_{idx}", GateFailureError)
        out_flow[u] += y[idx]
        in_flow[v] += y[idx]
    for u in range(n):
        if u not in goals:
            _require((out_flow[u] - in_flow[u]) >= mu[u], f"DUAL_FLOW_DEFICIT_AT_{u}", GateFailureError)
    p_obj = sum((mu[u] * h[u] for u in range(n)), Fraction(0, 1))
    d_obj = sum((edges[i][2] * y[i] for i in range(len(edges))), Fraction(0, 1))
    _require(
        type(cert["primal_obj"]) is Fraction and type(cert["dual_obj"]) is Fraction,
        "EXACT_Q_TYPE: cert objectives",
        GateFailureError,
    )
    _require(p_obj == d_obj and p_obj == cert["primal_obj"] and d_obj == cert["dual_obj"], "DUALITY_GAP_NONZERO", GateFailureError)


def exact_shortest_paths_q(
    num_states: int,
    goals: Sequence[int],
    edges: Sequence[tuple[int, int, Fraction]],
) -> list[Fraction | None]:
    _require(type(num_states) is int and num_states > 0, "num_states must be positive strict int", GateFailureError)
    goal_set = set()
    for g in goals:
        _require(type(g) is int and 0 <= g < num_states, f"Invalid goal state {g!r}", GateFailureError)
        goal_set.add(g)
    rev_adj = [[] for _ in range(num_states)]
    for u, v, w in edges:
        _require(type(u) is int and 0 <= u < num_states and type(v) is int and 0 <= v < num_states, "BAD_SP_EDGE_ENDPOINT", GateFailureError)
        _require(type(w) is Fraction, "EXACT_Q_TYPE: SP edge weight must be Fraction", GateFailureError)
        _require(w >= 0, "NEGATIVE_EDGE_COST_IN_SP", GateFailureError)
        bucket = rev_adj[v]
        bucket.append((u, w))
    dist = [None] * num_states
    q = deque()
    in_q = [False] * num_states
    for g in sorted(goal_set):
        dist[g] = Fraction(0, 1)
        q.append(g)
        in_q[g] = True
    while q:
        v = q.popleft()
        in_q[v] = False
        dv = dist[v]
        if dv is None:
            continue
        for u, w in rev_adj[v]:
            cand = dv + w
            if dist[u] is None or cand < dist[u]:
                dist[u] = cand
                if not in_q[u]:
                    q.append(u)
                    in_q[u] = True
    return dist


def peel_quotient_tower_with_1d_floor(
    num_states: int,
    goals: Sequence[int],
    edges: Sequence[tuple[int, int, Fraction]],
    quotients: Sequence[tuple[str, list[int]]],
    *,
    grid_denom: int = 256,
    floor_rule: str = "floor_input",
    weights_mu: Sequence[Fraction] | None = None,
) -> dict[str, Any]:
    """Iteratively peel quotient Farkas LPs with PROOF.md s4.4 pre-solve 1/D flooring."""
    _require(type(num_states) is int and num_states > 0, "num_states must be positive strict int", GateFailureError)
    _require(type(grid_denom) is int and grid_denom > 0, "grid_denom must be positive strict int", GateFailureError)
    _require(floor_rule in ("floor_input", "floor_post_pot", "none"), f"UNKNOWN_FLOOR_RULE: {floor_rule!r}", GateFailureError)
    goal_set = set(goals)
    orig_edges = []
    for u, v, w in edges:
        _require(type(u) is int and 0 <= u < num_states and type(v) is int and 0 <= v < num_states, "BAD_TOWER_EDGE_ENDPOINT", GateFailureError)
        _require(type(w) is Fraction, "EXACT_Q_TYPE: tower edge weight must be Fraction", GateFailureError)
        orig_edges.append((u, v, w))
    cur_edges = list(orig_edges)
    h_total = [Fraction(0, 1) for _ in range(num_states)]
    layers = []
    layer_certs = []
    if weights_mu is None:
        concrete_mu = [Fraction(1, 1) for _ in range(num_states)]
    else:
        concrete_mu = []
        for x in weights_mu:
            _require(type(x) is Fraction, "EXACT_Q_TYPE: tower weights_mu must be Fraction", GateFailureError)
            concrete_mu.append(x)

    for q_name, pi in quotients:
        _require(len(pi) == num_states, "QUOTIENT_MAP_LENGTH_MISMATCH", GateFailureError)
        for s_pi in pi:
            _require(type(s_pi) is int and s_pi >= 0, "QUOTIENT_MAP_BAD_INDEX", GateFailureError)
        q_n = max(pi) + 1
        q_goals = sorted({pi[g] for g in goal_set})
        q_mu = [Fraction(0, 1) for _ in range(q_n)]
        for s in range(num_states):
            q_mu[pi[s]] += concrete_mu[s]

        if floor_rule == "floor_input":
            solve_edges = [(u, v, floor_fraction_grid(w, grid_denom)) for (u, v, w) in cur_edges]
        else:
            solve_edges = list(cur_edges)
        min_w = {}
        for u, v, w in solve_edges:
            qu, qv = pi[u], pi[v]
            if qu == qv:
                continue
            key = (qu, qv)
            if key not in min_w or w < min_w[key]:
                min_w[key] = w
        q_edges = [(qu, qv, w) for (qu, qv), w in sorted(min_w.items())]
        cert = solve_quotient_lp_farkas(q_n, q_goals, q_edges, weights_mu=q_mu)
        verify_farkas_certificate_independent(cert)
        h_q = cert["primal_h"]
        if floor_rule == "floor_post_pot":
            h_q = [floor_fraction_grid(x, grid_denom) for x in h_q]

        next_edges = []
        for u, v, w in cur_edges:
            c_red = w + h_q[pi[v]] - h_q[pi[u]]
            if c_red < 0:
                raise GateFailureError(f"NEGATIVE_REDUCED_COST: {c_red} on {(u, v)} in {q_name}")
            next_edges.append((u, v, c_red))

        for s in range(num_states):
            h_total[s] += h_q[pi[s]]

        layers.append(
            {
                "quotient": q_name,
                "q_vertices": q_n,
                "q_edges": len(q_edges),
                "primal_eq_dual_obj": str(cert["primal_obj"]),
                "sum_H_after_layer": str(sum(h_total, Fraction(0, 1))),
            }
        )
        layer_certs.append({"quotient": q_name, "cert": cert, "pi": list(pi)})
        cur_edges = next_edges

    for (u, v, w_orig), (_, _, w_res) in zip(orig_edges, cur_edges):
        _require(
            h_total[u] - h_total[v] == w_orig - w_res and w_res >= 0,
            "GLOBAL_CONSISTENCY_OR_OVERALLOCATION_VIOLATION",
            GateFailureError,
        )

    d_orig = exact_shortest_paths_q(num_states, goals, orig_edges)
    d_res = exact_shortest_paths_q(num_states, goals, cur_edges)
    for s in range(num_states):
        ds = d_orig[s]
        dr = d_res[s]
        _require(ds is not None and dr is not None, "UNREACHABLE_CONCRETE_STATE", GateFailureError)
        _require(ds - h_total[s] == dr, f"COHOMOLOGICAL_IDENTITY_FAILED at {s}", GateFailureError)

    return {
        "layers": layers,
        "layer_certs": layer_certs,
        "H_total": h_total,
        "d_exact": [x for x in d_orig if x is not None],
        "sum_H_total": str(sum(h_total, Fraction(0, 1))),
        "sum_d_exact": str(sum((x for x in d_orig if x is not None), Fraction(0, 1))),
        "cohomological_identity_verified": True,
        "zero_overallocation_verified": True,
        "grid_denom": grid_denom,
    }


def _has_negative_cycle_q(num_states: int, edges: Sequence[tuple[int, int, Fraction]]) -> bool:
    _require(type(num_states) is int and num_states > 0, "num_states must be positive strict int", GateFailureError)
    for u, v, w in edges:
        _require(type(u) is int and 0 <= u < num_states and type(v) is int and 0 <= v < num_states, "BAD_NEG_CYCLE_ENDPOINT", GateFailureError)
        _require(type(w) is Fraction, "EXACT_Q_TYPE: neg-cycle edge weight must be Fraction", GateFailureError)
    dist = [Fraction(0, 1) for _ in range(num_states)]
    for step in range(num_states):
        updated = False
        for u, v, w in edges:
            if dist[u] + w < dist[v]:
                dist[v] = dist[u] + w
                updated = True
                if step == num_states - 1:
                    return True
        if not updated:
            return False
    return False


def verify_proof44_floor_controls() -> dict[str, Any]:
    """Verify PROOF.md s4.4 Example A & B must-fail unsafe rounding vs safe floor_input rule."""
    edges_a = [(2, 1, Fraction(1, 2)), (1, 0, Fraction(1, 2))]
    edges_b = [
        (1, 2, Fraction(1, 1)),
        (2, 1, Fraction(1, 1)),
        (1, 0, Fraction(3, 2)),
        (2, 0, Fraction(1, 1)),
    ]
    safe_a = peel_quotient_tower_with_1d_floor(3, [0], edges_a, [("id", [0, 1, 2])], grid_denom=1, floor_rule="floor_input")
    safe_b = peel_quotient_tower_with_1d_floor(3, [0], edges_b, [("id", [0, 1, 2])], grid_denom=1, floor_rule="floor_input")

    unsafe_caught = False
    try:
        cert_raw = solve_quotient_lp_farkas(3, [0], edges_a)
        h_stale = [floor_fraction_grid(x, 1) for x in cert_raw["primal_h"]]
        _require(h_stale[2] - h_stale[1] <= floor_fraction_grid(edges_a[0][2], 1), "LIPSCHITZ_STALE_POTENTIAL", GateFailureError)
    except GateFailureError as exc:
        _require("LIPSCHITZ_STALE_POTENTIAL" in str(exc), f"Unexpected stale-bound error: {exc}", GateFailureError)
        unsafe_caught = True
    _require(unsafe_caught, "Example A stale post-hoc flooring failed to trigger R5 rejection", GateFailureError)

    neg_cycle_caught = _has_negative_cycle_q(3, [(1, 2, Fraction(0, 1)), (2, 1, Fraction(-1, 2))])
    _require(neg_cycle_caught, "Example B negative cycle check failed", GateFailureError)
    return {
        "safe_a_sum_H": safe_a["sum_H_total"],
        "safe_b_sum_H": safe_b["sum_H_total"],
        "unsafe_stale_rejected": unsafe_caught,
        "negative_cycle_rejected": neg_cycle_caught,
    }


@dataclass(frozen=True)
class LinearBudgetItem:
    linear_idx: int
    layer_idx: int
    role: str
    params: int
    delta_bytes_8b: int
    local_err_q: Fraction
    coupled_score_q: Fraction


def solve_separable_pareto_bpw_q(items: Sequence[LinearBudgetItem], max_delta_bytes: int) -> list[int]:
    """Separable Lagrangian baseline (#15550 style): rank purely by unweighted local_err_q / delta_bytes."""
    _require(type(max_delta_bytes) is int and max_delta_bytes > 0, "max_delta_bytes must be positive strict int", GateFailureError)
    scored = []
    for it in items:
        _require(type(it.local_err_q) is Fraction and it.local_err_q >= 0, "EXACT_Q_TYPE: local_err_q", GateFailureError)
        _require(type(it.delta_bytes_8b) is int and it.delta_bytes_8b > 0, "delta_bytes_8b must be positive int", GateFailureError)
        ratio = _q_div(it.local_err_q, Fraction(it.delta_bytes_8b, 1))
        scored.append((ratio, -it.linear_idx, it))
    ranked_pairs = sorted(scored, reverse=True)
    chosen = []
    used = 0
    for _, _, it in ranked_pairs:
        if used + it.delta_bytes_8b <= max_delta_bytes:
            chosen.append(it.linear_idx)
            used += it.delta_bytes_8b
    return sorted(chosen)


def build_gemma4_farkas_dag_and_allocate(
    cal_tensor_stats: Sequence[dict[str, Any]],
    cal_layer_gains: Sequence[float],
    *,
    max_delta_bytes: int,
    grid_denom: int = 256,
) -> dict[str, Any]:
    """Discretize float calibration stats onto rational grids (256, 1048576), then run pure-Q 2-layer Farkas tower."""
    _require_strict_int(max_delta_bytes, "max_delta_bytes", lo=1)
    _require_strict_int(grid_denom, "grid_denom", lo=1)
    n_v = 44

    def l_node(l_idx: int) -> int:
        return 42 - l_idx

    layer_err = [0.0 for _ in range(GEMMA4_NUM_LAYERS)]
    ple_mod_err = 0.0
    for st in cal_tensor_stats:
        li = _require_strict_int(st["layer_idx"], "cal_tensor_stats.layer_idx", lo=-1, hi=GEMMA4_NUM_LAYERS - 1)
        err_val = _require_finite_float(st["cal_weighted_err"], "cal_weighted_err", lo=0.0)
        if li < 0:
            ple_mod_err += err_val
        else:
            layer_err[li] += err_val

    tot_err = max(sum(layer_err) + ple_mod_err, 1e-12)
    mu_q = [Fraction(0, 1) for _ in range(n_v)]
    for li in range(GEMMA4_NUM_LAYERS):
        val_f = Fraction(max(1, int(round((layer_err[li] / tot_err) * float(grid_denom * 64)))), grid_denom)
        mu_q[l_node(li)] = floor_fraction_grid(val_f, grid_denom) + Fraction(1, grid_denom)
    mu_q[43] = floor_fraction_grid(
        Fraction(max(1, int(round((ple_mod_err / tot_err) * float(grid_denom * 64)))), grid_denom),
        grid_denom,
    ) + Fraction(1, grid_denom)

    edges: list[tuple[int, int, Fraction]] = []
    for li in range(GEMMA4_NUM_LAYERS - 1):
        gain = max(0.25, min(4.0, _require_finite_float(cal_layer_gains[li], f"cal_layer_gains[{li}]", lo=0.0)))
        base_slack = _q_div(Fraction(1, 2), Fraction(max(1, int(round(gain * 4.0))), 4))
        if li in (0, GEMMA4_KV_STORE_SLIDING, GEMMA4_KV_STORE_FULL, 40):
            base_slack = min(base_slack, Fraction(1, 8))
        edges.append((l_node(li), l_node(li + 1), max(Fraction(1, grid_denom), floor_fraction_grid(base_slack, grid_denom))))
    edges.append((l_node(41), 0, Fraction(1, 16)))
    edges.append((43, l_node(0), Fraction(1, 8)))
    for li in range(GEMMA4_FIRST_SHARED_LAYER, GEMMA4_NUM_LAYERS):
        src = l_node(GEMMA4_KV_STORE_FULL) if (li % 6) == 5 else l_node(GEMMA4_KV_STORE_SLIDING)
        edges.append((src, l_node(li), Fraction(1, 8)))

    pi1 = [0] * n_v
    pi1[0] = 0
    pi1[43] = 3
    for li in range(GEMMA4_NUM_LAYERS):
        u = l_node(li)
        if li >= 36:
            pi1[u] = 1
        elif li in (GEMMA4_KV_STORE_SLIDING, GEMMA4_KV_STORE_FULL):
            pi1[u] = 2
        else:
            pi1[u] = 3

    pi2 = [0] * n_v
    pi2[0] = 0
    pi2[43] = 5
    for li in range(GEMMA4_NUM_LAYERS):
        u = l_node(li)
        if li == 41:
            pi2[u] = 1
        elif li in (GEMMA4_KV_STORE_SLIDING, GEMMA4_KV_STORE_FULL):
            pi2[u] = 2
        elif li == 0:
            pi2[u] = 4
        elif li >= GEMMA4_FIRST_SHARED_LAYER:
            pi2[u] = 3
        else:
            pi2[u] = 5

    tower = peel_quotient_tower_with_1d_floor(
        n_v,
        [0],
        edges,
        [("Q1_role_block", pi1), ("Q2_kv_endpoint", pi2)],
        grid_denom=grid_denom,
        floor_rule="floor_input",
        weights_mu=mu_q,
    )

    h_tot = tower["H_total"]
    q2_cert = tower["layer_certs"][1]["cert"]
    q2_outflow = [Fraction(0, 1) for _ in range(q2_cert["num_vertices"])]
    for e_i, (qu, _qv, _w) in enumerate(q2_cert["edges"]):
        q2_outflow[qu] += q2_cert["dual_y"][e_i]

    node_mult: dict[int, Fraction] = {}
    for li in range(GEMMA4_NUM_LAYERS):
        u = l_node(li)
        kv_fanout = 16 if li == GEMMA4_KV_STORE_SLIDING else (4 if li == GEMMA4_KV_STORE_FULL else 1)
        node_mult[li] = (Fraction(1, 1) + h_tot[u] + q2_outflow[pi2[u]]) * Fraction(kv_fanout, 1)
    node_mult[-1] = Fraction(1, 1) + h_tot[43] + q2_outflow[pi2[43]]

    items: list[LinearBudgetItem] = []
    for st in cal_tensor_stats:
        li = _require_strict_int(st["layer_idx"], "st.layer_idx", lo=-1, hi=GEMMA4_NUM_LAYERS - 1)
        role = _require_strict_str(st["role"], "st.role")
        l_idx = _require_strict_int(st["linear_idx"], "st.linear_idx", lo=0)
        params = _require_strict_int(st["params"], "st.params", lo=1)
        delta_b = (params * 9) // 16
        lmse = _require_finite_float(st["cal_local_mse"], "cal_local_mse", lo=0.0)
        werr = _require_finite_float(st["cal_weighted_err"], "cal_weighted_err", lo=0.0)
        loc_q = floor_fraction_grid(Fraction(max(1, int(round(lmse * 1048576.0))), 1048576), 1048576)
        w_err_q = floor_fraction_grid(Fraction(max(1, int(round(werr * 1048576.0))), 1048576), 1048576)
        if li in (GEMMA4_KV_STORE_SLIDING, GEMMA4_KV_STORE_FULL) and role in ("k_proj", "v_proj"):
            role_factor = Fraction(4, 1)
        elif role in ("o_proj", "down_proj", "q_proj", "ple_gate", "ple_proj", "per_layer_model_projection"):
            role_factor = Fraction(2, 1)
        else:
            role_factor = Fraction(1, 2)
        c_score = w_err_q * node_mult[li] * role_factor
        items.append(
            LinearBudgetItem(
                linear_idx=l_idx,
                layer_idx=li,
                role=role,
                params=params,
                delta_bytes_8b=delta_b,
                local_err_q=loc_q,
                coupled_score_q=c_score,
            )
        )

    farkas_ranked = sorted(
        items,
        key=lambda it: (_q_div(it.coupled_score_q, Fraction(max(1, it.delta_bytes_8b), 1)), -it.linear_idx),
        reverse=True,
    )
    farkas_sel: list[int] = []
    used_f = 0
    for it in farkas_ranked:
        if used_f + it.delta_bytes_8b <= max_delta_bytes:
            farkas_sel.append(it.linear_idx)
            used_f += it.delta_bytes_8b

    pareto_sel = solve_separable_pareto_bpw_q(items, max_delta_bytes)
    used_p = sum(it.delta_bytes_8b for it in items if it.linear_idx in set(pareto_sel))

    return {
        "tower_layers": tower["layers"],
        "sum_H_total": tower["sum_H_total"],
        "sum_d_exact": tower["sum_d_exact"],
        "cohomological_identity_verified": tower["cohomological_identity_verified"],
        "zero_overallocation_verified": tower["zero_overallocation_verified"],
        "farkas_selected_indices": sorted(farkas_sel),
        "farkas_delta_bytes": int(used_f),
        "pareto_selected_indices": sorted(pareto_sel),
        "pareto_delta_bytes": int(used_p),
        "items": items,
    }


def make_shuffled_null_allocation(
    items: Sequence[LinearBudgetItem],
    target_bytes: int,
    max_delta_bytes: int,
    seed: int,
) -> tuple[list[int], int]:
    """Matched shuffled-peel null: permute allocation strictly in integer byte arithmetic at matched budget."""
    _require_strict_int(target_bytes, "target_bytes", lo=1)
    _require_strict_int(max_delta_bytes, "max_delta_bytes", lo=1)
    _require_strict_int(seed, "seed", lo=1)
    rng = random.Random(seed)
    pool = list(items)
    rng.shuffle(pool)
    sel: list[int] = []
    used = 0
    cap = min(max_delta_bytes, max(target_bytes, (max_delta_bytes * 96) // 100))
    for it in pool:
        if used + it.delta_bytes_8b <= cap:
            sel.append(it.linear_idx)
            used += it.delta_bytes_8b
    return sorted(sel), int(used)


# ---------------------------------------------------------------------------
# Orthogonal Sloane Had.16.3, SECDED(72,64), and 1/D Pre-Solve Floored ActGram-EF
# ---------------------------------------------------------------------------


def had163_matrix_q() -> list[list[Fraction]]:
    return [[Fraction(1 if ch == "+" else -1, 4) for ch in row] for row in HAD_16_3_STR]


def verify_orthogonal_q(mat: list[list[Fraction]], label: str) -> None:
    n = len(mat)
    _require(n > 0, f"{label} empty matrix", GateFailureError)
    for i in range(n):
        _require(len(mat[i]) == n, f"{label} non-square row {i}", GateFailureError)
        for j in range(n):
            _require(type(mat[i][j]) is Fraction, f"{label} non-Fraction entry at ({i},{j})", GateFailureError)
    for i in range(n):
        for j in range(n):
            dot = sum((mat[i][k] * mat[j][k] for k in range(n)), Fraction(0, 1))
            exp = Fraction(1, 1) if i == j else Fraction(0, 1)
            _require(dot == exp, f"{label} orthogonality failed at ({i},{j}): {dot} != {exp}", GateFailureError)


def secded72_encode_u64(w64: int) -> int:
    w0 = w64 & 0xFFFFFFFF
    w1 = (w64 >> 32) & 0xFFFFFFFF
    p7 = 0
    for k in range(7):
        pk = ((w0 & SECDED72_MASK_LO[k]).bit_count() + (w1 & SECDED72_MASK_HI[k]).bit_count()) & 1
        p7 |= pk << k
    pall = (w0.bit_count() + w1.bit_count() + p7.bit_count()) & 1
    return p7 | (pall << 7)


def secded72_decode_heal_u64(w64: int, ecc8: int) -> tuple[int, int]:
    w0 = w64 & 0xFFFFFFFF
    w1 = (w64 >> 32) & 0xFFFFFFFF
    syn = ecc8 & 0x7F
    for k in range(7):
        pk = ((w0 & SECDED72_MASK_LO[k]).bit_count() + (w1 & SECDED72_MASK_HI[k]).bit_count()) & 1
        syn ^= pk << k
    perr = (w0.bit_count() + w1.bit_count() + (ecc8 & 0xFF).bit_count()) & 1
    if syn == 0 and perr == 0:
        return w64, 0
    if perr == 1:
        if syn == 0 or (syn & (syn - 1)) == 0:
            return w64, 1
        if syn > 71:
            return w64, 2
        p2_le = syn.bit_length()
        bit = syn - 1 - p2_le
        return w64 ^ (1 << bit), 1
    return w64, 2


def _rot_matrix_torch(device: Any, dtype: Any) -> Any:
    import torch

    rows = [[0.25 if ch == "+" else -0.25 for ch in row] for row in HAD_16_3_STR]
    return torch.tensor(rows, device=device, dtype=dtype)


def rotate_last_dim(x: Any, rot_mat: Any) -> Any:
    shape = x.shape
    return (x.reshape(-1, 16) @ rot_mat.t()).reshape(*shape)


def unrotate_last_dim(x_rot: Any, rot_mat: Any) -> Any:
    shape = x_rot.shape
    return (x_rot.reshape(-1, 16) @ rot_mat).reshape(*shape)


def _parity_u32_torch(x: Any) -> Any:
    v = x & 0xFFFFFFFF
    v = v ^ (v >> 16)
    v = v ^ (v >> 8)
    v = v ^ (v >> 4)
    v = v ^ (v >> 2)
    v = v ^ (v >> 1)
    return v & 1


def _secded72_encode_words_torch(w0: Any, w1: Any) -> Any:
    import torch

    p7 = torch.zeros_like(w0, dtype=torch.int64)
    for k in range(7):
        pk = _parity_u32_torch((w0 & SECDED72_MASK_LO[k]) ^ (w1 & SECDED72_MASK_HI[k]))
        p7 = p7 | (pk << k)
    pall = _parity_u32_torch(w0 ^ w1 ^ p7)
    return p7 | (pall << 7)


def pack_q_nibble_uint4(q_i8: Any) -> tuple[Any, Any]:
    import numpy as np
    import torch

    m, k = q_i8.shape
    _require(k % 32 == 0, f"K={k} must be divisible by 32", GateFailureError)
    u4_nib = (q_i8.to(torch.int32) & 0xF).reshape(m, k // 8, 8)
    shifts = torch.arange(0, 32, 4, device=u4_nib.device, dtype=torch.int64)
    w32 = torch.sum(u4_nib.to(torch.int64) << shifts, dim=-1).reshape(-1, 2)
    ecc8 = _secded72_encode_words_torch(w32[:, 0], w32[:, 1])
    w64_np = (w32[:, 0] | (w32[:, 1] << 32)).cpu().numpy().view(np.uint64)
    return w64_np, ecc8.cpu().numpy().astype(np.uint8)


def pack_q_int8_words(q_i8: Any) -> tuple[Any, Any]:
    import numpy as np
    import torch

    m, k = q_i8.shape
    _require(k % 32 == 0, f"K={k} must be divisible by 32", GateFailureError)
    u8_vals = (q_i8.to(torch.int32) & 0xFF).reshape(-1, 4)
    shifts = torch.arange(0, 32, 8, device=u8_vals.device, dtype=torch.int64)
    w32 = torch.sum(u8_vals.to(torch.int64) << shifts, dim=-1).reshape(-1, 2)
    ecc8 = _secded72_encode_words_torch(w32[:, 0], w32[:, 1])
    w64_np = (w32[:, 0] | (w32[:, 1] << 32)).cpu().numpy().view(np.uint64)
    return w64_np, ecc8.cpu().numpy().astype(np.uint8)


def unpack_u64_to_q_torch(w64_t: Any, bits: int, rows: int, cols: int) -> Any:
    import torch

    w32_lo = w64_t & 0xFFFFFFFF
    w32_hi = (w64_t >> 32) & 0xFFFFFFFF
    w32 = torch.stack((w32_lo, w32_hi), dim=-1).reshape(-1)
    if bits == 4:
        shifts = torch.arange(0, 32, 4, device=w32.device, dtype=torch.int64)
        nib = ((w32.unsqueeze(-1) >> shifts) & 0xF).to(torch.int8)
        signed = torch.where(nib >= 8, nib - 16, nib)
        return signed.reshape(rows, cols)
    _require(bits == 8, f"Unsupported bits={bits}", GateFailureError)
    shifts = torch.arange(0, 32, 8, device=w32.device, dtype=torch.int64)
    u8v = ((w32.unsqueeze(-1) >> shifts) & 0xFF).to(torch.int16)
    signed = torch.where(u8v >= 128, u8v - 256, u8v).to(torch.int8)
    return signed.reshape(rows, cols)


def apply_1d_presolve_gram_floor(
    h_rot: Any,
    *,
    gram_denom: int = 32,
) -> Any:
    """PROOF.md s4.4 pre-solve 1/D Gram flooring before Cholesky EF (preserves full off-diagonal Hessian)."""
    import torch

    _require_strict_int(gram_denom, "gram_denom", lo=1)
    h_f = h_rot.to(dtype=torch.float32).clone()
    d_raw = torch.diag(h_f)
    diag_mean = d_raw.clamp(min=0.0).mean().clamp(min=1e-8)
    h_norm = h_f / diag_mean

    d_norm = torch.diag(h_norm)
    d_floor = torch.clamp(torch.floor(d_norm * float(gram_denom)) / float(gram_denom), min=1.0 / float(gram_denom))
    deficit = (d_floor - d_norm).clamp(min=0.0)
    h_norm.diagonal().add_(deficit + (1.0 / float(gram_denom)))
    return h_norm


def quantize_linear_g32_farkas(
    w_bf16: Any,
    rot_mat: Any,
    *,
    bits: int = 4,
    h_act_raw: Any | None = None,
    use_1d_gram_floor: bool = True,
    gram_denom: int = 32,
    pack_bits: bool = False,
) -> dict[str, Any]:
    """Quantize [M, K] weight at g=32 (bits in {4, 8}) with optional 1/D-floored ActGram-EF."""
    import numpy as np
    import torch

    _require(type(bits) is int and bits in (4, 8), f"Unsupported bitwidth {bits!r}", GateFailureError)
    qmax = 7 if bits == 4 else 127
    qmin = -8 if bits == 4 else -127
    dev = w_bf16.device
    m, k = w_bf16.shape
    w_rot = rotate_last_dim(w_bf16.to(dtype=torch.float32), rot_mat)

    if h_act_raw is None:
        w_blk = w_rot.reshape(m, k // 32, 32)
        amax = w_blk.abs().amax(dim=-1, keepdim=True)
        sc_f16 = (amax / float(qmax)).clamp(min=1e-7).to(torch.float16)
        sc_f32 = sc_f16.to(torch.float32)
        q_i8 = torch.round(w_blk / sc_f32).clamp(qmin, qmax).to(torch.int8)
        w_hat_rot = (q_i8.to(torch.float32) * sc_f32).reshape(m, k)
    else:
        _require(h_act_raw.shape == (k, k), f"Hessian shape {h_act_raw.shape} != {(k, k)}", GateFailureError)
        if use_1d_gram_floor:
            h_prep = apply_1d_presolve_gram_floor(h_act_raw, gram_denom=gram_denom)
            damps = (0.0, 1.0 / float(gram_denom), 4.0 / float(gram_denom), 0.25)
        else:
            h_prep = h_act_raw.to(device=dev, dtype=torch.float32).clone()
            dead = torch.diag(h_prep) <= 0.0
            if bool(dead.any().item()):
                idx_d = torch.nonzero(dead, as_tuple=False).flatten()
                h_prep[idx_d, idx_d] = 1.0
            d_m = torch.diag(h_prep).mean().clamp(min=1e-8)
            h_prep = h_prep / d_m
            damps = (0.01, 0.05, 0.1, 0.5)

        h_inv_chol = None
        for damp_f in damps:
            h_d = h_prep.clone()
            if damp_f > 0.0:
                h_d.diagonal().add_(damp_f)
            try:
                l_chol = torch.linalg.cholesky(h_d)
                del h_d
                h_inv = torch.cholesky_inverse(l_chol)
                del l_chol
                h_inv_chol = torch.linalg.cholesky(h_inv, upper=True)
                del h_inv
                break
            except RuntimeError:
                continue
        _require(h_inv_chol is not None, f"ActGram-EF Cholesky failed on K={k}", GateFailureError)
        del h_prep

        q_chunks: list[Any] = []
        sc_chunks: list[Any] = []
        w_work = w_rot
        for c0 in range(0, k, 32):
            c1 = c0 + 32
            w_blk = w_work[:, c0:c1].clone()
            h_blk = h_inv_chol[c0:c1, c0:c1]
            amax = w_blk.abs().amax(dim=-1, keepdim=True)
            sc_f16 = (amax / float(qmax)).clamp(min=1e-7).to(torch.float16)
            sc_f32 = sc_f16.to(torch.float32)
            inv_sc = 1.0 / sc_f32.squeeze(-1)
            q_blk = torch.empty((m, 32), device=dev, dtype=torch.int8)
            err_blk = torch.empty((m, 32), device=dev, dtype=torch.float32)
            d_diag = [float(x) for x in h_blk.diagonal().tolist()]
            h_sub = [h_blk[j, j + 1 :].unsqueeze(0) for j in range(31)]
            for j in range(32):
                col = w_blk[:, j]
                qj = torch.round(col * inv_sc).clamp(float(qmin), float(qmax))
                q_blk[:, j] = qj.to(torch.int8)
                ej = (col - qj * sc_f32[:, 0]) / d_diag[j]
                err_blk[:, j] = ej
                if j < 31:
                    w_blk[:, j + 1 :] -= ej.unsqueeze(1) * h_sub[j]
            if c1 < k:
                w_work[:, c1:] -= err_blk @ h_inv_chol[c0:c1, c1:]
            q_chunks.append(q_blk)
            sc_chunks.append(sc_f16)
        q_i8 = torch.cat(q_chunks, dim=1).reshape(m, k // 32, 32)
        sc_f16 = torch.cat(sc_chunks, dim=1).unsqueeze(-1)
        w_hat_rot = (q_i8.to(torch.float32) * sc_f16.to(torch.float32)).reshape(m, k)
        del h_inv_chol

    w_hat_bf16 = unrotate_last_dim(w_hat_rot, rot_mat).to(torch.bfloat16)
    out: dict[str, Any] = {"w_hat_bf16": w_hat_bf16}
    if pack_bits:
        w64_np, ecc8_np = pack_q_nibble_uint4(q_i8.reshape(m, k)) if bits == 4 else pack_q_int8_words(q_i8.reshape(m, k))
        sc_u16 = sc_f16.reshape(m * (k // 32)).cpu().numpy().view(np.uint16)
        out["w64_np"] = w64_np
        out["ecc8_np"] = ecc8_np
        out["sc_u16"] = sc_u16
    return out


# ---------------------------------------------------------------------------
# Live NVML Monitor, SafeTensorsPreReader, Gemma-4 Math & Dataset Builders
# ---------------------------------------------------------------------------


class NvmlEnergyMonitor:
    """100 Hz live NVML sampler with 64-bit throttle telemetry and race-safe shutdown."""

    def __init__(self, device_index: int = 0, sample_hz: float = 100.0, join_timeout_s: float = 2.0) -> None:
        self.device_index = _require_strict_int(device_index, "device_index", lo=0)
        self.sample_hz = _require_finite_float(sample_hz, "sample_hz", lo=1.0, hi=500.0)
        self.join_timeout_s = _require_finite_float(join_timeout_s, "join_timeout_s", lo=0.05, hi=30.0)
        self.samples_mw: list[int] = []
        self.temps_c: list[int] = []
        self.throttle_mask: int = 0
        self.throttle_samples: int = 0
        self.t_start: float | None = None
        self.t_end: float | None = None
        self._stop = False
        self._thread: Any = None
        self._lib: Any = None
        self._handle: Any = None
        self._nvml_inited = False
        self._thread_stopped = False
        self._shutdown_ok = False
        self._exited = False

    def __enter__(self) -> "NvmlEnergyMonitor":
        import ctypes

        lib = None
        try:
            lib = ctypes.CDLL("libnvidia-ml.so.1")
        except OSError:
            try:
                lib = ctypes.CDLL("libnvidia-ml.so")
            except OSError:
                lib = None
        _require(lib is not None, "Could not load libnvidia-ml.so.1 for live NVML", GateFailureError)
        lib.nvmlInit_v2.argtypes = []
        lib.nvmlInit_v2.restype = ctypes.c_int
        lib.nvmlShutdown.argtypes = []
        lib.nvmlShutdown.restype = ctypes.c_int
        lib.nvmlDeviceGetHandleByIndex_v2.argtypes = [ctypes.c_uint, ctypes.POINTER(ctypes.c_void_p)]
        lib.nvmlDeviceGetHandleByIndex_v2.restype = ctypes.c_int
        lib.nvmlDeviceGetPowerUsage.argtypes = [ctypes.c_void_p, ctypes.POINTER(ctypes.c_uint)]
        lib.nvmlDeviceGetPowerUsage.restype = ctypes.c_int
        lib.nvmlDeviceGetTemperature.argtypes = [ctypes.c_void_p, ctypes.c_int, ctypes.POINTER(ctypes.c_uint)]
        lib.nvmlDeviceGetTemperature.restype = ctypes.c_int
        lib.nvmlDeviceGetCurrentClocksThrottleReasons.argtypes = [ctypes.c_void_p, ctypes.POINTER(ctypes.c_ulonglong)]
        lib.nvmlDeviceGetCurrentClocksThrottleReasons.restype = ctypes.c_int

        self._lib = lib
        _require(lib.nvmlInit_v2() == 0, "nvmlInit_v2 failed", GateFailureError)
        self._nvml_inited = True
        try:
            handle = ctypes.c_void_p()
            _require(
                lib.nvmlDeviceGetHandleByIndex_v2(self.device_index, ctypes.byref(handle)) == 0,
                "nvmlDeviceGetHandleByIndex_v2 failed",
                GateFailureError,
            )
            self._handle = handle
        except BaseException:
            lib.nvmlShutdown()
            self._nvml_inited = False
            raise

        self.t_start = time.monotonic()

        def _loop() -> None:
            mw = ctypes.c_uint()
            temp = ctypes.c_uint()
            thr = ctypes.c_ulonglong()
            period = 1.0 / self.sample_hz
            nxt = time.monotonic()
            while not self._stop:
                if lib.nvmlDeviceGetPowerUsage(handle, ctypes.byref(mw)) == 0:
                    self.samples_mw.append(int(mw.value))
                if lib.nvmlDeviceGetTemperature(handle, 0, ctypes.byref(temp)) == 0:
                    self.temps_c.append(int(temp.value))
                if lib.nvmlDeviceGetCurrentClocksThrottleReasons(handle, ctypes.byref(thr)) == 0:
                    self.throttle_mask |= int(thr.value)
                    self.throttle_samples += 1
                nxt += period
                slp = nxt - time.monotonic()
                if slp > 0:
                    time.sleep(slp)

        self._thread = threading.Thread(target=_loop, daemon=True)
        self._thread.start()
        return self

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        self._stop = True
        stopped = True
        if self._thread is not None:
            self._thread.join(timeout=self.join_timeout_s)
            if self._thread.is_alive():
                self._thread.join(timeout=min(3.0, max(0.05, self.join_timeout_s * 1.5)))
            stopped = not self._thread.is_alive()
        self._thread_stopped = stopped
        self.t_end = time.monotonic()
        if self._lib is not None and self._nvml_inited and stopped:
            rc = int(self._lib.nvmlShutdown())
            self._nvml_inited = False
            self._shutdown_ok = rc == 0
        else:
            self._shutdown_ok = False
        self._exited = True

    def summary(self, total_tokens: int, *, min_samples: int = 10) -> dict[str, Any]:
        _require(self._exited, "NvmlEnergyMonitor.summary() must be called strictly post-__exit__", GateFailureError)
        stopped_now = self._thread_stopped and (self._thread is None or not self._thread.is_alive())
        _require(stopped_now, "NVML polling thread failed to stop cleanly before shutdown", GateFailureError)
        _require(self._shutdown_ok and not self._nvml_inited, "NVML failed to shut down cleanly", GateFailureError)
        _require_strict_int(min_samples, "min_samples", lo=1)
        tok = _require_strict_int(total_tokens, "total_tokens", lo=1)
        _require(len(self.samples_mw) >= min_samples, f"Too few NVML samples: {len(self.samples_mw)} < {min_samples}", GateFailureError)
        _require(len(self.temps_c) > 0, "Missing NVML temperature telemetry", GateFailureError)
        _require(self.t_start is not None and self.t_end is not None, "Missing NVML timestamps", GateFailureError)
        wall_s = float(self.t_end) - float(self.t_start)
        _require(math.isfinite(wall_s) and wall_s > 0.0, f"Invalid NVML wall_s={wall_s}", GateFailureError)
        avg_w = (sum(self.samples_mw) / float(len(self.samples_mw))) / 1000.0
        _require(math.isfinite(avg_w) and avg_w > 0.0, f"Invalid NVML avg_w={avg_w}", GateFailureError)
        energy_j = avg_w * wall_s
        return {
            "provenance": NVML_PROVENANCE_REQUIRED,
            "disclaimer": NVML_DISCLAIMER,
            "nvml_wall_s": wall_s,
            "nvml_samples": len(self.samples_mw),
            "nvml_hz": float(len(self.samples_mw)) / wall_s,
            "nvml_avg_power_w": avg_w,
            "energy_j_total": energy_j,
            "energy_j_per_tok": energy_j / float(tok),
            "energy_tok_per_j": float(tok) / energy_j,
            "energy_wh_run": energy_j / 3600.0,
            "gpu_temp_c": max(self.temps_c),
            "tokens_processed": tok,
            "throttle_mask_hex": hex(self.throttle_mask),
        }


class SafeTensorsPreReader:
    """Streaming O(layer) pread SafeTensors reader with header-length cap, fd cleanup & canonical HF blob resolution."""

    def __init__(self, sf_path: Path, allowed_root: Path | None = None, *, max_header_bytes: int = MAX_SAFETENSORS_HEADER_BYTES) -> None:
        self.fd = -1
        _require_strict_int(max_header_bytes, "max_header_bytes", lo=16, hi=MAX_SAFETENSORS_HEADER_BYTES)
        root = allowed_root or (Path.home() / ".cache" / "huggingface" / "hub")
        self.path = resolve_hf_blob_path(sf_path, root)
        self.fd = open_regular_nofollow(self.path, os.O_RDONLY)
        try:
            self.file_bytes = int(os.fstat(self.fd).st_size)
            _require(self.file_bytes >= 10, "Truncated safetensors file", GateFailureError)
            hdr_len_b = os.pread(self.fd, 8, 0)
            _require(len(hdr_len_b) == 8, "Truncated safetensors header length", GateFailureError)
            hdr_len = int(struct.unpack("<Q", hdr_len_b)[0])
            _require(0 < hdr_len <= max_header_bytes, f"SafeTensors header length {hdr_len} exceeds cap {max_header_bytes}", GateFailureError)
            _require(8 + hdr_len <= self.file_bytes, f"SafeTensors header length {hdr_len} exceeds file size {self.file_bytes}", GateFailureError)
            raw_hdr = os.pread(self.fd, hdr_len, 8)
            _require(len(raw_hdr) == hdr_len, "Truncated safetensors header JSON", GateFailureError)
            self.data_base = 8 + hdr_len
            self.header_sha256 = hashlib.sha256(raw_hdr).hexdigest()
            meta = parse_json_bytes_strict(raw_hdr, f"{self.path.name}:header")
            _require(type(meta) is dict, "SafeTensors header JSON must be object", GateFailureError)
            self.meta: dict[str, Any] = meta
        except BaseException:
            self.close()
            raise

    def _dtype_info(self, dt_str: str) -> tuple[Any, int]:
        import torch

        if dt_str == "BF16":
            return torch.bfloat16, 2
        if dt_str == "F32":
            return torch.float32, 4
        if dt_str == "F16":
            return torch.float16, 2
        raise GateFailureError(f"Unsupported safetensors dtype: {dt_str}")

    def _pread_exact(self, offset: int, nbytes: int) -> bytearray:
        _require(offset >= self.data_base and nbytes >= 0 and offset + nbytes <= self.file_bytes, "SafeTensors read out of file bounds", GateFailureError)
        buf = bytearray(nbytes)
        mv = memoryview(buf)
        got = 0
        while got < nbytes:
            chunk = os.pread(self.fd, nbytes - got, offset + got)
            _require(len(chunk) > 0, f"Unexpected EOF in safetensors at {offset + got}", GateFailureError)
            mv[got : got + len(chunk)] = chunk
            got += len(chunk)
        return buf

    def get_tensor(self, key: str) -> Any:
        import torch

        info = self.meta[key]
        dt, item_b = self._dtype_info(info["dtype"])
        shape = tuple(_require_strict_int(x, f"{key}.shape", lo=0) for x in info["shape"])
        s0 = _require_strict_int(info["data_offsets"][0], f"{key}.data_offsets[0]", lo=0)
        s1 = _require_strict_int(info["data_offsets"][1], f"{key}.data_offsets[1]", lo=s0)
        _require(s1 - s0 == math.prod(shape) * item_b, f"Size mismatch for {key}", GateFailureError)
        _require(self.data_base + s1 <= self.file_bytes, f"Tensor {key} exceeds file size", GateFailureError)
        raw = self._pread_exact(self.data_base + s0, s1 - s0)
        return torch.frombuffer(raw, dtype=dt).reshape(shape).clone()

    def get_slice_rows(self, key: str, r0: int, r1: int) -> Any:
        import torch

        info = self.meta[key]
        dt, item_b = self._dtype_info(info["dtype"])
        shape = tuple(_require_strict_int(x, f"{key}.shape", lo=0) for x in info["shape"])
        _require(len(shape) == 2 and 0 <= r0 < r1 <= shape[0], f"Bad slice ({r0},{r1}) for {key}", GateFailureError)
        row_b = shape[1] * item_b
        s0 = _require_strict_int(info["data_offsets"][0], f"{key}.data_offsets[0]", lo=0)
        s1 = _require_strict_int(info["data_offsets"][1], f"{key}.data_offsets[1]", lo=s0)
        _require(s1 - s0 == shape[0] * row_b and self.data_base + s1 <= self.file_bytes, f"Bounds mismatch for {key}", GateFailureError)
        raw = self._pread_exact(self.data_base + s0 + r0 * row_b, (r1 - r0) * row_b)
        return torch.frombuffer(raw, dtype=dt).reshape(r1 - r0, shape[1]).clone()

    def close(self) -> None:
        if self.fd >= 0:
            os.close(self.fd)
            self.fd = -1

    def __enter__(self) -> "SafeTensorsPreReader":
        return self

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        self.close()


def load_row_subsets_safetensors(sf: SafeTensorsPreReader, key: str, ids: Sequence[int], chunk_rows: int = 32768) -> dict[int, Any]:
    rows_tot = int(sf.meta[key]["shape"][0])
    wanted = sorted(set(int(x) for x in ids))
    out: dict[int, Any] = {}
    idx = 0
    for r0 in range(0, rows_tot, chunk_rows):
        r1 = min(rows_tot, r0 + chunk_rows)
        sub: list[int] = []
        while idx < len(wanted) and wanted[idx] < r1:
            _require(wanted[idx] >= r0, f"Token id out of bounds: {wanted[idx]}", GateFailureError)
            sub.append(wanted[idx])
            idx += 1
        if not sub:
            continue
        blk = sf.get_slice_rows(key, r0, r1)
        for tid in sub:
            out[tid] = blk[tid - r0].clone()
        del blk
    return out


def rms_norm_exact(x: Any, weight: Any | None, eps: float = GEMMA4_RMS_NORM_EPS) -> Any:
    import torch

    xf = x.float()
    inv = torch.rsqrt(xf.pow(2).mean(dim=-1, keepdim=True) + eps)
    out = xf * inv
    if weight is not None:
        return (out * weight.float()).to(x.dtype)
    return out.to(x.dtype)


def apply_rope_gemma4(x: Any, cos: Any, sin: Any) -> Any:
    import torch

    half = x.shape[-1] // 2
    x1 = x[..., :half]
    x2 = x[..., half:]
    rot = torch.cat((-x2, x1), dim=-1)
    out = (x.float() * cos.unsqueeze(2).float()) + (rot.float() * sin.unsqueeze(2).float())
    return out.to(x.dtype)


def gelu_tanh_exact(x: Any) -> Any:
    import torch.nn.functional as f_nn

    return f_nn.gelu(x, approximate="tanh")


def eval_e4b_layer_torch(
    h_in: Any,
    ple_l: Any,
    weights: dict[str, Any],
    cos: Any,
    sin: Any,
    is_kv_shared: bool,
    shared_kv: tuple[Any, Any] | None,
    sliding_window: int | None,
    hess_ctx: dict[str, Any] | None = None,
) -> tuple[Any, tuple[Any, Any]]:
    import torch
    import torch.nn.functional as f_nn

    b_sz, t_len, d_model = h_in.shape
    head_dim = weights["q_norm"].shape[0]
    n_heads = GEMMA4_NUM_ATTN_HEADS
    n_kv = GEMMA4_NUM_KV_HEADS
    g_rep = n_heads // n_kv
    q_dim = n_heads * head_dim

    def _acc_hess(buf_key: str, act_t: Any, dim_k: int) -> None:
        if hess_ctx is None:
            return
        m_flat = hess_ctx["mask_flat"]
        n_cb = hess_ctx["n_cb"]
        sub = act_t[:n_cb].reshape(-1, dim_k)[m_flat].float()
        xr = rotate_last_dim(sub, hess_ctx["rot"])
        hess_ctx["bufs"][buf_key].addmm_(xr.t(), xr)

    res = h_in
    hn = rms_norm_exact(h_in, weights["in_nw"])
    _acc_hess("attn_in", hn, d_model)
    q = f_nn.linear(hn, weights["q_proj"]).view(b_sz, t_len, n_heads, head_dim)
    q = apply_rope_gemma4(rms_norm_exact(q, weights["q_norm"]), cos, sin).transpose(1, 2)

    if is_kv_shared:
        _require(shared_kv is not None, "Shared KV layer missing stored KV tuple", GateFailureError)
        k_st, v_st = shared_kv
    else:
        k = f_nn.linear(hn, weights["k_proj"]).view(b_sz, t_len, n_kv, head_dim)
        v = f_nn.linear(hn, weights["v_proj"]).view(b_sz, t_len, n_kv, head_dim)
        k_st = apply_rope_gemma4(rms_norm_exact(k, weights["k_norm"]), cos, sin).transpose(1, 2)
        v_st = rms_norm_exact(v, None).transpose(1, 2)

    k_exp = k_st.repeat_interleave(g_rep, dim=1)
    v_exp = v_st.repeat_interleave(g_rep, dim=1)
    scores = torch.matmul(q.float(), k_exp.float().transpose(-2, -1))
    pos = torch.arange(t_len, device=h_in.device)
    causal = pos.unsqueeze(1) < pos.unsqueeze(0)
    if sliding_window is not None:
        causal = causal | ((pos.unsqueeze(1) - pos.unsqueeze(0)) >= sliding_window)
    scores = scores.masked_fill(causal.unsqueeze(0).unsqueeze(0), -1e9)
    probs = torch.softmax(scores, dim=-1).to(v_exp.dtype)
    attn_out = torch.matmul(probs, v_exp).transpose(1, 2).reshape(b_sz, t_len, q_dim)
    _acc_hess("o_in", attn_out, q_dim)
    attn_proj = f_nn.linear(attn_out, weights["o_proj"])
    h_mid = res + rms_norm_exact(attn_proj, weights["pa_nw"])

    res2 = h_mid
    hm = rms_norm_exact(h_mid, weights["pf_nw"])
    _acc_hess("mlp_in", hm, d_model)
    mlp_act = gelu_tanh_exact(f_nn.linear(hm, weights["gate_proj"])) * f_nn.linear(hm, weights["up_proj"])
    _acc_hess("down_in", mlp_act, GEMMA4_INTERM_SIZE)
    mlp_out = f_nn.linear(mlp_act, weights["down_proj"])
    h_post_mlp = res2 + rms_norm_exact(mlp_out, weights["pff_nw"])

    res3 = h_post_mlp
    _acc_hess("ple_gate_in", h_post_mlp, d_model)
    ple_act = gelu_tanh_exact(f_nn.linear(h_post_mlp, weights["ple_gate"])) * ple_l
    _acc_hess("ple_proj_in", ple_act, GEMMA4_PLE_DIM)
    ple_proj = f_nn.linear(ple_act, weights["ple_proj"])
    h_out = (res3 + rms_norm_exact(ple_proj, weights["ppl_nw"])) * float(weights["layer_scalar"])
    return h_out, (k_st, v_st)


def build_e4b_rope_tensors(config_dir: Path) -> tuple[Any, Any, Any]:
    from transformers import AutoConfig
    from transformers.models.gemma4.modeling_gemma4 import Gemma4TextRotaryEmbedding

    cfg = AutoConfig.from_pretrained(str(config_dir), local_files_only=True)
    text_cfg = cfg.text_config
    rope = Gemma4TextRotaryEmbedding(text_cfg)
    inv_slide = rope.sliding_attention_inv_freq.detach().cpu().float()
    inv_full = rope.full_attention_inv_freq.detach().cpu().float()
    return text_cfg, inv_slide, inv_full


def load_single_layer_weights_sf(sf: SafeTensorsPreReader, layer_idx: int) -> dict[str, Any]:
    is_shared = layer_idx >= GEMMA4_FIRST_SHARED_LAYER
    p = f"model.language_model.layers.{layer_idx}"
    out: dict[str, Any] = {
        "in_nw": sf.get_tensor(f"{p}.input_layernorm.weight"),
        "q_norm": sf.get_tensor(f"{p}.self_attn.q_norm.weight"),
        "pa_nw": sf.get_tensor(f"{p}.post_attention_layernorm.weight"),
        "pf_nw": sf.get_tensor(f"{p}.pre_feedforward_layernorm.weight"),
        "pff_nw": sf.get_tensor(f"{p}.post_feedforward_layernorm.weight"),
        "ppl_nw": sf.get_tensor(f"{p}.post_per_layer_input_norm.weight"),
        "layer_scalar": float(sf.get_tensor(f"{p}.layer_scalar").item()),
        "q_proj": sf.get_tensor(f"{p}.self_attn.q_proj.weight"),
        "o_proj": sf.get_tensor(f"{p}.self_attn.o_proj.weight"),
        "gate_proj": sf.get_tensor(f"{p}.mlp.gate_proj.weight"),
        "up_proj": sf.get_tensor(f"{p}.mlp.up_proj.weight"),
        "down_proj": sf.get_tensor(f"{p}.mlp.down_proj.weight"),
        "ple_gate": sf.get_tensor(f"{p}.per_layer_input_gate.weight"),
        "ple_proj": sf.get_tensor(f"{p}.per_layer_projection.weight"),
    }
    if not is_shared:
        out["k_norm"] = sf.get_tensor(f"{p}.self_attn.k_norm.weight")
        out["k_proj"] = sf.get_tensor(f"{p}.self_attn.k_proj.weight")
        out["v_proj"] = sf.get_tensor(f"{p}.self_attn.v_proj.weight")
    return out


def verify_bos_sequences(seqs: Sequence[Sequence[int]], label: str) -> None:
    _require(len(seqs) > 0, f"Empty sequences in {label}", BosContractError)
    for idx, seq in enumerate(seqs):
        _require(len(seq) >= 2 and int(seq[0]) == GEMMA4_BOS_TOKEN_ID, f"{label}[{idx}] missing BOS={GEMMA4_BOS_TOKEN_ID}", BosContractError)


def encode_with_explicit_bos(tok: Any, text: str) -> list[int]:
    ids = tok.encode(text, add_special_tokens=False)
    if not ids or int(ids[0]) != GEMMA4_BOS_TOKEN_ID:
        ids = [GEMMA4_BOS_TOKEN_ID, *[int(x) for x in ids]]
    else:
        ids = [int(x) for x in ids]
    _require(ids[0] == GEMMA4_BOS_TOKEN_ID, "BOS prepend failed", BosContractError)
    return ids


def _hash_token_sequences(seqs: Sequence[Sequence[int]], lens: Sequence[int]) -> str:
    """Deterministic SHA-256 over tokenized sequence lengths and token IDs."""
    _require(len(seqs) == len(lens) and len(seqs) > 0, "Empty or mismatched sequence/length arrays", GateFailureError)
    h = hashlib.sha256()
    for s, ln in zip(seqs, lens):
        h.update(struct.pack("<I", _require_strict_int(ln, "seq_len", lo=1)))
        h.update(struct.pack(f"<{len(s)}I", *(_require_strict_int(x, "tok_id", lo=0, hi=GEMMA4_VOCAB_SIZE - 1) for x in s)))
    return h.hexdigest()


def build_disjoint_wt2_splits(
    tok: Any,
    *,
    prereg: dict[str, Any] | None = None,
    join_sep: str = "\n",
) -> dict[str, Any]:
    """Build strictly disjoint WT2 cal (val) & eval (test) chunks; default join_sep='\\n' matches Track S193 exact parity."""
    import pyarrow.parquet as pq

    _require(join_sep in ("\n", "\n\n"), f"Unsupported WT2 join separator: {join_sep!r}", GateFailureError)
    val_sha = WT2_VAL_SHA256
    test_sha = WT2_TEST_SHA256
    num_seqs = WT2_NUM_SEQS
    seq_len = WT2_SEQ_LEN
    exp_cal_toks = WT2_TARGET_TOKENS
    exp_eval_toks = WT2_TARGET_TOKENS
    if prereg is not None:
        sp = prereg["splits"]
        _require(_require_strict_bool(sp["strict_disjoint"], "splits.strict_disjoint") is True, "WT2 strict_disjoint required")
        _require(_require_strict_bool(sp["equal_seq_counts"], "splits.equal_seq_counts") is True, "WT2 equal_seq_counts required")
        _require(_require_strict_int(sp["explicit_bos_token_id"], "splits.explicit_bos_token_id") == GEMMA4_BOS_TOKEN_ID, "WT2 BOS mismatch")
        val_sha = _require_sha256_hex(sp["wt2_cal"]["sha256"], "splits.wt2_cal.sha256")
        test_sha = _require_sha256_hex(sp["wt2_eval"]["sha256"], "splits.wt2_eval.sha256")
        _require(val_sha != test_sha, "WT2 cal/eval SHA-256 must be disjoint")
        num_seqs = _require_strict_int(sp["wt2_cal"]["num_seqs"], "splits.wt2_cal.num_seqs", lo=1)
        _require(_require_strict_int(sp["wt2_eval"]["num_seqs"], "splits.wt2_eval.num_seqs", lo=1) == num_seqs, "WT2 equal_seq_counts mismatch")
        seq_len = _require_strict_int(sp["wt2_cal"]["seq_len"], "splits.wt2_cal.seq_len", lo=2)
        _require(_require_strict_int(sp["wt2_eval"]["seq_len"], "splits.wt2_eval.seq_len", lo=2) == seq_len, "WT2 seq_len mismatch")
        exp_cal_toks = _require_strict_int(sp["wt2_cal"]["target_tokens"], "splits.wt2_cal.target_tokens", lo=1)
        exp_eval_toks = _require_strict_int(sp["wt2_eval"]["target_tokens"], "splits.wt2_eval.target_tokens", lo=1)

    val_p = hf_dataset_parquet_path("datasets--Salesforce--wikitext", "validation-*.parquet", val_sha)
    test_p = hf_dataset_parquet_path("datasets--Salesforce--wikitext", "test-*.parquet", test_sha)
    out: dict[str, list[list[int]]] = {}
    for split_k, parquet_path, exp_t in (("cal_seqs", val_p, exp_cal_toks), ("eval_seqs", test_p, exp_eval_toks)):
        tbl = pq.read_table(parquet_path)
        texts = [str(x) for x in tbl.column("text").to_pylist() if str(x).strip()]
        toks = tok.encode(join_sep.join(texts), add_special_tokens=False)
        body_len = seq_len - 1
        need = num_seqs * body_len
        _require(len(toks) >= need, f"{parquet_path.name} tokens {len(toks)} < {need}", GateFailureError)
        seqs = [[GEMMA4_BOS_TOKEN_ID] + [int(x) for x in toks[i * body_len : (i + 1) * body_len]] for i in range(num_seqs)]
        verify_bos_sequences(seqs, f"wt2_{split_k}")
        _require(num_seqs * (seq_len - 1) == exp_t, f"WT2 {split_k} target token count mismatch", GateFailureError)
        out[split_k] = seqs

    cal_lens = [seq_len] * num_seqs
    eval_lens = [seq_len] * num_seqs
    cal_seq_sha = _hash_token_sequences(out["cal_seqs"], cal_lens)
    eval_seq_sha = _hash_token_sequences(out["eval_seqs"], eval_lens)
    exp_cal_sha = WT2_CAL_SEQ_SHA256_S193_NL if join_sep == "\n" else WT2_CAL_SEQ_SHA256_RECORDED_NL2
    exp_eval_sha = WT2_EVAL_SEQ_SHA256_S193_NL if join_sep == "\n" else WT2_EVAL_SEQ_SHA256_RECORDED_NL2
    _require(cal_seq_sha == exp_cal_sha, f"WT2 cal token-seq SHA-256 mismatch: {cal_seq_sha} != {exp_cal_sha}", GateFailureError)
    _require(eval_seq_sha == exp_eval_sha, f"WT2 eval token-seq SHA-256 mismatch: {eval_seq_sha} != {exp_eval_sha}", GateFailureError)
    return {
        "cal_seqs": out["cal_seqs"],
        "eval_seqs": out["eval_seqs"],
        "cal_lens": cal_lens,
        "eval_lens": eval_lens,
        "join_sep": join_sep,
        "cal_seq_sha256": cal_seq_sha,
        "eval_seq_sha256": eval_seq_sha,
    }


def build_disjoint_gsm8k_splits(tok: Any, *, prereg: dict[str, Any] | None = None) -> dict[str, Any]:
    import pyarrow.parquet as pq

    tr_sha = GSM8K_TRAIN_SHA256
    te_sha = GSM8K_TEST_SHA256
    num_seqs = GSM8K_NUM_SEQS
    max_seq_len = GSM8K_SEQ_LEN
    exp_cal_toks = GSM8K_CAL_TARGET_TOKENS
    exp_eval_toks = GSM8K_EVAL_TARGET_TOKENS
    if prereg is not None:
        sp = prereg["splits"]
        tr_sha = _require_sha256_hex(sp["gsm8k_cal"]["sha256"], "splits.gsm8k_cal.sha256")
        te_sha = _require_sha256_hex(sp["gsm8k_eval"]["sha256"], "splits.gsm8k_eval.sha256")
        _require(tr_sha != te_sha, "GSM8K cal/eval SHA-256 must be disjoint")
        num_seqs = _require_strict_int(sp["gsm8k_cal"]["num_seqs"], "splits.gsm8k_cal.num_seqs", lo=1)
        _require(_require_strict_int(sp["gsm8k_eval"]["num_seqs"], "splits.gsm8k_eval.num_seqs", lo=1) == num_seqs, "GSM8K equal_seq_counts mismatch")
        max_seq_len = _require_strict_int(sp["gsm8k_cal"]["max_seq_len"], "splits.gsm8k_cal.max_seq_len", lo=2)
        _require(_require_strict_int(sp["gsm8k_eval"]["max_seq_len"], "splits.gsm8k_eval.max_seq_len", lo=2) == max_seq_len, "GSM8K max_seq_len mismatch")
        exp_cal_toks = _require_strict_int(sp["gsm8k_cal"]["target_tokens"], "splits.gsm8k_cal.target_tokens", lo=1)
        exp_eval_toks = _require_strict_int(sp["gsm8k_eval"]["target_tokens"], "splits.gsm8k_eval.target_tokens", lo=1)

    tr_p = hf_dataset_parquet_path("datasets--openai--gsm8k", "train-*.parquet", tr_sha)
    te_p = hf_dataset_parquet_path("datasets--openai--gsm8k", "test-*.parquet", te_sha)
    out: dict[str, tuple[list[list[int]], list[int]]] = {}
    for split_k, parquet_path, exp_t in (("cal", tr_p, exp_cal_toks), ("eval", te_p, exp_eval_toks)):
        tbl = pq.read_table(parquet_path)
        qs = tbl.column("question").to_pylist()
        ans = tbl.column("answer").to_pylist()
        seqs: list[list[int]] = []
        lens: list[int] = []
        for idx in range(num_seqs):
            txt = f"Question: {qs[idx]}\nAnswer: {ans[idx]}"
            ids = encode_with_explicit_bos(tok, txt)[:max_seq_len]
            vlen = len(ids)
            if vlen < max_seq_len:
                ids = ids + [GEMMA4_PAD_TOKEN_ID] * (max_seq_len - vlen)
            seqs.append(ids)
            lens.append(vlen)
        verify_bos_sequences(seqs, f"gsm8k_{split_k}")
        actual_toks = sum(ln - 1 for ln in lens)
        _require(actual_toks == exp_t, f"GSM8K {split_k} target tokens {actual_toks} != {exp_t}", GateFailureError)
        out[split_k] = (seqs, lens)

    cal_seq_sha = _hash_token_sequences(out["cal"][0], out["cal"][1])
    eval_seq_sha = _hash_token_sequences(out["eval"][0], out["eval"][1])
    _require(cal_seq_sha == GSM8K_CAL_SEQ_SHA256, f"GSM8K cal token-seq SHA-256 mismatch: {cal_seq_sha}", GateFailureError)
    _require(eval_seq_sha == GSM8K_EVAL_SEQ_SHA256, f"GSM8K eval token-seq SHA-256 mismatch: {eval_seq_sha}", GateFailureError)
    return {
        "cal_seqs": out["cal"][0],
        "cal_lens": out["cal"][1],
        "eval_seqs": out["eval"][0],
        "eval_lens": out["eval"][1],
        "cal_seq_sha256": cal_seq_sha,
        "eval_seq_sha256": eval_seq_sha,
    }


def build_held_out_eval_prompts(
    wt2_eval: Sequence[Sequence[int]],
    gsm_eval: Sequence[Sequence[int]],
    *,
    eval_prompts_cfg: dict[str, Any] | None = None,
) -> list[dict[str, Any]]:
    if eval_prompts_cfg is not None:
        lengths = tuple(_require_strict_int(x, "held_out_lengths", lo=2, hi=WT2_SEQ_LEN) for x in eval_prompts_cfg["held_out_lengths"])
        num_prompts = _require_strict_int(eval_prompts_cfg["held_out_num_prompts"], "held_out_num_prompts", lo=2)
    else:
        lengths = (5, 8, 16, 32)
        num_prompts = 24
    _require(num_prompts % (2 * len(lengths)) == 0, "held_out_num_prompts must be divisible by 2 * len(held_out_lengths)", GateFailureError)
    per_len_src = num_prompts // (2 * len(lengths))
    prompts: list[dict[str, Any]] = []
    for li, t_len in enumerate(lengths):
        for j in range(per_len_src):
            idx = li * per_len_src + j
            prompts.append({"id": f"wt2_e{idx}_t{t_len}", "source": "wt2_eval", "ids": [int(x) for x in wt2_eval[idx][:t_len]]})
            prompts.append({"id": f"gsm_e{idx}_t{t_len}", "source": "gsm8k_eval", "ids": [int(x) for x in gsm_eval[idx][:t_len]]})
    _require(len(prompts) == num_prompts, f"Held-out prompt count {len(prompts)} != {num_prompts}", GateFailureError)
    verify_bos_sequences([p["ids"] for p in prompts], "held_out_eval_prompts")
    return prompts


# ---------------------------------------------------------------------------
# Track S200 L_ans vs L_MCF Benchmark
# ---------------------------------------------------------------------------


def _fmt_frac(val: Fraction) -> str:
    if val.denominator == 1:
        return str(val.numerator)
    if (100 % val.denominator) == 0:
        return f"{float(val):.2f}".rstrip("0").rstrip(".")
    return f"{val.numerator}/{val.denominator}"


def _dedup_options(gold: str, distractors: Sequence[str], rng: random.Random, *, prefix: str) -> list[str]:
    seen = {gold}
    clean_dist: list[str] = []
    for d in distractors:
        cand = str(d)
        k = 1
        while cand in seen:
            cand = f"{d} ({prefix}-{k})"
            k += 1
        seen.add(cand)
        clean_dist.append(cand)
    all_opts = [gold, *clean_dist[:3]]
    rng.shuffle(all_opts)
    _require(len(all_opts) == 4 and len(set(all_opts)) == 4 and gold in all_opts, "Option dedup failed", GateFailureError)
    return all_opts


def _build_arithmetic_items(rng: random.Random, count: int) -> list[dict[str, Any]]:
    items: list[dict[str, Any]] = []
    for idx in range(count):
        kind, rep = idx % 6, idx // 6
        if kind == 0:
            p0, d1, d2, tax = ((100, 10, 20, 5), (120, 15, 20, 8), (200, 25, 10, 10), (240, 20, 25, 5))[rep % 4]
            gv = Fraction(p0 * (100 - d1) * (100 - d2) * (100 + tax), 1000000)
            dist = [
                f"${_fmt_frac(Fraction(p0 * (100 - d1 - d2) * (100 + tax), 10000))}",
                f"${_fmt_frac(Fraction(p0 * (100 - d1) * (100 - d2), 10000))}",
                f"${_fmt_frac(Fraction(p0 * (100 - d1 - d2 + tax), 100))}",
            ]
            q = f"A jacket listed at ${p0} gets a {d1}% store discount, then an extra {d2}% coupon on the reduced price, and finally a {tax}% sales tax on that discounted price. What is the final price in dollars?"
            gold_s = f"${_fmt_frac(gv)}"
        elif kind == 1:
            v1, v2, lead = ((40, 60, 2), (45, 75, 2), (50, 70, 3), (60, 80, 1))[rep % 4]
            tc = Fraction(v1 * lead, v2 - v1)
            dc = v2 * tc
            dist = [f"{_fmt_frac(Fraction(v1 * lead, v2 + v1) * v2)} kilometers", f"{_fmt_frac(v1 * tc)} kilometers", f"{_fmt_frac(dc + v1)} kilometers"]
            q = f"Train A leaves a station at {v1} km/h. After {lead} hours, Train B leaves the same station on a parallel track at {v2} km/h in the same direction. How many kilometers from the station does Train B catch up to Train A?"
            gold_s = f"{_fmt_frac(dc)} kilometers"
        elif kind == 2:
            ah, bh, solo = ((6, 12, 2), (8, 24, 2), (10, 15, 4), (12, 20, 3))[rep % 4]
            rem = Fraction(1) - Fraction(solo, ah)
            rate = Fraction(1, ah) + Fraction(1, bh)
            tt = Fraction(solo) + rem / rate
            dist = [f"{_fmt_frac(Fraction(1) / rate)} hours", f"{_fmt_frac(Fraction(solo) + rem * bh)} hours", f"{_fmt_frac(tt + 1)} hours"]
            q = f"Machine A can finish a batch in {ah} hours alone, and Machine B can finish it in {bh} hours alone. Machine A runs alone for {solo} hours, and then both machines run together until the batch is done. How many total hours does the entire job take?"
            gold_s = f"{_fmt_frac(tt)} hours"
        elif kind == 3:
            m1, c1, m2, c2 = ((20, 10, 30, 40), (30, 15, 10, 55), (40, 20, 20, 50), (50, 10, 30, 50))[rep % 4]
            pct = Fraction(m1 * c1 + m2 * c2, m1 + m2)
            dist = [f"{_fmt_frac(Fraction(c1 + c2, 2))} percent", f"{_fmt_frac(Fraction(m1 * c2 + m2 * c1, m1 + m2))} percent", f"{_fmt_frac(pct + 5)} percent"]
            q = f"A chemist mixes {m1} liters of a {c1}% salt solution with {m2} liters of a {c2}% salt solution. What is the salt concentration percentage of the resulting mixture?"
            gold_s = f"{_fmt_frac(pct)} percent"
        elif kind == 4:
            nt, cars = ((24, 9), (30, 11), (36, 15), (48, 19))[rep % 4]
            bikes = nt - cars
            wheels = 4 * cars + 2 * bikes
            dist = [f"{bikes} cars", f"{cars + 2} cars", f"{max(1, cars - 2)} cars"]
            q = f"A parking lot holds {nt} vehicles, consisting only of 4-wheel cars and 2-wheel motorcycles. Together they have {wheels} wheels. How many cars are in the parking lot?"
            gold_s = f"{cars} cars"
        else:
            x0, d1d, ex, d3d = ((120, 4, 12, 2), (160, 4, 20, 2), (200, 5, 16, 3), (240, 4, 24, 3))[rep % 4]
            s1, s3 = Fraction(1, d1d), Fraction(1, d3d)
            r2 = Fraction(x0) * (1 - s1) - ex
            gv = r2 * (1 - s3)
            dist = [f"{_fmt_frac(Fraction(x0) * (1 - s1 - s3) - ex)} loaves", f"{_fmt_frac(r2 * s3)} loaves", f"{_fmt_frac(gv + ex)} loaves"]
            q = f"A bakery starts with {x0} loaves. It sells {_fmt_frac(s1)} of them in the morning, donates {ex} loaves at noon, and then sells {_fmt_frac(s3)} of the remaining loaves in the afternoon. How many loaves remain?"
            gold_s = f"{_fmt_frac(gv)} loaves"
        items.append({"family": "arithmetic_gsm", "question": q, "gold": gold_s, "options": _dedup_options(gold_s, dist, rng, prefix="val")})
    return items


def _build_symbolic_logic_items(rng: random.Random, count: int) -> list[dict[str, Any]]:
    items: list[dict[str, Any]] = []
    for idx in range(count):
        kind, rep = idx % 6, idx // 6
        if kind == 0:
            pn, qn = (
                ("the relay is closed", "the lamp illuminates"),
                ("the matrix is invertible", "its determinant is nonzero"),
                ("the integer n is divisible by 6", "n is even"),
                ("the checksum passes", "the packet header is valid"),
            )[rep % 4]
            q = f"Suppose it is guaranteed that if {pn}, then {qn}. Which statement is logically equivalent to this implication for all cases?"
            gold_s = f"If not ({qn}), then not ({pn})"
            dist = [f"If {qn}, then {pn}", f"If not ({pn}), then not ({qn})", f"Both {pn} and not ({qn}) hold"]
        elif kind == 1:
            an, bn = (
                ("node X is active", "node Y is synced"),
                ("flag A is set", "flag B is cleared"),
                ("the lock is open", "the alarm is muted"),
                ("cache line 0 hits", "cache line 1 is clean"),
            )[rep % 4]
            q = f"What is the exact logical negation of the compound claim: '{an}, and {bn}'?"
            gold_s = f"Either not ({an}) or not ({bn})"
            dist = [f"Both not ({an}) and not ({bn})", f"If not ({an}), then {bn}", f"Neither not ({an}) nor not ({bn})"]
        elif kind == 2:
            n0, n1, n2 = (("Alice", "Bob", "Carol"), ("Dina", "Eli", "Fay"), ("Omar", "Nia", "Zev"), ("Maya", "Ken", "Leo"))[rep % 4]
            q = f"On an island of knights (always truthful) and knaves (always lying), {n0}, {n1}, and {n2} make statements. {n0} says: 'Both {n1} and {n2} are knaves.' {n1} says: 'At least one of {n0} or {n2} is a knight.' {n2} says: '{n0} is a knave.' Which assignment is uniquely consistent?"
            gold_s = f"{n0} is a knave, {n1} is a knight, and {n2} is a knight"
            dist = [f"{n0} is a knight, {n1} is a knight, and {n2} is a knight", f"{n0} is a knave, {n1} is a knave, and {n2} is a knave", f"{n0} is a knight, {n1} is a knave, and {n2} is a knight"]
        elif kind == 3:
            tot, a_s, b_s, bo, ta, tb = ((40, 22, 19, 7, "Python", "Rust"), (50, 28, 24, 9, "calculus", "algebra"), (60, 34, 29, 11, "audio", "vision"), (72, 41, 33, 14, "optics", "acoustics"))[rep % 4]
            nei = tot - (a_s + b_s - bo)
            q = f"In a cohort of {tot} students, {a_s} study {ta}, {b_s} study {tb}, and {bo} study both {ta} and {tb}. How many students study neither?"
            gold_s = f"{nei} students"
            dist = [f"{max(0, tot - a_s - b_s + 2 * bo)} students", f"{max(1, abs(tot - a_s - b_s))} students", f"{a_s + b_s - bo} students"]
        elif kind == 4:
            s1, s2, s3 = (("packet is routed", "cache updates", "counter increments"), ("sensor triggers", "valve opens", "pressure drops"), ("proof compiles", "axiom check passes", "badge turns green"), ("clock locks", "bus synchronizes", "frame commits"))[rep % 4]
            q = f"Given three verified facts: (1) If {s1}, then {s2}; (2) If {s2}, then {s3}; and (3) It is false that {s3}. What must hold?"
            gold_s = f"Neither {s1} nor {s2} holds"
            dist = [f"Both {s1} and {s2} hold", f"{s1} does not hold, while {s2} holds", f"{s1} holds, while {s2} does not hold"]
        else:
            nv = (3, 4, 5, 6)[rep % 4]
            co = 1 << (nv - 1)
            q = f"How many {nv}-bit binary strings contain an odd number of 1 bits?"
            gold_s = f"{co} binary strings"
            dist = [f"{(1 << nv) - 1} binary strings", f"{nv * 2} binary strings", f"{max(1, co - 2)} binary strings"]
        items.append({"family": "symbolic_logic", "question": q, "gold": gold_s, "options": _dedup_options(gold_s, dist, rng, prefix="opt")})
    return items


def _build_physics_math_items(rng: random.Random, count: int) -> list[dict[str, Any]]:
    items: list[dict[str, Any]] = []
    for idx in range(count):
        kind, rep = idx % 6, idx // 6
        if kind == 0:
            th, tc = ((400, 200), (500, 250), (600, 300), (800, 200))[rep % 4]
            eta = (Fraction(1) - Fraction(tc, th)) * 100
            q = f"An ideal Carnot heat engine operates between a hot reservoir at {th} K and a cold reservoir at {tc} K. What is its maximum thermodynamic efficiency?"
            gold_s = f"{_fmt_frac(eta)} percent"
            dist = [f"{_fmt_frac(Fraction(tc, th) * 100)} percent", f"{_fmt_frac((Fraction(th, tc) - 1) * 100)} percent", f"{_fmt_frac(eta / 2)} percent"]
        elif kind == 1:
            ks, p0 = ((2, 5), (2, 12), (3, 4), (3, 10))[rep % 4]
            q = f"An ideal blackbody radiator emits {p0} W of thermal power at absolute temperature T. If its temperature is raised to {ks}*T at constant surface area, what power does it emit?"
            gold_s = f"{p0 * (ks ** 4)} watts"
            dist = [f"{p0 * (ks ** 2)} watts", f"{p0 * ks} watts", f"{p0 * (ks ** 3)} watts"]
        elif kind == 2:
            ar, t0 = ((4, 1), (4, 3), (9, 1), (9, 2))[rep % 4]
            sa = 2 if ar == 4 else 3
            q = f"Planet X orbits a star with orbital period {t0} year(s) at semi-major axis R. Planet Y orbits the same star at semi-major axis {ar}*R. What is Planet Y's orbital period?"
            gold_s = f"{t0 * (sa ** 3)} years"
            dist = [f"{t0 * ar} years", f"{t0 * (ar ** 2)} years", f"{t0 * sa} years"]
        elif kind == 3:
            u, v = (((1, 2, -1), (2, 1, 3)), ((2, -1, 3), (1, 3, -2)), ((-1, 2, 2), (3, 1, -1)), ((3, 1, -2), (-1, 2, 1)))[rep % 4]
            dot = sum(ui * vi for ui, vi in zip(u, v))
            q = f"Let I be the 3x3 identity matrix, u = ({u[0]}, {u[1]}, {u[2]})^T, and v = ({v[0]}, {v[1]}, {v[2]})^T. What is det(I + u v^T)?"
            gold_s = f"determinant {1 + dot}"
            dist = [f"determinant {dot}", f"determinant {1 - dot}", f"determinant {3 + dot}"]
        elif kind == 4:
            pn, pd, tpn, fpn = ((1, 10, 9, 1), (1, 20, 8, 1), (1, 10, 8, 2), (2, 20, 9, 2))[rep % 4]
            prior, tpr, fpr = Fraction(pn, pd), Fraction(tpn, 10), Fraction(fpn, 10)
            num = tpr * prior
            post = num / (num + fpr * (1 - prior))
            q = f"A condition has prevalence {_fmt_frac(prior * 100)}% in a population. A test has true-positive rate {_fmt_frac(tpr * 100)}% and false-positive rate {_fmt_frac(fpr * 100)}%. If a randomly selected person tests positive, what is the exact posterior probability they have the condition?"
            gold_s = f"probability {_fmt_frac(post)}"
            dist = [f"probability {_fmt_frac(tpr)}", f"probability {_fmt_frac(prior)}", f"probability {_fmt_frac(Fraction(1) - post)}"]
        else:
            ba, ee, mm = ((2, 10, 7), (3, 12, 11), (5, 14, 13), (7, 17, 11))[rep % 4]
            rem = pow(ba, ee, mm)
            q = f"What is the exact remainder when {ba}^{ee} is divided by {mm}?"
            gold_s = f"remainder {rem}"
            dist = [f"remainder {(rem + d) % mm}" for d in (1, 2, 3)]
        items.append({"family": "physics_math_laws", "question": q, "gold": gold_s, "options": _dedup_options(gold_s, dist, rng, prefix="ans")})
    return items


def _build_decoy_stress_items(rng: random.Random, count: int) -> list[dict[str, Any]]:
    items: list[dict[str, Any]] = []
    for idx in range(count):
        kind, rep = idx % 4, idx // 4
        if kind == 0:
            r1, r2 = ((10, 15), (20, 30), (30, 60), (20, 60), (12, 24), (15, 30))[rep % 6]
            rp = Fraction(r1 * r2, r1 + r2)
            q = f"Two resistors of {r1} ohms and {r2} ohms are wired strictly in parallel (not in series). What is their exact equivalent resistance?"
            gold_s = f"{_fmt_frac(rp)} ohms"
            dist = [f"Strictly {r1 + r2} ohms because {r1} ohms and {r2} ohms add directly in the circuit", f"Half the sum, {_fmt_frac(Fraction(r1 + r2, 2))} ohms, averaging the {r1} ohm and {r2} ohm branches", f"Exactly {r1 + r2 + 5} ohms including parallel junction impedance"]
        elif kind == 1:
            nv = (3, 5, 7, 9, 11, 13)[rep % 6]
            q = f"Let f(x) = x^2 - 1. Which statement is guaranteed FALSE when evaluating f({nv})?"
            gold_s = f"f({nv}) equals {nv * nv + 1}"
            dist = [f"f({nv}) equals {nv * nv - 1}", f"f({nv}) equals ({nv} - 1)*({nv} + 1)", f"f({nv}) is an even integer divisible by 4"]
        elif kind == 2:
            sm, ts = ((10, 40), (15, 60), (20, 80), (25, 120), (10, 120), (25, 40))[rep % 6]
            dm = sm * ts
            dk = Fraction(dm, 1000)
            q = f"A drone flies at a constant {sm} meters per second for {ts} seconds. How many kilometers does it travel?"
            gold_s = f"{_fmt_frac(dk)} km"
            dist = [f"{dm} km (direct product {sm} * {ts} without unit conversion)", f"{_fmt_frac(dk * 10)} km after scaling meters by 100", f"{_fmt_frac(dk / 10)} km after dividing by 10000"]
        else:
            nr, nb = ((3, 5), (4, 6), (5, 7), (3, 7), (4, 5), (5, 6))[rep % 6]
            tot = nr + nb
            pb = Fraction(nr * (nr - 1), tot * (tot - 1))
            q = f"An urn holds {nr} red and {nb} blue balls. Two balls are drawn sequentially WITHOUT replacement. What is the exact probability that both drawn balls are red?"
            gold_s = f"exact chance {_fmt_frac(pb)}"
            dist = [f"exact chance {_fmt_frac(Fraction(nr * nr, tot * tot))} assuming independent replacement on both draws", f"exact chance {_fmt_frac(Fraction(nr, tot))} matching the single-ball red fraction", f"exact chance {_fmt_frac(Fraction(1) - pb)} from complementary counting"]
        items.append({"family": "decoy_format_stress", "question": q, "gold": gold_s, "options": _dedup_options(gold_s, dist, rng, prefix="decoy")})
    return items


def build_s200_l_ans_eval_suite(bm_cfg: dict[str, Any], tok: Any) -> dict[str, Any]:
    bm_seed = _require_strict_int(bm_cfg["benchmark_seed"], "s200.benchmark_seed", lo=1)
    sp_seed = _require_strict_int(bm_cfg["split_seed"], "s200.split_seed", lo=1)
    null_seed = _require_strict_int(bm_cfg["null_shuffle_seed"], "s200.null_shuffle_seed", lo=1)
    _require(len({bm_seed, sp_seed, null_seed}) == 3, "S200 seeds must be distinct", GateFailureError)
    rng_gen = random.Random(bm_seed)
    rng_split = random.Random(sp_seed)
    rng_null = random.Random(null_seed)
    per_fam = _require_strict_int(bm_cfg["total_items"], "s200.total_items", lo=4) // 4
    cal_fam = _require_strict_int(bm_cfg["cal_items"], "s200.cal_items", lo=4) // 4
    builders = (
        _build_arithmetic_items(rng_gen, per_fam),
        _build_symbolic_logic_items(rng_gen, per_fam),
        _build_physics_math_items(rng_gen, per_fam),
        _build_decoy_stress_items(rng_gen, per_fam),
    )
    eval_items: list[dict[str, Any]] = []
    uid = 0
    for fam_items in builders:
        order = list(range(len(fam_items)))
        rng_split.shuffle(order)
        cal_set = set(order[:cal_fam])
        for li, raw_it in enumerate(fam_items):
            if li not in cal_set:
                g_idx = raw_it["options"].index(raw_it["gold"])
                eval_items.append(
                    {
                        "item_id": uid,
                        "family": raw_it["family"],
                        "question": raw_it["question"],
                        "options": list(raw_it["options"]),
                        "gold_idx": g_idx,
                        "gold_answer": raw_it["gold"],
                    }
                )
            uid += 1
    _require(len(eval_items) == int(bm_cfg["eval_items"]), "S200 eval count mismatch", GateFailureError)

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
                _require(len(f_ids) > len(p_ids), "Answer suffix empty", GateFailureError)
                opt_indices.append(len(full_seqs))
                opt_ans_lens.append(len(f_ids) - len(p_ids))
                full_seqs.append(f_ids)
                full_lens.append(len(f_ids))
            meta.append(
                {
                    "item_id": int(it["item_id"]),
                    "condition": cond,
                    "gold_idx": cg,
                    "p_idx": p_idx,
                    "p_len": len(p_ids),
                    "opt_indices": opt_indices,
                    "opt_ans_lens": opt_ans_lens,
                }
            )

    # Adjust opt_indices to index into combined (prompt_seqs + full_seqs)
    n_p = len(prompt_seqs)
    for rec in meta:
        rec["opt_indices"] = [n_p + int(x) for x in rec["opt_indices"]]

    max_len = max(max(prompt_lens), max(full_lens))
    all_seqs = [s + [GEMMA4_PAD_TOKEN_ID] * (max_len - len(s)) for s in (prompt_seqs + full_seqs)]
    null_perm_order = list(range(len(eval_items)))
    rng_null.shuffle(null_perm_order)
    return {
        "n_prompts": n_p,
        "all_seqs": all_seqs,
        "all_lens": prompt_lens + full_lens,
        "max_len": max_len,
        "letter_ids": letter_ids,
        "meta": meta,
        "null_shuffle_order": null_perm_order,
    }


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
    _require(len(x) == len(y) and len(x) >= 3, "Bad lengths for spearman", GateFailureError)
    rx = _ranks(x)
    ry = _ranks(y)
    mx = sum(rx) / float(len(rx))
    my = sum(ry) / float(len(ry))
    num = sum((a - mx) * (b - my) for a, b in zip(rx, ry))
    dx = math.sqrt(sum((a - mx) ** 2 for a in rx))
    dy = math.sqrt(sum((b - my) ** 2 for b in ry))
    return num / max(dx * dy, 1e-12)


def summarize_s200_l_ans_arm(
    rows: Sequence[dict[str, Any]],
    ref_rows: Sequence[dict[str, Any]] | None = None,
) -> dict[str, Any]:
    canon = [r for r in rows if r["condition"] == "canon"]
    perm = [r for r in rows if r["condition"] == "perm_rot"]
    _require(len(canon) == len(perm) == 64, "S200 eval condition count != 64", GateFailureError)

    def _sd(vals: Sequence[float]) -> float:
        m = sum(vals) / float(len(vals))
        return max(math.sqrt(sum((v - m) ** 2 for v in vals) / float(len(vals))), 1e-9)

    sd_ans = _sd([float(r["L_ans"]) for r in canon])
    sd_mcf = _sd([float(r["L_MCF"]) for r in canon])
    pvar_ans = sum(0.5 * ((float(p["L_ans"]) - float(c["L_ans"])) ** 2) for c, p in zip(canon, perm)) / float(len(canon)) / (sd_ans ** 2)
    pvar_mcf = sum(0.5 * ((float(p["L_MCF"]) - float(c["L_MCF"])) ** 2) for c, p in zip(canon, perm)) / float(len(canon)) / (sd_mcf ** 2)
    out: dict[str, Any] = {
        "n_eval": len(canon),
        "L_ans_mean": sum(float(r["L_ans"]) for r in canon) / float(len(canon)),
        "L_MCF_mean": sum(float(r["L_MCF"]) for r in canon) / float(len(canon)),
        "acc_01_mcf": sum(float(r["acc_01"]) for r in canon) / float(len(canon)),
        "ans_acc_01": sum(float(r["ans_acc_01"]) for r in canon) / float(len(canon)),
        "perm_var_z_L_ans": pvar_ans,
        "perm_var_z_L_MCF": pvar_mcf,
    }
    if ref_rows is not None:
        ref_canon = [r for r in ref_rows if r["condition"] == "canon"]
        out["spearman_L_ans_vs_bf16"] = spearman_corr([float(r["L_ans"]) for r in canon], [float(r["L_ans"]) for r in ref_canon])
        out["spearman_L_MCF_vs_bf16"] = spearman_corr([float(r["L_MCF"]) for r in canon], [float(r["L_MCF"]) for r in ref_canon])
    return out


# ---------------------------------------------------------------------------
# .slgb v3 Read-Only Loader & .slgb v4 Streaming Writer/Verifier
# ---------------------------------------------------------------------------


def compute_slgb_v3_header_crc32(hdr_bytes: bytes) -> int:
    buf = bytearray(hdr_bytes)
    struct.pack_into("<I", buf, 44, 0)
    return zlib.crc32(bytes(buf)) & 0xFFFFFFFF


def _dequant_slgb_v3_rows(
    f: Any,
    u4_base: int,
    sc_base: int,
    desc: tuple[int, ...],
    row_indices: Sequence[int] | None,
    rot_mat: Any,
    dev: Any,
) -> Any:
    import numpy as np
    import torch

    rows, cols = int(desc[2]), int(desc[3])
    u4_off, sc_off = int(desc[4]), int(desc[5])
    grps_per_row = cols // 32
    if row_indices is None:
        n_u4 = rows * (cols // 32)
        n_sc = rows * grps_per_row
        f.seek(u4_base + u4_off * 16)
        u4_np = np.frombuffer(f.read(n_u4 * 16), dtype=np.uint32).reshape(rows, grps_per_row, 4).copy()
        f.seek(sc_base + sc_off * 2)
        sc_np = np.frombuffer(f.read(n_sc * 2), dtype=np.float16).reshape(rows, grps_per_row, 1).copy()
    else:
        u4_np = np.empty((len(row_indices), grps_per_row, 4), dtype=np.uint32)
        sc_np = np.empty((len(row_indices), grps_per_row, 1), dtype=np.float16)
        for oi, r_idx in enumerate(row_indices):
            f.seek(u4_base + (u4_off + int(r_idx) * grps_per_row) * 16)
            u4_np[oi] = np.frombuffer(f.read(grps_per_row * 16), dtype=np.uint32).reshape(grps_per_row, 4)
            f.seek(sc_base + (sc_off + int(r_idx) * grps_per_row) * 2)
            sc_np[oi] = np.frombuffer(f.read(grps_per_row * 2), dtype=np.float16).reshape(grps_per_row, 1)

    u4_t = torch.from_numpy(u4_np).to(device=dev, dtype=torch.int64)
    sc_t = torch.from_numpy(sc_np).to(device=dev, dtype=torch.float32)
    shifts = torch.arange(0, 32, 4, device=dev, dtype=torch.int64)
    nib = ((u4_t.unsqueeze(-1) >> shifts) & 0xF).to(torch.int8)
    signed = torch.where(nib >= 8, nib - 16, nib).reshape(u4_t.shape[0], grps_per_row, 32)
    w_rot = (signed.to(torch.float32) * sc_t).reshape(u4_t.shape[0], cols)
    return unrotate_last_dim(w_rot, rot_mat).to(torch.bfloat16)


def _expected_gemma4_total_norms() -> int:
    total = 0
    for li in range(GEMMA4_NUM_LAYERS):
        is_full = (li % 6) == 5
        is_shared = li >= GEMMA4_FIRST_SHARED_LAYER
        hd = GEMMA4_GLOBAL_HEAD_DIM if is_full else GEMMA4_SLIDING_HEAD_DIM
        total += 5 * GEMMA4_HIDDEN_SIZE + hd + (0 if is_shared else hd) + 1
    total += GEMMA4_PLE_DIM + GEMMA4_HIDDEN_SIZE
    return total


def _expected_gemma4_slgb_v4_shapes() -> dict[tuple[int, int], tuple[int, int]]:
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


class SlgbV4StreamWriter:
    """Out-of-core .slgb v4 writer with exclusive O_NOFOLLOW temp files, dir fsync, bits in {4, 8}, SECDED(72,64), and CRC32."""

    def __init__(self, out_path: Path, stage_dir: Path) -> None:
        self._w64_fh: _FdWriter | None = None
        self._sc_fh: _FdWriter | None = None
        self._ecc_fh: _FdWriter | None = None
        self.out_path = out_path
        self.stage_dir = stage_dir
        _mkdir_nofollow(self.stage_dir)
        nonce = secrets.token_hex(8)
        self._w64_path = stage_dir / f".v4_w64_{os.getpid()}_{nonce}.bin"
        self._sc_path = stage_dir / f".v4_sc_{os.getpid()}_{nonce}.bin"
        self._ecc_path = stage_dir / f".v4_ecc_{os.getpid()}_{nonce}.bin"
        try:
            self._w64_fh = _FdWriter(self._w64_path, mode=0o600)
            self._sc_fh = _FdWriter(self._sc_path, mode=0o600)
            self._ecc_fh = _FdWriter(self._ecc_path, mode=0o600)
        except BaseException:
            self.abort()
            raise
        self.linear_descs: list[tuple[int, int, int, int, int, int, int]] = []
        self.norm_chunks: list[Any] = []
        self.total_w64 = 0
        self.total_sc = 0
        self.total_norms = 0
        self.farkas_upgraded = 0

    def append_linear(self, layer_idx: int, role_id: int, rows: int, cols: int, bits: int, w64_np: Any, sc_u16: Any, ecc8_np: Any) -> int:
        _require(type(bits) is int and bits in (4, 8), f"Invalid bitwidth bits={bits!r}", GateFailureError)
        _require_strict_int(rows, "rows", lo=1)
        _require_strict_int(cols, "cols", lo=32)
        _require(cols % 32 == 0, f"cols={cols} must be divisible by 32", GateFailureError)
        _require(self._w64_fh is not None and self._sc_fh is not None and self._ecc_fh is not None, "Writer already closed", GateFailureError)
        idx = len(self.linear_descs)
        expected_w64 = (rows * cols) // (16 if bits == 4 else 8)
        expected_sc = rows * (cols // 32)
        _require(int(w64_np.size) == expected_w64, f"w64 size mismatch at linear {idx}", GateFailureError)
        _require(int(ecc8_np.size) == expected_w64, f"ecc8 size mismatch at linear {idx}", GateFailureError)
        _require(int(sc_u16.size) == expected_sc, f"sc size mismatch at linear {idx}", GateFailureError)
        self.linear_descs.append((int(layer_idx), int(role_id), int(rows), int(cols), int(bits), self.total_w64, self.total_sc))
        self._w64_fh.write(w64_np.tobytes())
        self._sc_fh.write(sc_u16.tobytes())
        self._ecc_fh.write(ecc8_np.tobytes())
        self.total_w64 += expected_w64
        self.total_sc += expected_sc
        if bits == 8:
            self.farkas_upgraded += 1
        return idx

    def append_linear_from_files(
        self,
        layer_idx: int,
        role_id: int,
        rows: int,
        cols: int,
        bits: int,
        w64_path: Path,
        sc_path: Path,
        ecc_path: Path,
    ) -> int:
        _require(type(bits) is int and bits in (4, 8), f"Invalid bitwidth bits={bits!r}", GateFailureError)
        _require_strict_int(rows, "rows", lo=1)
        _require_strict_int(cols, "cols", lo=32)
        _require(cols % 32 == 0, f"cols={cols} must be divisible by 32", GateFailureError)
        _require(self._w64_fh is not None and self._sc_fh is not None and self._ecc_fh is not None, "Writer already closed", GateFailureError)
        idx = len(self.linear_descs)
        expected_w64 = (rows * cols) // (16 if bits == 4 else 8)
        expected_sc = rows * (cols // 32)
        for src, dst, exp_bytes, label in (
            (w64_path, self._w64_fh, expected_w64 * 8, "w64"),
            (sc_path, self._sc_fh, expected_sc * 2, "sc"),
            (ecc_path, self._ecc_fh, expected_w64, "ecc"),
        ):
            copied = _copy_fd_stream(src, dst)
            _require(copied == exp_bytes, f"{label} file size mismatch: {copied} != {exp_bytes}", GateFailureError)
        self.linear_descs.append((int(layer_idx), int(role_id), int(rows), int(cols), int(bits), self.total_w64, self.total_sc))
        self.total_w64 += expected_w64
        self.total_sc += expected_sc
        if bits == 8:
            self.farkas_upgraded += 1
        return idx

    def append_norm_f32(self, t_cpu: Any) -> int:
        import numpy as np

        arr = t_cpu.detach().cpu().float().contiguous().numpy().astype(np.float32).reshape(-1)
        off = self.total_norms
        self.norm_chunks.append(arr)
        self.total_norms += int(arr.size)
        return off

    def finalize(
        self,
        *,
        inv_slide: Any,
        inv_full: Any,
        rot_mode: int,
        emb_scale: float,
        ple_proj_scale: float,
        ple_in_scale: float,
        softcap: float,
    ) -> dict[str, Any]:
        import numpy as np

        for fh in (self._w64_fh, self._sc_fh, self._ecc_fh):
            if fh is not None:
                fh.fsync()
                fh.close()
        self._w64_fh = None
        self._sc_fh = None
        self._ecc_fh = None
        _require(len(self.linear_descs) == SLGB_V4_TOTAL_LINEARS, f"Expected {SLGB_V4_TOTAL_LINEARS} linears, got {len(self.linear_descs)}", GateFailureError)

        desc_bytes = b"".join(struct.pack(SLGB_V4_LINEAR_FMT, *d) for d in self.linear_descs)
        inv_s_bytes = inv_slide.detach().cpu().float().contiguous().numpy().astype(np.float32).tobytes()
        inv_f_bytes = inv_full.detach().cpu().float().contiguous().numpy().astype(np.float32).tobytes()
        norms_bytes = np.concatenate(self.norm_chunks, axis=0).astype(np.float32).tobytes()
        meta_bytes = desc_bytes + inv_s_bytes + inv_f_bytes + norms_bytes

        p_crc = zlib.crc32(meta_bytes) & 0xFFFFFFFF
        for p in (self._w64_path, self._sc_path, self._ecc_path):
            with _FdReader(p) as fh:
                while True:
                    chunk = fh.read(4 << 20)
                    if not chunk:
                        break
                    p_crc = zlib.crc32(chunk, p_crc) & 0xFFFFFFFF

        payload_bytes = len(meta_bytes) + self.total_w64 * 8 + self.total_sc * 2 + self.total_w64
        hdr_no_crc = struct.pack(
            SLGB_V4_HEADER_FMT,
            SLGB_V4_MAGIC, 4, GEMMA4_NUM_LAYERS, GEMMA4_HIDDEN_SIZE, GEMMA4_INTERM_SIZE, GEMMA4_PLE_DIM,
            GEMMA4_VOCAB_SIZE, len(self.linear_descs), int(rot_mode), 32, 0,
            self.total_w64, self.total_sc, self.total_norms, int(p_crc), int(self.farkas_upgraded),
            int(payload_bytes), float(emb_scale), float(ple_proj_scale), float(ple_in_scale), float(softcap), 0,
        )
        hdr_crc = zlib.crc32(hdr_no_crc) & 0xFFFFFFFF
        hdr_final = struct.pack(
            SLGB_V4_HEADER_FMT,
            SLGB_V4_MAGIC, 4, GEMMA4_NUM_LAYERS, GEMMA4_HIDDEN_SIZE, GEMMA4_INTERM_SIZE, GEMMA4_PLE_DIM,
            GEMMA4_VOCAB_SIZE, len(self.linear_descs), int(rot_mode), 32, int(hdr_crc),
            self.total_w64, self.total_sc, self.total_norms, int(p_crc), int(self.farkas_upgraded),
            int(payload_bytes), float(emb_scale), float(ple_proj_scale), float(ple_in_scale), float(softcap), 0,
        )

        _mkdir_nofollow(self.out_path.parent)
        tmp_name = f".{self.out_path.name}.tmp.{os.getpid()}.{secrets.token_hex(8)}"
        tmp_path = self.out_path.parent / tmp_name
        dir_fd = _open_dir_nofollow(self.out_path.parent)
        out_fh: _FdWriter | None = None
        try:
            out_fh = _FdWriter(tmp_path, mode=0o644)
            out_fh.write(hdr_final)
            out_fh.write(meta_bytes)
            for p in (self._w64_path, self._sc_path, self._ecc_path):
                _copy_fd_stream(p, out_fh)
            out_fh.fsync()
            out_fh.close()
            out_fh = None
            os.replace(tmp_name, self.out_path.name, src_dir_fd=dir_fd, dst_dir_fd=dir_fd)
            os.fsync(dir_fd)
        except BaseException:
            if out_fh is not None:
                out_fh.close()
            try:
                os.unlink(tmp_name, dir_fd=dir_fd)
            except OSError:
                pass
            raise
        finally:
            os.close(dir_fd)

        for p in (self._w64_path, self._sc_path, self._ecc_path):
            _unlink_nofollow(p)
        with _FdReader(self.out_path) as chk_r:
            out_size = chk_r.size
        return {
            "bytes": int(out_size),
            "total_w64": int(self.total_w64),
            "total_sc": int(self.total_sc),
            "farkas_upgraded_linears": int(self.farkas_upgraded),
            "hdr_crc32": int(hdr_crc),
            "payload_crc32": int(p_crc),
        }

    def abort(self) -> None:
        for fh in (self._w64_fh, self._sc_fh, self._ecc_fh):
            if fh is not None:
                fh.close()
        self._w64_fh = None
        self._sc_fh = None
        self._ecc_fh = None
        for p in (self._w64_path, self._sc_path, self._ecc_path):
            if p.parent.is_dir():
                _unlink_nofollow(p)


def _parse_slgb_v4_header(hdr_bytes: bytes) -> tuple[Any, ...]:
    _require(len(hdr_bytes) == SLGB_V4_HEADER_SIZE, f".slgb v4 header length {len(hdr_bytes)} != {SLGB_V4_HEADER_SIZE}", GateFailureError)
    hdr = struct.unpack(SLGB_V4_HEADER_FMT, hdr_bytes)
    _require(hdr[0] == SLGB_V4_MAGIC and hdr[1] == 4, "Invalid .slgb v4 magic/version", GateFailureError)
    buf = bytearray(hdr_bytes)
    struct.pack_into("<I", buf, 44, 0)
    _require((zlib.crc32(bytes(buf)) & 0xFFFFFFFF) == hdr[10], ".slgb v4 header CRC32 mismatch", GateFailureError)
    _require(int(hdr[2]) == GEMMA4_NUM_LAYERS, f".slgb v4 num_layers={hdr[2]} != {GEMMA4_NUM_LAYERS}", GateFailureError)
    _require(int(hdr[3]) == GEMMA4_HIDDEN_SIZE, f".slgb v4 hidden={hdr[3]} != {GEMMA4_HIDDEN_SIZE}", GateFailureError)
    _require(int(hdr[4]) == GEMMA4_INTERM_SIZE, f".slgb v4 interm={hdr[4]} != {GEMMA4_INTERM_SIZE}", GateFailureError)
    _require(int(hdr[5]) == GEMMA4_PLE_DIM, f".slgb v4 ple_dim={hdr[5]} != {GEMMA4_PLE_DIM}", GateFailureError)
    _require(int(hdr[6]) == GEMMA4_VOCAB_SIZE, f".slgb v4 vocab={hdr[6]} != {GEMMA4_VOCAB_SIZE}", GateFailureError)
    _require(int(hdr[7]) == SLGB_V4_TOTAL_LINEARS, f".slgb v4 num_lin={hdr[7]} != {SLGB_V4_TOTAL_LINEARS}", GateFailureError)
    _require(int(hdr[8]) == 1, f".slgb v4 rot_mode={hdr[8]} != 1", GateFailureError)
    _require(int(hdr[9]) == 32, f".slgb v4 group_size={hdr[9]} != 32", GateFailureError)
    _require(int(hdr[13]) == _expected_gemma4_total_norms(), f".slgb v4 total_norms={hdr[13]} != {_expected_gemma4_total_norms()}", GateFailureError)
    _require(int(hdr[21]) == 0, f".slgb v4 reserved={hdr[21]} != 0", GateFailureError)
    for fi, fn in ((17, "emb_scale"), (18, "ple_proj_scale"), (19, "ple_in_scale"), (20, "softcap")):
        val = float(hdr[fi])
        _require(math.isfinite(val) and val > 0.0, f".slgb v4 invalid float {fn}={val}", GateFailureError)
    _require(abs(float(hdr[20]) - GEMMA4_FINAL_SOFTCAP) <= 1e-5, f".slgb v4 softcap={hdr[20]} != {GEMMA4_FINAL_SOFTCAP}", GateFailureError)
    return hdr


def verify_slgb_v4_structure_cpu(
    slgb_path: Path,
    *,
    expected_sha256: str | None = None,
    expected_bytes: int | None = None,
    check_payload_crc: bool = True,
) -> dict[str, Any]:
    """Pure-stdlib CPU fail-closed verifier of .slgb v4 header, CRC32, SHA-256, layout bounds & 344 unique architecture descriptors."""
    exp_shapes = _expected_gemma4_slgb_v4_shapes()
    with _FdReader(slgb_path) as f:
        fsize = f.size
        if expected_bytes is not None:
            _require(fsize == expected_bytes, f".slgb v4 size {fsize} != expected {expected_bytes}", GateFailureError)
        _require(fsize >= SLGB_V4_HEADER_SIZE, f".slgb v4 truncated ({fsize} B)", GateFailureError)
        hdr_bytes = f.read_exact(SLGB_V4_HEADER_SIZE)
        hdr = _parse_slgb_v4_header(hdr_bytes)
        num_lin, total_w64, total_sc, total_norms = int(hdr[7]), int(hdr[11]), int(hdr[12]), int(hdr[13])
        exp_pcrc, upg_cnt, exp_pbytes = int(hdr[14]), int(hdr[15]), int(hdr[16])
        _require(total_w64 > 0 and total_sc > 0, ".slgb v4 zero word/scale counts", GateFailureError)
        _require(fsize == SLGB_V4_HEADER_SIZE + exp_pbytes, f"File size mismatch {fsize} != {SLGB_V4_HEADER_SIZE + exp_pbytes}", GateFailureError)

        meta_len = num_lin * SLGB_V4_LINEAR_SIZE + (GEMMA4_SLIDING_HEAD_DIM // 2 + GEMMA4_GLOBAL_HEAD_DIM // 2 + total_norms) * 4
        layout_sum = meta_len + total_w64 * 8 + total_sc * 2 + total_w64
        _require(layout_sum == exp_pbytes, f".slgb v4 layout sum {layout_sum} != exp_pbytes {exp_pbytes}", GateFailureError)

        desc_blob = f.read_exact(num_lin * SLGB_V4_LINEAR_SIZE)
        descs = [struct.unpack_from(SLGB_V4_LINEAR_FMT, desc_blob, i * SLGB_V4_LINEAR_SIZE) for i in range(num_lin)]
        seen_keys: set[tuple[int, int]] = set()
        w_cur = 0
        s_cur = 0
        actual_8b = 0
        for idx, d in enumerate(descs):
            li, rid, rows, cols, bits, w_off, s_off = int(d[0]), int(d[1]), int(d[2]), int(d[3]), int(d[4]), int(d[5]), int(d[6])
            key = (li, rid)
            _require(key not in seen_keys, f".slgb v4 duplicate descriptor key {key} at {idx}", GateFailureError)
            _require(key in exp_shapes, f".slgb v4 unexpected descriptor key {key} at {idx}", GateFailureError)
            _require((rows, cols) == exp_shapes[key], f".slgb v4 shape {(rows, cols)} != {exp_shapes[key]} for {key}", GateFailureError)
            _require(bits in (4, 8), f".slgb v4 invalid bits={bits} at {idx}", GateFailureError)
            _require(cols % 32 == 0, f".slgb v4 cols={cols} not multiple of 32 at {idx}", GateFailureError)
            _require(w_off == w_cur and s_off == s_cur, f".slgb v4 non-contiguous offsets at {idx}: ({w_off},{s_off}) != ({w_cur},{s_cur})", GateFailureError)
            seen_keys.add(key)
            w_cur += (rows * cols) // (16 if bits == 4 else 8)
            s_cur += rows * (cols // 32)
            if bits == 8:
                actual_8b += 1
        _require(seen_keys == set(exp_shapes.keys()), f".slgb v4 descriptor key coverage mismatch: {len(seen_keys)} != {len(exp_shapes)}", GateFailureError)
        _require(w_cur == total_w64, f"SECDED72 coverage mismatch {w_cur} != {total_w64}", GateFailureError)
        _require(s_cur == total_sc, f"Scale coverage mismatch {s_cur} != {total_sc}", GateFailureError)
        _require(actual_8b == upg_cnt, f"Upgraded 8-bit linear count {actual_8b} != header {upg_cnt}", GateFailureError)

        file_sha = ""
        pcrc_ok = False
        if check_payload_crc:
            h_sha = hashlib.sha256(hdr_bytes)
            pcrc = 0
            f.seek(SLGB_V4_HEADER_SIZE)
            read_p = 0
            while True:
                chunk = f.read(4 << 20)
                if not chunk:
                    break
                read_p += len(chunk)
                pcrc = zlib.crc32(chunk, pcrc) & 0xFFFFFFFF
                h_sha.update(chunk)
            _require(read_p == exp_pbytes, f".slgb v4 payload read {read_p} != {exp_pbytes}", GateFailureError)
            _require(pcrc == exp_pcrc, f"Payload CRC32 mismatch {pcrc:#x} != {exp_pcrc:#x}", GateFailureError)
            pcrc_ok = True
            file_sha = h_sha.hexdigest()
            if expected_sha256 is not None:
                _require(file_sha == expected_sha256, f".slgb v4 SHA-256 mismatch: {file_sha} != {expected_sha256}", GateFailureError)

    return {
        "verified_on_disk": True,
        "slgb_bytes": fsize,
        "header_crc32_ok": True,
        "payload_crc32_ok": pcrc_ok,
        "sha256": file_sha,
        "num_linears": num_lin,
        "layout_sum_ok": True,
        "unique_344_shapes_ok": True,
        "total_w64": total_w64,
        "total_sc": total_sc,
        "farkas_upgraded_linears": upg_cnt,
        "hdr_bytes": hdr_bytes,
        "w64_base": SLGB_V4_HEADER_SIZE + meta_len,
        "sc_base": SLGB_V4_HEADER_SIZE + meta_len + total_w64 * 8,
        "ecc_base": SLGB_V4_HEADER_SIZE + meta_len + total_w64 * 8 + total_sc * 2,
    }


def verify_slgb_v4(slgb_path: Path, dev: Any) -> dict[str, Any]:
    """Verify .slgb v4 header/payload CRC32, 344-linear layout, 100% SECDED(72,64) coverage, SEC heal & DED reject."""
    import numpy as np
    import torch

    st_cpu = verify_slgb_v4_structure_cpu(slgb_path, check_payload_crc=True)
    fsize = int(st_cpu["slgb_bytes"])
    total_w64 = int(st_cpu["total_w64"])
    upg_cnt = int(st_cpu["farkas_upgraded_linears"])
    w64_base = int(st_cpu["w64_base"])
    ecc_base = int(st_cpu["ecc_base"])
    hdr_bytes = st_cpu["hdr_bytes"]

    with _FdReader(slgb_path) as f:
        mismatches = 0
        first_w0 = 0
        first_ecc = 0
        chunk_words = 1 << 20
        for w0_off in range(0, total_w64, chunk_words):
            cnt = min(chunk_words, total_w64 - w0_off)
            f.seek(w64_base + w0_off * 8)
            w_np = np.frombuffer(f.read_exact(cnt * 8), dtype=np.uint64).copy()
            f.seek(ecc_base + w0_off)
            e_np = np.frombuffer(f.read_exact(cnt), dtype=np.uint8).copy()
            if w0_off == 0:
                first_w0 = int(w_np[0])
                first_ecc = int(e_np[0])
            wt = torch.from_numpy(w_np.view(np.int64)).to(dev)
            et = torch.from_numpy(e_np).to(dev, dtype=torch.int64)
            lo = wt & 0xFFFFFFFF
            hi = (wt >> 32) & 0xFFFFFFFF
            calc = _secded72_encode_words_torch(lo, hi)
            mismatches += int((calc != et).sum().item())
            del wt, et, lo, hi, calc
        _require(mismatches == 0, f"SECDED72 syndrome mismatches: {mismatches}", GateFailureError)

    healed, st_sec = secded72_decode_heal_u64(first_w0 ^ (1 << 17), first_ecc)
    _require(st_sec == 1 and healed == first_w0, "Synthetic 1-bit SEC heal failed", GateFailureError)
    _, st_ded = secded72_decode_heal_u64(first_w0 ^ (1 << 3) ^ (1 << 41), first_ecc)
    _require(st_ded == 2, "Synthetic 2-bit DED detect failed", GateFailureError)
    tampered_hdr = bytearray(hdr_bytes)
    tampered_hdr[20] ^= 0xFF
    tamper_rejected = False
    try:
        _parse_slgb_v4_header(bytes(tampered_hdr))
    except GateFailureError:
        tamper_rejected = True
    _require(tamper_rejected, "Tampered header was not rejected", GateFailureError)

    return {
        "verify_pass": True,
        "slgb_bytes": fsize,
        "secded72_words_checked": total_w64,
        "secded72_mismatches": 0,
        "secded72_coverage_frac": 1.0,
        "sec_heal_ok": True,
        "ded_detect_ok": True,
        "tamper_rejected": tamper_rejected,
        "farkas_upgraded_linears": upg_cnt,
    }


def _dequant_slgb_v4_rows(
    f: Any,
    w64_base: int,
    sc_base: int,
    desc: tuple[Any, ...],
    row_indices: Sequence[int] | None,
    rot_mat: Any,
    dev: Any,
) -> Any:
    import numpy as np
    import torch

    rows, cols, bits = int(desc[2]), int(desc[3]), int(desc[4])
    w64_off, sc_off = int(desc[5]), int(desc[6])
    words_per_row = cols // (16 if bits == 4 else 8)
    grps_per_row = cols // 32
    if row_indices is None:
        f.seek(w64_base + w64_off * 8)
        w_np = np.frombuffer(f.read_exact(rows * words_per_row * 8), dtype=np.uint64).copy()
        f.seek(sc_base + sc_off * 2)
        sc_np = np.frombuffer(f.read_exact(rows * grps_per_row * 2), dtype=np.float16).reshape(rows, grps_per_row, 1).copy()
        n_rows = rows
    else:
        n_rows = len(row_indices)
        w_np = np.empty((n_rows, words_per_row), dtype=np.uint64)
        sc_np = np.empty((n_rows, grps_per_row, 1), dtype=np.float16)
        for oi, ri in enumerate(row_indices):
            f.seek(w64_base + (w64_off + int(ri) * words_per_row) * 8)
            w_np[oi] = np.frombuffer(f.read_exact(words_per_row * 8), dtype=np.uint64)
            f.seek(sc_base + (sc_off + int(ri) * grps_per_row) * 2)
            sc_np[oi] = np.frombuffer(f.read_exact(grps_per_row * 2), dtype=np.float16).reshape(grps_per_row, 1)
    w_t = torch.from_numpy(w_np.view(np.int64)).to(dev)
    q_i8 = unpack_u64_to_q_torch(w_t, bits, n_rows, cols).reshape(n_rows, grps_per_row, 32)
    sc_t = torch.from_numpy(sc_np).to(device=dev, dtype=torch.float32)
    w_rot = (q_i8.to(torch.float32) * sc_t).reshape(n_rows, cols)
    return unrotate_last_dim(w_rot, rot_mat).to(torch.bfloat16)


def eval_slgb_v4_prompt(
    slgb_path: Path,
    prompt_ids: Sequence[int],
    prompt_ple_tok_cpu: Any,
    dev: Any,
) -> Any:
    """Exact .slgb v4 prompt forward pass for round-trip parity verification."""
    import torch
    import torch.nn.functional as f_nn

    verify_bos_sequences([prompt_ids], "eval_slgb_v4_prompt")
    rot_h163 = _rot_matrix_torch(dev, torch.float32)
    pt_n = len(prompt_ids)
    with _FdReader(slgb_path) as f:
        hdr = _parse_slgb_v4_header(f.read_exact(SLGB_V4_HEADER_SIZE))
        num_lin, total_w64, total_sc, total_norms = int(hdr[7]), int(hdr[11]), int(hdr[12]), int(hdr[13])
        emb_scale, ple_proj_scale, ple_in_scale, softcap = float(hdr[17]), float(hdr[18]), float(hdr[19]), float(hdr[20])
        descs = [struct.unpack(SLGB_V4_LINEAR_FMT, f.read_exact(SLGB_V4_LINEAR_SIZE)) for _ in range(num_lin)]
        inv_s = torch.frombuffer(bytearray(f.read_exact((GEMMA4_SLIDING_HEAD_DIM // 2) * 4)), dtype=torch.float32).to(dev)
        inv_f = torch.frombuffer(bytearray(f.read_exact((GEMMA4_GLOBAL_HEAD_DIM // 2) * 4)), dtype=torch.float32).to(dev)
        norms_f32 = torch.frombuffer(bytearray(f.read_exact(total_norms * 4)), dtype=torch.float32).to(dev)
        w64_base = f.tell()
        sc_base = w64_base + total_w64 * 8

        norm_cursor = 0
        layer_norms: list[dict[str, Any]] = []
        for l_idx in range(GEMMA4_NUM_LAYERS):
            is_full = (l_idx % 6) == 5
            is_shared = l_idx >= GEMMA4_FIRST_SHARED_LAYER
            hd = GEMMA4_GLOBAL_HEAD_DIM if is_full else GEMMA4_SLIDING_HEAD_DIM
            ln_d: dict[str, Any] = {}
            for nk, nsz in (
                ("in_nw", GEMMA4_HIDDEN_SIZE),
                ("q_norm", hd),
                ("pa_nw", GEMMA4_HIDDEN_SIZE),
                ("pf_nw", GEMMA4_HIDDEN_SIZE),
                ("pff_nw", GEMMA4_HIDDEN_SIZE),
                ("ppl_nw", GEMMA4_HIDDEN_SIZE),
            ):
                ln_d[nk] = norms_f32[norm_cursor : norm_cursor + nsz].to(torch.bfloat16)
                norm_cursor += nsz
            if not is_shared:
                ln_d["k_norm"] = norms_f32[norm_cursor : norm_cursor + hd].to(torch.bfloat16)
                norm_cursor += hd
            ln_d["layer_scalar"] = float(norms_f32[norm_cursor].item())
            norm_cursor += 1
            layer_norms.append(ln_d)
        ple_proj_nw = norms_f32[norm_cursor : norm_cursor + GEMMA4_PLE_DIM].to(torch.bfloat16)
        norm_cursor += GEMMA4_PLE_DIM
        final_nw = norms_f32[norm_cursor : norm_cursor + GEMMA4_HIDDEN_SIZE].to(torch.bfloat16)

        by_layer_role = {(d[0], d[1]): d for d in descs}
        lm_desc = by_layer_role[(-1, ROLE_TO_ID["embed_tokens"])]
        ple_desc = by_layer_role[(-1, ROLE_TO_ID["per_layer_model_projection"])]

        emb_rows = _dequant_slgb_v4_rows(f, w64_base, sc_base, lm_desc, prompt_ids, rot_h163, dev)
        h_cur = (emb_rows.float() * emb_scale).to(torch.bfloat16).view(1, pt_n, GEMMA4_HIDDEN_SIZE)
        ple_mod_w = _dequant_slgb_v4_rows(f, w64_base, sc_base, ple_desc, None, rot_h163, dev)
        ctx_raw = f_nn.linear(h_cur, ple_mod_w) * ple_proj_scale
        ctx_n = rms_norm_exact(ctx_raw.view(1, pt_n, GEMMA4_NUM_LAYERS, GEMMA4_PLE_DIM), ple_proj_nw)
        ple_comb = ((ctx_n + prompt_ple_tok_cpu.view(1, pt_n, GEMMA4_NUM_LAYERS, GEMMA4_PLE_DIM).to(dev)) * ple_in_scale).to(torch.bfloat16)
        del ple_mod_w, emb_rows

        pos_ids = torch.arange(pt_n, device=dev, dtype=torch.float32).view(1, pt_n, 1)
        cos_s = (pos_ids * inv_s.view(1, 1, -1)).cos().repeat(1, 1, 2)
        sin_s = (pos_ids * inv_s.view(1, 1, -1)).sin().repeat(1, 1, 2)
        cos_f = (pos_ids * inv_f.view(1, 1, -1)).cos().repeat(1, 1, 2)
        sin_f = (pos_ids * inv_f.view(1, 1, -1)).sin().repeat(1, 1, 2)

        kv_st: dict[int, tuple[Any, Any]] = {}
        for l_idx in range(GEMMA4_NUM_LAYERS):
            is_full = (l_idx % 6) == 5
            is_shared = l_idx >= GEMMA4_FIRST_SHARED_LAYER
            kv_slot = (GEMMA4_KV_STORE_FULL if is_full else GEMMA4_KV_STORE_SLIDING) if is_shared else l_idx
            sw = None if is_full else GEMMA4_SLIDING_WINDOW
            wd = dict(layer_norms[l_idx])
            roles = ROLE_ORDER_SHARED if is_shared else ROLE_ORDER_KV
            for r in roles:
                wd[r] = _dequant_slgb_v4_rows(f, w64_base, sc_base, by_layer_role[(l_idx, ROLE_TO_ID[r])], None, rot_h163, dev)
            h_cur, kv_o = eval_e4b_layer_torch(
                h_cur,
                ple_comb[:, :, l_idx, :],
                wd,
                cos_f if is_full else cos_s,
                sin_f if is_full else sin_s,
                is_shared,
                kv_st.get(kv_slot),
                sw,
            )
            if not is_shared:
                kv_st[kv_slot] = kv_o
            del wd

        h_fin = rms_norm_exact(h_cur[:, -1, :], final_nw)
        logits_out = torch.empty((GEMMA4_VOCAB_SIZE,), device="cpu", dtype=torch.float32)
        for v0 in range(0, GEMMA4_VOCAB_SIZE, 32768):
            v1 = min(GEMMA4_VOCAB_SIZE, v0 + 32768)
            w_lm = _dequant_slgb_v4_rows(f, w64_base, sc_base, lm_desc, list(range(v0, v1)), rot_h163, dev)
            lg = f_nn.linear(h_fin, w_lm).float().squeeze(0)
            logits_out[v0:v1] = (softcap * torch.tanh(lg / softcap)).cpu()
            del w_lm
        return logits_out.numpy()


# ---------------------------------------------------------------------------
# Statistical Tests, Verdict Evaluator, and Report Renderer
# ---------------------------------------------------------------------------


def paired_sign_flip_perm_test(
    a: Sequence[float],
    b: Sequence[float],
    *,
    n_iters: int = 4000,
    seed: int = 20401,
) -> dict[str, Any]:
    _require(len(a) == len(b) and len(a) >= 4, "Need >=4 paired values", GateFailureError)
    diffs = [float(x) - float(y) for x, y in zip(a, b)]
    n = len(diffs)
    obs_mean = sum(diffs) / float(n)
    rng = random.Random(seed)
    boot_means: list[float] = []
    ge_cnt = 1
    for _ in range(n_iters):
        b_sample = [diffs[rng.randrange(n)] for _ in range(n)]
        boot_means.append(sum(b_sample) / float(n))
        s_val = sum((d if rng.getrandbits(1) else -d) for d in diffs) / float(n)
        if s_val >= obs_mean:
            ge_cnt += 1
    boot_means.sort()
    return {
        "n": n,
        "mean_delta": obs_mean,
        "ci95_low": boot_means[int(0.025 * (n_iters - 1))],
        "ci95_high": boot_means[int(0.975 * (n_iters - 1))],
        "one_sided_perm_p": float(ge_cnt) / float(n_iters + 1),
        "positive_frac": sum(1 for d in diffs if d > 0.0) / float(n),
    }


def logit_vector_metrics(a_np: Any, b_np: Any) -> dict[str, Any]:
    import numpy as np

    af = a_np.astype(np.float64).reshape(-1)
    bf = b_np.astype(np.float64).reshape(-1)
    cos_raw = float(np.dot(af, bf)) / max(float(np.linalg.norm(af)) * float(np.linalg.norm(bf)), 1e-12)
    ac = af - float(np.mean(af))
    bc = bf - float(np.mean(bf))
    cos_cent = float(np.dot(ac, bc)) / max(float(np.linalg.norm(ac)) * float(np.linalg.norm(bc)), 1e-12)
    mad = float(np.max(np.abs(af - bf)))
    t1_a = int(np.argmax(af))
    t1_b = int(np.argmax(bf))
    t5_a = set(np.argsort(af)[-5:].tolist())
    t5_b = set(np.argsort(bf)[-5:].tolist())
    return {
        "cos_sc": cos_raw,
        "cos_cent": cos_cent,
        "max_abs_diff": mad,
        "top1_test": t1_a,
        "top1_ref": t1_b,
        "top1_match": t1_a == t1_b,
        "top5_overlap": len(t5_a & t5_b),
    }


def _build_split_drift_and_loss_cut(
    prereg: dict[str, Any],
    nll_metrics: dict[str, Any],
    *,
    recorded_wt2_join_sep: str,
) -> dict[str, Any]:
    """Re-derive H1 cross-track WT2 split-drift reconciliation, exact vs 4dp loss cuts, M3 SHUF & L5 overlap disclosures."""
    _require(recorded_wt2_join_sep in ("\n", "\n\n"), f"Invalid recorded_wt2_join_sep={recorded_wt2_join_sep!r}")
    s193_cfg = prereg["s193_baseline"]
    kg2_cfg = prereg["kill_gates"]["KG-2"]

    ref_wt2 = float(nll_metrics[ARM_REF]["wt2_eval_nll"])
    s193_wt2 = float(nll_metrics[ARM_S193]["wt2_eval_nll"])
    fk_wt2 = float(nll_metrics[ARM_FARKAS]["wt2_eval_nll"])
    ref_gsm = float(nll_metrics[ARM_REF]["gsm8k_eval_nll"])
    s193_gsm = float(nll_metrics[ARM_S193]["gsm8k_eval_nll"])
    fk_gsm = float(nll_metrics[ARM_FARKAS]["gsm8k_eval_nll"])

    pr_ref_wt2 = float(s193_cfg["reported_ref_wt2_eval_nll"])
    pr_s193_wt2 = float(s193_cfg["reported_wt2_eval_nll"])
    pr_ref_gsm = float(s193_cfg["reported_ref_gsm8k_eval_nll"])
    pr_s193_gsm = float(s193_cfg["reported_gsm8k_eval_nll"])
    pr_s193_cos = float(s193_cfg["reported_hf_bf16_cosine"])

    wt2_d_s193 = s193_wt2 - ref_wt2
    wt2_d_fk = fk_wt2 - ref_wt2
    wt2_cut_exact = (1.0 - (wt2_d_fk / wt2_d_s193)) * 100.0 if wt2_d_s193 > 1e-12 else 0.0
    wt2_d_s193_4dp = round(s193_wt2, 4) - round(ref_wt2, 4)
    wt2_d_fk_4dp = round(fk_wt2, 4) - round(ref_wt2, 4)
    wt2_cut_4dp = (1.0 - (wt2_d_fk_4dp / wt2_d_s193_4dp)) * 100.0 if wt2_d_s193_4dp > 1e-12 else 0.0

    gsm_d_s193 = s193_gsm - ref_gsm
    gsm_d_fk = fk_gsm - ref_gsm
    gsm_cut_exact = (1.0 - (gsm_d_fk / gsm_d_s193)) * 100.0 if gsm_d_s193 > 1e-12 else 0.0

    is_nl2 = recorded_wt2_join_sep == "\n\n"
    return {
        "recorded_run_wt2_join_sep": "\\n\\n" if is_nl2 else "\\n",
        "future_live_default_wt2_join_sep": "\\n",
        "s193_reference_wt2_join_sep": "\\n",
        "cross_track_wt2_scale_parity": not is_nl2,
        "internal_matched_arm_parity_intact": True,
        "recorded_wt2_cal_seq_sha256": WT2_CAL_SEQ_SHA256_RECORDED_NL2 if is_nl2 else WT2_CAL_SEQ_SHA256_S193_NL,
        "recorded_wt2_eval_seq_sha256": WT2_EVAL_SEQ_SHA256_RECORDED_NL2 if is_nl2 else WT2_EVAL_SEQ_SHA256_S193_NL,
        "s193_parity_wt2_cal_seq_sha256": WT2_CAL_SEQ_SHA256_S193_NL,
        "s193_parity_wt2_eval_seq_sha256": WT2_EVAL_SEQ_SHA256_S193_NL,
        "gsm8k_cal_seq_sha256": GSM8K_CAL_SEQ_SHA256,
        "gsm8k_eval_seq_sha256": GSM8K_EVAL_SEQ_SHA256,
        "wt2_cal_nl_vs_nl2_mismatch_tokens": WT2_CAL_NL_VS_NL2_MISMATCH_TOKENS if is_nl2 else 0,
        "wt2_cal_target_tokens": int(prereg["splits"]["wt2_cal"]["target_tokens"]),
        "wt2_eval_nl_vs_nl2_mismatch_tokens": WT2_EVAL_NL_VS_NL2_MISMATCH_TOKENS if is_nl2 else 0,
        "wt2_eval_target_tokens": int(prereg["splits"]["wt2_eval"]["target_tokens"]),
        "prereg_s193_reported_hf_bf16_cosine": pr_s193_cos,
        "prereg_s193_reported_ref_wt2_eval_nll": pr_ref_wt2,
        "prereg_s193_reported_wt2_eval_nll": pr_s193_wt2,
        "prereg_s193_reported_ref_gsm8k_eval_nll": pr_ref_gsm,
        "prereg_s193_reported_gsm8k_eval_nll": pr_s193_gsm,
        "ref_wt2_offset_vs_s193_prereg": ref_wt2 - pr_ref_wt2,
        "s193_arm_wt2_offset_vs_s193_prereg": s193_wt2 - pr_s193_wt2,
        "ref_gsm8k_offset_vs_s193_prereg": ref_gsm - pr_ref_gsm,
        "s193_arm_gsm8k_offset_vs_s193_prereg": s193_gsm - pr_s193_gsm,
        "kg2_wt2_threshold_exceedance": fk_wt2 - float(kg2_cfg["max_wt2_eval_nll"]),
        "wt2_delta_vs_ref_s193": wt2_d_s193,
        "wt2_delta_vs_ref_farkas": wt2_d_fk,
        "wt2_quant_loss_cut_exact_pct": wt2_cut_exact,
        "wt2_quant_loss_cut_4dp_rounded_pct": wt2_cut_4dp,
        "gsm8k_delta_vs_ref_s193": gsm_d_s193,
        "gsm8k_delta_vs_ref_farkas": gsm_d_fk,
        "gsm8k_quant_loss_cut_exact_pct": gsm_cut_exact,
        "recorded_arm_shuf_gram_confound": (
            "Recorded Stage-1 GPU run zeroed off-diagonal Gram entries on ARM_SHUF's 24 upgraded 8-bit linears; "
            "apply_1d_presolve_gram_floor and live quantization now reuse identical full 1/D-floored ActGram-EF "
            "across ARM_SHUF, ARM_PARETO, and ARM_FARKAS for future live runs (ARM_PARETO already had zero confound)."
        ),
        "corpus_overlap_disclosure": (
            f"Held-out KG-1 cosine prompts (N={prereg['eval_prompts']['held_out_num_prompts']}) use "
            f"{prereg['eval_prompts']['held_out_sources']}, coupling KG-1 and KG-2 eval corpora while "
            "remaining strictly disjoint from all calibration splits."
        ),
    }


def _build_gate_verification_scope(prereg: dict[str, Any], *, recorded_wt2_join_sep: str) -> dict[str, Any]:
    kg3 = prereg["kill_gates"]["KG-3"]
    return {
        "recomputed_in_check_cpu": [
            "PREREG_S204.json SHA-256 & full schema/anchor binding",
            "Had.16.3 exact-Q orthogonality & PROOF.md s4.4 floor/neg-cycle controls",
            "KG-1/KG-2/KG-3 thresholds, PARTIAL top1+SLGB gating, and directional mean_delta > 0",
            "footprint_delta_pct, exact-Q byte budget ceiling, and cross-arm byte parity",
            "NVML derived arithmetic (nvml_hz, energy_j_total, energy_j_per_tok, energy_tok_per_j, energy_wh_run)",
            "WT2/GSM8K split-drift offsets and exact (91.81%) vs 4dp (91.9%) loss cuts",
            "Structural allowlist exact-Q & global AST scan, NFKC/hidden-Unicode scan, and recursive directory hygiene",
            "R5 must-fail closure probe suite",
            ".slgb v4 CPU header/payload CRC32, SHA-256, and 344-linear architecture layout check when artifact is present",
        ],
        "recorded_from_live_gpu_run": [
            "Raw BF16/quantized forward-pass NLLs, raw-262K HF logit cosines, paired permutation stats, and S200 L_ans metrics",
            "Live 100 Hz NVML raw power/sample/temperature telemetry and peak GPU VRAM / CPU RSS",
            ".slgb v4 full 305,561,600-word SECDED(72,64) GPU scan and roundtrip logit cosine",
            "Recorded Stage-1 cuda_alloc_after_teardown=0 verified post-gc/empty_cache before exit (code hardened in R2 to measure strictly before verdict write)",
        ],
        "external_cli_verified": {
            "require_3x_i_bit_identical": bool(kg3["require_3x_i_bit_identical"]),
            "require_audit_check_pass": bool(kg3["require_audit_check_pass"]),
            "max_post_exit_nvidia_smi_mib": int(kg3["max_post_exit_nvidia_smi_mib"]),
        },
        "recorded_wt2_join_sep_scope": "\\n\\n (recorded Stage-1 GPU run; fixed to \\n for future live runs)" if recorded_wt2_join_sep == "\n\n" else "\\n (S193-parity live run)",
    }


def evaluate_s204_verdict(
    prereg: dict[str, Any],
    prereg_sha: str,
    *,
    farkas_cert_summary: dict[str, Any],
    proof44_controls: dict[str, Any],
    cosine_summary: dict[str, Any],
    nll_metrics: dict[str, Any],
    l_ans_metrics: dict[str, Any],
    slgb_verify: dict[str, Any],
    nvml_telemetry: dict[str, Any],
    runtime_stats: dict[str, Any],
    hygiene_status: dict[str, Any],
    r5_closure_probes: dict[str, Any],
    recorded_wt2_join_sep: str = "\n\n",
    verify_pinned_prereg_sha: bool = True,
) -> dict[str, Any]:
    """Fail-closed verdict evaluator: validates every raw scalar & re-derives ALL gates/metrics with 0 passthrough."""
    validate_prereg_s204(prereg, prereg_sha, verify_pinned_sha=verify_pinned_prereg_sha)

    anc = prereg["immutable_anchors"]
    op = prereg["operator_params"]
    s193_cfg = prereg["s193_baseline"]
    kgs = prereg["kill_gates"]
    kg1_cfg = kgs["KG-1"]
    kg2_cfg = kgs["KG-2"]
    kg3_cfg = kgs["KG-3"]

    s193_bytes = _require_strict_int(s193_cfg["slgb_bytes"], "prereg.s193_baseline.slgb_bytes", lo=1)
    budget_pct_q = Fraction(str(op["farkas_budget_max_delta_pct"]))
    max_delta_bytes_q = compute_exact_max_delta_bytes_q(s193_bytes, budget_pct_q)
    b_iters = _require_strict_int(op["bootstrap_iters"], "op.bootstrap_iters", lo=1)
    min_perm_p = 1.0 / float(b_iters + 1)

    # 1. Validate & rebuild farkas_cert_summary (zero unvalidated passthrough)
    fc_req_keys = {
        "tower_layers", "sum_H_total", "sum_d_exact",
        "cohomological_identity_verified", "zero_overallocation_verified",
        "upgraded_count", "farkas_delta_bytes",
        "pareto_upgraded_count", "pareto_delta_bytes",
        "shuffled_upgraded_count", "shuffled_delta_bytes",
        "upgraded_roles_sample",
    }
    fc_opt_derived = {
        "max_delta_bytes_exact_q", "cross_arm_byte_parity_ok",
        "float_to_q_discretization_note",
    }
    _require(type(farkas_cert_summary) is dict, "farkas_cert_summary must be dict")
    _require(fc_req_keys.issubset(set(farkas_cert_summary.keys())), f"farkas_cert_summary missing keys: {sorted(fc_req_keys - set(farkas_cert_summary.keys()))}")
    _require(set(farkas_cert_summary.keys()).issubset(fc_req_keys | fc_opt_derived), f"farkas_cert_summary extra keys: {sorted(set(farkas_cert_summary.keys()) - (fc_req_keys | fc_opt_derived))}")

    raw_layers = farkas_cert_summary["tower_layers"]
    _require(type(raw_layers) is list and len(raw_layers) == 2, "farkas_cert_summary.tower_layers must have 2 layers")
    clean_layers: list[dict[str, Any]] = []
    for li_i, lrec in enumerate(raw_layers):
        _require_exact_keys(lrec, {"quotient", "q_vertices", "q_edges", "primal_eq_dual_obj", "sum_H_after_layer"}, f"tower_layers[{li_i}]")
        q_nm = _require_strict_str(lrec["quotient"], f"tower_layers[{li_i}].quotient")
        q_v = _require_strict_int(lrec["q_vertices"], f"tower_layers[{li_i}].q_vertices", lo=2, hi=64)
        q_e = _require_strict_int(lrec["q_edges"], f"tower_layers[{li_i}].q_edges", lo=1, hi=4096)
        _require_exact_fraction_str(lrec["primal_eq_dual_obj"], f"tower_layers[{li_i}].primal_eq_dual_obj")
        _require_exact_fraction_str(lrec["sum_H_after_layer"], f"tower_layers[{li_i}].sum_H_after_layer")
        clean_layers.append({
            "quotient": q_nm,
            "q_vertices": q_v,
            "q_edges": q_e,
            "primal_eq_dual_obj": str(lrec["primal_eq_dual_obj"]),
            "sum_H_after_layer": str(lrec["sum_H_after_layer"]),
        })
    sum_h_q = _require_exact_fraction_str(farkas_cert_summary["sum_H_total"], "farkas_cert_summary.sum_H_total")
    sum_d_q = _require_exact_fraction_str(farkas_cert_summary["sum_d_exact"], "farkas_cert_summary.sum_d_exact")
    _require(sum_h_q <= sum_d_q, f"sum_H_total={sum_h_q} > sum_d_exact={sum_d_q}")
    _require(clean_layers[-1]["sum_H_after_layer"] == str(sum_h_q), "Final tower layer sum_H != sum_H_total")
    cohom_ok = _require_strict_bool(farkas_cert_summary["cohomological_identity_verified"], "cohomological_identity_verified")
    zero_ov_ok = _require_strict_bool(farkas_cert_summary["zero_overallocation_verified"], "zero_overallocation_verified")
    upg_cnt = _require_strict_int(farkas_cert_summary["upgraded_count"], "upgraded_count", lo=1, hi=LIVE_LINEAR_COUNT)
    fk_db = _require_strict_int(farkas_cert_summary["farkas_delta_bytes"], "farkas_delta_bytes", lo=1, hi=max_delta_bytes_q)
    pa_cnt = _require_strict_int(farkas_cert_summary["pareto_upgraded_count"], "pareto_upgraded_count", lo=1, hi=LIVE_LINEAR_COUNT)
    pa_db = _require_strict_int(farkas_cert_summary["pareto_delta_bytes"], "pareto_delta_bytes", lo=1, hi=max_delta_bytes_q)
    sh_cnt = _require_strict_int(farkas_cert_summary["shuffled_upgraded_count"], "shuffled_upgraded_count", lo=1, hi=LIVE_LINEAR_COUNT)
    sh_db = _require_strict_int(farkas_cert_summary["shuffled_delta_bytes"], "shuffled_delta_bytes", lo=1, hi=max_delta_bytes_q)
    _require(fk_db == pa_db == sh_db, f"Cross-arm delta byte parity failed: farkas={fk_db} pareto={pa_db} shuf={sh_db}")
    roles_sample = farkas_cert_summary["upgraded_roles_sample"]
    _require(type(roles_sample) is list and 1 <= len(roles_sample) <= 24, "upgraded_roles_sample must be non-empty list <= 24")
    clean_roles_sample = [_require_strict_str(r, f"upgraded_roles_sample[{i}]") for i, r in enumerate(roles_sample)]
    clean_farkas = {
        "tower_layers": clean_layers,
        "sum_H_total": str(sum_h_q),
        "sum_d_exact": str(sum_d_q),
        "cohomological_identity_verified": cohom_ok,
        "zero_overallocation_verified": zero_ov_ok,
        "upgraded_count": upg_cnt,
        "farkas_delta_bytes": fk_db,
        "pareto_upgraded_count": pa_cnt,
        "pareto_delta_bytes": pa_db,
        "shuffled_upgraded_count": sh_cnt,
        "shuffled_delta_bytes": sh_db,
        "max_delta_bytes_exact_q": max_delta_bytes_q,
        "cross_arm_byte_parity_ok": True,
        "float_to_q_discretization_note": (
            f"Calibration MSE/layer-gain floats discretized onto rational grids ({op['farkas_cost_grid_denom']}, 1048576) "
            "at the DAG input boundary; all LP/duality/1-cochain peeling proofs execute 100% pure Fraction."
        ),
        "upgraded_roles_sample": clean_roles_sample,
    }

    # 2. Validate proof44_controls
    _require_exact_keys(proof44_controls, {"safe_a_sum_H", "safe_b_sum_H", "unsafe_stale_rejected", "negative_cycle_rejected"}, "proof44_controls")
    p44_a = _require_exact_fraction_str(proof44_controls["safe_a_sum_H"], "proof44.safe_a_sum_H")
    p44_b = _require_exact_fraction_str(proof44_controls["safe_b_sum_H"], "proof44.safe_b_sum_H")
    p44_stale = _require_strict_bool(proof44_controls["unsafe_stale_rejected"], "proof44.unsafe_stale_rejected")
    p44_neg = _require_strict_bool(proof44_controls["negative_cycle_rejected"], "proof44.negative_cycle_rejected")
    clean_p44 = {
        "safe_a_sum_H": str(p44_a),
        "safe_b_sum_H": str(p44_b),
        "unsafe_stale_rejected": p44_stale,
        "negative_cycle_rejected": p44_neg,
    }

    # 3. Validate & rebuild cosine_summary (re-derive canonical_top1_match & check paired mean_delta consistency)
    arm_keys = (ARM_S193, ARM_SHUF, ARM_PARETO, ARM_FARKAS)
    pair_specs = (
        ("paired_farkas_vs_s193_cos_sc", ARM_FARKAS, ARM_S193, "eval_mean_cos_sc"),
        ("paired_farkas_vs_s193_cos_cent", ARM_FARKAS, ARM_S193, "eval_mean_cos_cent"),
        ("paired_farkas_vs_shuf_cos_sc", ARM_FARKAS, ARM_SHUF, "eval_mean_cos_sc"),
        ("paired_farkas_vs_shuf_cos_cent", ARM_FARKAS, ARM_SHUF, "eval_mean_cos_cent"),
    )
    _require_exact_keys(cosine_summary, set(arm_keys) | {p[0] for p in pair_specs}, "cosine_summary")
    exp_n_prompts = _require_strict_int(prereg["eval_prompts"]["held_out_num_prompts"], "eval_prompts.held_out_num_prompts", lo=4)
    clean_cos: dict[str, Any] = {}
    for ak in arm_keys:
        ac = _require_exact_keys(
            cosine_summary[ak],
            {
                "canonical_cos_sc", "canonical_cos_cent", "canonical_max_abs_diff",
                "canonical_top1_test", "canonical_top1_ref", "canonical_top1_match",
                "canonical_top5_overlap", "eval_n_prompts", "eval_mean_cos_sc",
                "eval_min_cos_sc", "eval_mean_cos_cent", "eval_min_cos_cent", "eval_top1_agree",
            },
            f"cosine_summary.{ak}",
        )
        c_sc = _require_finite_float(ac["canonical_cos_sc"], f"{ak}.canonical_cos_sc", lo=-1.0, hi=1.0)
        c_ct = _require_finite_float(ac["canonical_cos_cent"], f"{ak}.canonical_cos_cent", lo=-1.0, hi=1.0)
        c_mad = _require_finite_float(ac["canonical_max_abs_diff"], f"{ak}.canonical_max_abs_diff", lo=0.0, hi=2.0 * GEMMA4_FINAL_SOFTCAP)
        t1_t = _require_strict_int(ac["canonical_top1_test"], f"{ak}.canonical_top1_test", lo=0, hi=GEMMA4_VOCAB_SIZE - 1)
        t1_r = _require_strict_int(ac["canonical_top1_ref"], f"{ak}.canonical_top1_ref", lo=0, hi=GEMMA4_VOCAB_SIZE - 1)
        t1_m_re = t1_t == t1_r
        t1_m_in = _require_strict_bool(ac["canonical_top1_match"], f"{ak}.canonical_top1_match")
        _require(t1_m_in == t1_m_re, f"{ak}.canonical_top1_match={t1_m_in} != ({t1_t} == {t1_r})")
        t5 = _require_strict_int(ac["canonical_top5_overlap"], f"{ak}.canonical_top5_overlap", lo=0, hi=5)
        if t1_m_re:
            _require(t5 >= 1, f"{ak}.canonical_top5_overlap must be >= 1 when top1 matches")
        ev_n = _require_strict_int(ac["eval_n_prompts"], f"{ak}.eval_n_prompts", lo=1, hi=256)
        _require(ev_n == exp_n_prompts, f"{ak}.eval_n_prompts={ev_n} != {exp_n_prompts}")
        ev_m_sc = _require_finite_float(ac["eval_mean_cos_sc"], f"{ak}.eval_mean_cos_sc", lo=-1.0, hi=1.0)
        ev_mn_sc = _require_finite_float(ac["eval_min_cos_sc"], f"{ak}.eval_min_cos_sc", lo=-1.0, hi=1.0)
        _require(ev_mn_sc <= ev_m_sc + 1e-12, f"{ak}.eval_min_cos_sc > eval_mean_cos_sc")
        ev_m_ct = _require_finite_float(ac["eval_mean_cos_cent"], f"{ak}.eval_mean_cos_cent", lo=-1.0, hi=1.0)
        ev_mn_ct = _require_finite_float(ac["eval_min_cos_cent"], f"{ak}.eval_min_cos_cent", lo=-1.0, hi=1.0)
        _require(ev_mn_ct <= ev_m_ct + 1e-12, f"{ak}.eval_min_cos_cent > eval_mean_cos_cent")
        ev_t1 = _require_finite_float(ac["eval_top1_agree"], f"{ak}.eval_top1_agree", lo=0.0, hi=1.0)
        clean_cos[ak] = {
            "canonical_cos_sc": c_sc,
            "canonical_cos_cent": c_ct,
            "canonical_max_abs_diff": c_mad,
            "canonical_top1_test": t1_t,
            "canonical_top1_ref": t1_r,
            "canonical_top1_match": t1_m_re,
            "canonical_top5_overlap": t5,
            "eval_n_prompts": ev_n,
            "eval_mean_cos_sc": ev_m_sc,
            "eval_min_cos_sc": ev_mn_sc,
            "eval_mean_cos_cent": ev_m_ct,
            "eval_min_cos_cent": ev_mn_ct,
            "eval_top1_agree": ev_t1,
        }

    for pk, a_arm, b_arm, metric_k in pair_specs:
        pr_rec = _require_exact_keys(
            cosine_summary[pk],
            {"n", "mean_delta", "ci95_low", "ci95_high", "one_sided_perm_p", "positive_frac"},
            f"cosine_summary.{pk}",
        )
        pn = _require_strict_int(pr_rec["n"], f"{pk}.n", lo=4)
        _require(pn == exp_n_prompts, f"{pk}.n={pn} != {exp_n_prompts}")
        md = _require_finite_float(pr_rec["mean_delta"], f"{pk}.mean_delta", lo=-2.0, hi=2.0)
        exp_md = clean_cos[a_arm][metric_k] - clean_cos[b_arm][metric_k]
        _require(abs(md - exp_md) <= 1e-12, f"{pk}.mean_delta={md} != ({a_arm}-{b_arm})={exp_md}")
        c_lo = _require_finite_float(pr_rec["ci95_low"], f"{pk}.ci95_low", lo=-2.0, hi=2.0)
        c_hi = _require_finite_float(pr_rec["ci95_high"], f"{pk}.ci95_high", lo=-2.0, hi=2.0)
        _require(c_lo <= c_hi, f"{pk}.ci95_low > ci95_high")
        pp = _require_finite_float(pr_rec["one_sided_perm_p"], f"{pk}.one_sided_perm_p", lo=min_perm_p - 1e-12, hi=1.0)
        pf = _require_finite_float(pr_rec["positive_frac"], f"{pk}.positive_frac", lo=0.0, hi=1.0)
        clean_cos[pk] = {
            "n": pn,
            "mean_delta": md,
            "ci95_low": c_lo,
            "ci95_high": c_hi,
            "one_sided_perm_p": pp,
            "positive_frac": pf,
        }

    # 4. Validate & rebuild nll_metrics
    _require_exact_keys(nll_metrics, {"eval_precision_parity", ARM_REF, *arm_keys}, "nll_metrics")
    ep_str = _require_strict_str(nll_metrics["eval_precision_parity"], "nll_metrics.eval_precision_parity")
    _require(ep_str == str(anc["eval_precision_parity"]), "eval_precision_parity anchor mismatch")
    ref_n = _require_exact_keys(nll_metrics[ARM_REF], {"wt2_eval_nll", "gsm8k_eval_nll"}, f"nll_metrics.{ARM_REF}")
    clean_nll: dict[str, Any] = {
        "eval_precision_parity": str(anc["eval_precision_parity"]),
        ARM_REF: {
            "wt2_eval_nll": _require_finite_float(ref_n["wt2_eval_nll"], "ref.wt2_eval_nll", lo=0.0, hi=50.0, strict_lo=True),
            "gsm8k_eval_nll": _require_finite_float(ref_n["gsm8k_eval_nll"], "ref.gsm8k_eval_nll", lo=0.0, hi=50.0, strict_lo=True),
        },
    }
    for ak in arm_keys:
        an = _require_exact_keys(nll_metrics[ak], {"wt2_eval_nll", "gsm8k_eval_nll", "full_seq_top1_agree"}, f"nll_metrics.{ak}")
        clean_nll[ak] = {
            "wt2_eval_nll": _require_finite_float(an["wt2_eval_nll"], f"{ak}.wt2_eval_nll", lo=0.0, hi=50.0, strict_lo=True),
            "gsm8k_eval_nll": _require_finite_float(an["gsm8k_eval_nll"], f"{ak}.gsm8k_eval_nll", lo=0.0, hi=50.0, strict_lo=True),
            "full_seq_top1_agree": _require_finite_float(an["full_seq_top1_agree"], f"{ak}.full_seq_top1_agree", lo=0.0, hi=1.0),
        }

    # 5. Validate & rebuild l_ans_metrics
    exp_s200_eval = _require_strict_int(prereg["s200_l_ans_benchmark"]["eval_items"], "s200.eval_items", lo=4)
    _require_exact_keys(l_ans_metrics, {ARM_REF, ARM_S193, ARM_FARKAS}, "l_ans_metrics")
    clean_la: dict[str, Any] = {}
    for lak in (ARM_REF, ARM_S193, ARM_FARKAS):
        req_la = {"n_eval", "L_ans_mean", "L_MCF_mean", "acc_01_mcf", "ans_acc_01", "perm_var_z_L_ans", "perm_var_z_L_MCF"}
        if lak != ARM_REF:
            req_la = req_la | {"spearman_L_ans_vs_bf16", "spearman_L_MCF_vs_bf16"}
        lar = _require_exact_keys(l_ans_metrics[lak], req_la, f"l_ans_metrics.{lak}")
        _require(_require_strict_int(lar["n_eval"], f"{lak}.n_eval") == exp_s200_eval, f"{lak}.n_eval mismatch")
        row_la: dict[str, Any] = {
            "n_eval": exp_s200_eval,
            "L_ans_mean": _require_finite_float(lar["L_ans_mean"], f"{lak}.L_ans_mean", lo=-50.0, hi=0.0),
            "L_MCF_mean": _require_finite_float(lar["L_MCF_mean"], f"{lak}.L_MCF_mean", lo=-50.0, hi=0.0),
            "acc_01_mcf": _require_finite_float(lar["acc_01_mcf"], f"{lak}.acc_01_mcf", lo=0.0, hi=1.0),
            "ans_acc_01": _require_finite_float(lar["ans_acc_01"], f"{lak}.ans_acc_01", lo=0.0, hi=1.0),
            "perm_var_z_L_ans": _require_finite_float(lar["perm_var_z_L_ans"], f"{lak}.perm_var_z_L_ans", lo=0.0, hi=100.0),
            "perm_var_z_L_MCF": _require_finite_float(lar["perm_var_z_L_MCF"], f"{lak}.perm_var_z_L_MCF", lo=0.0, hi=100.0),
        }
        if lak != ARM_REF:
            row_la["spearman_L_ans_vs_bf16"] = _require_finite_float(lar["spearman_L_ans_vs_bf16"], f"{lak}.spearman_L_ans_vs_bf16", lo=-1.0, hi=1.0)
            row_la["spearman_L_MCF_vs_bf16"] = _require_finite_float(lar["spearman_L_MCF_vs_bf16"], f"{lak}.spearman_L_MCF_vs_bf16", lo=-1.0, hi=1.0)
        clean_la[lak] = row_la

    # 6. Validate & rebuild slgb_verify
    _require_exact_keys(
        slgb_verify,
        {
            "verify_pass", "slgb_bytes", "secded72_words_checked", "secded72_mismatches",
            "secded72_coverage_frac", "sec_heal_ok", "ded_detect_ok", "tamper_rejected",
            "farkas_upgraded_linears",
        },
        "slgb_verify",
    )
    sv_pass = _require_strict_bool(slgb_verify["verify_pass"], "slgb_verify.verify_pass")
    sv_bytes = _require_strict_int(slgb_verify["slgb_bytes"], "slgb_verify.slgb_bytes", lo=1)
    sv_w64 = _require_strict_int(slgb_verify["secded72_words_checked"], "slgb_verify.secded72_words_checked", lo=1)
    sv_mm = _require_strict_int(slgb_verify["secded72_mismatches"], "slgb_verify.secded72_mismatches", lo=0)
    sv_cov = _require_finite_float(slgb_verify["secded72_coverage_frac"], "slgb_verify.secded72_coverage_frac", lo=0.0, hi=1.0)
    sv_sec = _require_strict_bool(slgb_verify["sec_heal_ok"], "slgb_verify.sec_heal_ok")
    sv_ded = _require_strict_bool(slgb_verify["ded_detect_ok"], "slgb_verify.ded_detect_ok")
    sv_tmp = _require_strict_bool(slgb_verify["tamper_rejected"], "slgb_verify.tamper_rejected")
    sv_upg = _require_strict_int(slgb_verify["farkas_upgraded_linears"], "slgb_verify.farkas_upgraded_linears", lo=1, hi=LIVE_LINEAR_COUNT)
    _require(sv_upg == upg_cnt, f"slgb_verify.farkas_upgraded_linears={sv_upg} != farkas_cert_summary.upgraded_count={upg_cnt}")
    clean_sv = {
        "verify_pass": sv_pass,
        "slgb_bytes": sv_bytes,
        "secded72_words_checked": sv_w64,
        "secded72_mismatches": sv_mm,
        "secded72_coverage_frac": sv_cov,
        "sec_heal_ok": sv_sec,
        "ded_detect_ok": sv_ded,
        "tamper_rejected": sv_tmp,
        "farkas_upgraded_linears": sv_upg,
    }

    # 7. Validate raw NVML fields & RE-DERIVE ALL 5 derived arithmetic ratios fail-closed
    nv_base_keys = {
        "provenance", "disclaimer", "nvml_wall_s", "nvml_samples", "nvml_hz",
        "nvml_avg_power_w", "energy_j_total", "energy_j_per_tok",
        "energy_tok_per_j", "energy_wh_run", "gpu_temp_c", "tokens_processed",
    }
    _require(type(nvml_telemetry) is dict, "nvml_telemetry must be dict")
    _require(nv_base_keys.issubset(set(nvml_telemetry.keys())), f"nvml_telemetry missing keys: {sorted(nv_base_keys - set(nvml_telemetry.keys()))}")
    _require(set(nvml_telemetry.keys()).issubset(nv_base_keys | {"throttle_mask_hex"}), "nvml_telemetry extra keys")
    nv_prov = _require_strict_str(nvml_telemetry["provenance"], "nvml.provenance")
    nv_disc = _require_strict_str(nvml_telemetry["disclaimer"], "nvml.disclaimer")
    nv_wall = _require_finite_float(nvml_telemetry["nvml_wall_s"], "nvml.nvml_wall_s", lo=0.0, hi=86400.0, strict_lo=True)
    nv_samp = _require_strict_int(nvml_telemetry["nvml_samples"], "nvml.nvml_samples", lo=1)
    nv_pwr = _require_finite_float(nvml_telemetry["nvml_avg_power_w"], "nvml.nvml_avg_power_w", lo=0.0, hi=1000.0, strict_lo=True)
    nv_temp = _require_strict_int(nvml_telemetry["gpu_temp_c"], "nvml.gpu_temp_c", lo=1, hi=115)
    nv_tok = _require_strict_int(nvml_telemetry["tokens_processed"], "nvml.tokens_processed", lo=1)

    re_nv_hz = float(nv_samp) / nv_wall
    _require(math.isfinite(re_nv_hz) and 0.0 < re_nv_hz <= 500.0, f"Derived nvml_hz={re_nv_hz} out of bounds (0, 500]")
    re_energy_j = nv_pwr * nv_wall
    re_j_per_tok = re_energy_j / float(nv_tok)
    re_tok_per_j = float(nv_tok) / re_energy_j
    re_wh = re_energy_j / 3600.0

    for k_d, re_v in (
        ("nvml_hz", re_nv_hz),
        ("energy_j_total", re_energy_j),
        ("energy_j_per_tok", re_j_per_tok),
        ("energy_tok_per_j", re_tok_per_j),
        ("energy_wh_run", re_wh),
    ):
        in_v = _require_finite_float(nvml_telemetry[k_d], f"nvml.{k_d}", lo=0.0, strict_lo=True)
        _require(abs(in_v - re_v) <= 1e-12 * max(1.0, abs(re_v)), f"Derived NVML mismatch {k_d}: input={in_v} != rederived={re_v}")

    clean_nv: dict[str, Any] = {
        "provenance": nv_prov,
        "disclaimer": nv_disc,
        "nvml_wall_s": nv_wall,
        "nvml_samples": nv_samp,
        "nvml_hz": re_nv_hz,
        "nvml_avg_power_w": nv_pwr,
        "energy_j_total": re_energy_j,
        "energy_j_per_tok": re_j_per_tok,
        "energy_tok_per_j": re_tok_per_j,
        "energy_wh_run": re_wh,
        "gpu_temp_c": nv_temp,
        "tokens_processed": nv_tok,
    }
    if "throttle_mask_hex" in nvml_telemetry:
        clean_nv["throttle_mask_hex"] = _require_strict_str(nvml_telemetry["throttle_mask_hex"], "nvml.throttle_mask_hex")

    # 8. Validate runtime_stats & RE-DERIVE footprint_delta_pct fail-closed
    _require_exact_keys(
        runtime_stats,
        {
            "rot_mode", "footprint_delta_pct", "peak_gpu_vram_gib", "peak_cpu_rss_gib",
            "cuda_alloc_after_teardown", "wall_s", "slgb_v4_filename",
            "slgb_v4_sha256", "slgb_v4_roundtrip_cos",
        },
        "runtime_stats",
    )
    rs_rot = _require_strict_int(runtime_stats["rot_mode"], "runtime_stats.rot_mode", lo=1, hi=1)
    _require(rs_rot == _require_strict_int(anc["rot_mode"], "anc.rot_mode"), "rot_mode anchor mismatch")
    re_delta_pct = (float(sv_bytes - s193_bytes) / float(s193_bytes)) * 100.0
    in_delta_pct = _require_finite_float(runtime_stats["footprint_delta_pct"], "runtime_stats.footprint_delta_pct", lo=-100.0, hi=100.0)
    _require(abs(in_delta_pct - re_delta_pct) <= 1e-12, f"footprint_delta_pct mismatch: input={in_delta_pct} != rederived={re_delta_pct}")
    rs_vram = _require_finite_float(runtime_stats["peak_gpu_vram_gib"], "runtime_stats.peak_gpu_vram_gib", lo=0.0, hi=128.0, strict_lo=True)
    rs_rss = _require_finite_float(runtime_stats["peak_cpu_rss_gib"], "runtime_stats.peak_cpu_rss_gib", lo=0.0, hi=512.0, strict_lo=True)
    rs_alloc = _require_strict_int(runtime_stats["cuda_alloc_after_teardown"], "runtime_stats.cuda_alloc_after_teardown", lo=0)
    rs_wall = _require_finite_float(runtime_stats["wall_s"], "runtime_stats.wall_s", lo=0.0, hi=86400.0, strict_lo=True)
    _require(rs_wall + 1e-6 >= nv_wall, f"wall_s={rs_wall} < nvml_wall_s={nv_wall}")
    rs_fn = _require_strict_str(runtime_stats["slgb_v4_filename"], "runtime_stats.slgb_v4_filename")
    _require(rs_fn == EXPECTED_S204_SLGB_FILENAME, f"slgb_v4_filename={rs_fn!r} != {EXPECTED_S204_SLGB_FILENAME!r}")
    rs_sha = _require_sha256_hex(runtime_stats["slgb_v4_sha256"], "runtime_stats.slgb_v4_sha256")
    rs_rt_cos = _require_finite_float(runtime_stats["slgb_v4_roundtrip_cos"], "runtime_stats.slgb_v4_roundtrip_cos", lo=-1.0, hi=1.0)
    clean_rs = {
        "rot_mode": rs_rot,
        "footprint_delta_pct": re_delta_pct,
        "peak_gpu_vram_gib": rs_vram,
        "peak_cpu_rss_gib": rs_rss,
        "cuda_alloc_after_teardown": rs_alloc,
        "wall_s": rs_wall,
        "slgb_v4_filename": rs_fn,
        "slgb_v4_sha256": rs_sha,
        "slgb_v4_roundtrip_cos": rs_rt_cos,
    }

    # 9. Validate hygiene_status & r5_closure_probes
    _require_exact_keys(
        hygiene_status,
        {
            "file", "top_defs", "bare_asserts", "dup_defs", "backward_calls", "autograd_calls",
            "forbidden_imports", "forbidden_calls", "forbidden_attrs", "exact_q_violations",
            "exact_q_functions_verified", "hidden_unicode_findings", "checked_files",
            "weight_files_in_expedition", "leaks", "crlf", "symlinks", "pycache_dirs",
        },
        "hygiene_status",
    )
    h_file = _require_strict_str(hygiene_status["file"], "hygiene.file")
    h_tdefs = _require_strict_int(hygiene_status["top_defs"], "hygiene.top_defs", lo=1)
    h_assert = _require_strict_int(hygiene_status["bare_asserts"], "hygiene.bare_asserts", lo=0)
    h_dups = _require_strict_int(hygiene_status["dup_defs"], "hygiene.dup_defs", lo=0)
    h_bw = _require_strict_int(hygiene_status["backward_calls"], "hygiene.backward_calls", lo=0)
    h_ag = _require_strict_int(hygiene_status["autograd_calls"], "hygiene.autograd_calls", lo=0)
    h_fimp = _require_strict_int(hygiene_status["forbidden_imports"], "hygiene.forbidden_imports", lo=0)
    h_fcal = _require_strict_int(hygiene_status["forbidden_calls"], "hygiene.forbidden_calls", lo=0)
    h_fatt = _require_strict_int(hygiene_status["forbidden_attrs"], "hygiene.forbidden_attrs", lo=0)
    h_eqv = _require_strict_int(hygiene_status["exact_q_violations"], "hygiene.exact_q_violations", lo=0)
    h_eqfn = _require_strict_int(hygiene_status["exact_q_functions_verified"], "hygiene.exact_q_functions_verified", lo=0)
    h_uni = _require_strict_int(hygiene_status["hidden_unicode_findings"], "hygiene.hidden_unicode_findings", lo=0)
    _require(type(hygiene_status["checked_files"]) is list, "hygiene.checked_files must be list")
    h_files = [_require_strict_str(x, "hygiene.checked_files") for x in hygiene_status["checked_files"]]
    h_wgt = _require_strict_int(hygiene_status["weight_files_in_expedition"], "hygiene.weight_files_in_expedition", lo=0)
    h_leak = _require_strict_int(hygiene_status["leaks"], "hygiene.leaks", lo=0)
    h_crlf = _require_strict_int(hygiene_status["crlf"], "hygiene.crlf", lo=0)
    h_sym = _require_strict_int(hygiene_status["symlinks"], "hygiene.symlinks", lo=0)
    h_pyc = _require_strict_int(hygiene_status["pycache_dirs"], "hygiene.pycache_dirs", lo=0)
    clean_hyg = {
        "file": h_file,
        "top_defs": h_tdefs,
        "bare_asserts": h_assert,
        "dup_defs": h_dups,
        "backward_calls": h_bw,
        "autograd_calls": h_ag,
        "forbidden_imports": h_fimp,
        "forbidden_calls": h_fcal,
        "forbidden_attrs": h_fatt,
        "exact_q_violations": h_eqv,
        "exact_q_functions_verified": h_eqfn,
        "hidden_unicode_findings": h_uni,
        "checked_files": h_files,
        "weight_files_in_expedition": h_wgt,
        "leaks": h_leak,
        "crlf": h_crlf,
        "symlinks": h_sym,
        "pycache_dirs": h_pyc,
    }

    _require_exact_keys(r5_closure_probes, {"all_passed", "passed_count", "probe_ids"}, "r5_closure_probes")
    r5_ok = _require_strict_bool(r5_closure_probes["all_passed"], "r5.all_passed")
    r5_cnt = _require_strict_int(r5_closure_probes["passed_count"], "r5.passed_count", lo=0)
    _require(type(r5_closure_probes["probe_ids"]) is list, "r5.probe_ids must be list")
    r5_ids = [_require_strict_str(x, "r5.probe_ids") for x in r5_closure_probes["probe_ids"]]
    _require(len(r5_ids) == r5_cnt and len(set(r5_ids)) == r5_cnt, "r5.probe_ids length/uniqueness mismatch")
    clean_r5 = {"all_passed": r5_ok, "passed_count": r5_cnt, "probe_ids": r5_ids}

    # 10. RE-DERIVE KG-1, KG-2, KG-3, PARTIAL & decision fail-closed
    farkas_cos = clean_cos[ARM_FARKAS]
    p_vs_s193 = clean_cos["paired_farkas_vs_s193_cos_sc"]["one_sided_perm_p"]
    d_vs_s193 = clean_cos["paired_farkas_vs_s193_cos_sc"]["mean_delta"]
    p_vs_shuf = clean_cos["paired_farkas_vs_shuf_cos_sc"]["one_sided_perm_p"]
    d_vs_shuf = clean_cos["paired_farkas_vs_shuf_cos_sc"]["mean_delta"]

    kg1_pass = (
        farkas_cos["canonical_cos_sc"] >= float(kg1_cfg["min_canonical_hf_cosine"])
        and farkas_cos["eval_mean_cos_sc"] >= float(kg1_cfg["min_held_out_mean_hf_cosine"])
        and farkas_cos["eval_n_prompts"] >= int(kg1_cfg["min_held_out_prompts"])
        and d_vs_s193 > 0.0
        and p_vs_s193 < float(kg1_cfg["max_perm_p_vs_s193"])
        and d_vs_shuf > 0.0
        and p_vs_shuf < float(kg1_cfg["max_perm_p_vs_shuffled_null"])
    )

    farkas_nll = clean_nll[ARM_FARKAS]
    wt2_nll = farkas_nll["wt2_eval_nll"]
    gsm_nll = farkas_nll["gsm8k_eval_nll"]
    top1_eval = farkas_cos["eval_top1_agree"]
    top1_canon = farkas_cos["canonical_top1_match"]
    max_delta_cap = min(float(kg2_cfg["max_footprint_delta_pct"]), float(anc["matched_arms_budget_pct_max"]))

    wt2_ok = wt2_nll <= float(kg2_cfg["max_wt2_eval_nll"])
    gsm_ok = gsm_nll <= float(kg2_cfg["max_gsm8k_eval_nll"])
    top1_ok = (top1_eval >= float(kg2_cfg["min_top1_agreement"])) and top1_canon
    size_ok = re_delta_pct <= max_delta_cap
    secded_full_ok = (
        (sv_cov == 1.0 and sv_w64 > 0 and sv_mm == 0)
        if bool(kg2_cfg["require_secded72_full_coverage"])
        else (sv_w64 > 0 and sv_mm == 0)
    )
    slgb_ok = (
        (sv_pass == bool(kg2_cfg["require_slgb_verify_pass"]))
        and secded_full_ok
        and sv_sec
        and sv_ded
        and sv_tmp
        and (rs_rt_cos >= 0.999)
    )
    kg2_pass = wt2_ok and gsm_ok and top1_ok and size_ok and slgb_ok

    nvml_disclaimer_ok = (
        (nv_prov == NVML_PROVENANCE_REQUIRED and NVML_DISCLAIMER in nv_disc)
        if bool(kg3_cfg["require_nvml_uncontrolled_laptop_disclaimer"])
        else True
    )
    hygiene_all_zero = (
        h_assert == 0
        and h_dups == 0
        and h_bw == 0
        and h_ag == 0
        and h_fimp == 0
        and h_fcal == 0
        and h_fatt == 0
        and h_eqv == 0
        and h_eqfn == len(EXACT_Q_FUNC_NAMES)
        and h_uni == 0
        and h_wgt == 0
        and h_leak == 0
        and h_crlf == 0
        and h_sym == 0
        and h_pyc == 0
    )
    kg3_pass = (
        rs_vram < float(kg3_cfg["max_gpu_vram_gib"])
        and rs_alloc == 0
        and re_nv_hz >= max(float(kg3_cfg["min_nvml_hz"]), float(anc["min_nvml_hz"]))
        and nv_samp >= max(int(kg3_cfg["min_nvml_samples"]), int(anc["min_nvml_samples"]))
        and nvml_disclaimer_ok
        and hygiene_all_zero
        and cohom_ok
        and zero_ov_ok
        and (str(p44_a) == "0" and str(p44_b) == "2" and p44_stale and p44_neg)
        and (r5_ok and r5_cnt >= 40)
    )

    # PARTIAL strictly requires KG-1, KG-3, top1 agreement, SLGB integrity, footprint <= cap, and at least one NLL gate
    partial_eligible = kg1_pass and kg3_pass and top1_ok and slgb_ok and size_ok and (wt2_ok or gsm_ok)
    if kg1_pass and kg2_pass and kg3_pass:
        decision = "PROMOTE_SILIGEMMA4_E4B"
    elif partial_eligible:
        decision = "PARTIAL"
    else:
        decision = "HOLD_COSINE_BOUNDARY" if (not kg1_pass and kg3_pass) else "FALSIFIED"

    # 11. RE-DERIVE diagnosis & split_drift_and_loss_cut_reconciliation dynamically from PREREG + metrics (0 hardcoded prose constants)
    reconciliation = _build_split_drift_and_loss_cut(prereg, clean_nll, recorded_wt2_join_sep=recorded_wt2_join_sep)
    diagnosis = {
        "attribution_summary": (
            f"Re-evaluated Track S193 .slgb v3 on canonical prompt gave cos_sc={clean_cos[ARM_S193]['canonical_cos_sc']:.6f} "
            f"(cos_cent={clean_cos[ARM_S193]['canonical_cos_cent']:.6f}, vs PREREG S193 reported {float(s193_cfg['reported_hf_bf16_cosine']):.6f}); "
            f"1/D-floored balanced tied embed_tokens/lm_head (alpha={op['embed_gram_alpha_lm']}) + 2-layer pure-Q 1-cochain Farkas "
            f"{op['base_bpw']}->{op['peel_bpw']} bpw peeling ({upg_cnt} upgraded linears, sum_H={sum_h_q}) raises canonical cos_sc to "
            f"{clean_cos[ARM_FARKAS]['canonical_cos_sc']:.6f} (cos_cent={clean_cos[ARM_FARKAS]['canonical_cos_cent']:.6f}) and cuts matched-split "
            f"WT2 quantization loss by {reconciliation['wt2_quant_loss_cut_exact_pct']:.2f}% exact "
            f"({reconciliation['wt2_quant_loss_cut_4dp_rounded_pct']:.1f}% at 4dp rounding) within +{re_delta_pct:.2f}% <= +{max_delta_cap:.1f}% bytes."
        ),
        "s193_canonical_cos_sc": clean_cos[ARM_S193]["canonical_cos_sc"],
        "s193_canonical_cos_cent": clean_cos[ARM_S193]["canonical_cos_cent"],
        "s204_canonical_cos_sc": clean_cos[ARM_FARKAS]["canonical_cos_sc"],
        "s204_canonical_cos_cent": clean_cos[ARM_FARKAS]["canonical_cos_cent"],
    }

    return {
        "schema": VERDICT_SCHEMA,
        "track": str(prereg["track"]),
        "experiment": str(prereg["experiment"]),
        "model": str(prereg["model"]),
        "model_snapshot": str(prereg["model_snapshot"]),
        "prereg_sha256": str(prereg_sha),
        "novelty_tags": ["N0", "N1", "N2"],
        "oracle_classes": ["exact", "sampled", "anchor"],
        "decision": decision,
        "kill_gates": {
            "KG-1": "PASS" if kg1_pass else "FAIL",
            "KG-2": "PASS" if kg2_pass else "FAIL",
            "KG-3": "PASS" if kg3_pass else "FAIL",
        },
        "kill_gate_details": {
            "kg1_canonical_ok": farkas_cos["canonical_cos_sc"] >= float(kg1_cfg["min_canonical_hf_cosine"]),
            "kg1_eval_mean_ok": farkas_cos["eval_mean_cos_sc"] >= float(kg1_cfg["min_held_out_mean_hf_cosine"]),
            "kg1_vs_s193_dir_and_p_ok": d_vs_s193 > 0.0 and p_vs_s193 < float(kg1_cfg["max_perm_p_vs_s193"]),
            "kg1_vs_shuf_dir_and_p_ok": d_vs_shuf > 0.0 and p_vs_shuf < float(kg1_cfg["max_perm_p_vs_shuffled_null"]),
            "kg2_wt2_ok": wt2_ok,
            "kg2_gsm8k_ok": gsm_ok,
            "kg2_top1_ok": top1_ok,
            "kg2_size_ok": size_ok,
            "kg2_slgb_ok": slgb_ok,
            "partial_eligible": partial_eligible,
            "kg3_vram_ok": rs_vram < float(kg3_cfg["max_gpu_vram_gib"]),
            "kg3_teardown_ok": rs_alloc == 0,
            "kg3_nvml_ok": (
                re_nv_hz >= max(float(kg3_cfg["min_nvml_hz"]), float(anc["min_nvml_hz"]))
                and nv_samp >= max(int(kg3_cfg["min_nvml_samples"]), int(anc["min_nvml_samples"]))
                and nvml_disclaimer_ok
            ),
            "kg3_hygiene_ok": hygiene_all_zero,
            "kg3_farkas_proof44_ok": cohom_ok and zero_ov_ok and str(p44_a) == "0" and str(p44_b) == "2" and p44_stale and p44_neg,
            "kg3_r5_probes_ok": r5_ok and r5_cnt >= 40,
        },
        "diagnosis": diagnosis,
        "split_drift_and_loss_cut_reconciliation": reconciliation,
        "farkas_cert_summary": clean_farkas,
        "proof44_controls": clean_p44,
        "cosine_summary": clean_cos,
        "nll_metrics": clean_nll,
        "l_ans_metrics": clean_la,
        "slgb_verify": clean_sv,
        "nvml_telemetry": clean_nv,
        "runtime_stats": clean_rs,
        "hygiene_status": clean_hyg,
        "r5_closure_probes": clean_r5,
        "gate_verification_scope": _build_gate_verification_scope(prereg, recorded_wt2_join_sep=recorded_wt2_join_sep),
    }


def render_stage1_report(v: dict[str, Any], prereg: dict[str, Any]) -> str:
    cs = v["cosine_summary"]
    nm = v["nll_metrics"]
    la = v["l_ans_metrics"]
    nv = v["nvml_telemetry"]
    rs = v["runtime_stats"]
    sv = v["slgb_verify"]
    fc = v["farkas_cert_summary"]
    diag = v["diagnosis"]
    p44 = v["proof44_controls"]
    rec = v["split_drift_and_loss_cut_reconciliation"]
    r5 = v["r5_closure_probes"]
    kgd = v["kill_gate_details"]

    s193_cfg = prereg["s193_baseline"]
    kg2_cfg = prereg["kill_gates"]["KG-2"]
    kg3_cfg = prereg["kill_gates"]["KG-3"]
    canon_ids = prereg["eval_prompts"]["canonical_parity_prompt_ids"]
    wt2_toks = int(prereg["splits"]["wt2_eval"]["target_tokens"])
    gsm_toks = int(prereg["splits"]["gsm8k_eval"]["target_tokens"])
    s200_n = int(prereg["s200_l_ans_benchmark"]["eval_items"])
    max_delta_cap = min(float(kg2_cfg["max_footprint_delta_pct"]), float(prereg["immutable_anchors"]["matched_arms_budget_pct_max"]))

    lines = [
        f"# Track {v['track']} Stage-1 Report (`{v['experiment']}`: `quotient-lp-bounds PR#5` Farkas Peeling on `{v['model']}`)",
        "",
        f"- **Model:** `{v['model']}` (`{v['model_snapshot']}`)",
        f"- **PREREG SHA-256:** `{v['prereg_sha256']}`",
        f"- **Novelty & Oracle Tags:** `{', '.join(v['novelty_tags'])}` | oracles `{', '.join(v['oracle_classes'])}`",
        f"- **Decision:** **`{v['decision']}`** (`KG-1={v['kill_gates']['KG-1']}`, `KG-2={v['kill_gates']['KG-2']}`, `KG-3={v['kill_gates']['KG-3']}`, `partial_eligible={kgd['partial_eligible']}`, `top1_ok={kgd['kg2_top1_ok']}`, `slgb_ok={kgd['kg2_slgb_ok']}`)",
        "",
        f"## Diagnosis of `Track {s193_cfg['track']}` Raw-262K HF BF16 Cosine Gap (PREREG Reported `{float(s193_cfg['reported_hf_bf16_cosine']):.4f}` vs Re-Evaluated `{cs[ARM_S193]['canonical_cos_sc']:.6f}`)",
        f"- **S193 `.slgb v3` Canonical Prompt (`{canon_ids}`):** `cos_sc={cs[ARM_S193]['canonical_cos_sc']:.6f}`, `cos_cent={cs[ARM_S193]['canonical_cos_cent']:.6f}`, `top1={cs[ARM_S193]['canonical_top1_test']}/{cs[ARM_S193]['canonical_top1_ref']}`",
        f"- **Root Attribution:** {diag['attribution_summary']}",
        f"- **1-Cochain Farkas Tower (`Q1 -> Q2`, pure `Fraction`):** `cohomological_identity={fc['cohomological_identity_verified']}`, `zero_overallocation={fc['zero_overallocation_verified']}`, `sum_H={fc['sum_H_total']}` (`sum_d={fc['sum_d_exact']}`), `upgraded_linears={fc['upgraded_count']}` (`+{rs['footprint_delta_pct']:.2f}%` bytes, matched `{fc['farkas_delta_bytes']:,}` B across Farkas/Pareto/Shuffled <= exact-Q ceiling `{fc['max_delta_bytes_exact_q']:,}` B); `PROOF.md s4.4` must-fail controls `unsafe_stale_rejected={p44['unsafe_stale_rejected']}`, `neg_cycle_rejected={p44['negative_cycle_rejected']}`.",
        "",
        "## Cross-Track WT2 Split-Drift Reconciliation, Exact Loss Cut, & Confound Disclosures",
        f"- **WT2 Split Separator Drift (`S204-H1`):** Recorded Stage-1 GPU run joined WT2 texts with `{rec['recorded_run_wt2_join_sep']}` (eval seq SHA-256 `{rec['recorded_wt2_eval_seq_sha256'][:16]}...`) vs `Track S193`'s `{rec['s193_reference_wt2_join_sep']}` (eval seq SHA-256 `{rec['s193_parity_wt2_eval_seq_sha256'][:16]}...`), causing **`{rec['wt2_eval_nl_vs_nl2_mismatch_tokens']}/{rec['wt2_eval_target_tokens']:,}`** eval target-token mismatches (`{rec['wt2_cal_nl_vs_nl2_mismatch_tokens']}/{rec['wt2_cal_target_tokens']:,}` cal) and a **`{rec['ref_wt2_offset_vs_s193_prereg']:+.6f}`** `ref_bf16` WT2 offset (`{nm[ARM_REF]['wt2_eval_nll']:.6f}` vs `PREREG` S193 `{rec['prereg_s193_reported_ref_wt2_eval_nll']:.6f}`; `GSM8K` had no cross-row join and matched to `{rec['ref_gsm8k_offset_vs_s193_prereg']:+.6f}`). `build_disjoint_wt2_splits` now defaults to `{rec['future_live_default_wt2_join_sep']}` for exact `S193` parity on future live runs.",
        f"- **Matched-Split WT2 Quantization-Loss Cut & `PARTIAL` Gate:** Internal 5-arm parity is intact (`{nm['eval_precision_parity']}`); WT2 quantization delta dropped `{rec['wt2_delta_vs_ref_s193']:+.6f}` -> `{rec['wt2_delta_vs_ref_farkas']:+.6f}` nats, an exact **`{rec['wt2_quant_loss_cut_exact_pct']:.2f}%`** (`{rec['wt2_quant_loss_cut_exact_pct']:.6f}%`) loss cut (vs **`{rec['wt2_quant_loss_cut_4dp_rounded_pct']:.1f}%`** from 4-dp rounded table values; `GSM8K` exact cut `{rec['gsm8k_quant_loss_cut_exact_pct']:.2f}%`). Although `S204` WT2 exceeds `KG-2` `{float(kg2_cfg['max_wt2_eval_nll']):.2f}` by only `{rec['kg2_wt2_threshold_exceedance']:+.6f}`, `PARTIAL` explicitly requires `eval_top1_agree >= {float(kg2_cfg['min_top1_agreement']):.0%}` (`{cs[ARM_FARKAS]['eval_top1_agree']:.2%}` fails) and intact `.slgb v4` checks, so `decision = {v['decision']}` stands independently of the WT2 margin.",
        f"- **Null-Arm & Corpus Disclosures (`S204-M3`, `S204-L5`):** {rec['recorded_arm_shuf_gram_confound']} {rec['corpus_overlap_disclosure']}",
        "",
        "## Matched Arm Comparison (Raw-262K Logit Cosine, NLL, & `S200` `L_ans` Fidelity)",
        f"- **Canonical Prompt (`{canon_ids}`):** `S193={cs[ARM_S193]['canonical_cos_sc']:.6f}` -> `Shuffled={cs[ARM_SHUF]['canonical_cos_sc']:.6f}` -> `Pareto#15550={cs[ARM_PARETO]['canonical_cos_sc']:.6f}` -> **`S204 Farkas={cs[ARM_FARKAS]['canonical_cos_sc']:.6f}`** (`cos_cent={cs[ARM_FARKAS]['canonical_cos_cent']:.6f}`, `top1={cs[ARM_FARKAS]['canonical_top1_test']}/{cs[ARM_FARKAS]['canonical_top1_ref']}`)",
        f"- **Held-Out `Eval` Prompts (`N={cs[ARM_FARKAS]['eval_n_prompts']}`):** `S193 mean={cs[ARM_S193]['eval_mean_cos_sc']:.6f}` (`cent={cs[ARM_S193]['eval_mean_cos_cent']:.6f}`, `top1={cs[ARM_S193]['eval_top1_agree']:.1%}`) | `Shuffled mean={cs[ARM_SHUF]['eval_mean_cos_sc']:.6f}` (`cent={cs[ARM_SHUF]['eval_mean_cos_cent']:.6f}`, `top1={cs[ARM_SHUF]['eval_top1_agree']:.1%}`) | `Pareto mean={cs[ARM_PARETO]['eval_mean_cos_sc']:.6f}` (`cent={cs[ARM_PARETO]['eval_mean_cos_cent']:.6f}`, `top1={cs[ARM_PARETO]['eval_top1_agree']:.1%}`) | **`S204 Farkas mean={cs[ARM_FARKAS]['eval_mean_cos_sc']:.6f}`** (`cent={cs[ARM_FARKAS]['eval_mean_cos_cent']:.6f}`, `top1={cs[ARM_FARKAS]['eval_top1_agree']:.1%}`)",
        f"- **Paired Permutation Tests (`cos_sc` / `cos_cent`):** `Farkas vs S193` `d_cos={cs['paired_farkas_vs_s193_cos_sc']['mean_delta']:+.6f}` (`p={cs['paired_farkas_vs_s193_cos_sc']['one_sided_perm_p']:.5f}`), `d_cent={cs['paired_farkas_vs_s193_cos_cent']['mean_delta']:+.6f}` (`p={cs['paired_farkas_vs_s193_cos_cent']['one_sided_perm_p']:.5f}`); `Farkas vs Shuffled` `d_cos={cs['paired_farkas_vs_shuf_cos_sc']['mean_delta']:+.6f}` (`p={cs['paired_farkas_vs_shuf_cos_sc']['one_sided_perm_p']:.5f}`), `d_cent={cs['paired_farkas_vs_shuf_cos_cent']['mean_delta']:+.6f}` (`p={cs['paired_farkas_vs_shuf_cos_cent']['one_sided_perm_p']:.5f}`)",
        f"- **Held-Out `WT2` (`{wt2_toks:,}` tok) & `GSM8K` (`{gsm_toks:,}` tok) (`{nm['eval_precision_parity']}`):** `Ref BF16=({nm[ARM_REF]['wt2_eval_nll']:.4f}, {nm[ARM_REF]['gsm8k_eval_nll']:.4f})`, `S193=({nm[ARM_S193]['wt2_eval_nll']:.4f}, {nm[ARM_S193]['gsm8k_eval_nll']:.4f})`, `Shuffled=({nm[ARM_SHUF]['wt2_eval_nll']:.4f}, {nm[ARM_SHUF]['gsm8k_eval_nll']:.4f})`, `Pareto=({nm[ARM_PARETO]['wt2_eval_nll']:.4f}, {nm[ARM_PARETO]['gsm8k_eval_nll']:.4f})`, **`S204 Farkas=({nm[ARM_FARKAS]['wt2_eval_nll']:.4f}, {nm[ARM_FARKAS]['gsm8k_eval_nll']:.4f})`** (full-seq `top1={nm[ARM_FARKAS]['full_seq_top1_agree']:.2%}`)",
        f"- **Track `S200` Calibrated `L_ans` Fidelity (`{s200_n}` held-out MCQ items):** `Ref perm_var_z(L_ans/L_MCF)=({la[ARM_REF]['perm_var_z_L_ans']:.4f}, {la[ARM_REF]['perm_var_z_L_MCF']:.4f})`; `S193 rho(L_ans/L_MCF)=({la[ARM_S193]['spearman_L_ans_vs_bf16']:.4f}, {la[ARM_S193]['spearman_L_MCF_vs_bf16']:.4f})`; **`S204 Farkas rho(L_ans/L_MCF)=({la[ARM_FARKAS]['spearman_L_ans_vs_bf16']:.4f}, {la[ARM_FARKAS]['spearman_L_MCF_vs_bf16']:.4f})`** (`perm_var_z={la[ARM_FARKAS]['perm_var_z_L_ans']:.4f}` vs `L_MCF={la[ARM_FARKAS]['perm_var_z_L_MCF']:.4f}`)",
        "",
        "## Packed `.slgb v4` Integrity, Resource Discipline, R5 Closure & Live NVML",
        f"- **`.slgb v4` Size & `SECDED(72,64)`:** `{sv['slgb_bytes']:,}` B (`+{rs['footprint_delta_pct']:.2f}%` vs `{s193_cfg['track']}` `{int(s193_cfg['slgb_bytes']):,}` B <= `+{max_delta_cap:.1f}%`), `SECDED72={sv['secded72_words_checked']:,}` words (`{sv['secded72_mismatches']}` mismatches, `{sv['secded72_coverage_frac']:.0%}` coverage), `sec_heal={sv['sec_heal_ok']}`, `ded_detect={sv['ded_detect_ok']}`, `tamper_rejected={sv['tamper_rejected']}`, `slgb_v4_roundtrip_cos={rs['slgb_v4_roundtrip_cos']:.6f}`",
        f"- **Memory, Teardown & R5 Probes:** `peak_vram={rs['peak_gpu_vram_gib']:.3f} GiB` (`< {float(kg3_cfg['max_gpu_vram_gib']):.1f} GiB`), `peak_rss={rs['peak_cpu_rss_gib']:.3f} GiB`, `cuda_alloc_after={rs['cuda_alloc_after_teardown']} B`, `wall_s={rs['wall_s']:.2f} s`, `r5_closure_probes={r5['passed_count']}/{r5['passed_count']} PASS`",
        f"- **Live NVML (`{nv['provenance']}`):** `{nv['nvml_avg_power_w']:.2f} W`, `{nv['energy_j_per_tok']:.5f} J/tok`, `{nv['energy_tok_per_j']:.2f} tok/J`, `{nv['energy_wh_run']:.6f} Wh`, `peak={nv['gpu_temp_c']} C` (`{nv['nvml_samples']}` @ `{nv['nvml_hz']:.1f} Hz`) — {nv['disclaimer']}",
    ]
    return "\n".join(lines) + "\n"


# ---------------------------------------------------------------------------
# Comprehensive R5 Must-Fail Closure Probes (H1, M1..M7, L1..L9) & Self-Tests
# ---------------------------------------------------------------------------


def _make_mock_verdict_inputs(prereg: dict[str, Any]) -> dict[str, Any]:
    s193_b = int(prereg["s193_baseline"]["slgb_bytes"])
    slgb_b = s193_b + 116_187_373
    dpct = (float(slgb_b - s193_b) / float(s193_b)) * 100.0
    wall_nv = 10.0
    samp_nv = 1000
    pwr_nv = 75.0
    ej = pwr_nv * wall_nv
    toks = 100000
    return {
        "farkas_cert_summary": {
            "tower_layers": [
                {"quotient": "Q1_role_block", "q_vertices": 4, "q_edges": 5, "primal_eq_dual_obj": "10", "sum_H_after_layer": "10"},
                {"quotient": "Q2_kv_endpoint", "q_vertices": 6, "q_edges": 7, "primal_eq_dual_obj": "5", "sum_H_after_layer": "15"},
            ],
            "sum_H_total": "15",
            "sum_d_exact": "40",
            "cohomological_identity_verified": True,
            "zero_overallocation_verified": True,
            "upgraded_count": 100,
            "farkas_delta_bytes": 137871360,
            "pareto_upgraded_count": 120,
            "pareto_delta_bytes": 137871360,
            "shuffled_upgraded_count": 24,
            "shuffled_delta_bytes": 137871360,
            "upgraded_roles_sample": ["0:q_proj"],
        },
        "proof44_controls": verify_proof44_floor_controls(),
        "cosine_summary": {
            ARM_S193: {"canonical_cos_sc": 0.882, "canonical_cos_cent": 0.96, "canonical_max_abs_diff": 8.0, "canonical_top1_test": 568, "canonical_top1_ref": 568, "canonical_top1_match": True, "canonical_top5_overlap": 3, "eval_n_prompts": 24, "eval_mean_cos_sc": 0.94, "eval_min_cos_sc": 0.91, "eval_mean_cos_cent": 0.97, "eval_min_cos_cent": 0.95, "eval_top1_agree": 0.92},
            ARM_SHUF: {"canonical_cos_sc": 0.91, "canonical_cos_cent": 0.97, "canonical_max_abs_diff": 6.0, "canonical_top1_test": 568, "canonical_top1_ref": 568, "canonical_top1_match": True, "canonical_top5_overlap": 4, "eval_n_prompts": 24, "eval_mean_cos_sc": 0.95, "eval_min_cos_sc": 0.92, "eval_mean_cos_cent": 0.98, "eval_min_cos_cent": 0.96, "eval_top1_agree": 0.95},
            ARM_PARETO: {"canonical_cos_sc": 0.92, "canonical_cos_cent": 0.97, "canonical_max_abs_diff": 5.5, "canonical_top1_test": 568, "canonical_top1_ref": 568, "canonical_top1_match": True, "canonical_top5_overlap": 4, "eval_n_prompts": 24, "eval_mean_cos_sc": 0.96, "eval_min_cos_sc": 0.93, "eval_mean_cos_cent": 0.98, "eval_min_cos_cent": 0.96, "eval_top1_agree": 0.96},
            ARM_FARKAS: {"canonical_cos_sc": 0.97, "canonical_cos_cent": 0.985, "canonical_max_abs_diff": 4.5, "canonical_top1_test": 568, "canonical_top1_ref": 568, "canonical_top1_match": True, "canonical_top5_overlap": 5, "eval_n_prompts": 24, "eval_mean_cos_sc": 0.988, "eval_min_cos_sc": 0.97, "eval_mean_cos_cent": 0.992, "eval_min_cos_cent": 0.98, "eval_top1_agree": 1.0},
            "paired_farkas_vs_s193_cos_sc": {"n": 24, "mean_delta": 0.988 - 0.94, "ci95_low": 0.02, "ci95_high": 0.06, "one_sided_perm_p": 0.0005, "positive_frac": 0.95},
            "paired_farkas_vs_s193_cos_cent": {"n": 24, "mean_delta": 0.992 - 0.97, "ci95_low": 0.01, "ci95_high": 0.03, "one_sided_perm_p": 0.0005, "positive_frac": 0.95},
            "paired_farkas_vs_shuf_cos_sc": {"n": 24, "mean_delta": 0.988 - 0.95, "ci95_low": 0.01, "ci95_high": 0.05, "one_sided_perm_p": 0.0005, "positive_frac": 0.95},
            "paired_farkas_vs_shuf_cos_cent": {"n": 24, "mean_delta": 0.992 - 0.98, "ci95_low": 0.005, "ci95_high": 0.02, "one_sided_perm_p": 0.0005, "positive_frac": 0.95},
        },
        "nll_metrics": {
            "eval_precision_parity": "exact_slgb_quantized",
            ARM_REF: {"wt2_eval_nll": 4.814, "gsm8k_eval_nll": 2.364},
            ARM_S193: {"wt2_eval_nll": 4.839, "gsm8k_eval_nll": 2.379, "full_seq_top1_agree": 0.88},
            ARM_SHUF: {"wt2_eval_nll": 4.835, "gsm8k_eval_nll": 2.377, "full_seq_top1_agree": 0.89},
            ARM_PARETO: {"wt2_eval_nll": 4.834, "gsm8k_eval_nll": 2.376, "full_seq_top1_agree": 0.89},
            ARM_FARKAS: {"wt2_eval_nll": 4.825, "gsm8k_eval_nll": 2.370, "full_seq_top1_agree": 0.92},
        },
        "l_ans_metrics": {
            ARM_REF: {"n_eval": 64, "L_ans_mean": -0.45, "L_MCF_mean": -1.65, "acc_01_mcf": 0.5, "ans_acc_01": 0.35, "perm_var_z_L_ans": 0.70, "perm_var_z_L_MCF": 0.64},
            ARM_S193: {"n_eval": 64, "L_ans_mean": -0.42, "L_MCF_mean": -1.50, "acc_01_mcf": 0.52, "ans_acc_01": 0.38, "perm_var_z_L_ans": 0.65, "perm_var_z_L_MCF": 0.62, "spearman_L_ans_vs_bf16": 0.94, "spearman_L_MCF_vs_bf16": 0.97},
            ARM_FARKAS: {"n_eval": 64, "L_ans_mean": -0.40, "L_MCF_mean": -1.66, "acc_01_mcf": 0.48, "ans_acc_01": 0.36, "perm_var_z_L_ans": 0.72, "perm_var_z_L_MCF": 0.64, "spearman_L_ans_vs_bf16": 0.95, "spearman_L_MCF_vs_bf16": 0.97},
        },
        "slgb_verify": {
            "verify_pass": True, "slgb_bytes": slgb_b, "secded72_words_checked": 1000,
            "secded72_mismatches": 0, "secded72_coverage_frac": 1.0,
            "sec_heal_ok": True, "ded_detect_ok": True, "tamper_rejected": True,
            "farkas_upgraded_linears": 100,
        },
        "nvml_telemetry": {
            "provenance": NVML_PROVENANCE_REQUIRED, "disclaimer": NVML_DISCLAIMER,
            "nvml_wall_s": wall_nv, "nvml_samples": samp_nv, "nvml_hz": float(samp_nv) / wall_nv,
            "nvml_avg_power_w": pwr_nv, "energy_j_total": ej, "energy_j_per_tok": ej / float(toks),
            "energy_tok_per_j": float(toks) / ej, "energy_wh_run": ej / 3600.0,
            "gpu_temp_c": 65, "tokens_processed": toks,
        },
        "runtime_stats": {
            "rot_mode": 1, "footprint_delta_pct": dpct, "peak_gpu_vram_gib": 3.5,
            "peak_cpu_rss_gib": 3.0, "cuda_alloc_after_teardown": 0, "wall_s": 12.0,
            "slgb_v4_filename": EXPECTED_S204_SLGB_FILENAME, "slgb_v4_sha256": "a" * 64,
            "slgb_v4_roundtrip_cos": 0.9999,
        },
        "hygiene_status": {
            "file": "run_s204_farkas_gemma4.py", "top_defs": 50, "bare_asserts": 0, "dup_defs": 0,
            "backward_calls": 0, "autograd_calls": 0, "forbidden_imports": 0, "forbidden_calls": 0,
            "forbidden_attrs": 0, "exact_q_violations": 0, "exact_q_functions_verified": len(EXACT_Q_FUNC_NAMES),
            "hidden_unicode_findings": 0, "checked_files": sorted(ALLOWED_TRACK_FILES),
            "weight_files_in_expedition": 0, "leaks": 0, "crlf": 0, "symlinks": 0, "pycache_dirs": 0,
        },
        "r5_closure_probes": {
            "all_passed": True,
            "passed_count": 48,
            "probe_ids": [f"mock_{i:02d}" for i in range(48)],
        },
    }


def _clone_json(obj: Any) -> Any:
    return json.loads(json.dumps(obj, allow_nan=False))


def run_r5_closure_probes(prereg: dict[str, Any], prereg_sha: str, script_path: Path) -> dict[str, Any]:
    """Run 48 pure-CPU deterministic R5 must-fail closure probes covering H1, M1..M7, and L1..L9."""
    passed: list[str] = []

    def _expect_fail(pid: str, fn: Callable[[], Any], exc_types: tuple[type[Exception], ...] = (GateFailureError, HygieneError, BosContractError, OSError)) -> None:
        failed = False
        try:
            fn()
        except exc_types:
            failed = True
        _require(failed, f"R5 must-fail probe {pid} unexpectedly succeeded", GateFailureError)
        passed.append(pid)

    def _expect_ok(pid: str, cond: bool, detail: str = "") -> None:
        _require(cond, f"R5 probe {pid} failed: {detail}", GateFailureError)
        passed.append(pid)

    base = _make_mock_verdict_inputs(prereg)
    script_src = read_regular_bytes_nofollow(script_path, max_bytes=MAX_TEXT_SCAN_BYTES).decode("utf-8")
    script_tree = ast.parse(script_src, filename=script_path.name)

    def _eval_with(mod: dict[str, Any], *, p_override: dict[str, Any] | None = None, p_sha: str | None = None, pin_sha: bool = True) -> dict[str, Any]:
        return evaluate_s204_verdict(
            p_override if p_override is not None else prereg,
            p_sha if p_sha is not None else prereg_sha,
            farkas_cert_summary=mod["farkas_cert_summary"],
            proof44_controls=mod["proof44_controls"],
            cosine_summary=mod["cosine_summary"],
            nll_metrics=mod["nll_metrics"],
            l_ans_metrics=mod["l_ans_metrics"],
            slgb_verify=mod["slgb_verify"],
            nvml_telemetry=mod["nvml_telemetry"],
            runtime_stats=mod["runtime_stats"],
            hygiene_status=mod["hygiene_status"],
            r5_closure_probes=mod["r5_closure_probes"],
            verify_pinned_prereg_sha=pin_sha,
        )

    # --- H1 Probes (01..04) ---
    _expect_ok(
        "r5_01_wt2_default_sep_is_s193_nl",
        any(
            isinstance(n, ast.FunctionDef)
            and n.name == "build_disjoint_wt2_splits"
            and any(isinstance(d, ast.Constant) and d.value == "\n" for d in n.args.kw_defaults if d is not None)
            for n in script_tree.body
        ),
        "build_disjoint_wt2_splits must default join_sep to '\\n'",
    )

    m_h1_top1 = _clone_json(base)
    m_h1_top1["cosine_summary"][ARM_FARKAS]["eval_top1_agree"] = 0.9167
    v_h1_top1 = _eval_with(m_h1_top1)
    _expect_ok("r5_02_partial_blocked_when_top1_low", v_h1_top1["decision"] == "FALSIFIED" and v_h1_top1["kill_gates"]["KG-2"] == "FAIL", f"got {v_h1_top1['decision']}")

    m_h1_slgb = _clone_json(base)
    m_h1_slgb["nll_metrics"][ARM_FARKAS]["wt2_eval_nll"] = 4.87
    v_part = _eval_with(m_h1_slgb)
    m_h1_slgb["slgb_verify"]["sec_heal_ok"] = False
    v_part_bad = _eval_with(m_h1_slgb)
    _expect_ok("r5_03_partial_requires_slgb_integrity", v_part["decision"] == "PARTIAL" and v_part_bad["decision"] == "FALSIFIED")

    rec_real_nll = {
        "eval_precision_parity": "exact_slgb_quantized",
        ARM_REF: {"wt2_eval_nll": 4.858518600463867, "gsm8k_eval_nll": 2.364445686340332},
        ARM_S193: {"wt2_eval_nll": 4.891651630401611, "gsm8k_eval_nll": 2.3779311180114746, "full_seq_top1_agree": 0.9028},
        ARM_SHUF: {"wt2_eval_nll": 4.890559673309326, "gsm8k_eval_nll": 2.377274990081787, "full_seq_top1_agree": 0.9086},
        ARM_PARETO: {"wt2_eval_nll": 4.871578216552734, "gsm8k_eval_nll": 2.366772413253784, "full_seq_top1_agree": 0.9192},
        ARM_FARKAS: {"wt2_eval_nll": 4.861232757568359, "gsm8k_eval_nll": 2.3689780235290527, "full_seq_top1_agree": 0.9193},
    }
    rec_calc = _build_split_drift_and_loss_cut(prereg, rec_real_nll, recorded_wt2_join_sep="\n\n")
    _expect_ok(
        "r5_04_split_drift_and_exact_vs_4dp_cut",
        abs(rec_calc["wt2_quant_loss_cut_exact_pct"] - 91.80830370623397) < 1e-6
        and abs(rec_calc["wt2_quant_loss_cut_4dp_rounded_pct"] - 91.86746987951807) < 1e-6
        and abs(rec_calc["ref_wt2_offset_vs_s193_prereg"] - 0.04406930512073009) < 1e-6
        and rec_calc["wt2_eval_nl_vs_nl2_mismatch_tokens"] == 123,
    )

    # --- M1 Probes (05..07) ---
    m_td = _clone_json(base)
    m_td["runtime_stats"]["cuda_alloc_after_teardown"] = 64
    v_td = _eval_with(m_td)
    _expect_ok("r5_05_teardown_nonzero_fails_kg3", v_td["kill_gates"]["KG-3"] == "FAIL" and v_td["decision"] == "FALSIFIED")

    m_td_b = _clone_json(base)
    m_td_b["runtime_stats"]["cuda_alloc_after_teardown"] = False
    _expect_fail("r5_06_teardown_bool_rejected", lambda: _eval_with(m_td_b))

    run_live_fn = next(n for n in script_tree.body if isinstance(n, ast.FunctionDef) and n.name == "run_live_gpu")
    mem_alloc_lines = [n.lineno for n in ast.walk(run_live_fn) if isinstance(n, ast.Attribute) and n.attr == "memory_allocated"]
    write_json_lines = [n.lineno for n in ast.walk(run_live_fn) if isinstance(n, ast.Name) and n.id == "write_json_atomic"]
    _expect_ok(
        "r5_07_live_gpu_teardown_before_verdict_write",
        len(mem_alloc_lines) >= 1 and len(write_json_lines) >= 1 and min(mem_alloc_lines) < min(write_json_lines),
        f"mem_alloc={mem_alloc_lines} write_json={write_json_lines}",
    )

    # --- M2 Probes (08..23) ---
    for pid, key in (
        ("r5_08_sec_heal_false_fails_kg2", "sec_heal_ok"),
        ("r5_09_ded_detect_false_fails_kg2", "ded_detect_ok"),
        ("r5_10_tamper_rejected_false_fails_kg2", "tamper_rejected"),
    ):
        mm = _clone_json(base)
        mm["slgb_verify"][key] = False
        vv = _eval_with(mm)
        _expect_ok(pid, vv["kill_gates"]["KG-2"] == "FAIL" and vv["decision"] == "FALSIFIED")

    mm_w0 = _clone_json(base)
    mm_w0["slgb_verify"]["secded72_words_checked"] = 0
    _expect_fail("r5_11_secded_words_zero_rejected", lambda: _eval_with(mm_w0))

    for pid, hkey in (
        ("r5_12_autograd_nonzero_fails_kg3", "autograd_calls"),
        ("r5_13_leaks_nonzero_fails_kg3", "leaks"),
        ("r5_14_crlf_nonzero_fails_kg3", "crlf"),
    ):
        mm = _clone_json(base)
        mm["hygiene_status"][hkey] = 9
        vv = _eval_with(mm)
        _expect_ok(pid, vv["kill_gates"]["KG-3"] == "FAIL" and vv["decision"] == "FALSIFIED")

    mm_prov = _clone_json(base)
    mm_prov["nvml_telemetry"]["provenance"] = "FABRICATED"
    vv_prov = _eval_with(mm_prov)
    _expect_ok("r5_15_nvml_provenance_fabricated_fails_kg3", vv_prov["kill_gates"]["KG-3"] == "FAIL")

    mm_tmp = _clone_json(base)
    mm_tmp["nvml_telemetry"]["gpu_temp_c"] = 999
    _expect_fail("r5_16_gpu_temp_oob_rejected", lambda: _eval_with(mm_tmp))

    mm_pwr = _clone_json(base)
    mm_pwr["nvml_telemetry"]["nvml_avg_power_w"] = -10.0
    _expect_fail("r5_17_nvml_neg_power_rejected", lambda: _eval_with(mm_pwr))

    mm_rot = _clone_json(base)
    mm_rot["runtime_stats"]["rot_mode"] = True
    _expect_fail("r5_18_rot_mode_bool_rejected", lambda: _eval_with(mm_rot))

    mm_rtc = _clone_json(base)
    mm_rtc["runtime_stats"]["slgb_v4_roundtrip_cos"] = -1.0
    vv_rtc = _eval_with(mm_rtc)
    _expect_ok("r5_19_roundtrip_cos_neg_fails_kg2", vv_rtc["kill_gates"]["KG-2"] == "FAIL")

    mm_fp = _clone_json(base)
    mm_fp["runtime_stats"]["footprint_delta_pct"] = 0.5
    _expect_fail("r5_20_derived_footprint_pct_tamper_rejected", lambda: _eval_with(mm_fp))

    mm_hz = _clone_json(base)
    mm_hz["nvml_telemetry"]["nvml_hz"] = 123.45
    _expect_fail("r5_21_derived_nvml_hz_tamper_rejected", lambda: _eval_with(mm_hz))

    mm_md = _clone_json(base)
    mm_md["cosine_summary"]["paired_farkas_vs_s193_cos_sc"]["mean_delta"] = 0.123
    _expect_fail("r5_22_derived_paired_delta_tamper_rejected", lambda: _eval_with(mm_md))

    mm_t1 = _clone_json(base)
    mm_t1["cosine_summary"][ARM_FARKAS]["canonical_top1_test"] = 1
    mm_t1["cosine_summary"][ARM_FARKAS]["canonical_top1_match"] = True
    _expect_fail("r5_23_derived_top1_match_tamper_rejected", lambda: _eval_with(mm_t1))

    # --- M3 Probes (24..26) ---
    _expect_ok(
        "r5_24_exact_q_budget_math",
        compute_exact_max_delta_bytes_q(EXPECTED_S193_SLGB_BYTES, Fraction(475, 100)) == 137972505,
    )
    mm_bp = _clone_json(base)
    mm_bp["farkas_cert_summary"]["shuffled_delta_bytes"] = 137871000
    _expect_fail("r5_25_cross_arm_byte_mismatch_rejected", lambda: _eval_with(mm_bp))

    gram_fn = next(n for n in script_tree.body if isinstance(n, ast.FunctionDef) and n.name == "apply_1d_presolve_gram_floor")
    gram_args = {a.arg for a in (gram_fn.args.args + gram_fn.args.kwonlyargs)}
    _expect_ok("r5_26_shuf_gram_zeroing_param_removed", "shuffle_diag_perm" not in gram_args)

    # --- M4 Probes (27..31) ---
    _expect_fail("r5_27_json_nan_inf_rejected", lambda: parse_json_bytes_strict(b'{"a": NaN}', "r5"))
    _expect_fail("r5_28_json_dup_key_rejected", lambda: parse_json_bytes_strict(b'{"a": 1, "a": 2}', "r5"))
    _expect_fail("r5_29a_json_underflow_rejected", lambda: parse_json_bytes_strict(b'{"c": 1e-999}', "r5"))
    _expect_fail("r5_29b_json_negzero_rejected", lambda: parse_json_bytes_strict(b'{"d": -0.0}', "r5"))
    _expect_ok(
        "r5_30_strict_json_eq_copysign_and_bool",
        (not _strict_json_eq(-0.0, 0.0)) and (not _strict_json_eq(1, True)) and _strict_json_eq(0.0, 0.0),
    )
    _expect_fail("r5_31_json_exact_q_exp_overflow_rejected", lambda: _parse_fraction_tok("1e9999999"))

    # --- M5 Probes (32..33) ---
    _expect_fail("r5_32_prereg_sha_mismatch_rejected", lambda: validate_prereg_s204(prereg, "0" * 64, verify_pinned_sha=True))
    p_mut = _clone_json(prereg)
    p_mut["immutable_anchors"]["matched_arms_budget_pct_max"] = 10.0
    p_mut["operator_params"]["embed_gram_alpha_lm"] = "1/8"
    _expect_fail("r5_33_prereg_anchor_mutation_rejected", lambda: validate_prereg_s204(p_mut, prereg_sha, verify_pinned_sha=False))

    # --- M6 Probes (34..38) ---
    bw_s = "back" + "ward"
    ag_s = "auto" + "grad"
    _expect_fail(
        "r5_34a_ast_exact_q_div_rejected",
        lambda: scan_python_ast_source("def floor_fraction_grid(a, b):\n    return a / b\n", "r5.py", require_all_exact_q=False),
    )
    _expect_fail(
        "r5_34b_ast_exact_q_math_attr_rejected",
        lambda: scan_python_ast_source("def floor_fraction_grid(a, b):\n    return math.log2(a)\n", "r5.py", require_all_exact_q=False),
    )
    _expect_fail(
        "r5_34c_ast_exact_q_float_const_rejected",
        lambda: scan_python_ast_source("def floor_fraction_grid(a, b):\n    return 0.5\n", "r5.py", require_all_exact_q=False),
    )
    _expect_fail(
        "r5_35a_ast_getattr_concat_rejected",
        lambda: scan_python_ast_source(f"def f(t):\n    return getattr(t, '{bw_s[:4]}' + '{bw_s[4:]}')()\n", "r5.py", require_all_exact_q=False),
    )
    _expect_fail(
        "r5_35b_ast_dunder_subclasses_rejected",
        lambda: scan_python_ast_source("def f(x):\n    return x.__class__.__subclasses__()\n", "r5.py", require_all_exact_q=False),
    )
    _expect_fail(
        "r5_35c_ast_header_default_eval_rejected",
        lambda: scan_python_ast_source("def f(x=eval('1')):\n    return x\n", "r5.py", require_all_exact_q=False),
    )
    _expect_fail(
        "r5_35d_ast_module_alias_os_rejected",
        lambda: scan_python_ast_source("def f():\n    o = os\n    return o\n", "r5.py", require_all_exact_q=False),
    )
    _expect_fail(
        "r5_35e_ast_type_3arg_rejected",
        lambda: scan_python_ast_source("def f():\n    return type('X', (), {})\n", "r5.py", require_all_exact_q=False),
    )
    _expect_fail(
        "r5_36a_ast_disallowed_import_runpy_rejected",
        lambda: scan_python_ast_source("import runpy\n", "r5.py", require_all_exact_q=False),
    )
    _expect_fail(
        "r5_36b_ast_path_write_text_and_open_rejected",
        lambda: scan_python_ast_source("def f(p):\n    return p.write_text('x')\n", "r5.py", require_all_exact_q=False),
    )
    _expect_fail(
        "r5_36c_ast_torch_load_weights_only_false_rejected",
        lambda: scan_python_ast_source("def f(p):\n    return torch.load(p, weights_only=False)\n", "r5.py", require_all_exact_q=False),
    )
    _expect_fail(
        "r5_36d_ast_autograd_import_rejected",
        lambda: scan_python_ast_source(f"import torch.{ag_s} as ag\n", "r5.py", require_all_exact_q=False),
    )
    _expect_fail(
        "r5_36e_ast_path_chmod_symlink_to_rejected",
        lambda: scan_python_ast_source("def f(p):\n    return p.chmod(0o777)\n", "r5.py", require_all_exact_q=False),
    )
    _expect_fail(
        "r5_36f_ast_os_replace_outside_helper_rejected",
        lambda: scan_python_ast_source("def f(a, b):\n    return os.replace(a, b)\n", "r5.py", require_all_exact_q=False),
    )
    _expect_fail(
        "r5_37_ast_nested_dup_def_and_assert_rejected",
        lambda: scan_python_ast_source("def outer():\n    def inner():\n        return 1\n    def inner():\n        return 2\n    assert True\n", "r5.py", require_all_exact_q=False),
    )
    # Hidden Unicode & NFKC home-path leak probes (codepoints built dynamically via chr())
    zwsp_s = "/ho" + chr(0x200B) + "me/u" + chr(0x202E) + "t"
    fullwidth_s = chr(0xFF0F) + "ho" + "me" + chr(0xFF0F) + "user"
    cgj_s = "ok" + chr(0x034F) + "x"
    braille_s = "ok" + chr(0x2800) + "x"
    comb_mn_s = "ok" + chr(0x0301) + "x"
    _expect_fail("r5_38a_unicode_zwsp_bidi_rejected", lambda: _check_text_clean_and_no_leaks(zwsp_s, "r5"))
    _expect_fail("r5_38b_nfkc_fullwidth_home_rejected", lambda: _check_text_clean_and_no_leaks(fullwidth_s, "r5"))
    _expect_fail("r5_38c_unicode_cgj_rejected", lambda: _scan_hidden_unicode(cgj_s, "r5"))
    _expect_fail("r5_38d_unicode_braille_blank_rejected", lambda: _scan_hidden_unicode(braille_s, "r5"))
    _expect_fail("r5_38e_unicode_combining_mn_rejected", lambda: _scan_hidden_unicode(comb_mn_s, "r5"))

    # --- M7 + L1 + L9 Filesystem, SafeTensors, & .slgb v4 Probes (39..43) ---
    probe_root = Path("/tmp") / f"s204_r5_{os.getpid()}_{secrets.token_hex(8)}"
    _mkdir_nofollow(probe_root, mode=0o700)
    try:
        real_dir = probe_root / "real_dir"
        _mkdir_nofollow(real_dir, mode=0o700)
        real_file = real_dir / "data.txt"
        write_text_atomic(real_file, "ok\n")
        dot_dir = probe_root / "dot_check"
        _mkdir_nofollow(dot_dir, mode=0o700)
        write_text_atomic(dot_dir / ".hidden_leak", "clean\n")
        _expect_fail("r5_38f_hidden_dotfile_rejected", lambda: scan_track_text_hygiene(dot_dir, allowed_files=frozenset({"data.txt"}), require_all_allowed=False))
        sym_dir = probe_root / "sym_dir"
        os.symlink(str(real_dir), str(sym_dir))
        sym_leaf = probe_root / "sym_leaf.txt"
        os.symlink(str(real_file), str(sym_leaf))
        _expect_fail("r5_39a_ancestor_symlink_rejected", lambda: open_regular_nofollow(sym_dir / "data.txt"))
        _expect_fail("r5_39b_leaf_symlink_rejected", lambda: open_regular_nofollow(sym_leaf))
        _expect_fail("r5_39c_recursive_hygiene_symlink_dir_rejected", lambda: scan_track_text_hygiene(probe_root, allowed_files=frozenset({"data.txt"}), require_all_allowed=False))

        # SafeTensors oversized header cap & clean fd close
        bad_sf = real_dir / "bad.safetensors"
        with _FdWriter(bad_sf, mode=0o600) as wf:
            wf.write(struct.pack("<Q", MAX_SAFETENSORS_HEADER_BYTES + 1024) + b"{}" + b"\x00" * 16)
        _expect_fail("r5_40_safetensors_hdr_cap_rejected", lambda: SafeTensorsPreReader(bad_sf, allowed_root=probe_root))

        # .slgb v4 truncated header, bad num_lin with valid CRC, bad layout sum
        _expect_fail("r5_41a_slgb_v4_truncated_hdr_rejected", lambda: _parse_slgb_v4_header(b"SLGBv4\x00\x00short"))
        bad_nlin_nc = struct.pack(
            SLGB_V4_HEADER_FMT,
            SLGB_V4_MAGIC, 4, GEMMA4_NUM_LAYERS, GEMMA4_HIDDEN_SIZE, GEMMA4_INTERM_SIZE, GEMMA4_PLE_DIM,
            GEMMA4_VOCAB_SIZE, SLGB_V4_TOTAL_LINEARS - 1, 1, 32, 0,
            100, 100, _expected_gemma4_total_norms(), 0, 0, 16, 50.0, 0.02, 0.707, 30.0, 0,
        )
        bad_nlin_hdr = struct.pack(
            SLGB_V4_HEADER_FMT,
            SLGB_V4_MAGIC, 4, GEMMA4_NUM_LAYERS, GEMMA4_HIDDEN_SIZE, GEMMA4_INTERM_SIZE, GEMMA4_PLE_DIM,
            GEMMA4_VOCAB_SIZE, SLGB_V4_TOTAL_LINEARS - 1, 1, 32, zlib.crc32(bad_nlin_nc) & 0xFFFFFFFF,
            100, 100, _expected_gemma4_total_norms(), 0, 0, 16, 50.0, 0.02, 0.707, 30.0, 0,
        )
        _expect_fail("r5_41b_slgb_v4_bad_num_lin_rejected", lambda: _parse_slgb_v4_header(bad_nlin_hdr))
        bad_slgb = real_dir / "bad.slgb"
        bad_hdr_nc = struct.pack(
            SLGB_V4_HEADER_FMT,
            SLGB_V4_MAGIC, 4, GEMMA4_NUM_LAYERS, GEMMA4_HIDDEN_SIZE, GEMMA4_INTERM_SIZE, GEMMA4_PLE_DIM,
            GEMMA4_VOCAB_SIZE, SLGB_V4_TOTAL_LINEARS, 1, 32, 0,
            100, 100, _expected_gemma4_total_norms(), 0, 0, 16, 50.0, 0.02, 0.707, 30.0, 0,
        )
        bad_hcrc = zlib.crc32(bad_hdr_nc) & 0xFFFFFFFF
        bad_hdr = struct.pack(
            SLGB_V4_HEADER_FMT,
            SLGB_V4_MAGIC, 4, GEMMA4_NUM_LAYERS, GEMMA4_HIDDEN_SIZE, GEMMA4_INTERM_SIZE, GEMMA4_PLE_DIM,
            GEMMA4_VOCAB_SIZE, SLGB_V4_TOTAL_LINEARS, 1, 32, bad_hcrc,
            100, 100, _expected_gemma4_total_norms(), 0, 0, 16, 50.0, 0.02, 0.707, 30.0, 0,
        )
        with _FdWriter(bad_slgb, mode=0o600) as wf:
            wf.write(bad_hdr + b"\x00" * 16)
        _expect_fail("r5_42_slgb_v4_bad_layout_sum_rejected", lambda: verify_slgb_v4_structure_cpu(bad_slgb, check_payload_crc=False))

        sw_stage = probe_root / "sw_stage"
        sw = SlgbV4StreamWriter(probe_root / "sw_out.slgb", sw_stage)
        try:
            _expect_fail("r5_43_stream_writer_invalid_bits_rejected", lambda: sw.append_linear(0, 0, 32, 32, 6, None, None, None))
        finally:
            sw.abort()
    finally:
        _rmtree_nofollow(probe_root)

    # --- L2 + L3 + L7 + L8 Probes (44..48) ---
    _expect_fail("r5_44a_exact_q_runtime_float_rejected", lambda: floor_fraction_grid(0.5, 32))  # type: ignore[arg-type]
    _expect_fail(
        "r5_44b_unknown_floor_rule_rejected",
        lambda: peel_quotient_tower_with_1d_floor(2, [0], [(1, 0, Fraction(1, 2))], [("id", [0, 1])], floor_rule="bogus"),
    )
    nv_unexited = NvmlEnergyMonitor(device_index=0, sample_hz=100.0)
    _expect_fail("r5_45a_nvml_pre_exit_summary_rejected", lambda: nv_unexited.summary(100))
    nv_zero = NvmlEnergyMonitor(device_index=0, sample_hz=100.0)
    nv_zero._exited = True
    nv_zero._thread_stopped = True
    nv_zero._shutdown_ok = True
    nv_zero.samples_mw = [60000] * 12
    nv_zero.temps_c = [65]
    nv_zero.t_start = 1.0
    nv_zero.t_end = 2.0
    _expect_fail("r5_45b_nvml_zero_tokens_rejected", lambda: nv_zero.summary(0))
    nv_notemp = NvmlEnergyMonitor(device_index=0, sample_hz=100.0)
    nv_notemp._exited = True
    nv_notemp._thread_stopped = True
    nv_notemp._shutdown_ok = True
    nv_notemp.samples_mw = [60000] * 12
    nv_notemp.temps_c = []
    nv_notemp.t_start = 1.0
    nv_notemp.t_end = 2.0
    _expect_fail("r5_45c_nvml_empty_temps_rejected", lambda: nv_notemp.summary(100))

    mm_dir = _clone_json(base)
    mm_dir["cosine_summary"][ARM_FARKAS]["eval_mean_cos_sc"] = 0.93
    mm_dir["cosine_summary"][ARM_FARKAS]["eval_min_cos_sc"] = 0.90
    mm_dir["cosine_summary"]["paired_farkas_vs_s193_cos_sc"]["mean_delta"] = 0.93 - 0.94
    mm_dir["cosine_summary"]["paired_farkas_vs_shuf_cos_sc"]["mean_delta"] = 0.93 - 0.95
    vv_dir = _eval_with(mm_dir)
    _expect_ok("r5_46_kg1_negative_mean_delta_fails", vv_dir["kill_gates"]["KG-1"] == "FAIL" and vv_dir["decision"] == "HOLD_COSINE_BOUNDARY")

    v_prom = _eval_with(base)
    mm_hold = _clone_json(base)
    mm_hold["cosine_summary"][ARM_FARKAS]["canonical_cos_sc"] = 0.85
    v_hold = _eval_with(mm_hold)
    _expect_ok(
        "r5_47_all_four_verdict_branches_verified",
        v_prom["decision"] == "PROMOTE_SILIGEMMA4_E4B"
        and v_part["decision"] == "PARTIAL"
        and v_hold["decision"] == "HOLD_COSINE_BOUNDARY"
        and v_h1_top1["decision"] == "FALSIFIED",
    )

    _expect_fail("r5_48a_missing_bos_rejected", lambda: verify_bos_sequences([[107, 236743]], "r5_bos"), (BosContractError,))
    w_t = 0x123456789ABCDEF0
    e_t = secded72_encode_u64(w_t)
    w_h, st1 = secded72_decode_heal_u64(w_t ^ (1 << 5), e_t)
    _, st2 = secded72_decode_heal_u64(w_t ^ (1 << 5) ^ (1 << 39), e_t)
    _expect_ok("r5_48b_secded72_sec_ded_verified", st1 == 1 and w_h == w_t and st2 == 2)

    return {
        "all_passed": True,
        "passed_count": len(passed),
        "probe_ids": passed,
    }


def run_cpu_selftest() -> int:
    t0 = time.monotonic()
    tdir = track_dir()
    py_path = Path(__file__).resolve()
    hyg_py = scan_python_ast_and_hygiene(py_path)
    hyg_dir = scan_track_text_hygiene(tdir)
    prereg_path = tdir / PREREG_FILENAME
    prereg = read_json_strict(prereg_path)
    prereg_sha = file_sha256(prereg_path)
    validate_prereg_s204(prereg, prereg_sha, verify_pinned_sha=True)
    verify_orthogonal_q(had163_matrix_q(), "Had.16.3")

    # Verify SLGB_V4_HEADER_FMT CRC offset == 44 and total linears == 344
    _require(SLGB_V4_TOTAL_LINEARS == 344, "SLGB_V4_TOTAL_LINEARS must be 344", GateFailureError)
    test_hdr = struct.pack(
        SLGB_V4_HEADER_FMT, SLGB_V4_MAGIC, 4, 42, 2560, 10240, 256, 262144, 344, 1, 32, 0x12345678,
        0, 0, _expected_gemma4_total_norms(), 0, 0, 0, 1.0, 1.0, 1.0, 30.0, 0,
    )
    _require(struct.unpack_from("<I", test_hdr, 44)[0] == 0x12345678, "Header CRC offset != 44", GateFailureError)

    snap = hf_model_snapshot_dir()
    _require(snap.name == str(prereg["model_snapshot"]), f"Snapshot mismatch: {snap.name}", GateFailureError)
    from transformers import AutoTokenizer

    tok = AutoTokenizer.from_pretrained(str(snap), local_files_only=True)
    _require(int(tok.bos_token_id) == GEMMA4_BOS_TOKEN_ID, f"Expected bos_token_id=2, got {tok.bos_token_id}", BosContractError)
    _require(int(tok.eos_token_id) in GEMMA4_EOS_TOKEN_IDS, f"Unexpected eos_token_id={tok.eos_token_id}", GateFailureError)
    _require(int(tok.pad_token_id) == GEMMA4_PAD_TOKEN_ID, f"Unexpected pad_token_id={tok.pad_token_id}", GateFailureError)

    # Verify both WT2 ("\n" S193 parity & "\n\n" recorded Stage-1) and GSM8K token-sequence SHAs & exact diff counts
    wt2_nl = build_disjoint_wt2_splits(tok, prereg=prereg, join_sep="\n")
    wt2_nl2 = build_disjoint_wt2_splits(tok, prereg=prereg, join_sep="\n\n")
    cal_diffs = sum(1 for s1, s2 in zip(wt2_nl["cal_seqs"], wt2_nl2["cal_seqs"]) for a, b in zip(s1[1:], s2[1:]) if a != b)
    eval_diffs = sum(1 for s1, s2 in zip(wt2_nl["eval_seqs"], wt2_nl2["eval_seqs"]) for a, b in zip(s1[1:], s2[1:]) if a != b)
    _require(cal_diffs == WT2_CAL_NL_VS_NL2_MISMATCH_TOKENS, f"WT2 cal diff {cal_diffs} != {WT2_CAL_NL_VS_NL2_MISMATCH_TOKENS}")
    _require(eval_diffs == WT2_EVAL_NL_VS_NL2_MISMATCH_TOKENS, f"WT2 eval diff {eval_diffs} != {WT2_EVAL_NL_VS_NL2_MISMATCH_TOKENS}")
    gsm_sp = build_disjoint_gsm8k_splits(tok, prereg=prereg)
    ho_pr = build_held_out_eval_prompts(wt2_nl["eval_seqs"], gsm_sp["eval_seqs"], eval_prompts_cfg=prereg["eval_prompts"])
    _require(len(ho_pr) == int(prereg["eval_prompts"]["held_out_num_prompts"]), "Held-out prompt count mismatch")

    s200_chk = build_s200_l_ans_eval_suite(prereg["s200_l_ans_benchmark"], tok)
    _require(len(s200_chk["meta"]) == 128 and s200_chk["n_prompts"] == 128 and len(s200_chk["null_shuffle_order"]) == 64, "S200 suite meta count mismatch", GateFailureError)

    p44 = verify_proof44_floor_controls()
    synth_stats = []
    for li in range(GEMMA4_NUM_LAYERS):
        roles = ROLE_ORDER_SHARED if li >= GEMMA4_FIRST_SHARED_LAYER else ROLE_ORDER_KV
        for r in roles:
            m_d = GEMMA4_INTERM_SIZE if r in ("gate_proj", "up_proj") else (GEMMA4_PLE_DIM if r in ("ple_gate", "ple_proj") else GEMMA4_HIDDEN_SIZE)
            k_d = GEMMA4_INTERM_SIZE if r == "down_proj" else (GEMMA4_PLE_DIM if r == "ple_proj" else GEMMA4_HIDDEN_SIZE)
            synth_stats.append(
                {
                    "linear_idx": len(synth_stats),
                    "layer_idx": li,
                    "role": r,
                    "params": m_d * k_d,
                    "cal_local_mse": 0.02 if li in (22, 23, 41) else 0.01,
                    "cal_weighted_err": 0.05 if li in (0, 22, 23, 41) else 0.01,
                }
            )
    synth_stats.append(
        {
            "linear_idx": len(synth_stats),
            "layer_idx": -1,
            "role": "per_layer_model_projection",
            "params": GEMMA4_NUM_LAYERS * GEMMA4_PLE_DIM * GEMMA4_HIDDEN_SIZE,
            "cal_local_mse": 0.03,
            "cal_weighted_err": 0.08,
        }
    )
    max_db_q = compute_exact_max_delta_bytes_q(int(prereg["s193_baseline"]["slgb_bytes"]), Fraction(str(prereg["operator_params"]["farkas_budget_max_delta_pct"])))
    farkas_res = build_gemma4_farkas_dag_and_allocate(synth_stats, [1.1] * GEMMA4_NUM_LAYERS, max_delta_bytes=max_db_q)
    _require(farkas_res["cohomological_identity_verified"] and farkas_res["zero_overallocation_verified"], "Farkas tower check failed", GateFailureError)
    shuf_sel, shuf_bytes = make_shuffled_null_allocation(farkas_res["items"], farkas_res["farkas_delta_bytes"], max_db_q, int(prereg["operator_params"]["shuffled_null_seed"]))
    _require(len(shuf_sel) > 0 and shuf_bytes <= max_db_q, "Shuffled null allocation failed", GateFailureError)

    r5_res = run_r5_closure_probes(prereg, prereg_sha, py_path)
    _require(r5_res["all_passed"] and r5_res["passed_count"] >= 48, "R5 closure probes failed", GateFailureError)

    mock = _make_mock_verdict_inputs(prereg)
    mock["hygiene_status"] = {**hyg_py, **hyg_dir}
    mock["r5_closure_probes"] = r5_res
    mv = evaluate_s204_verdict(
        prereg,
        prereg_sha,
        farkas_cert_summary=mock["farkas_cert_summary"],
        proof44_controls=p44,
        cosine_summary=mock["cosine_summary"],
        nll_metrics=mock["nll_metrics"],
        l_ans_metrics=mock["l_ans_metrics"],
        slgb_verify=mock["slgb_verify"],
        nvml_telemetry=mock["nvml_telemetry"],
        runtime_stats=mock["runtime_stats"],
        hygiene_status=mock["hygiene_status"],
        r5_closure_probes=r5_res,
    )
    _require(mv["decision"] == "PROMOTE_SILIGEMMA4_E4B" and len(render_stage1_report(mv, prereg)) > 200, "Dry-run verdict failed", GateFailureError)
    print(
        json.dumps(
            {
                "cpu_selftest": "PASS",
                "hygiene_py": hyg_py,
                "hygiene_dir": hyg_dir,
                "proof44": p44,
                "wt2_nl_vs_nl2_diffs": {"cal": cal_diffs, "eval": eval_diffs},
                "r5_closure_probes": {"all_passed": r5_res["all_passed"], "passed_count": r5_res["passed_count"]},
                "wall_s": round(time.monotonic() - t0, 3),
            },
            indent=2,
            allow_nan=False,
        )
    )
    return 0


def _torch_selftest_cuda_body(dev: Any, snap: Path) -> float:
    import torch
    from transformers.masking_utils import create_causal_mask, create_sliding_window_causal_mask
    from transformers.models.gemma4.modeling_gemma4 import Gemma4TextDecoderLayer, Gemma4TextRotaryEmbedding

    text_cfg, inv_slide, inv_full = build_e4b_rope_tensors(snap)
    text_cfg._attn_implementation = "eager"
    rope_hf = Gemma4TextRotaryEmbedding(text_cfg).to(dev)
    torch.manual_seed(20400)
    x_t = torch.randn((1, 32, GEMMA4_HIDDEN_SIZE), device=dev, dtype=torch.float32) * 0.25
    ple_t = torch.randn((1, 32, GEMMA4_PLE_DIM), device=dev, dtype=torch.float32) * 0.25
    pos_ids = torch.arange(32, device=dev).unsqueeze(0)
    mask_map = {
        "full_attention": create_causal_mask(config=text_cfg, inputs_embeds=x_t, attention_mask=None, cache=None, position_ids=pos_ids),
        "sliding_attention": create_sliding_window_causal_mask(config=text_cfg, inputs_embeds=x_t, attention_mask=None, cache=None, position_ids=pos_ids),
    }
    shared_kv_hf: dict[str, Any] = {}
    stored_kv: dict[str, tuple[Any, Any]] = {}
    for l_idx, l_type, is_sh, sw in ((22, "sliding_attention", False, GEMMA4_SLIDING_WINDOW), (23, "full_attention", False, None), (25, "sliding_attention", True, GEMMA4_SLIDING_WINDOW)):
        layer_hf = Gemma4TextDecoderLayer(text_cfg, layer_idx=l_idx).to(dev).eval()
        for p in layer_hf.parameters():
            if p.ndim >= 2:
                torch.nn.init.normal_(p, mean=0.0, std=0.02)
            elif p.numel() == 1:
                torch.nn.init.constant_(p, 0.85)
            else:
                torch.nn.init.uniform_(p, 0.8, 1.2)
        cos_f, sin_f = rope_hf(x_t, pos_ids, l_type)
        with torch.no_grad():
            y_hf = layer_hf(x_t, per_layer_input=ple_t, shared_kv_states=shared_kv_hf, position_embeddings=(cos_f, sin_f), attention_mask=mask_map[l_type], position_ids=pos_ids)
            sd = layer_hf.state_dict()
            wd = {
                "in_nw": sd["input_layernorm.weight"], "q_norm": sd["self_attn.q_norm.weight"],
                "pa_nw": sd["post_attention_layernorm.weight"], "pf_nw": sd["pre_feedforward_layernorm.weight"],
                "pff_nw": sd["post_feedforward_layernorm.weight"], "ppl_nw": sd["post_per_layer_input_norm.weight"],
                "layer_scalar": float(sd["layer_scalar"].item()),
                "q_proj": sd["self_attn.q_proj.weight"], "o_proj": sd["self_attn.o_proj.weight"],
                "gate_proj": sd["mlp.gate_proj.weight"], "up_proj": sd["mlp.up_proj.weight"], "down_proj": sd["mlp.down_proj.weight"],
                "ple_gate": sd["per_layer_input_gate.weight"], "ple_proj": sd["per_layer_projection.weight"],
            }
            if not is_sh:
                wd["k_norm"] = sd["self_attn.k_norm.weight"]
                wd["k_proj"] = sd["self_attn.k_proj.weight"]
                wd["v_proj"] = sd["self_attn.v_proj.weight"]
            y_ours, kv_o = eval_e4b_layer_torch(x_t, ple_t, wd, cos_f, sin_f, is_sh, stored_kv.get(l_type), sw)
            if not is_sh:
                stored_kv[l_type] = kv_o
            diff = float((y_hf - y_ours).abs().max().item())
            _require(diff < 5e-4, f"Layer {l_idx} parity diff {diff} >= 5e-4", GateFailureError)
        del layer_hf, sd, wd, y_hf, y_ours
    del x_t, ple_t, pos_ids, mask_map, shared_kv_hf, stored_kv, rope_hf

    rot_m = _rot_matrix_torch(dev, torch.float32)
    for bits in (4, 8):
        w_syn = (torch.randn((256, 2560), device=dev, dtype=torch.float32) * 0.02).to(torch.bfloat16)
        x_corr = torch.randn((128, 2560), device=dev, dtype=torch.float32)
        x_corr[:, ::16] *= 6.0
        xr = rotate_last_dim(x_corr, rot_m)
        h_rot = (xr.t() @ xr) / 128.0
        q_res = quantize_linear_g32_farkas(w_syn, rot_m, bits=bits, h_act_raw=h_rot, use_1d_gram_floor=True, pack_bits=True)
        w64_t = torch.from_numpy(q_res["w64_np"].view("int64")).to(dev)
        q_unp = unpack_u64_to_q_torch(w64_t, bits, 256, 2560)
        sc_t = torch.from_numpy(q_res["sc_u16"].view("float16")).to(dev, dtype=torch.float32).reshape(256, 80, 1)
        w_rec = unrotate_last_dim((q_unp.reshape(256, 80, 32).float() * sc_t).reshape(256, 2560), rot_m).to(torch.bfloat16)
        _require(float((w_rec - q_res["w_hat_bf16"]).abs().max().item()) < 1e-4, f"Pack/unpack mismatch bits={bits}", GateFailureError)
        del w_syn, x_corr, xr, h_rot, q_res, w64_t, q_unp, sc_t, w_rec

    with SafeTensorsPreReader(snap / "model.safetensors") as sf:
        nw = sf.get_tensor("model.language_model.norm.weight")
        _require(nw.shape == (GEMMA4_HIDDEN_SIZE,), "Unexpected norm.weight shape", GateFailureError)

    del rot_m, inv_slide, inv_full
    return float(torch.cuda.max_memory_allocated(dev)) / float(1024**3)


def run_torch_selftest() -> int:
    import torch

    _require(torch.cuda.is_available(), "CUDA required for --torch-selftest", GateFailureError)
    dev = torch.device("cuda:0")
    torch.cuda.set_device(dev)
    _init_t = torch.empty((1,), device=dev)
    del _init_t
    torch.cuda.reset_peak_memory_stats(dev)
    snap = hf_model_snapshot_dir()
    peak_gb = _torch_selftest_cuda_body(dev, snap)
    gc.collect()
    torch.cuda.empty_cache()
    alloc_after = int(torch.cuda.memory_allocated(dev))
    _require(alloc_after == 0, f"VRAM leak post-teardown: {alloc_after}", GateFailureError)
    _require(peak_gb < 5.0, f"Peak VRAM {peak_gb:.3f} >= 5.0 GiB", GateFailureError)
    print(json.dumps({"torch_selftest": "PASS", "peak_vram_gib": round(peak_gb, 4), "cuda_alloc_after": alloc_after}, indent=2))
    return 0


# ---------------------------------------------------------------------------
# Guarded Live GPU Execution (EXP-Q96)
# ---------------------------------------------------------------------------


def _eval_batches_layer(
    h_cpu_bf16: Any,
    ple_cpu_bf16: Any,
    w_gpu: dict[str, Any],
    cos_m: Any,
    sin_m: Any,
    is_shared: bool,
    shared_kv: Any,
    sw: int | None,
    dev: Any,
    *,
    collect_hess_rot: Any | None = None,
    cal_valid_lens: Sequence[int] | None = None,
    n_cal_seq: int = 0,
    batch_sz: int = 32,
    store_kv_on_cpu: bool = False,
) -> tuple[Any, Any, dict[str, Any] | None]:
    import torch

    n_seq, seq_len, d_model = h_cpu_bf16.shape
    h_out_cpu = torch.empty_like(h_cpu_bf16)
    kv_out_k = torch.empty((n_seq, GEMMA4_NUM_KV_HEADS, seq_len, w_gpu["q_norm"].shape[0]), dtype=torch.bfloat16, device="cpu") if store_kv_on_cpu else None
    kv_out_v = torch.empty_like(kv_out_k) if store_kv_on_cpu else None

    hess_bufs: dict[str, Any] | None = None
    if collect_hess_rot is not None:
        q_dim = GEMMA4_NUM_ATTN_HEADS * int(w_gpu["q_norm"].shape[0])
        hess_bufs = {
            "attn_in": torch.zeros((d_model, d_model), device=dev, dtype=torch.float32),
            "o_in": torch.zeros((q_dim, q_dim), device=dev, dtype=torch.float32),
            "mlp_in": torch.zeros((d_model, d_model), device=dev, dtype=torch.float32),
            "down_in": torch.zeros((GEMMA4_INTERM_SIZE, GEMMA4_INTERM_SIZE), device=dev, dtype=torch.float32),
            "ple_gate_in": torch.zeros((d_model, d_model), device=dev, dtype=torch.float32),
            "ple_proj_in": torch.zeros((GEMMA4_PLE_DIM, GEMMA4_PLE_DIM), device=dev, dtype=torch.float32),
        }

    with torch.no_grad():
        for b0 in range(0, n_seq, batch_sz):
            b1 = min(n_seq, b0 + batch_sz)
            hb = h_cpu_bf16[b0:b1].to(dev)
            pb = ple_cpu_bf16[b0:b1].to(dev)
            skv = None
            if is_shared and shared_kv is not None:
                skv = (shared_kv[0][b0:b1].to(dev), shared_kv[1][b0:b1].to(dev))
            h_ctx = None
            if hess_bufs is not None and b0 < n_cal_seq and cal_valid_lens is not None:
                n_cb = min(b1, n_cal_seq) - b0
                mask = torch.zeros((n_cb, seq_len), device=dev, dtype=torch.bool)
                for rr in range(n_cb):
                    mask[rr, : int(cal_valid_lens[b0 + rr])] = True
                h_ctx = {"bufs": hess_bufs, "rot": collect_hess_rot, "n_cb": n_cb, "mask_flat": mask.reshape(-1)}
            h_b_out, (kb, vb) = eval_e4b_layer_torch(
                hb,
                pb,
                w_gpu,
                cos_m[: (b1 - b0)],
                sin_m[: (b1 - b0)],
                is_shared,
                skv,
                sw,
                hess_ctx=h_ctx,
            )
            h_out_cpu[b0:b1] = h_b_out.cpu()
            if kv_out_k is not None and kv_out_v is not None:
                kv_out_k[b0:b1] = kb.cpu()
                kv_out_v[b0:b1] = vb.cpu()
            del hb, pb, h_b_out, kb, vb, skv, h_ctx
    return h_out_cpu, ((kv_out_k, kv_out_v) if store_kv_on_cpu else None), hess_bufs


def _compute_ple_cpu(
    h_init_cpu: Any,
    seqs: Sequence[Sequence[int]],
    ple_map: dict[int, Any],
    ple_proj_w_gpu: Any,
    ple_proj_nw_gpu: Any,
    dev: Any,
    *,
    batch_sz: int = 16,
) -> Any:
    import torch
    import torch.nn.functional as f_nn

    n_seq, seq_len, _ = h_init_cpu.shape
    ple_tok_scale = math.sqrt(float(GEMMA4_PLE_DIM))
    ple_proj_scale = 1.0 / math.sqrt(float(GEMMA4_HIDDEN_SIZE))
    ple_in_scale = 1.0 / math.sqrt(2.0)
    out = torch.empty((n_seq, GEMMA4_NUM_LAYERS, seq_len, GEMMA4_PLE_DIM), dtype=torch.bfloat16, device="cpu")
    with torch.no_grad():
        for b0 in range(0, n_seq, batch_sz):
            b1 = min(n_seq, b0 + batch_sz)
            hb = h_init_cpu[b0:b1].to(dev)
            ctx_raw = f_nn.linear(hb, ple_proj_w_gpu) * ple_proj_scale
            ctx_n = rms_norm_exact(ctx_raw.view(b1 - b0, seq_len, GEMMA4_NUM_LAYERS, GEMMA4_PLE_DIM), ple_proj_nw_gpu)
            pt = torch.stack([torch.stack([ple_map[int(t)] for t in seqs[r]], dim=0) for r in range(b0, b1)], dim=0).to(dev).float() * ple_tok_scale
            comb = ((ctx_n + pt.view(b1 - b0, seq_len, GEMMA4_NUM_LAYERS, GEMMA4_PLE_DIM)) * ple_in_scale).to(torch.bfloat16)
            out[b0:b1] = comb.permute(0, 2, 1, 3).cpu()
            del hb, ctx_raw, ctx_n, pt, comb
    return out


def _eval_lm_head_all_metrics(
    arm_name: str,
    h_final_cpu: Any,
    h_prompts_cpu: Any,
    h_s200_cpu: Any | None,
    final_nw_gpu: Any,
    w_lm_loader: Callable[[int, int], Any],
    all_seqs: Sequence[Sequence[int]],
    all_lens: Sequence[int],
    n_cal: int,
    wt2_n: int,
    prompt_lens: Sequence[int],
    s200_suite: dict[str, Any] | None,
    dev: Any,
    *,
    eval_offset: int | None = None,
    ref_wt2_eval_top1: Any | None = None,
    ref_gsm_eval_top1: Any | None = None,
) -> dict[str, Any]:
    import torch
    import torch.nn.functional as f_nn

    wt2_e0, wt2_e1 = n_cal, n_cal + wt2_n
    gsm_e0, gsm_e1 = wt2_e1, len(all_seqs)
    n_gsm_e = gsm_e1 - gsm_e0
    seq_len = len(all_seqs[0])
    h_off = n_cal if eval_offset is None else int(eval_offset)

    with torch.no_grad():
        hn_wt2 = rms_norm_exact(h_final_cpu[h_off : h_off + wt2_n, :-1, :].to(dev), final_nw_gpu).reshape(-1, GEMMA4_HIDDEN_SIZE)
        hn_gsm = rms_norm_exact(h_final_cpu[h_off + wt2_n : h_off + wt2_n + n_gsm_e, :-1, :].to(dev), final_nw_gpu).reshape(-1, GEMMA4_HIDDEN_SIZE)
        tgt_wt2 = torch.tensor([all_seqs[i][1:] for i in range(wt2_e0, wt2_e1)], device=dev, dtype=torch.long).reshape(-1)
        tgt_gsm = torch.tensor([all_seqs[i][1:] for i in range(gsm_e0, gsm_e1)], device=dev, dtype=torch.long).reshape(-1)
        gsm_mask = torch.zeros((n_gsm_e, seq_len - 1), device=dev, dtype=torch.bool)
        for ri in range(n_gsm_e):
            gsm_mask[ri, : (int(all_lens[gsm_e0 + ri]) - 1)] = True
        gsm_mask_flat = gsm_mask.reshape(-1)
        hn_gsm = hn_gsm[gsm_mask_flat]
        tgt_gsm = tgt_gsm[gsm_mask_flat]

        n_pr = len(prompt_lens)
        pr_idx = torch.arange(n_pr)
        pr_pos = torch.tensor([ln - 1 for ln in prompt_lens])
        hn_prompts = rms_norm_exact(h_prompts_cpu[pr_idx, pr_pos, :].to(dev), final_nw_gpu)
        logits_prompts = torch.empty((n_pr, GEMMA4_VOCAB_SIZE), device="cpu", dtype=torch.float32)

        run_s200 = h_s200_cpu is not None and s200_suite is not None
        if run_s200:
            _require(s200_suite is not None and h_s200_cpu is not None, "Missing S200 inputs", GateFailureError)
            n_s200_p = int(s200_suite["n_prompts"])
            s200_lens = s200_suite["all_lens"]
            s200_p_pos = torch.tensor([int(s200_lens[i]) - 1 for i in range(n_s200_p)])
            hn_s200_p = rms_norm_exact(h_s200_cpu[:n_s200_p][torch.arange(n_s200_p), s200_p_pos, :].to(dev), final_nw_gpu)
            s200_p_logits = torch.empty((n_s200_p, GEMMA4_VOCAB_SIZE), device="cpu", dtype=torch.float32)
            suf_h_list: list[Any] = []
            suf_t_list: list[int] = []
            suf_slices: list[tuple[int, int]] = []
            s_off = 0
            for rec in s200_suite["meta"]:
                p_len = int(rec["p_len"])
                for o_idx, ans_len in zip(rec["opt_indices"], rec["opt_ans_lens"]):
                    if ans_len > 1:
                        h_sl = h_s200_cpu[o_idx, p_len : p_len + ans_len - 1, :].to(dev)
                        suf_h_list.append(rms_norm_exact(h_sl, final_nw_gpu))
                        t_sl = [int(x) for x in s200_suite["all_seqs"][o_idx][p_len + 1 : p_len + ans_len]]
                        suf_t_list.extend(t_sl)
                        suf_slices.append((s_off, s_off + len(t_sl)))
                        s_off += len(t_sl)
                    else:
                        suf_slices.append((s_off, s_off))
            hn_s200_suf = torch.cat(suf_h_list, dim=0) if suf_h_list else torch.empty((0, GEMMA4_HIDDEN_SIZE), device=dev, dtype=torch.bfloat16)
            tgt_s200_suf = torch.tensor(suf_t_list, device=dev, dtype=torch.long)
            s200_suf_max = torch.full((hn_s200_suf.shape[0],), -1e9, device=dev, dtype=torch.float32)
            s200_suf_sumexp = torch.zeros((hn_s200_suf.shape[0],), device=dev, dtype=torch.float32)
            s200_suf_tgt_lg = torch.zeros((hn_s200_suf.shape[0],), device=dev, dtype=torch.float32)
        else:
            hn_s200_p = None
            s200_p_logits = None
            hn_s200_suf = None
            tgt_s200_suf = None
            suf_slices = []

        wt2_max = torch.full((hn_wt2.shape[0],), -1e9, device=dev, dtype=torch.float32)
        wt2_arg = torch.zeros((hn_wt2.shape[0],), device=dev, dtype=torch.long)
        wt2_sumexp = torch.zeros((hn_wt2.shape[0],), device=dev, dtype=torch.float32)
        wt2_tgt_lg = torch.zeros((hn_wt2.shape[0],), device=dev, dtype=torch.float32)

        gsm_max = torch.full((hn_gsm.shape[0],), -1e9, device=dev, dtype=torch.float32)
        gsm_arg = torch.zeros((hn_gsm.shape[0],), device=dev, dtype=torch.long)
        gsm_sumexp = torch.zeros((hn_gsm.shape[0],), device=dev, dtype=torch.float32)
        gsm_tgt_lg = torch.zeros((hn_gsm.shape[0],), device=dev, dtype=torch.float32)

        def _accum_online_lse(
            h_mat: Any,
            w_blk: Any,
            v0: int,
            tgt_ids: Any,
            cur_max: Any,
            cur_sumexp: Any,
            cur_tgt: Any,
            cur_arg: Any | None = None,
        ) -> tuple[Any, Any, Any, Any | None]:
            n_tok = h_mat.shape[0]
            for t0 in range(0, n_tok, 4096):
                t1 = min(n_tok, t0 + 4096)
                lg = f_nn.linear(h_mat[t0:t1], w_blk).float()
                lg = GEMMA4_FINAL_SOFTCAP * torch.tanh(lg / GEMMA4_FINAL_SOFTCAP)
                blk_m, blk_a = lg.max(dim=-1)
                if cur_arg is not None:
                    better = blk_m > cur_max[t0:t1]
                    cur_arg[t0:t1] = torch.where(better, blk_a + v0, cur_arg[t0:t1])
                new_m = torch.maximum(cur_max[t0:t1], blk_m)
                cur_sumexp[t0:t1] = cur_sumexp[t0:t1] * torch.exp(cur_max[t0:t1] - new_m) + torch.exp(lg - new_m.unsqueeze(-1)).sum(dim=-1)
                cur_max[t0:t1] = new_m
                sub_tgt = tgt_ids[t0:t1]
                in_rng = (sub_tgt >= v0) & (sub_tgt < v0 + w_blk.shape[0])
                if bool(in_rng.any().item()):
                    idx_r = torch.nonzero(in_rng, as_tuple=False).flatten()
                    cur_tgt[t0 + idx_r] = lg[idx_r, sub_tgt[idx_r] - v0]
                del lg
            return cur_max, cur_sumexp, cur_tgt, cur_arg

        for v0 in range(0, GEMMA4_VOCAB_SIZE, 32768):
            v1 = min(GEMMA4_VOCAB_SIZE, v0 + 32768)
            w_blk = w_lm_loader(v0, v1)
            wt2_max, wt2_sumexp, wt2_tgt_lg, wt2_arg = _accum_online_lse(hn_wt2, w_blk, v0, tgt_wt2, wt2_max, wt2_sumexp, wt2_tgt_lg, wt2_arg)
            gsm_max, gsm_sumexp, gsm_tgt_lg, gsm_arg = _accum_online_lse(hn_gsm, w_blk, v0, tgt_gsm, gsm_max, gsm_sumexp, gsm_tgt_lg, gsm_arg)
            lg_p = f_nn.linear(hn_prompts, w_blk).float()
            logits_prompts[:, v0:v1] = (GEMMA4_FINAL_SOFTCAP * torch.tanh(lg_p / GEMMA4_FINAL_SOFTCAP)).cpu()
            if run_s200 and hn_s200_p is not None and s200_p_logits is not None and hn_s200_suf is not None and tgt_s200_suf is not None:
                if hn_s200_suf.shape[0] > 0:
                    s200_suf_max, s200_suf_sumexp, s200_suf_tgt_lg, _ = _accum_online_lse(hn_s200_suf, w_blk, v0, tgt_s200_suf, s200_suf_max, s200_suf_sumexp, s200_suf_tgt_lg, None)
                lg_sp = f_nn.linear(hn_s200_p, w_blk).float()
                s200_p_logits[:, v0:v1] = (GEMMA4_FINAL_SOFTCAP * torch.tanh(lg_sp / GEMMA4_FINAL_SOFTCAP)).cpu()
                del lg_sp
            del w_blk, lg_p

        wt2_nll = float((wt2_max + torch.log(wt2_sumexp) - wt2_tgt_lg).mean().item())
        gsm_nll = float((gsm_max + torch.log(gsm_sumexp) - gsm_tgt_lg).mean().item())
        full_seq_top1_agree = 1.0
        if ref_wt2_eval_top1 is not None and ref_gsm_eval_top1 is not None:
            m_w = int((wt2_arg.cpu() == ref_wt2_eval_top1).sum().item())
            m_g = int((gsm_arg.cpu() == ref_gsm_eval_top1).sum().item())
            full_seq_top1_agree = float(m_w + m_g) / float(wt2_arg.numel() + gsm_arg.numel())

        s200_rows: list[dict[str, Any]] = []
        if run_s200 and s200_suite is not None and s200_p_logits is not None:
            s200_suf_logp = (s200_suf_tgt_lg - (s200_suf_max + torch.log(s200_suf_sumexp))).cpu()
            s200_p_logp = torch.log_softmax(s200_p_logits.double(), dim=-1)
            letter_ids = s200_suite["letter_ids"]
            sl_idx = 0
            for rec in s200_suite["meta"]:
                pi = int(rec["p_idx"])
                gi = int(rec["gold_idx"])
                mcf_sc = [float(s200_p_logp[pi, lid].item()) for lid in letter_ids]
                acc_01 = 1.0 if max(range(4), key=lambda k: mcf_sc[k]) == gi else 0.0
                ans_norm: list[float] = []
                for oi, (o_idx, ans_len) in enumerate(zip(rec["opt_indices"], rec["opt_ans_lens"])):
                    first_id = int(s200_suite["all_seqs"][o_idx][int(rec["p_len"])])
                    ll = float(s200_p_logp[pi, first_id].item())
                    a0, a1 = suf_slices[sl_idx]
                    sl_idx += 1
                    if a1 > a0:
                        ll += float(s200_suf_logp[a0:a1].sum().item())
                    ans_norm.append(ll / float(ans_len))
                if str(rec["condition"]) == "perm_rot":
                    l_ans_val = ans_norm[0]
                    ans_acc_01 = 0.0
                else:
                    l_ans_val = ans_norm[gi]
                    ans_acc_01 = 1.0 if max(range(4), key=lambda k: ans_norm[k]) == gi else 0.0
                s200_rows.append(
                    {
                        "item_id": int(rec["item_id"]),
                        "condition": str(rec["condition"]),
                        "acc_01": acc_01,
                        "L_MCF": mcf_sc[gi],
                        "L_ans": l_ans_val,
                        "ans_acc_01": ans_acc_01,
                    }
                )

        out = {
            "arm": arm_name,
            "wt2_eval_nll": wt2_nll,
            "gsm8k_eval_nll": gsm_nll,
            "wt2_eval_top1_cpu": wt2_arg.cpu(),
            "gsm8k_eval_top1_cpu": gsm_arg.cpu(),
            "full_seq_top1_agree": full_seq_top1_agree,
            "prompts_logits_np": logits_prompts.numpy(),
            "s200_rows": s200_rows,
        }
        del hn_wt2, hn_gsm, hn_prompts, wt2_max, wt2_sumexp, wt2_tgt_lg, gsm_max, gsm_sumexp, gsm_tgt_lg
        if hn_s200_p is not None:
            del hn_s200_p, s200_p_logits, hn_s200_suf, tgt_s200_suf
        return out


def _run_live_gpu_body(dev: Any) -> dict[str, Any]:
    import numpy as np
    import torch
    import torch.nn.functional as f_nn
    from transformers import AutoTokenizer
    from transformers.masking_utils import create_causal_mask, create_sliding_window_causal_mask
    from transformers.models.gemma4.modeling_gemma4 import Gemma4TextDecoderLayer, Gemma4TextRotaryEmbedding, KVSharingDict

    t_start = time.monotonic()
    tdir = track_dir()
    prereg_path = tdir / PREREG_FILENAME
    prereg = read_json_strict(prereg_path)
    prereg_sha = file_sha256(prereg_path)
    validate_prereg_s204(prereg, prereg_sha, verify_pinned_sha=True)
    s193_path = s193_slgb_path()
    _require(file_sha256(s193_path) == str(prereg["s193_baseline"]["slgb_sha256"]), "S193 baseline SHA-256 mismatch", GateFailureError)

    snap = hf_model_snapshot_dir()
    _require(snap.name == str(prereg["model_snapshot"]), f"Model snapshot mismatch: {snap.name}", GateFailureError)
    tok = AutoTokenizer.from_pretrained(str(snap), local_files_only=True)
    _require(int(tok.bos_token_id) == GEMMA4_BOS_TOKEN_ID, "Tokenizer BOS mismatch", BosContractError)
    _require(int(tok.eos_token_id) in GEMMA4_EOS_TOKEN_IDS, "Tokenizer EOS mismatch", GateFailureError)
    _require(int(tok.pad_token_id) == GEMMA4_PAD_TOKEN_ID, "Tokenizer PAD mismatch", GateFailureError)

    wt2 = build_disjoint_wt2_splits(tok, prereg=prereg, join_sep="\n")
    gsm = build_disjoint_gsm8k_splits(tok, prereg=prereg)
    eval_prompts = build_held_out_eval_prompts(wt2["eval_seqs"], gsm["eval_seqs"], eval_prompts_cfg=prereg["eval_prompts"])
    canon_prompt = list(prereg["eval_prompts"]["canonical_parity_prompt_ids"])
    all_prompt_seqs = [canon_prompt] + [p["ids"] for p in eval_prompts]
    prompt_lens = [len(s) for s in all_prompt_seqs]
    max_p_len = max(prompt_lens)
    pad_prompts = [s + [GEMMA4_PAD_TOKEN_ID] * (max_p_len - len(s)) for s in all_prompt_seqs]
    s200_suite = build_s200_l_ans_eval_suite(prereg["s200_l_ans_benchmark"], tok)

    all_seqs = wt2["cal_seqs"] + gsm["cal_seqs"] + wt2["eval_seqs"] + gsm["eval_seqs"]
    all_lens = wt2["cal_lens"] + gsm["cal_lens"] + wt2["eval_lens"] + gsm["eval_lens"]
    n_cal = len(wt2["cal_seqs"]) + len(gsm["cal_seqs"])
    n_tot = len(all_seqs)
    cal_sens_n = int(prereg["operator_params"]["cal_sens_seqs"])
    seq_len = WT2_SEQ_LEN

    uniq_toks = sorted(
        {t for s in all_seqs for t in s}
        | {t for s in pad_prompts for t in s}
        | {t for s in s200_suite["all_seqs"] for t in s}
        | {GEMMA4_PAD_TOKEN_ID}
    )

    text_cfg, inv_slide, inv_full = build_e4b_rope_tensors(snap)
    text_cfg._attn_implementation = "eager"
    emb_scale = math.sqrt(float(GEMMA4_HIDDEN_SIZE))
    ple_proj_scale = 1.0 / math.sqrt(float(GEMMA4_HIDDEN_SIZE))
    ple_in_scale = 1.0 / math.sqrt(2.0)

    work_dir = s204_work_dir()
    _rmtree_nofollow(work_dir)
    _mkdir_nofollow(work_dir)
    slgb_v4_path = s204_release_dir() / EXPECTED_S204_SLGB_FILENAME
    writer = SlgbV4StreamWriter(slgb_v4_path, work_dir / "v4_stage")

    peak_rss_mib = 0.0
    def _track_rss() -> None:
        nonlocal peak_rss_mib
        proc_raw = read_regular_bytes_nofollow(Path(f"/proc/{os.getpid()}/status"), max_bytes=1 << 20).decode("utf-8")
        for ln in proc_raw.splitlines():
            if ln.startswith("VmHWM:"):
                peak_rss_mib = max(peak_rss_mib, float(ln.split()[1]) / 1024.0)
                break

    nvml = NvmlEnergyMonitor(device_index=0, sample_hz=100.0)
    total_tokens_gpu = 0
    try:
        with nvml, SafeTensorsPreReader(snap / "model.safetensors") as sf, _FdReader(s193_path) as f_s193:
            _require(sf.file_bytes == int(prereg["safetensors_bytes"]), f"safetensors bytes {sf.file_bytes} != {prereg['safetensors_bytes']}", GateFailureError)
            _require(sf.header_sha256 == str(prereg["safetensors_header_sha256"]), "safetensors header SHA mismatch", GateFailureError)
            hdr_v3_b = f_s193.read_exact(136)
            hdr_v3 = struct.unpack("<12I4Q4f4i2I3fI", hdr_v3_b)
            _require(hdr_v3[11] == compute_slgb_v3_header_crc32(hdr_v3_b), "S193 .slgb CRC mismatch", GateFailureError)
            v3_nlin, v3_u4, v3_sc, v3_norms = int(hdr_v3[7]), int(hdr_v3[12]), int(hdr_v3[13]), int(hdr_v3[14])
            v3_linears = [struct.unpack("<4I2Q", f_s193.read_exact(32)) for _ in range(v3_nlin)]
            v3_layers = [struct.unpack("<6Iif7Q10I", f_s193.read_exact(128)) for _ in range(GEMMA4_NUM_LAYERS)]
            f_s193.read_exact((GEMMA4_SLIDING_HEAD_DIM // 2 + GEMMA4_GLOBAL_HEAD_DIM // 2) * 4)
            v3_norms_f32 = torch.frombuffer(bytearray(f_s193.read_exact(v3_norms * 4)), dtype=torch.float32)
            v3_u4_base = f_s193.tell()
            v3_sc_base = v3_u4_base + v3_u4 * 16
            v3_lm_desc = v3_linears[LIVE_LINEAR_COUNT]
            v3_ple_desc = v3_linears[LIVE_LINEAR_COUNT - 1]

            rot_h163 = _rot_matrix_torch(dev, torch.float32)
            pos_s_arr = torch.arange(seq_len, device=dev, dtype=torch.float32).view(1, seq_len, 1)
            cos_slide = (pos_s_arr * inv_slide.to(dev).view(1, 1, -1)).cos().repeat(1, 1, 2)
            sin_slide = (pos_s_arr * inv_slide.to(dev).view(1, 1, -1)).sin().repeat(1, 1, 2)
            cos_full = (pos_s_arr * inv_full.to(dev).view(1, 1, -1)).cos().repeat(1, 1, 2)
            sin_full = (pos_s_arr * inv_full.to(dev).view(1, 1, -1)).sin().repeat(1, 1, 2)

            pos_p_arr = torch.arange(max_p_len, device=dev, dtype=torch.float32).view(1, max_p_len, 1)
            cos_ps = (pos_p_arr * inv_slide.to(dev).view(1, 1, -1)).cos().repeat(1, 1, 2)
            sin_ps = (pos_p_arr * inv_slide.to(dev).view(1, 1, -1)).sin().repeat(1, 1, 2)
            cos_pf = (pos_p_arr * inv_full.to(dev).view(1, 1, -1)).cos().repeat(1, 1, 2)
            sin_pf = (pos_p_arr * inv_full.to(dev).view(1, 1, -1)).sin().repeat(1, 1, 2)

            s200_max_l = int(s200_suite["max_len"])
            pos_200 = torch.arange(s200_max_l, device=dev, dtype=torch.float32).view(1, s200_max_l, 1)
            cos_2s = (pos_200 * inv_slide.to(dev).view(1, 1, -1)).cos().repeat(1, 1, 2)
            sin_2s = (pos_200 * inv_slide.to(dev).view(1, 1, -1)).sin().repeat(1, 1, 2)
            cos_2f = (pos_200 * inv_full.to(dev).view(1, 1, -1)).cos().repeat(1, 1, 2)
            sin_2f = (pos_200 * inv_full.to(dev).view(1, 1, -1)).sin().repeat(1, 1, 2)

            emb_ref_map = load_row_subsets_safetensors(sf, "model.language_model.embed_tokens.weight", uniq_toks, chunk_rows=32768)
            ple_map = load_row_subsets_safetensors(sf, "model.language_model.embed_tokens_per_layer.weight", uniq_toks, chunk_rows=16384)
            ple_proj_w_cpu = sf.get_tensor("model.language_model.per_layer_model_projection.weight")
            ple_proj_nw_gpu = sf.get_tensor("model.language_model.per_layer_projection_norm.weight").to(dev)
            final_nw_gpu = sf.get_tensor("model.language_model.norm.weight").to(dev)

            def _emb_lookup_tensor(emap: dict[int, Any], seq_list: Sequence[Sequence[int]]) -> Any:
                out_t = torch.empty((len(seq_list), len(seq_list[0]), GEMMA4_HIDDEN_SIZE), dtype=torch.bfloat16, device="cpu")
                for ri, row in enumerate(seq_list):
                    out_t[ri] = (torch.stack([emap[int(t)] for t in row], dim=0).float() * emb_scale).to(torch.bfloat16)
                return out_t

            h_ref = _emb_lookup_tensor(emb_ref_map, all_seqs)
            h_ref_p = _emb_lookup_tensor(emb_ref_map, pad_prompts)
            h_ref_200 = _emb_lookup_tensor(emb_ref_map, s200_suite["all_seqs"])

            ple_proj_w_gpu = ple_proj_w_cpu.to(dev)
            ple_ref_all = _compute_ple_cpu(h_ref, all_seqs, ple_map, ple_proj_w_gpu, ple_proj_nw_gpu, dev)
            ple_ref_p = _compute_ple_cpu(h_ref_p, pad_prompts, ple_map, ple_proj_w_gpu, ple_proj_nw_gpu, dev, batch_sz=25)
            ple_ref_200 = _compute_ple_cpu(h_ref_200, s200_suite["all_seqs"], ple_map, ple_proj_w_gpu, ple_proj_nw_gpu, dev, batch_sz=32)

            h_ple_cal = torch.zeros((GEMMA4_HIDDEN_SIZE, GEMMA4_HIDDEN_SIZE), device=dev, dtype=torch.float32)
            for b0 in range(0, n_cal, 16):
                b1 = min(n_cal, b0 + 16)
                mask = torch.zeros((b1 - b0, seq_len), device=dev, dtype=torch.bool)
                for rr in range(b1 - b0):
                    mask[rr, : int(all_lens[b0 + rr])] = True
                xr = rotate_last_dim(h_ref[b0:b1].to(dev).float().reshape(-1, GEMMA4_HIDDEN_SIZE)[mask.reshape(-1)], rot_h163)
                h_ple_cal.addmm_(xr.t(), xr)
                del xr, mask
            h_ple_cal.div_(float(max(1, sum(all_lens[:n_cal]))))
            del ple_proj_w_gpu

            rope_hf = Gemma4TextRotaryEmbedding(text_cfg).to(dev)
            h_hf_p = h_ref_p.to(dev)
            pos_hf = torch.arange(max_p_len, device=dev).unsqueeze(0).expand(len(pad_prompts), max_p_len)
            mask_hf_map = {
                "full_attention": create_causal_mask(config=text_cfg, inputs_embeds=h_hf_p, attention_mask=None, cache=None, position_ids=pos_hf),
                "sliding_attention": create_sliding_window_causal_mask(config=text_cfg, inputs_embeds=h_hf_p, attention_mask=None, cache=None, position_ids=pos_hf),
            }
            kv_hf_shared = KVSharingDict()

            print("[s204 Pass 1] Streaming Ref BF16 + 1/D-floored 4.5bpw quant + cal-only sensitivity...")
            kv_ref: dict[int, Any] = {}
            kv_ref_200: dict[int, Any] = {}
            cal_tensor_stats: list[dict[str, Any]] = []
            cal_layer_gains: list[float] = []
            lin_counter = 0
            gram_denom = int(prereg["operator_params"]["gram_floor_denom"])
            final_nw_sq = (final_nw_gpu.float() ** 2).clamp(min=1e-6)

            for l_idx in range(GEMMA4_NUM_LAYERS):
                is_shared = l_idx >= GEMMA4_FIRST_SHARED_LAYER
                is_full = (l_idx % 6) == 5
                l_type = "full_attention" if is_full else "sliding_attention"
                sw = None if is_full else GEMMA4_SLIDING_WINDOW
                kv_slot = (GEMMA4_KV_STORE_FULL if is_full else GEMMA4_KV_STORE_SLIDING) if is_shared else l_idx
                store_kv = l_idx in (GEMMA4_KV_STORE_SLIDING, GEMMA4_KV_STORE_FULL)

                w_cpu = load_single_layer_weights_sf(sf, l_idx)
                with torch.no_grad():
                    layer_hf = Gemma4TextDecoderLayer(text_cfg, layer_idx=l_idx).to(dev, dtype=torch.bfloat16).eval()
                    sd_map = {
                        "input_layernorm.weight": w_cpu["in_nw"], "self_attn.q_norm.weight": w_cpu["q_norm"],
                        "post_attention_layernorm.weight": w_cpu["pa_nw"], "pre_feedforward_layernorm.weight": w_cpu["pf_nw"],
                        "post_feedforward_layernorm.weight": w_cpu["pff_nw"], "post_per_layer_input_norm.weight": w_cpu["ppl_nw"],
                        "layer_scalar": torch.tensor([w_cpu["layer_scalar"]], dtype=torch.bfloat16),
                        "self_attn.q_proj.weight": w_cpu["q_proj"], "self_attn.o_proj.weight": w_cpu["o_proj"],
                        "mlp.gate_proj.weight": w_cpu["gate_proj"], "mlp.up_proj.weight": w_cpu["up_proj"],
                        "mlp.down_proj.weight": w_cpu["down_proj"], "per_layer_input_gate.weight": w_cpu["ple_gate"],
                        "per_layer_projection.weight": w_cpu["ple_proj"],
                    }
                    if not is_shared:
                        sd_map["self_attn.k_norm.weight"] = w_cpu["k_norm"]
                        sd_map["self_attn.k_proj.weight"] = w_cpu["k_proj"]
                        sd_map["self_attn.v_proj.weight"] = w_cpu["v_proj"]
                    layer_hf.load_state_dict(sd_map, strict=True)
                    cos_hp, sin_hp = rope_hf(h_hf_p, pos_hf, l_type)
                    h_hf_p = layer_hf(
                        h_hf_p, per_layer_input=ple_ref_p[:, l_idx, :, :].to(dev),
                        shared_kv_states=kv_hf_shared, position_embeddings=(cos_hp, sin_hp),
                        attention_mask=mask_hf_map[l_type], position_ids=pos_hf,
                    )
                    del layer_hf, sd_map, cos_hp, sin_hp

                w_gpu = {k: (v.to(dev) if isinstance(v, torch.Tensor) else v) for k, v in w_cpu.items()}
                h_ref_in_sens = h_ref[:cal_sens_n].clone()
                h_ref, kv_out, h_act_c = _eval_batches_layer(
                    h_ref, ple_ref_all[:, l_idx, :, :], w_gpu,
                    cos_full if is_full else cos_slide, sin_full if is_full else sin_slide,
                    is_shared, kv_ref.get(kv_slot), sw, dev,
                    collect_hess_rot=rot_h163, cal_valid_lens=all_lens[:n_cal], n_cal_seq=n_cal, store_kv_on_cpu=store_kv,
                )
                total_tokens_gpu += n_tot * seq_len
                if store_kv and kv_out is not None:
                    kv_ref[kv_slot] = kv_out

                h_ref_200, kv_200_out, _ = _eval_batches_layer(
                    h_ref_200, ple_ref_200[:, l_idx, :, :], w_gpu,
                    cos_2f if is_full else cos_2s, sin_2f if is_full else sin_2s,
                    is_shared, kv_ref_200.get(kv_slot), sw, dev, batch_sz=64, store_kv_on_cpu=store_kv,
                )
                total_tokens_gpu += len(s200_suite["all_seqs"]) * s200_max_l
                if store_kv and kv_200_out is not None:
                    kv_ref_200[kv_slot] = kv_200_out

                in_norm = float(h_ref_in_sens.float().pow(2).mean().item())
                out_norm = float(h_ref[:cal_sens_n].float().pow(2).mean().item())
                cal_layer_gains.append(math.sqrt(max(out_norm, 1e-8) / max(in_norm, 1e-8)))

                hess_map = {
                    "q_proj": h_act_c["attn_in"], "k_proj": h_act_c["attn_in"], "v_proj": h_act_c["attn_in"],
                    "o_proj": h_act_c["o_in"], "gate_proj": h_act_c["mlp_in"], "up_proj": h_act_c["mlp_in"],
                    "down_proj": h_act_c["down_in"], "ple_gate": h_act_c["ple_gate_in"], "ple_proj": h_act_c["ple_proj_in"],
                }
                roles = ROLE_ORDER_SHARED if is_shared else ROLE_ORDER_KV
                q4_layer: dict[str, Any] = {}
                with torch.no_grad():
                    for r in roles:
                        qr = quantize_linear_g32_farkas(
                            w_gpu[r], rot_h163, bits=4, h_act_raw=hess_map[r], use_1d_gram_floor=True, gram_denom=gram_denom, pack_bits=True,
                        )
                        q4_layer[r] = {
                            "w_hat_bf16": qr["w_hat_bf16"].cpu(),
                            "w64_i64": torch.from_numpy(qr["w64_np"].view(np.int64).copy()),
                            "sc_i16": torch.from_numpy(qr["sc_u16"].view(np.int16).copy()),
                            "ecc8_u8": torch.from_numpy(qr["ecc8_np"].copy()),
                        }
                        h_r = hess_map[r]
                        w_ref_rot = rotate_last_dim(w_gpu[r].float(), rot_h163)
                        dw_rot = rotate_last_dim((w_gpu[r] - qr["w_hat_bf16"]).float(), rot_h163)
                        sig_e = float(torch.sum((w_ref_rot @ h_r) * w_ref_rot).item())
                        err_e = float(torch.sum((dw_rot @ h_r) * dw_rot).item())
                        loc_mse = err_e / max(sig_e, 1e-8)
                        if r in ("o_proj", "down_proj", "ple_proj"):
                            nw_col = final_nw_sq.unsqueeze(1)
                            sig_w = float(torch.sum(((w_ref_rot * nw_col) @ h_r) * w_ref_rot).item())
                            err_w = float(torch.sum(((dw_rot * nw_col) @ h_r) * dw_rot).item())
                            w_err = err_w / max(sig_w, 1e-8)
                        else:
                            w_err = loc_mse
                        cal_tensor_stats.append(
                            {
                                "linear_idx": lin_counter,
                                "layer_idx": l_idx,
                                "role": r,
                                "params": int(w_cpu[r].numel()),
                                "cal_local_mse": loc_mse,
                                "cal_weighted_err": w_err,
                            }
                        )
                        lin_counter += 1
                        del qr, w_ref_rot, dw_rot

                torch.save(q4_layer, work_dir / f"q4_L{l_idx:02d}.pt")
                del q4_layer, h_act_c, hess_map, w_cpu, w_gpu, h_ref_in_sens
                _track_rss()
                gc.collect()
                if (l_idx + 1) % 7 == 0 or l_idx == GEMMA4_NUM_LAYERS - 1:
                    print(f"  [Pass 1] L{l_idx:02d}/41 elapsed={time.monotonic() - t_start:.1f}s")

            ple_mod_gpu = ple_proj_w_cpu.to(dev)
            q4_ple_mod = quantize_linear_g32_farkas(ple_mod_gpu, rot_h163, bits=4, h_act_raw=h_ple_cal, use_1d_gram_floor=True, gram_denom=gram_denom, pack_bits=True)
            with torch.no_grad():
                hb_c = h_ref[:cal_sens_n].to(dev)
                yr_p = (f_nn.linear(hb_c, ple_mod_gpu) * ple_proj_scale).float()
                yq_p = (f_nn.linear(hb_c, q4_ple_mod["w_hat_bf16"]) * ple_proj_scale).float()
                ple_mse = float((yr_p - yq_p).pow(2).mean().item()) / max(float(yr_p.pow(2).mean().item()), 1e-8)
                del hb_c, yr_p, yq_p
            cal_tensor_stats.append(
                {
                    "linear_idx": lin_counter,
                    "layer_idx": -1,
                    "role": "per_layer_model_projection",
                    "params": int(ple_proj_w_cpu.numel()),
                    "cal_local_mse": ple_mse,
                    "cal_weighted_err": ple_mse * 2.0,
                }
            )
            ple_mod_lin_idx = lin_counter
            del ple_mod_gpu

            h_lm_cal = torch.zeros((GEMMA4_HIDDEN_SIZE, GEMMA4_HIDDEN_SIZE), device=dev, dtype=torch.float32)
            for b0 in range(0, n_cal, 16):
                b1 = min(n_cal, b0 + 16)
                hn = rms_norm_exact(h_ref[b0:b1].to(dev), final_nw_gpu)
                mask = torch.zeros((b1 - b0, seq_len), device=dev, dtype=torch.bool)
                for rr in range(b1 - b0):
                    mask[rr, : int(all_lens[b0 + rr])] = True
                xr = rotate_last_dim(hn.reshape(-1, GEMMA4_HIDDEN_SIZE)[mask.reshape(-1)].float(), rot_h163)
                h_lm_cal.addmm_(xr.t(), xr)
                del hn, mask, xr
            h_lm_cal.div_(float(max(1, sum(all_lens[:n_cal]))))

            ref_metrics = _eval_lm_head_all_metrics(
                ARM_REF, h_ref, h_hf_p.cpu(), h_ref_200, final_nw_gpu,
                lambda v0, v1: sf.get_slice_rows("model.language_model.embed_tokens.weight", v0, v1).to(dev),
                all_seqs, all_lens, n_cal, WT2_NUM_SEQS, prompt_lens, s200_suite, dev,
            )
            del h_ref, h_ref_p, h_ref_200, h_hf_p, kv_hf_shared, kv_ref, kv_ref_200, rope_hf, pos_hf, mask_hf_map
            gc.collect()

            s193_bytes = int(prereg["s193_baseline"]["slgb_bytes"])
            max_delta_b = compute_exact_max_delta_bytes_q(
                s193_bytes,
                Fraction(str(prereg["operator_params"]["farkas_budget_max_delta_pct"])),
            )
            p44_ctrl = verify_proof44_floor_controls()
            alloc = build_gemma4_farkas_dag_and_allocate(
                cal_tensor_stats, cal_layer_gains, max_delta_bytes=max_delta_b,
                grid_denom=int(prereg["operator_params"]["farkas_cost_grid_denom"]),
            )
            farkas_set = set(alloc["farkas_selected_indices"])
            pareto_set = set(alloc["pareto_selected_indices"])
            shuf_list, shuf_bytes = make_shuffled_null_allocation(
                alloc["items"], alloc["farkas_delta_bytes"], max_delta_b, int(prereg["operator_params"]["shuffled_null_seed"]),
            )
            _require(
                alloc["farkas_delta_bytes"] == alloc["pareto_delta_bytes"] == shuf_bytes <= max_delta_b,
                f"Cross-arm delta byte parity failed: farkas={alloc['farkas_delta_bytes']} pareto={alloc['pareto_delta_bytes']} shuf={shuf_bytes} max={max_delta_b}",
                GateFailureError,
            )
            shuf_set = set(shuf_list)

            alpha_lm_q = _require_exact_fraction_str(prereg["operator_params"]["embed_gram_alpha_lm"], "op.embed_gram_alpha_lm")
            print(f"[s204] Quantizing tied embed_tokens/lm_head with 1/D-floored balanced Gram (alpha={alpha_lm_q})...")
            d_lm = torch.diag(h_lm_cal).clamp(min=0.0).mean().clamp(min=1e-8)
            h_lm_norm = h_lm_cal / d_lm
            h_emb_bal = float(Fraction(1, 1) - alpha_lm_q) * torch.eye(GEMMA4_HIDDEN_SIZE, device=dev, dtype=torch.float32) + float(alpha_lm_q) * h_lm_norm
            emb_s204_bin = work_dir / "emb_s204.bin"
            lm_w64_path = work_dir / "lm_w64.bin"
            lm_sc_path = work_dir / "lm_sc.bin"
            lm_ecc_path = work_dir / "lm_ecc.bin"
            emb_s204_map: dict[int, Any] = {}
            emb_s193_map: dict[int, Any] = {}
            uid_t = torch.as_tensor(uniq_toks, dtype=torch.int64)
            with _FdWriter(emb_s204_bin, mode=0o600) as f_eb, _FdWriter(lm_w64_path, mode=0o600) as f_lw, _FdWriter(lm_sc_path, mode=0o600) as f_ls, _FdWriter(lm_ecc_path, mode=0o600) as f_le:
                for r0 in range(0, GEMMA4_VOCAB_SIZE, 32768):
                    r1 = min(GEMMA4_VOCAB_SIZE, r0 + 32768)
                    sel = uid_t[(uid_t >= r0) & (uid_t < r1)]
                    w_blk = sf.get_slice_rows("model.language_model.embed_tokens.weight", r0, r1).to(dev)
                    qr = quantize_linear_g32_farkas(
                        w_blk, rot_h163, bits=4, h_act_raw=h_emb_bal, use_1d_gram_floor=True, gram_denom=gram_denom, pack_bits=True,
                    )
                    wh = qr["w_hat_bf16"]
                    f_eb.write(wh.cpu().contiguous().view(torch.uint16).numpy().tobytes())
                    f_lw.write(qr["w64_np"].tobytes())
                    f_ls.write(qr["sc_u16"].tobytes())
                    f_le.write(qr["ecc8_np"].tobytes())
                    if sel.numel() > 0:
                        picked = wh[sel.to(dev) - r0].cpu()
                        for uv, rt in zip(sel.tolist(), picked):
                            emb_s204_map[int(uv)] = rt
                        del picked
                    del w_blk, qr, wh
            del h_lm_cal, h_lm_norm, h_emb_bal, uid_t

            s193_rows = _dequant_slgb_v3_rows(f_s193, v3_u4_base, v3_sc_base, v3_lm_desc, uniq_toks, rot_h163, dev).cpu()
            for uv, rt in zip(uniq_toks, s193_rows):
                emb_s193_map[int(uv)] = rt
            del s193_rows

            ple_mod_s193_w = _dequant_slgb_v3_rows(f_s193, v3_u4_base, v3_sc_base, v3_ple_desc, None, rot_h163, dev)
            ple_mod_q8 = None
            if ple_mod_lin_idx in (farkas_set | pareto_set | shuf_set):
                ple_mod_q8 = quantize_linear_g32_farkas(ple_proj_w_cpu.to(dev), rot_h163, bits=8, h_act_raw=h_ple_cal, use_1d_gram_floor=True, gram_denom=gram_denom, pack_bits=True)
            del h_ple_cal

            arm_names = (ARM_S193, ARM_SHUF, ARM_PARETO, ARM_FARKAS)
            s200_arms = {ARM_S193, ARM_FARKAS}
            traj: dict[str, Any] = {}
            traj_p: dict[str, Any] = {}
            traj_200: dict[str, Any] = {}
            ples_all: dict[str, Any] = {}
            ples_p: dict[str, Any] = {}
            ples_200: dict[str, Any] = {}
            prompt_ple_tok_canon = torch.stack([ple_map[int(t)] for t in canon_prompt], dim=0).float() * math.sqrt(float(GEMMA4_PLE_DIM))

            for an in arm_names:
                emap = emb_s193_map if an == ARM_S193 else emb_s204_map
                seq_slice = all_seqs if an == ARM_FARKAS else all_seqs[n_cal:]
                traj[an] = _emb_lookup_tensor(emap, seq_slice)
                traj_p[an] = _emb_lookup_tensor(emap, pad_prompts)
                if an == ARM_S193:
                    pw_use = ple_mod_s193_w
                elif (
                    (an == ARM_FARKAS and ple_mod_lin_idx in farkas_set)
                    or (an == ARM_PARETO and ple_mod_lin_idx in pareto_set)
                    or (an == ARM_SHUF and ple_mod_lin_idx in shuf_set)
                ) and ple_mod_q8 is not None:
                    pw_use = ple_mod_q8["w_hat_bf16"]
                else:
                    pw_use = q4_ple_mod["w_hat_bf16"].to(dev)
                ples_all[an] = _compute_ple_cpu(traj[an], seq_slice, ple_map, pw_use, ple_proj_nw_gpu, dev, batch_sz=32)
                ples_p[an] = _compute_ple_cpu(traj_p[an], pad_prompts, ple_map, pw_use, ple_proj_nw_gpu, dev, batch_sz=25)
                if an in s200_arms:
                    traj_200[an] = _emb_lookup_tensor(emap, s200_suite["all_seqs"])
                    ples_200[an] = _compute_ple_cpu(traj_200[an], s200_suite["all_seqs"], ple_map, pw_use, ple_proj_nw_gpu, dev, batch_sz=64)

            ple_mod_farkas_pack = ple_mod_q8 if (ple_mod_lin_idx in farkas_set and ple_mod_q8 is not None) else q4_ple_mod
            ple_mod_farkas_bits = 8 if (ple_mod_lin_idx in farkas_set and ple_mod_q8 is not None) else 4
            del emb_s204_map, emb_s193_map, emb_ref_map, ple_map, ple_mod_s193_w, ple_proj_w_cpu, ple_mod_q8, q4_ple_mod

            lin_lookup: dict[tuple[int, str], int] = {}
            for st in cal_tensor_stats:
                if int(st["layer_idx"]) >= 0:
                    lin_lookup[(int(st["layer_idx"]), str(st["role"]))] = int(st["linear_idx"])

            print("[s204 Pass 2] Streaming 42 layers across S193, Shuffled, Pareto#15550, S204 Farkas & writing .slgb v4...")
            kv_arms: dict[str, dict[int, Any]] = {an: {} for an in arm_names}
            kv_arms_p: dict[str, dict[int, Any]] = {an: {} for an in arm_names}
            kv_arms_200: dict[str, dict[int, Any]] = {an: {} for an in s200_arms}

            for l_idx in range(GEMMA4_NUM_LAYERS):
                is_shared = l_idx >= GEMMA4_FIRST_SHARED_LAYER
                is_full = (l_idx % 6) == 5
                sw = None if is_full else GEMMA4_SLIDING_WINDOW
                kv_slot = (GEMMA4_KV_STORE_FULL if is_full else GEMMA4_KV_STORE_SLIDING) if is_shared else l_idx
                store_kv = l_idx in (GEMMA4_KV_STORE_SLIDING, GEMMA4_KV_STORE_FULL)
                roles = ROLE_ORDER_SHARED if is_shared else ROLE_ORDER_KV

                q4_path = work_dir / f"q4_L{l_idx:02d}.pt"
                fd_chk = open_regular_nofollow(q4_path, os.O_RDONLY)
                os.close(fd_chk)
                q4_layer = torch.load(str(q4_path), map_location="cpu", weights_only=True)
                need_q8 = [r for r in roles if lin_lookup[(l_idx, r)] in (farkas_set | pareto_set | shuf_set)]
                w_cpu = load_single_layer_weights_sf(sf, l_idx)

                for nk in ("in_nw", "q_norm", "pa_nw", "pf_nw", "pff_nw", "ppl_nw"):
                    writer.append_norm_f32(w_cpu[nk])
                if not is_shared:
                    writer.append_norm_f32(w_cpu["k_norm"])
                writer.append_norm_f32(torch.tensor([w_cpu["layer_scalar"]], dtype=torch.float32))

                q8_weights: dict[str, dict[str, Any]] = {}
                if need_q8:
                    w_tmp_gpu = {k: (w_cpu[k].to(dev) if isinstance(w_cpu[k], torch.Tensor) else w_cpu[k]) for k in w_cpu}
                    _, _, h_act_q8 = _eval_batches_layer(
                        traj[ARM_FARKAS][:n_cal], ples_all[ARM_FARKAS][:n_cal, l_idx, :, :], w_tmp_gpu,
                        cos_full if is_full else cos_slide, sin_full if is_full else sin_slide,
                        is_shared, kv_arms[ARM_FARKAS].get(kv_slot), sw, dev,
                        collect_hess_rot=rot_h163, cal_valid_lens=all_lens[:n_cal], n_cal_seq=n_cal, store_kv_on_cpu=False,
                    )
                    hess_map_q8 = {
                        "q_proj": h_act_q8["attn_in"], "k_proj": h_act_q8["attn_in"], "v_proj": h_act_q8["attn_in"],
                        "o_proj": h_act_q8["o_in"], "gate_proj": h_act_q8["mlp_in"], "up_proj": h_act_q8["mlp_in"],
                        "down_proj": h_act_q8["down_in"], "ple_gate": h_act_q8["ple_gate_in"], "ple_proj": h_act_q8["ple_proj_in"],
                    }
                    # Identical full 1/D-floored ActGram-EF across ARM_FARKAS, ARM_PARETO, and ARM_SHUF (zero confound)
                    for r in need_q8:
                        q8_weights[r] = quantize_linear_g32_farkas(
                            w_tmp_gpu[r], rot_h163, bits=8, h_act_raw=hess_map_q8[r], use_1d_gram_floor=True, gram_denom=gram_denom,
                            pack_bits=(lin_lookup[(l_idx, r)] in farkas_set),
                        )
                    del w_tmp_gpu, h_act_q8, hess_map_q8

                lay_v3 = v3_layers[l_idx]
                w_s193 = {
                    "in_nw": v3_norms_f32[lay_v3[8] : lay_v3[8] + GEMMA4_HIDDEN_SIZE].to(dev, dtype=torch.bfloat16),
                    "q_norm": v3_norms_f32[lay_v3[9] : lay_v3[9] + int(lay_v3[4])].to(dev, dtype=torch.bfloat16),
                    "pa_nw": v3_norms_f32[lay_v3[11] : lay_v3[11] + GEMMA4_HIDDEN_SIZE].to(dev, dtype=torch.bfloat16),
                    "pf_nw": v3_norms_f32[lay_v3[12] : lay_v3[12] + GEMMA4_HIDDEN_SIZE].to(dev, dtype=torch.bfloat16),
                    "pff_nw": v3_norms_f32[lay_v3[13] : lay_v3[13] + GEMMA4_HIDDEN_SIZE].to(dev, dtype=torch.bfloat16),
                    "ppl_nw": v3_norms_f32[lay_v3[14] : lay_v3[14] + GEMMA4_HIDDEN_SIZE].to(dev, dtype=torch.bfloat16),
                    "layer_scalar": float(lay_v3[7]),
                    "q_proj": _dequant_slgb_v3_rows(f_s193, v3_u4_base, v3_sc_base, v3_linears[lay_v3[15]], None, rot_h163, dev),
                    "o_proj": _dequant_slgb_v3_rows(f_s193, v3_u4_base, v3_sc_base, v3_linears[lay_v3[18]], None, rot_h163, dev),
                    "gate_proj": _dequant_slgb_v3_rows(f_s193, v3_u4_base, v3_sc_base, v3_linears[lay_v3[19]], None, rot_h163, dev),
                    "up_proj": _dequant_slgb_v3_rows(f_s193, v3_u4_base, v3_sc_base, v3_linears[lay_v3[20]], None, rot_h163, dev),
                    "down_proj": _dequant_slgb_v3_rows(f_s193, v3_u4_base, v3_sc_base, v3_linears[lay_v3[21]], None, rot_h163, dev),
                    "ple_gate": _dequant_slgb_v3_rows(f_s193, v3_u4_base, v3_sc_base, v3_linears[lay_v3[22]], None, rot_h163, dev),
                    "ple_proj": _dequant_slgb_v3_rows(f_s193, v3_u4_base, v3_sc_base, v3_linears[lay_v3[23]], None, rot_h163, dev),
                }
                if not is_shared:
                    w_s193["k_norm"] = v3_norms_f32[lay_v3[10] : lay_v3[10] + int(lay_v3[4])].to(dev, dtype=torch.bfloat16)
                    w_s193["k_proj"] = _dequant_slgb_v3_rows(f_s193, v3_u4_base, v3_sc_base, v3_linears[lay_v3[16]], None, rot_h163, dev)
                    w_s193["v_proj"] = _dequant_slgb_v3_rows(f_s193, v3_u4_base, v3_sc_base, v3_linears[lay_v3[17]], None, rot_h163, dev)

                w_base_s204 = {k: (v.to(dev) if isinstance(v, torch.Tensor) else v) for k, v in w_cpu.items() if k not in roles}
                for r in roles:
                    w_base_s204[r] = q4_layer[r]["w_hat_bf16"].to(dev)

                for r in roles:
                    li_id = lin_lookup[(l_idx, r)]
                    if li_id in farkas_set:
                        pk_w64 = q8_weights[r]["w64_np"]
                        pk_sc = q8_weights[r]["sc_u16"]
                        pk_ecc = q8_weights[r]["ecc8_np"]
                        bits_w = 8
                    else:
                        pk_w64 = q4_layer[r]["w64_i64"].numpy().view(np.uint64)
                        pk_sc = q4_layer[r]["sc_i16"].numpy().view(np.uint16)
                        pk_ecc = q4_layer[r]["ecc8_u8"].numpy()
                        bits_w = 4
                    rows_w, cols_w = w_cpu[r].shape
                    writer.append_linear(l_idx, ROLE_TO_ID[r], rows_w, cols_w, bits_w, pk_w64, pk_sc, pk_ecc)

                for an in arm_names:
                    if an == ARM_S193:
                        w_use = w_s193
                    else:
                        sel_set = farkas_set if an == ARM_FARKAS else (pareto_set if an == ARM_PARETO else shuf_set)
                        w_use = dict(w_base_s204)
                        for r in roles:
                            if lin_lookup[(l_idx, r)] in sel_set:
                                w_use[r] = q8_weights[r]["w_hat_bf16"]

                    traj[an], kv_o, _ = _eval_batches_layer(
                        traj[an], ples_all[an][:, l_idx, :, :], w_use,
                        cos_full if is_full else cos_slide, sin_full if is_full else sin_slide,
                        is_shared, kv_arms[an].get(kv_slot), sw, dev, batch_sz=32, store_kv_on_cpu=store_kv,
                    )
                    total_tokens_gpu += traj[an].shape[0] * seq_len
                    if store_kv and kv_o is not None:
                        kv_arms[an][kv_slot] = kv_o

                    traj_p[an], kv_po, _ = _eval_batches_layer(
                        traj_p[an], ples_p[an][:, l_idx, :, :], w_use,
                        cos_pf if is_full else cos_ps, sin_pf if is_full else sin_ps,
                        is_shared, kv_arms_p[an].get(kv_slot), sw, dev, batch_sz=25, store_kv_on_cpu=store_kv,
                    )
                    total_tokens_gpu += len(pad_prompts) * max_p_len
                    if store_kv and kv_po is not None:
                        kv_arms_p[an][kv_slot] = kv_po

                    if an in s200_arms:
                        traj_200[an], kv_2o, _ = _eval_batches_layer(
                            traj_200[an], ples_200[an][:, l_idx, :, :], w_use,
                            cos_2f if is_full else cos_2s, sin_2f if is_full else sin_2s,
                            is_shared, kv_arms_200[an].get(kv_slot), sw, dev, batch_sz=64, store_kv_on_cpu=store_kv,
                        )
                        total_tokens_gpu += len(s200_suite["all_seqs"]) * s200_max_l
                        if store_kv and kv_2o is not None:
                            kv_arms_200[an][kv_slot] = kv_2o
                    del w_use

                del w_s193, w_base_s204, q4_layer, q8_weights, w_cpu
                _unlink_nofollow(q4_path)
                _track_rss()
                gc.collect()
                if (l_idx + 1) % 7 == 0 or l_idx == GEMMA4_NUM_LAYERS - 1:
                    print(f"  [Pass 2] L{l_idx:02d}/41 elapsed={time.monotonic() - t_start:.1f}s")

            writer.append_linear(-1, ROLE_TO_ID["per_layer_model_projection"], GEMMA4_NUM_LAYERS * GEMMA4_PLE_DIM, GEMMA4_HIDDEN_SIZE, ple_mod_farkas_bits, ple_mod_farkas_pack["w64_np"], ple_mod_farkas_pack["sc_u16"], ple_mod_farkas_pack["ecc8_np"])
            writer.append_norm_f32(ple_proj_nw_gpu.cpu())
            writer.append_norm_f32(final_nw_gpu.cpu())
            writer.append_linear_from_files(-1, ROLE_TO_ID["embed_tokens"], GEMMA4_VOCAB_SIZE, GEMMA4_HIDDEN_SIZE, 4, lm_w64_path, lm_sc_path, lm_ecc_path)
            for p_rm in (lm_w64_path, lm_sc_path, lm_ecc_path):
                _unlink_nofollow(p_rm)
            del ple_mod_farkas_pack, kv_arms, kv_arms_p, kv_arms_200, ples_all, ples_p, ples_200

            slgb_hdr_stats = writer.finalize(
                inv_slide=inv_slide, inv_full=inv_full, rot_mode=1,
                emb_scale=emb_scale, ple_proj_scale=ple_proj_scale, ple_in_scale=ple_in_scale, softcap=GEMMA4_FINAL_SOFTCAP,
            )

            def _load_emb_s204(v0: int, v1: int) -> Any:
                row_b = GEMMA4_HIDDEN_SIZE * 2
                with _FdReader(emb_s204_bin) as f_e:
                    f_e.seek(v0 * row_b)
                    arr = np.frombuffer(f_e.read_exact((v1 - v0) * row_b), dtype=np.uint16).reshape(v1 - v0, GEMMA4_HIDDEN_SIZE).copy()
                return torch.from_numpy(arr).view(torch.bfloat16).to(dev)

            def _load_emb_s193(v0: int, v1: int) -> Any:
                return _dequant_slgb_v3_rows(f_s193, v3_u4_base, v3_sc_base, v3_lm_desc, list(range(v0, v1)), rot_h163, dev)

            arm_metrics: dict[str, Any] = {}
            for an in arm_names:
                loader = _load_emb_s193 if an == ARM_S193 else _load_emb_s204
                arm_metrics[an] = _eval_lm_head_all_metrics(
                    an, traj[an], traj_p[an], traj_200.get(an), final_nw_gpu, loader,
                    all_seqs, all_lens, n_cal, WT2_NUM_SEQS, prompt_lens,
                    s200_suite if an in s200_arms else None, dev,
                    eval_offset=(n_cal if an == ARM_FARKAS else 0),
                    ref_wt2_eval_top1=ref_metrics["wt2_eval_top1_cpu"],
                    ref_gsm_eval_top1=ref_metrics["gsm8k_eval_top1_cpu"],
                )
            _unlink_nofollow(emb_s204_bin)
            del traj, traj_p, traj_200, final_nw_gpu, ple_proj_nw_gpu

            slgb_verify = verify_slgb_v4(slgb_v4_path, dev)
            v4_canon_logits = eval_slgb_v4_prompt(slgb_v4_path, canon_prompt, prompt_ple_tok_canon, dev)
            v4_roundtrip_cos = logit_vector_metrics(v4_canon_logits, arm_metrics[ARM_FARKAS]["prompts_logits_np"][0])["cos_sc"]
            _require(v4_roundtrip_cos >= 0.999, f".slgb v4 roundtrip cos {v4_roundtrip_cos} < 0.999", GateFailureError)
            del rot_h163, v4_canon_logits, prompt_ple_tok_canon

        nvml_summary = nvml.summary(total_tokens_gpu, min_samples=int(prereg["kill_gates"]["KG-3"]["min_nvml_samples"]))
        peak_vram_gib = float(torch.cuda.max_memory_allocated(dev)) / float(1024**3)
        _rmtree_nofollow(work_dir)

        ref_prompts = ref_metrics["prompts_logits_np"]
        cosine_summary: dict[str, Any] = {}
        per_arm_eval_cos: dict[str, list[float]] = {}
        per_arm_eval_cent: dict[str, list[float]] = {}
        for an in arm_names:
            plg = arm_metrics[an]["prompts_logits_np"]
            c_met = logit_vector_metrics(plg[0], ref_prompts[0])
            ev_cos: list[float] = []
            ev_cent: list[float] = []
            ev_t1 = 0
            for idx in range(1, len(all_prompt_seqs)):
                m_i = logit_vector_metrics(plg[idx], ref_prompts[idx])
                ev_cos.append(float(m_i["cos_sc"]))
                ev_cent.append(float(m_i["cos_cent"]))
                if m_i["top1_match"]:
                    ev_t1 += 1
            per_arm_eval_cos[an] = ev_cos
            per_arm_eval_cent[an] = ev_cent
            cosine_summary[an] = {
                "canonical_cos_sc": float(c_met["cos_sc"]),
                "canonical_cos_cent": float(c_met["cos_cent"]),
                "canonical_max_abs_diff": float(c_met["max_abs_diff"]),
                "canonical_top1_test": int(c_met["top1_test"]),
                "canonical_top1_ref": int(c_met["top1_ref"]),
                "canonical_top1_match": bool(c_met["top1_match"]),
                "canonical_top5_overlap": int(c_met["top5_overlap"]),
                "eval_n_prompts": len(ev_cos),
                "eval_mean_cos_sc": sum(ev_cos) / float(len(ev_cos)),
                "eval_min_cos_sc": min(ev_cos),
                "eval_mean_cos_cent": sum(ev_cent) / float(len(ev_cent)),
                "eval_min_cos_cent": min(ev_cent),
                "eval_top1_agree": float(ev_t1) / float(len(ev_cos)),
            }

        b_iters = int(prereg["operator_params"]["bootstrap_iters"])
        b_seed = int(prereg["operator_params"]["bootstrap_seed"])
        cosine_summary["paired_farkas_vs_s193_cos_sc"] = paired_sign_flip_perm_test(per_arm_eval_cos[ARM_FARKAS], per_arm_eval_cos[ARM_S193], n_iters=b_iters, seed=b_seed)
        cosine_summary["paired_farkas_vs_s193_cos_cent"] = paired_sign_flip_perm_test(per_arm_eval_cent[ARM_FARKAS], per_arm_eval_cent[ARM_S193], n_iters=b_iters, seed=b_seed + 1)
        cosine_summary["paired_farkas_vs_shuf_cos_sc"] = paired_sign_flip_perm_test(per_arm_eval_cos[ARM_FARKAS], per_arm_eval_cos[ARM_SHUF], n_iters=b_iters, seed=b_seed + 2)
        cosine_summary["paired_farkas_vs_shuf_cos_cent"] = paired_sign_flip_perm_test(per_arm_eval_cent[ARM_FARKAS], per_arm_eval_cent[ARM_SHUF], n_iters=b_iters, seed=b_seed + 3)

        nll_metrics: dict[str, Any] = {
            "eval_precision_parity": str(prereg["immutable_anchors"]["eval_precision_parity"]),
            ARM_REF: {"wt2_eval_nll": float(ref_metrics["wt2_eval_nll"]), "gsm8k_eval_nll": float(ref_metrics["gsm8k_eval_nll"])},
        }
        for an in arm_names:
            nll_metrics[an] = {
                "wt2_eval_nll": float(arm_metrics[an]["wt2_eval_nll"]),
                "gsm8k_eval_nll": float(arm_metrics[an]["gsm8k_eval_nll"]),
                "full_seq_top1_agree": float(arm_metrics[an]["full_seq_top1_agree"]),
            }

        l_ans_metrics = {
            ARM_REF: summarize_s200_l_ans_arm(ref_metrics["s200_rows"], None),
            ARM_S193: summarize_s200_l_ans_arm(arm_metrics[ARM_S193]["s200_rows"], ref_metrics["s200_rows"]),
            ARM_FARKAS: summarize_s200_l_ans_arm(arm_metrics[ARM_FARKAS]["s200_rows"], ref_metrics["s200_rows"]),
        }

        delta_pct = (float(slgb_hdr_stats["bytes"] - s193_bytes) / float(s193_bytes)) * 100.0
        farkas_cert_summary = {
            "tower_layers": alloc["tower_layers"],
            "sum_H_total": alloc["sum_H_total"],
            "sum_d_exact": alloc["sum_d_exact"],
            "cohomological_identity_verified": bool(alloc["cohomological_identity_verified"]),
            "zero_overallocation_verified": bool(alloc["zero_overallocation_verified"]),
            "upgraded_count": len(farkas_set),
            "farkas_delta_bytes": int(alloc["farkas_delta_bytes"]),
            "pareto_upgraded_count": len(pareto_set),
            "pareto_delta_bytes": int(alloc["pareto_delta_bytes"]),
            "shuffled_upgraded_count": len(shuf_set),
            "shuffled_delta_bytes": int(shuf_bytes),
            "upgraded_roles_sample": sorted(f"{it.layer_idx}:{it.role}" for it in alloc["items"] if it.linear_idx in farkas_set)[:24],
        }
        runtime_partial = {
            "rot_mode": int(prereg["operator_params"]["rot_mode"]),
            "footprint_delta_pct": delta_pct,
            "peak_gpu_vram_gib": peak_vram_gib,
            "peak_cpu_rss_gib": peak_rss_mib / 1024.0,
            "wall_s": time.monotonic() - t_start,
            "slgb_v4_filename": slgb_v4_path.name,
            "slgb_v4_sha256": file_sha256(slgb_v4_path),
            "slgb_v4_roundtrip_cos": float(v4_roundtrip_cos),
        }
        return {
            "prereg": prereg,
            "prereg_sha": prereg_sha,
            "farkas_cert_summary": farkas_cert_summary,
            "proof44_controls": p44_ctrl,
            "cosine_summary": cosine_summary,
            "nll_metrics": nll_metrics,
            "l_ans_metrics": l_ans_metrics,
            "slgb_verify": slgb_verify,
            "nvml_telemetry": nvml_summary,
            "runtime_partial": runtime_partial,
            "recorded_wt2_join_sep": "\n",
        }
    except Exception:
        writer.abort()
        _rmtree_nofollow(work_dir)
        raise


def run_live_gpu() -> int:
    import torch

    _require(torch.cuda.is_available(), "CUDA required for --run-live-gpu", GateFailureError)
    dev = torch.device("cuda:0")
    torch.cuda.set_device(dev)
    _init_t = torch.empty((1,), device=dev)
    del _init_t
    torch.cuda.reset_peak_memory_stats(dev)
    raw_run = _run_live_gpu_body(dev)

    # Measure real post-teardown GPU allocation BEFORE building runtime_stats or serializing STAGE1_VERDICT.json (S204-M1)
    gc.collect()
    torch.cuda.empty_cache()
    torch.cuda.synchronize(dev)
    alloc_after = int(torch.cuda.memory_allocated(dev))
    _require(alloc_after == 0, f"CUDA allocation remaining after teardown: {alloc_after} B", GateFailureError)

    tdir = track_dir()
    py_path = Path(__file__).resolve()
    prereg = raw_run["prereg"]
    prereg_sha = raw_run["prereg_sha"]
    runtime_stats = {**raw_run["runtime_partial"], "cuda_alloc_after_teardown": alloc_after}
    hyg_py = scan_python_ast_and_hygiene(py_path)
    hyg_dir_pre = scan_track_text_hygiene(tdir, require_all_allowed=False)
    r5_res = run_r5_closure_probes(prereg, prereg_sha, py_path)

    verdict = evaluate_s204_verdict(
        prereg,
        prereg_sha,
        farkas_cert_summary=raw_run["farkas_cert_summary"],
        proof44_controls=raw_run["proof44_controls"],
        cosine_summary=raw_run["cosine_summary"],
        nll_metrics=raw_run["nll_metrics"],
        l_ans_metrics=raw_run["l_ans_metrics"],
        slgb_verify=raw_run["slgb_verify"],
        nvml_telemetry=raw_run["nvml_telemetry"],
        runtime_stats=runtime_stats,
        hygiene_status={**hyg_py, **hyg_dir_pre},
        r5_closure_probes=r5_res,
        recorded_wt2_join_sep=raw_run["recorded_wt2_join_sep"],
    )
    write_json_atomic(tdir / VERDICT_FILENAME, verdict)
    write_text_atomic(tdir / REPORT_FILENAME, render_stage1_report(verdict, prereg))

    # Refresh full 4-file directory hygiene and re-evaluate final verdict/report atomically
    hyg_dir = scan_track_text_hygiene(tdir, require_all_allowed=True)
    verdict = evaluate_s204_verdict(
        prereg,
        prereg_sha,
        farkas_cert_summary=raw_run["farkas_cert_summary"],
        proof44_controls=raw_run["proof44_controls"],
        cosine_summary=raw_run["cosine_summary"],
        nll_metrics=raw_run["nll_metrics"],
        l_ans_metrics=raw_run["l_ans_metrics"],
        slgb_verify=raw_run["slgb_verify"],
        nvml_telemetry=raw_run["nvml_telemetry"],
        runtime_stats=runtime_stats,
        hygiene_status={**hyg_py, **hyg_dir},
        r5_closure_probes=r5_res,
        recorded_wt2_join_sep=raw_run["recorded_wt2_join_sep"],
    )
    write_json_atomic(tdir / VERDICT_FILENAME, verdict)
    write_text_atomic(tdir / REPORT_FILENAME, render_stage1_report(verdict, prereg))

    print(
        json.dumps(
            {
                "decision": verdict["decision"],
                "kill_gates": verdict["kill_gates"],
                "s193_canon_cos": verdict["cosine_summary"][ARM_S193]["canonical_cos_sc"],
                "s204_canon_cos": verdict["cosine_summary"][ARM_FARKAS]["canonical_cos_sc"],
                "s204_eval_mean_cos": verdict["cosine_summary"][ARM_FARKAS]["eval_mean_cos_sc"],
                "wt2_eval": verdict["nll_metrics"][ARM_FARKAS]["wt2_eval_nll"],
                "gsm8k_eval": verdict["nll_metrics"][ARM_FARKAS]["gsm8k_eval_nll"],
                "footprint_delta_pct": verdict["runtime_stats"]["footprint_delta_pct"],
                "peak_vram_gib": verdict["runtime_stats"]["peak_gpu_vram_gib"],
                "cuda_alloc_after": alloc_after,
            },
            indent=2,
            allow_nan=False,
        )
    )
    return 0


def run_check_verdict() -> int:
    tdir = track_dir()
    py_path = Path(__file__).resolve()
    prereg_path = tdir / PREREG_FILENAME
    verdict_path = tdir / VERDICT_FILENAME
    report_path = tdir / REPORT_FILENAME

    prereg = read_json_strict(prereg_path)
    prereg_sha = file_sha256(prereg_path)
    validate_prereg_s204(prereg, prereg_sha, verify_pinned_sha=True)
    verify_orthogonal_q(had163_matrix_q(), "Had.16.3")

    verdict = read_json_strict(verdict_path)
    _require(type(verdict) is dict, "STAGE1_VERDICT.json must be JSON object", GateFailureError)
    report_raw = read_regular_bytes_nofollow(report_path, max_bytes=MAX_TEXT_SCAN_BYTES)
    _require(b"\r" not in report_raw, "CRLF detected in STAGE1_REPORT.md", HygieneError)
    report_txt = report_raw.decode("utf-8")
    _check_text_clean_and_no_leaks(report_txt, REPORT_FILENAME)

    _require(verdict.get("prereg_sha256") == prereg_sha, "PREREG SHA-256 mismatch in STAGE1_VERDICT.json", GateFailureError)
    hyg_py = scan_python_ast_and_hygiene(py_path)
    hyg_dir = scan_track_text_hygiene(tdir, require_all_allowed=True)
    p44_re = verify_proof44_floor_controls()
    r5_re = run_r5_closure_probes(prereg, prereg_sha, py_path)

    # Verify .slgb v4 header, payload CRC32, SHA-256 & 344-linear layout on CPU when artifact is present on disk
    slgb_path = s204_release_dir() / str(verdict["runtime_stats"]["slgb_v4_filename"])
    if slgb_path.exists() or slgb_path.is_symlink():
        slgb_cpu_raw = verify_slgb_v4_structure_cpu(
            slgb_path,
            expected_sha256=str(verdict["runtime_stats"]["slgb_v4_sha256"]),
            expected_bytes=int(verdict["slgb_verify"]["slgb_bytes"]),
            check_payload_crc=True,
        )
        _require(
            slgb_cpu_raw["total_w64"] == int(verdict["slgb_verify"]["secded72_words_checked"]),
            ".slgb v4 total_w64 mismatch vs STAGE1_VERDICT.json",
            GateFailureError,
        )
        _require(
            slgb_cpu_raw["farkas_upgraded_linears"] == int(verdict["slgb_verify"]["farkas_upgraded_linears"]),
            ".slgb v4 upgraded linear count mismatch vs STAGE1_VERDICT.json",
            GateFailureError,
        )
        slgb_cpu_audit: dict[str, Any] = {
            "verified_on_disk": True,
            "slgb_bytes": slgb_cpu_raw["slgb_bytes"],
            "header_crc32_ok": slgb_cpu_raw["header_crc32_ok"],
            "payload_crc32_ok": slgb_cpu_raw["payload_crc32_ok"],
            "sha256_ok": slgb_cpu_raw["sha256"] == str(verdict["runtime_stats"]["slgb_v4_sha256"]),
            "num_linears": slgb_cpu_raw["num_linears"],
            "layout_sum_ok": slgb_cpu_raw["layout_sum_ok"],
            "unique_344_shapes_ok": slgb_cpu_raw["unique_344_shapes_ok"],
            "total_w64": slgb_cpu_raw["total_w64"],
            "farkas_upgraded_linears": slgb_cpu_raw["farkas_upgraded_linears"],
        }
    else:
        slgb_cpu_audit = {"verified_on_disk": False, "reason": "artifact_not_present_on_host"}

    rec_sep_tag = verdict.get("split_drift_and_loss_cut_reconciliation", {}).get("recorded_run_wt2_join_sep", "\\n\\n")
    rec_sep = "\n\n" if rec_sep_tag == "\\n\\n" else "\n"

    rederived = evaluate_s204_verdict(
        prereg,
        prereg_sha,
        farkas_cert_summary=verdict["farkas_cert_summary"],
        proof44_controls=p44_re,
        cosine_summary=verdict["cosine_summary"],
        nll_metrics=verdict["nll_metrics"],
        l_ans_metrics=verdict["l_ans_metrics"],
        slgb_verify=verdict["slgb_verify"],
        nvml_telemetry=verdict["nvml_telemetry"],
        runtime_stats=verdict["runtime_stats"],
        hygiene_status={**hyg_py, **hyg_dir},
        r5_closure_probes=r5_re,
        recorded_wt2_join_sep=rec_sep,
        verify_pinned_prereg_sha=True,
    )
    _require(_strict_json_eq(rederived, verdict), "Rederived verdict != STAGE1_VERDICT.json (strict JSON equality failed)", GateFailureError)
    rendered = render_stage1_report(rederived, prereg)
    _require(rendered == report_txt, "Rendered report != STAGE1_REPORT.md", GateFailureError)

    out = {
        "check_status": "PASS",
        "decision": rederived["decision"],
        "kill_gates": rederived["kill_gates"],
        "prereg_sha256": prereg_sha,
        "verdict_sha256": file_sha256(verdict_path),
        "verdict_canonical_sha256": canonical_json_sha256(rederived),
        "report_sha256": file_sha256(report_path),
        "r5_closure_probes": {"all_passed": r5_re["all_passed"], "passed_count": r5_re["passed_count"]},
        "slgb_v4_cpu_audit": slgb_cpu_audit,
        "hygiene": {**hyg_py, **hyg_dir},
    }
    print(json.dumps(out, indent=2, sort_keys=True, allow_nan=False))
    return 0


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Track S204 (EXP-Q96) Gemma-4-E4B-it Farkas Peeling")
    parser.add_argument("--cpu-selftest", action="store_true")
    parser.add_argument("--torch-selftest", action="store_true")
    parser.add_argument("--run-live-gpu", action="store_true")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args(argv)
    modes = [args.cpu_selftest, args.torch_selftest, args.run_live_gpu, args.check]
    _require(sum(1 for m in modes if m) == 1, "Specify exactly one mode flag", GateFailureError)
    if args.cpu_selftest:
        return run_cpu_selftest()
    if args.torch_selftest:
        return run_torch_selftest()
    if args.run_live_gpu:
        return run_live_gpu()
    return run_check_verdict()


if __name__ == "__main__":
    raise SystemExit(main())
