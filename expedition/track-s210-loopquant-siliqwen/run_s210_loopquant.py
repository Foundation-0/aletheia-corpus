#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Track S210 (EXP-Q105a): LoopQuant + xllm-loop Curing the S206 Quantized-Loop Wall.

Tests whether LoopQuant (CLDC cross-loop diagonal canonicalization + joint k=1,2
Hessian GPTQ in exact U1_G32 4-bit Had.16.3 group-32 format + per-step LCTC
gain/bias/low-rank transport) and xllm-loop (signal-whitened k=1 error-subspace
damping + Gram-Schmidt prelude orthoinj) cure SiliQwen 2.0's K=2 damped Euler
accuracy collapse on held-out N_eval=1,164 (ARC-Easy + ARC-Challenge + S200 MCQ)
and WikiText-2 without K=1 or WT2 PPL regression, benchmarked against parameter-
and compute-matched R5 adversarial nulls (shuffled-Hessian, random-ortho, combined).

MANDATORY K-06 LIVE GPU WRAPPER:
  time env HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 \
    PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True \
    python3 -I -B \
    "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" \
    --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900 -- \
    "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B \
    "$HOME/Projects/expedition/track-s210-loopquant-siliqwen/run_s210_loopquant.py" \
    --run-live-gpu
"""

from __future__ import annotations

import argparse
import ast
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
import stat
import struct
import sys
import threading
import time
from typing import Any, Sequence
import zlib

TRACK_NAME = "S210"
EXPERIMENT_ID = "EXP-Q105a"
PREREG_FILENAME = "PREREGISTRATION.md"
VERDICT_FILENAME = "STAGE1_VERDICT.json"
REPORT_FILENAME = "STAGE1_REPORT.md"
OUTCOMES_FILENAME = "paired_outcomes.json"
PINNED_PREREG_SHA256 = "b6c74f07e9f9448566c9dfd331e10fe4b79c2a8dac304b257d77109d05a7a037"

MODEL_KEY = "models--Qwen--Qwen2.5-1.5B-Instruct"
MODEL_SNAPSHOT_SHA = "989aa7980e4cf806f80c7fef2b1adb7bc71aa306"
ARC_DATASET_KEY = "datasets--allenai--ai2_arc"
ARC_DATASET_REV = "210d026faf9955653af8916fad021475a3f00453"
WT2_DATASET_KEY = "datasets--Salesforce--wikitext"
WT2_DATASET_REV = "b08601e04326c79dfdd32d625aee71d232d685c3"
SLQW_FILENAME = "siliqwen_2.0_u1_mxfp8.slqw"

SLQW_MAGIC = 0x534C5157
SLQW_VERSION_V2 = 2
SLQW_FMT_U1_G32 = 1
SLQW_FMT_MXFP8_G32 = 2

QWEN2_BOS_TOKEN_ID = 151643
QWEN2_PAD_TOKEN_ID = 151643
QWEN2_EOS_TOKEN_ID = 151645
QWEN2_VOCAB_SIZE = 151936
QWEN2_HIDDEN_SIZE = 1536
QWEN2_INTERM_SIZE = 8960
QWEN2_NUM_LAYERS = 28
QWEN2_NUM_ATTN_HEADS = 12
QWEN2_NUM_KV_HEADS = 2
QWEN2_HEAD_DIM = 128
QWEN2_Q_DIM = 1536
QWEN2_KV_DIM = 256
QWEN2_RMS_NORM_EPS = 1e-6
QWEN2_ROPE_THETA = 1000000.0
QWEN2_LAYER_LINEARS = 196
QWEN2_TOTAL_LINEARS = 197
QWEN2_TOTAL_PARAMS = 1_543_714_304

HAD163_ROW_NEG_MASKS = (
    0x0000, 0xAAAA, 0xCCCC, 0x6666, 0xF0F0, 0x5A5A, 0x3C3C, 0x9696,
    0xFF00, 0x17E8, 0x8B74, 0x639C, 0x2DD2, 0xC53A, 0x59A6, 0xB14E,
)

NVML_DISCLAIMER = (
    "Energy readings are not guaranteed to be consistent due to uncontrollable variables "
    "(thermal state, ambient temperature, fan curve, and dynamic power limits)."
)

MAX_JSON_BYTES = 32 * 1024 * 1024
MAX_SAFETENSORS_HDR_BYTES = 16 * 1024 * 1024
OPTION_LETTERS = ("A", "B", "C", "D")
OPTION_LETTERS_LOWER = ("a", "b", "c", "d")
LINEAR_NAMES = ("q_proj", "k_proj", "v_proj", "o_proj", "gate_proj", "up_proj", "down_proj")

TREATMENTS_ORDER = ("slqw_loopquant", "slqw_xllm_loop", "slqw_loopquant_xllm")
ALL_SLQW_ARMS = (
    "slqw_base_k1",
    "slqw_base_k2",
    "slqw_loopquant_k1",
    "slqw_loopquant_k2",
    "slqw_xllm_loop_k2",
    "slqw_loopquant_xllm_k2",
    "null_shuffled_hessian_k1",
    "null_shuffled_hessian_k2",
    "null_random_ortho_k2",
    "null_combined_k2",
)


class GateFailureError(RuntimeError):
    """Raised when a preregistered contract, check, or gate fails."""


class HygieneError(RuntimeError):
    """Raised when file, AST, path, or serialization hygiene fails."""


class BosContractError(ValueError):
    """Raised when explicit BOS token enforcement fails."""


def _require(cond: bool, message: str, exc_cls: type[Exception] = GateFailureError) -> None:
    if not cond:
        raise exc_cls(message)


def _is_strict_int(val: Any) -> bool:
    return type(val) is int


def _require_finite(val: float, label: str) -> float:
    if type(val) is bool or not isinstance(val, (int, float)):
        raise GateFailureError(f"Non-numeric value for {label}: {type(val).__name__}")
    fval = float(val)
    if not math.isfinite(fval):
        raise GateFailureError(f"Non-finite value for {label}: {val!r}")
    return fval


def _strict_json_eq(a: Any, b: Any) -> bool:
    """Strict structural JSON equality requiring matching Python types (True != 1)."""
    if type(a) is not type(b):
        return False
    if isinstance(a, dict):
        if set(a.keys()) != set(b.keys()):
            return False
        return all(_strict_json_eq(a[k], b[k]) for k in a)
    if isinstance(a, list):
        if len(a) != len(b):
            return False
        return all(_strict_json_eq(x, y) for x, y in zip(a, b))
    if isinstance(a, float):
        if not (math.isfinite(a) and math.isfinite(b)):
            return False
        return a == b
    return a == b


def _track_dir() -> Path:
    return Path(__file__).resolve().parent


def _hf_hub_root() -> Path:
    return Path.home() / ".cache" / "huggingface" / "hub"


def _model_snapshot_dir() -> Path:
    return _hf_hub_root() / MODEL_KEY / "snapshots" / MODEL_SNAPSHOT_SHA


def _arc_snapshot_dir() -> Path:
    return _hf_hub_root() / ARC_DATASET_KEY / "snapshots" / ARC_DATASET_REV


def _wt2_snapshot_dir() -> Path:
    return _hf_hub_root() / WT2_DATASET_KEY / "snapshots" / WT2_DATASET_REV


def _siliqwen2_slqw_path() -> Path:
    return Path.home() / "hf-releases" / "SiliQwen-2.0" / SLQW_FILENAME


def _sha256_bytes(raw: bytes) -> str:
    return hashlib.sha256(raw).hexdigest()


def _open_dir_nofollow(dir_path: Path) -> int:
    flags = os.O_RDONLY | os.O_DIRECTORY
    if hasattr(os, "O_NOFOLLOW"):
        flags |= os.O_NOFOLLOW
    if hasattr(os, "O_CLOEXEC"):
        flags |= os.O_CLOEXEC
    fd = os.open(str(dir_path), flags)
    try:
        st = os.fstat(fd)
        _require(stat.S_ISDIR(st.st_mode), f"Not a directory: {dir_path}", HygieneError)
        return fd
    except Exception:
        os.close(fd)
        raise


def _open_regular_nofollow(path: Path, flags: int) -> int:
    parent_fd = _open_dir_nofollow(path.parent)
    try:
        oflags = flags
        if hasattr(os, "O_NOFOLLOW"):
            oflags |= os.O_NOFOLLOW
        if hasattr(os, "O_CLOEXEC"):
            oflags |= os.O_CLOEXEC
        fd = os.open(path.name, oflags, dir_fd=parent_fd)
    finally:
        os.close(parent_fd)
    try:
        st = os.fstat(fd)
        _require(stat.S_ISREG(st.st_mode), f"Not a regular file: {path}", HygieneError)
        return fd
    except Exception:
        os.close(fd)
        raise


def _read_regular_bytes_nofollow(path: Path, *, max_bytes: int = MAX_JSON_BYTES) -> bytes:
    fd = _open_regular_nofollow(path, os.O_RDONLY)
    try:
        chunks: list[bytes] = []
        total = 0
        while True:
            chunk = os.read(fd, min(1 << 20, max_bytes - total + 1))
            if not chunk:
                break
            total += len(chunk)
            _require(total <= max_bytes, f"File exceeds max_bytes={max_bytes}: {path.name}", HygieneError)
            chunks.append(chunk)
        return b"".join(chunks)
    finally:
        os.close(fd)


def _file_sha256(path: Path) -> str:
    fd = _open_regular_nofollow(path, os.O_RDONLY)
    try:
        h = hashlib.sha256()
        while True:
            chunk = os.read(fd, 4 << 20)
            if not chunk:
                break
            h.update(chunk)
        return h.hexdigest()
    finally:
        os.close(fd)


def _resolve_hf_blob_regular(path: Path) -> Path:
    resolved = path.resolve(strict=True)
    _require(resolved.is_file() and not resolved.is_symlink(), f"Invalid resolved blob: {path.name}", HygieneError)
    return resolved


def parse_json_bytes_strict(raw: bytes, label: str) -> Any:
    def _reject_const(tok: str) -> Any:
        raise GateFailureError(f"Invalid JSON constant {tok!r} in {label}")

    def _reject_dup_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        out: dict[str, Any] = {}
        for k, v in pairs:
            if k in out:
                raise GateFailureError(f"Duplicate JSON key {k!r} in {label}")
            out[k] = v
        return out

    return json.loads(
        raw.decode("utf-8"),
        parse_constant=_reject_const,
        object_pairs_hook=_reject_dup_keys,
    )


def read_json_strict(path: Path) -> Any:
    return parse_json_bytes_strict(_read_regular_bytes_nofollow(path), path.name)


def load_prereg_from_markdown(md_path: Path) -> tuple[dict[str, Any], str]:
    raw = _read_regular_bytes_nofollow(md_path)
    _require(b"\r" not in raw, f"CR byte detected in {md_path.name}", HygieneError)
    sha = _sha256_bytes(raw)
    text = raw.decode("utf-8")
    blocks = re.findall(r"```json\n(.*?)\n```", text, flags=re.S)
    _require(len(blocks) == 1, f"Expected exactly 1 fenced json block in {md_path.name}, found {len(blocks)}")
    obj = parse_json_bytes_strict(blocks[0].encode("utf-8"), md_path.name)
    _require(isinstance(obj, dict), "PREREGISTRATION JSON root must be an object")
    return obj, sha


def canonical_json_bytes(obj: Any) -> bytes:
    txt = json.dumps(obj, indent=2, sort_keys=True, allow_nan=False) + "\n"
    raw = txt.encode("utf-8")
    _require(b"\r" not in raw, "CR byte in canonical JSON output", HygieneError)
    return raw


def compact_json_bytes(obj: Any) -> bytes:
    txt = json.dumps(obj, separators=(",", ":"), sort_keys=True, allow_nan=False) + "\n"
    raw = txt.encode("utf-8")
    _require(b"\r" not in raw, "CR byte in compact JSON output", HygieneError)
    return raw


def atomic_write_bytes(path: Path, payload: bytes) -> None:
    _require(b"\r" not in payload, f"Refusing CRLF write to {path.name}", HygieneError)
    parent_fd = _open_dir_nofollow(path.parent)
    tmp_name = f".{path.name}.tmp.{os.getpid()}.{time.monotonic_ns()}"
    tmp_fd = -1
    try:
        oflags = os.O_WRONLY | os.O_CREAT | os.O_EXCL
        if hasattr(os, "O_NOFOLLOW"):
            oflags |= os.O_NOFOLLOW
        if hasattr(os, "O_CLOEXEC"):
            oflags |= os.O_CLOEXEC
        tmp_fd = os.open(tmp_name, oflags, 0o644, dir_fd=parent_fd)
        mv = memoryview(payload)
        written = 0
        while written < len(payload):
            n = os.write(tmp_fd, mv[written:])
            _require(n > 0, f"Short write to {tmp_name}")
            written += n
        os.fsync(tmp_fd)
        os.close(tmp_fd)
        tmp_fd = -1
        os.replace(tmp_name, path.name, src_dir_fd=parent_fd, dst_dir_fd=parent_fd)
        os.fsync(parent_fd)
    except Exception:
        if tmp_fd >= 0:
            os.close(tmp_fd)
        try:
            os.unlink(tmp_name, dir_fd=parent_fd)
        except OSError:
            pass
        raise
    finally:
        os.close(parent_fd)


def write_json_atomic(path: Path, obj: Any) -> None:
    atomic_write_bytes(path, canonical_json_bytes(obj))


def write_text_atomic(path: Path, text: str) -> None:
    atomic_write_bytes(path, text.encode("utf-8"))


def _leak_needles() -> tuple[str, ...]:
    user_name = Path.home().name
    return (
        "/ho" + "me/" + user_name,
        "/Us" + "ers/" + user_name,
    )


def _backprop_needles() -> tuple[str, ...]:
    return ("back" + "ward(", "auto" + "grad.grad(")


def scan_python_ast_and_hygiene(py_path: Path) -> dict[str, Any]:
    raw = _read_regular_bytes_nofollow(py_path)
    _require(b"\r" not in raw, f"CR byte detected in {py_path.name}", HygieneError)
    text = raw.decode("utf-8")
    for needle in _leak_needles():
        _require(needle not in text, f"Home path leak in {py_path.name}", HygieneError)
    for bneedle in _backprop_needles():
        _require(bneedle not in text, f"Forbidden backprop call literal in {py_path.name}", HygieneError)

    tree = ast.parse(text, filename=py_path.name)
    bare_asserts = 0
    bad_calls = 0
    dup_defs: list[str] = []

    def _check_scope(stmts: Sequence[ast.stmt], scope_prefix: str) -> None:
        seen: set[str] = set()
        for st in stmts:
            if isinstance(st, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                if st.name in seen:
                    dup_defs.append(f"{scope_prefix}{st.name}")
                seen.add(st.name)
                _check_scope(st.body, f"{scope_prefix}{st.name}.")

    _check_scope(tree.body, "")

    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            bare_asserts += 1
        elif isinstance(node, ast.Call):
            fn = node.func
            if isinstance(fn, ast.Attribute) and fn.attr in ("back" + "ward", "grad"):
                bad_calls += 1
    _require(bare_asserts == 0, f"Bare assert detected in {py_path.name}: {bare_asserts}", HygieneError)
    _require(bad_calls == 0, f"Backprop AST call detected in {py_path.name}: {bad_calls}", HygieneError)
    _require(not dup_defs, f"AST_DUP_DEF detected in {py_path.name}: {dup_defs}", HygieneError)
    return {
        "py_ast_clean": True,
        "ast_dup_def_count": 0,
        "zero_bare_asserts": True,
        "zero_backprop_calls": True,
        "zero_home_leaks_py": True,
        "zero_crlf_py": True,
    }


def scan_track_text_hygiene(tdir: Path) -> dict[str, Any]:
    weight_exts = {".slgb", ".slqw", ".safetensors", ".bin", ".pt", ".pth", ".gguf", ".slqi"}
    text_exts = {".py", ".json", ".md", ".sh"}
    needles = _leak_needles()
    for p in sorted(tdir.iterdir()):
        if p.name == "__pycache__" or p.name.endswith(".pyc"):
            raise HygieneError(f"Forbidden pycache artifact in track dir: {p.name}")
        _require(not p.is_symlink(), f"Symlink forbidden in track dir: {p.name}", HygieneError)
        if p.is_file():
            _require(p.suffix not in weight_exts, f"Weight binary forbidden in track dir: {p.name}", HygieneError)
            if p.suffix in text_exts:
                raw = _read_regular_bytes_nofollow(p)
                _require(b"\r" not in raw, f"CR byte found in {p.name}", HygieneError)
                txt = raw.decode("utf-8")
                for needle in needles:
                    _require(needle not in txt, f"Home path leak found in {p.name}", HygieneError)
    return {
        "zero_home_leaks_dir": True,
        "zero_crlf_dir": True,
        "zero_weight_files_in_track": True,
        "zero_pycache": True,
    }


# ---------------------------------------------------------------------------
# SafeTensors Reader, Sloane Had.16.3 Exact Algebra, & .slqw v2 Exact Dequant
# ---------------------------------------------------------------------------

class SafeTensorsPreReader:
    """Zero-load pread safetensors reader resolving HF snapshot->blob safely."""

    def __init__(self, sf_path: Path) -> None:
        self.path = _resolve_hf_blob_regular(sf_path)
        self.fd = _open_regular_nofollow(self.path, os.O_RDONLY)
        try:
            hdr_len_b = os.pread(self.fd, 8, 0)
            _require(len(hdr_len_b) == 8, "Truncated safetensors header length", GateFailureError)
            self.hlen = int(struct.unpack("<Q", hdr_len_b)[0])
            _require(0 < self.hlen <= MAX_SAFETENSORS_HDR_BYTES, "Invalid safetensors header size", GateFailureError)
            self.hbytes = os.pread(self.fd, self.hlen, 8)
            _require(len(self.hbytes) == self.hlen, "Truncated safetensors header JSON", GateFailureError)
            self.header = parse_json_bytes_strict(self.hbytes, "safetensors_header")
            self.data_base = 8 + self.hlen
            self.file_bytes = int(os.fstat(self.fd).st_size)
            self.header_sha256 = _sha256_bytes(self.hbytes)
        except Exception:
            os.close(self.fd)
            self.fd = -1
            raise

    def __enter__(self) -> "SafeTensorsPreReader":
        return self

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        if self.fd >= 0:
            os.close(self.fd)
            self.fd = -1

    def get_tensor(self, name: str) -> Any:
        import numpy as np
        import torch

        meta = self.header[name]
        _require(meta.get("dtype") == "BF16", f"Expected BF16 tensor for {name}, got {meta.get('dtype')}")
        off0, off1 = int(meta["data_offsets"][0]), int(meta["data_offsets"][1])
        nbytes = off1 - off0
        _require(nbytes > 0 and self.data_base + off1 <= self.file_bytes, f"Invalid offsets for {name}")
        raw = bytearray(nbytes)
        mv = memoryview(raw)
        got = 0
        while got < nbytes:
            chunk = os.pread(self.fd, min(nbytes - got, 16 << 20), self.data_base + off0 + got)
            _require(bool(chunk), f"Short pread on {name}")
            mv[got : got + len(chunk)] = chunk
            got += len(chunk)
        arr = np.frombuffer(raw, dtype=np.uint16).reshape(tuple(meta["shape"]))
        return torch.from_numpy(arr.copy()).view(torch.bfloat16)


def had163_matrix_q() -> list[list[Fraction]]:
    scale = Fraction(1, 4)
    return [[(-scale if ((HAD163_ROW_NEG_MASKS[r] >> c) & 1) else scale) for c in range(16)] for r in range(16)]


def _rot_matrix_torch(device: Any, dtype: Any) -> Any:
    import torch

    f_mat = [[float(x) for x in row] for row in had163_matrix_q()]
    return torch.tensor(f_mat, device=device, dtype=dtype)


def rotate_last_dim(x: Any, rot_mat: Any) -> Any:
    """Forward Sloane Had.16.3 rotation: x_rot = x @ R^T blockwise (block=16)."""
    orig_shape = x.shape
    k = int(orig_shape[-1])
    _require(k % 16 == 0, f"Dimension {k} must be multiple of 16")
    return (x.reshape(-1, k // 16, 16) @ rot_mat.T).reshape(orig_shape)


def unrotate_last_dim(x_rot: Any, rot_mat: Any) -> Any:
    """Inverse Sloane Had.16.3 rotation: x = x_rot @ R blockwise (block=16)."""
    orig_shape = x_rot.shape
    k = int(orig_shape[-1])
    _require(k % 16 == 0, f"Dimension {k} must be multiple of 16")
    return (x_rot.reshape(-1, k // 16, 16) @ rot_mat).reshape(orig_shape)


def rotate_symmetric_hessian(h_mat: Any, rot_mat: Any) -> Any:
    """Transform symmetric Hessian H -> R_blk H R_blk^T where (x @ R^T) gives R_blk x."""
    k = int(h_mat.shape[0])
    _require(h_mat.shape == (k, k) and k % 16 == 0, f"Bad Hessian shape: {tuple(h_mat.shape)}")
    # Right-multiply columns by R^T (rows of H_rot = H @ R_blk^T)
    tmp = (h_mat.reshape(k, k // 16, 16) @ rot_mat.T).reshape(k, k)
    # Left-multiply rows by R_blk (= (tmp^T @ R_blk^T)^T)
    out = (tmp.T.reshape(k, k // 16, 16) @ rot_mat.T).reshape(k, k).T.contiguous()
    return 0.5 * (out + out.T)


def _compute_slqw_header_crc32(hdr_bytes: bytes) -> int:
    _require(len(hdr_bytes) == 128, "SLQW header must be 128 bytes")
    return zlib.crc32(hdr_bytes[104:128], zlib.crc32(hdr_bytes[:100], 0)) & 0xFFFFFFFF


def inspect_slqw_v2_header(slqw_path: Path, *, verify_payload_crc: bool = False) -> dict[str, Any]:
    fd = _open_regular_nofollow(slqw_path, os.O_RDONLY)
    try:
        st_size = int(os.fstat(fd).st_size)
        _require(st_size >= 128, "Truncated .slqw file")
        hdr_bytes = os.pread(fd, 128, 0)
        _require(len(hdr_bytes) == 128, "Short .slqw header read")
        hdr = struct.unpack("<12I4Q2f10I", hdr_bytes)
        (
            magic, version, num_layers, hidden_size, interm_size, vocab_size,
            num_attn_heads, num_kv_heads, head_dim, num_linears, rot_mode, flags,
            total_u4, total_mx, total_nb, total_payload_bytes,
            _rms_eps, _rope_theta, _iris_step, _iris_full,
            payload_crc, hdr_crc,
        ) = hdr[:22]
        _require(magic == SLQW_MAGIC and version == SLQW_VERSION_V2, f"Bad SLQW magic/version: 0x{magic:08x}/{version}")
        _require(
            num_layers == QWEN2_NUM_LAYERS
            and hidden_size == QWEN2_HIDDEN_SIZE
            and interm_size == QWEN2_INTERM_SIZE
            and vocab_size == QWEN2_VOCAB_SIZE
            and num_attn_heads == QWEN2_NUM_ATTN_HEADS
            and num_kv_heads == QWEN2_NUM_KV_HEADS
            and head_dim == QWEN2_HEAD_DIM
            and num_linears == QWEN2_TOTAL_LINEARS,
            "SLQW geometry mismatch",
        )
        _require(rot_mode == 1 and flags == 1, f"Expected rot_mode=1/flags=1, got {rot_mode}/{flags}")
        calc_hdr_crc = _compute_slqw_header_crc32(hdr_bytes)
        _require(hdr_crc == calc_hdr_crc, f"SLQW header CRC mismatch: 0x{hdr_crc:08x} != 0x{calc_hdr_crc:08x}")

        meta_bytes = QWEN2_TOTAL_LINEARS * 32 + QWEN2_NUM_LAYERS * 88 + (QWEN2_HEAD_DIM // 2) * 4 + total_nb * 4
        expected_payload = meta_bytes + total_u4 * 18 + total_mx * 33
        _require(total_payload_bytes == expected_payload, f"SLQW payload mismatch: {total_payload_bytes} != {expected_payload}")
        _require(st_size == 128 + expected_payload, f"SLQW byte size mismatch: {st_size} != {128 + expected_payload}")

        info: dict[str, Any] = {
            "bytes": st_size,
            "rot_mode": int(rot_mode),
            "total_u4_groups": int(total_u4),
            "total_mxfp8_groups": int(total_mx),
            "total_nb_f32": int(total_nb),
            "header_crc32": f"0x{hdr_crc:08x}",
            "payload_crc32": f"0x{payload_crc:08x}",
        }
        if verify_payload_crc:
            h = hashlib.sha256()
            h.update(hdr_bytes)
            crc = 0
            pos = 128
            while pos < st_size:
                chunk = os.pread(fd, min(4 << 20, st_size - pos), pos)
                _require(bool(chunk), "Short read during SLQW CRC check")
                h.update(chunk)
                crc = zlib.crc32(chunk, crc)
                pos += len(chunk)
            _require((crc & 0xFFFFFFFF) == payload_crc, "SLQW payload CRC32 mismatch")
            info["sha256"] = h.hexdigest()
        return info
    finally:
        os.close(fd)


def _pread_exact(fd: int, size: int, offset: int) -> bytes:
    buf = bytearray(size)
    mv = memoryview(buf)
    got = 0
    while got < size:
        chunk = os.pread(fd, size - got, offset + got)
        _require(bool(chunk), f"Short pread at offset={offset + got}")
        mv[got : got + len(chunk)] = chunk
        got += len(chunk)
    return bytes(buf)


def _dequant_slqw_linear(
    fd: int,
    u4_base: int,
    sc_base: int,
    mx_w_base: int,
    mx_s_base: int,
    desc: tuple[Any, ...],
    rot_h163: Any,
    dev: Any,
) -> Any:
    import numpy as np
    import torch

    _, _, qfmt, out_f, in_f, _, goff = desc
    n_grp = (out_f * in_f) // 32
    if qfmt == SLQW_FMT_MXFP8_G32:
        e4m3_np = np.frombuffer(_pread_exact(fd, out_f * in_f, mx_w_base + goff * 32), dtype=np.uint8).copy()
        ue8m0_np = np.frombuffer(_pread_exact(fd, n_grp, mx_s_base + goff), dtype=np.uint8).copy()
        q_t = torch.from_numpy(e4m3_np).to(dev).view(torch.float8_e4m3fn).to(torch.float32).reshape(out_f, in_f // 32, 32)
        s_t = torch.pow(2.0, torch.from_numpy(ue8m0_np).to(dev).to(torch.int32) - 127).reshape(out_f, in_f // 32, 1)
        return (q_t * s_t).reshape(out_f, in_f).to(torch.bfloat16)

    _require(qfmt == SLQW_FMT_U1_G32, f"Unsupported SLQW quant format: {qfmt}")
    u4_np = np.frombuffer(_pread_exact(fd, n_grp * 16, u4_base + goff * 16), dtype=np.uint8).reshape(out_f, in_f // 32, 4, 4).copy()
    sc_np = np.frombuffer(_pread_exact(fd, n_grp * 2, sc_base + goff * 2), dtype=np.uint16).copy()
    u_t = torch.from_numpy(u4_np).to(dev)
    lo = ((u_t & 0xF).to(torch.int16) ^ 8) - 8
    hi = (((u_t >> 4) & 0xF).to(torch.int16) ^ 8) - 8
    q_i8 = torch.stack((lo, hi), dim=-1).reshape(out_f, in_f // 32, 32).to(torch.float32)
    sc_t = torch.from_numpy(sc_np.view(np.float16)).to(dev).to(torch.float32).reshape(out_f, in_f // 32, 1)
    return unrotate_last_dim((q_i8 * sc_t).reshape(out_f, in_f), rot_h163).to(torch.bfloat16)


def compute_sqnr_db_fp64(ref_t: Any, approx_t: Any) -> float:
    import torch

    r64 = ref_t.detach().to(dtype=torch.float64, device="cpu")
    a64 = approx_t.detach().to(dtype=torch.float64, device="cpu")
    sig = float(torch.sum(r64 * r64).item())
    err = float(torch.sum((r64 - a64) * (r64 - a64)).item())
    if err <= 0.0:
        return 120.0
    return 10.0 * math.log10(max(sig, 1e-30) / err)


def compute_cosine_drift_fp64(ref_vec: Any, approx_vec: Any) -> float:
    """Compute exact 1 - cos(approx, ref) in float64."""
    import torch

    r64 = ref_vec.detach().to(dtype=torch.float64, device="cpu").reshape(-1)
    a64 = approx_vec.detach().to(dtype=torch.float64, device="cpu").reshape(-1)
    nr = float(torch.linalg.vector_norm(r64).item())
    na = float(torch.linalg.vector_norm(a64).item())
    if nr <= 1e-30 or na <= 1e-30:
        return 1.0
    cos_v = float(torch.dot(r64, a64).item()) / (nr * na)
    cos_v = max(-1.0, min(1.0, cos_v))
    return _require_finite(1.0 - cos_v, "cosine_drift")


# ---------------------------------------------------------------------------
# Live NVML Energy Telemetry Monitor
# ---------------------------------------------------------------------------

class NvmlEnergyMonitor:
    """100 Hz live NVML sampler whose summary() is safely called strictly after __exit__."""

    def __init__(self, device_index: int = 0, sample_hz: float = 100.0) -> None:
        self.device_index = int(device_index)
        self.sample_hz = float(sample_hz)
        self.samples_mw: list[int] = []
        self.temps_c: list[int] = []
        self.t_start: float | None = None
        self.t_end: float | None = None
        self._stop = False
        self._thread: Any = None
        self._lib: Any = None
        self._handle = ctypes.c_void_p()
        self._exited = False

    def __enter__(self) -> "NvmlEnergyMonitor":
        try:
            lib = ctypes.CDLL("libnvidia-ml.so.1")
        except OSError:
            lib = ctypes.CDLL("/usr/lib/libnvidia-ml.so.1")
        _require(lib.nvmlInit_v2() == 0, "nvmlInit_v2 failed")
        rc = lib.nvmlDeviceGetHandleByIndex_v2(ctypes.c_uint(self.device_index), ctypes.byref(self._handle))
        _require(rc == 0, "nvmlDeviceGetHandleByIndex_v2 failed")
        self._lib = lib
        self._stop = False
        self.samples_mw.clear()
        self.temps_c.clear()
        self._exited = False
        self.t_start = time.monotonic()

        def _poll() -> None:
            pw = ctypes.c_uint()
            tp = ctypes.c_uint()
            period = 1.0 / self.sample_hz
            while not self._stop:
                if lib.nvmlDeviceGetPowerUsage(self._handle, ctypes.byref(pw)) == 0:
                    self.samples_mw.append(int(pw.value))
                if lib.nvmlDeviceGetTemperature(self._handle, ctypes.c_uint(0), ctypes.byref(tp)) == 0:
                    self.temps_c.append(int(tp.value))
                time.sleep(period)

        self._thread = threading.Thread(target=_poll, daemon=True)
        self._thread.start()
        return self

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        self._stop = True
        if self._thread is not None:
            self._thread.join(timeout=2.0)
        self.t_end = time.monotonic()
        if self._lib is not None:
            self._lib.nvmlShutdown()
        self._exited = True

    def summary(self, tokens: int) -> dict[str, Any]:
        _require(self._exited, "NvmlEnergyMonitor.summary() must run strictly AFTER __exit__")
        _require(self.t_start is not None and self.t_end is not None, "Missing NVML timestamps")
        dur = max(1e-6, float(self.t_end - self.t_start))
        n_samp = len(self.samples_mw)
        _require(n_samp >= 1, "Zero NVML samples captured")
        avg_w = (sum(self.samples_mw) / float(n_samp)) * 1e-3
        energy_j = avg_w * dur
        tok = max(1, int(tokens))
        peak_t = float(max(self.temps_c) if self.temps_c else 0.0)
        mean_t = float(sum(self.temps_c) / float(len(self.temps_c)) if self.temps_c else 0.0)
        return {
            "provenance_tag": "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
            "disclaimer": NVML_DISCLAIMER,
            "duration_s": dur,
            "tokens_processed": tok,
            "nvml_samples": n_samp,
            "nvml_hz": float(n_samp) / dur,
            "nvml_avg_power_w": avg_w,
            "energy_j_total": energy_j,
            "energy_j_per_tok": energy_j / float(tok),
            "energy_tok_per_j": float(tok) / max(energy_j, 1e-12),
            "energy_wh_run": energy_j / 3600.0,
            "gpu_temp_c": peak_t,
            "gpu_temp_mean_c": mean_t,
        }


# ---------------------------------------------------------------------------
# Deterministic Benchmarks (ARC-Easy/Challenge + S200 MCQ + WikiText-2)
# ---------------------------------------------------------------------------

def _dedup_4_options(gold: str, candidates: Sequence[str], rng: random.Random) -> tuple[list[str], int]:
    opts: list[str] = [gold]
    seen = {gold}
    for c in candidates:
        if c not in seen and len(opts) < 4:
            seen.add(c)
            opts.append(c)
    step = 1
    while len(opts) < 4:
        cand = f"{gold} ({step})"
        if cand not in seen:
            seen.add(cand)
            opts.append(cand)
        step += 1
    rng.shuffle(opts)
    return opts, opts.index(gold)


def _build_s200_style_mcq(prereg: dict[str, Any]) -> dict[str, Any]:
    cfg = prereg["benchmarks"]["s200_mcq"]
    rng_g = random.Random(int(cfg["benchmark_seed"]))
    rng_s = random.Random(int(cfg["split_seed"]))
    total = int(cfg["total_items"])
    cal_n = int(cfg["cal_items"])
    eval_n = int(cfg["eval_items"])
    per_fam = total // 4
    cal_pf = cal_n // 4
    eval_pf = eval_n // 4
    _require(per_fam == cal_pf + eval_pf and per_fam * 4 == total, "Bad S200 MCQ split counts")

    families_raw: list[list[dict[str, Any]]] = []
    seen_q: set[str] = set()

    arith: list[dict[str, Any]] = []
    while len(arith) < per_fam:
        idx = len(arith)
        a = rng_g.randint(12, 49)
        b = rng_g.randint(3, 19)
        c = rng_g.randint(5, 29)
        kind = idx % 3
        if kind == 0:
            q = f"A warehouse packs {a} boxes per crate and loads {b} crates, then ships {c} boxes. How many boxes remain?"
            ans = a * b - c
            cands = [str(ans + b), str(ans - a), str(a * b + c), str(ans + 11)]
        elif kind == 1:
            q = f"A technician earns {a} dollars per hour for {b} hours and pays {c} dollars for supplies. What is net pay?"
            ans = a * b - c
            cands = [str(ans + c), str(ans - b), str(a * (b + 1) - c), str(ans + 7)]
        else:
            q = f"Each tray holds {a} vials across {b} racks, and {c} extra vials arrive. What is the total count?"
            ans = a * b + c
            cands = [str(a * b - c), str(ans + a), str(ans - b), str(ans + 9)]
        if q in seen_q:
            continue
        seen_q.add(q)
        opts, g_i = _dedup_4_options(f"{ans}", cands, rng_g)
        arith.append({"family": "arithmetic_gsm", "question": q, "options": opts, "gold_idx": g_i})
    families_raw.append(arith)

    logic: list[dict[str, Any]] = []
    while len(logic) < per_fam:
        idx = len(logic)
        p = rng_g.randint(2, 18)
        q_v = rng_g.randint(3, 19)
        r = rng_g.randint(1, 15)
        if idx % 2 == 0:
            val = (p * q_v) + r
            q = f"Define f(x, y, z) = x * y + z. What is f({p}, {q_v}, {r})?"
            cands = [str(p + q_v * r), str((p + r) * q_v), str(val + 3), str(val - 2)]
        else:
            x0 = p + q_v
            val = x0 * 2 - r
            q = f"If m = {p} + {q_v} and n = 2 * m - {r}, what is the exact value of n?"
            cands = [str(x0 * 2 + r), str(x0 + r), str(val + 4), str(val - 3)]
        if q in seen_q:
            continue
        seen_q.add(q)
        opts, g_i = _dedup_4_options(str(val), cands, rng_g)
        logic.append({"family": "symbolic_logic", "question": q, "options": opts, "gold_idx": g_i})
    families_raw.append(logic)

    phys: list[dict[str, Any]] = []
    while len(phys) < per_fam:
        idx = len(phys)
        if idx % 3 == 0:
            m = rng_g.randint(2, 24)
            v = rng_g.randint(3, 18)
            if (m * v * v) % 2 != 0:
                m *= 2
            ke = m * v * v // 2
            q = f"An object of mass {m} kg moves at speed {v} m/s. What is its kinetic energy in joules?"
            cands = [str(m * v), str(m * v * v), str(ke + m), str(ke + v)]
            gold = str(ke)
        elif idx % 3 == 1:
            r_ohm = rng_g.randint(4, 35)
            i_amp = rng_g.randint(2, 16)
            volts = r_ohm * i_amp
            q = f"A current of {i_amp} A flows through a {r_ohm} ohm resistor. What is the voltage drop in volts?"
            cands = [str(r_ohm + i_amp), str(volts + r_ohm), str(volts - i_amp), str(i_amp * i_amp * r_ohm)]
            gold = str(volts)
        else:
            side = rng_g.randint(4, 48)
            area = side * side
            q = f"A square plate has perimeter {4 * side} cm. What is its area in square cm?"
            cands = [str(4 * side), str(2 * side), str(area + side), str(area - side)]
            gold = str(area)
        if q in seen_q:
            continue
        seen_q.add(q)
        opts, g_i = _dedup_4_options(gold, cands, rng_g)
        phys.append({"family": "physics_math_laws", "question": q, "options": opts, "gold_idx": g_i})
    families_raw.append(phys)

    decoy: list[dict[str, Any]] = []
    while len(decoy) < per_fam:
        idx = len(decoy)
        base_n = rng_g.randint(15, 65)
        delta_n = rng_g.randint(4, 18)
        decoy_n = rng_g.randint(100, 199)
        if idx % 2 == 0:
            ans = base_n + delta_n
            q = f"Note code {decoy_n} is an identifier only. Add {base_n} and {delta_n}."
            cands = [str(decoy_n), str(base_n - delta_n), str(ans + 10), str(decoy_n + base_n)]
        else:
            ans = base_n - delta_n
            q = f"Ignore label #{decoy_n} on the folder. Subtract {delta_n} from {base_n}."
            cands = [str(decoy_n), str(base_n + delta_n), str(ans - 5), str(decoy_n - delta_n)]
        if q in seen_q:
            continue
        seen_q.add(q)
        opts, g_i = _dedup_4_options(str(ans), cands, rng_g)
        decoy.append({"family": "decoy_format_stress", "question": q, "options": opts, "gold_idx": g_i})
    families_raw.append(decoy)

    cal_items: list[dict[str, Any]] = []
    eval_items: list[dict[str, Any]] = []
    uid = 0
    for fam_rows in families_raw:
        order = list(range(len(fam_rows)))
        rng_s.shuffle(order)
        cal_set = set(order[:cal_pf])
        for li, row in enumerate(fam_rows):
            rec = {
                "item_id": f"s200_{uid}",
                "suite": "s200_mcq",
                "family": row["family"],
                "split": "cal" if li in cal_set else "eval",
                "question": row["question"],
                "options": row["options"],
                "gold_idx": row["gold_idx"],
            }
            uid += 1
            if rec["split"] == "cal":
                cal_items.append(rec)
            else:
                eval_items.append(rec)

    _require(len(cal_items) == cal_n and len(eval_items) == eval_n, "S200 MCQ split length mismatch")
    _require({x["question"] for x in cal_items}.isdisjoint({x["question"] for x in eval_items}), "S200 cal/eval overlap")
    return {"cal": cal_items, "eval": eval_items}


def _verify_and_read_parquet(parquet_path: Path, expected_bytes: int, expected_sha256: str) -> list[dict[str, Any]]:
    import pyarrow.parquet as pq

    resolved = _resolve_hf_blob_regular(parquet_path)
    actual_bytes = int(resolved.stat().st_size)
    _require(actual_bytes == expected_bytes, f"Parquet byte mismatch for {parquet_path.name}: {actual_bytes} != {expected_bytes}")
    actual_sha = _file_sha256(resolved)
    _require(actual_sha == expected_sha256, f"Parquet sha256 mismatch for {parquet_path.name}")
    return pq.read_table(str(resolved)).to_pylist()


def _load_arc_subset(
    parquet_path: Path,
    *,
    expected_bytes: int,
    expected_sha256: str,
    sample_count: int,
    seed: int,
    suite: str,
    split: str,
) -> list[dict[str, Any]]:
    rows = _verify_and_read_parquet(parquet_path, expected_bytes, expected_sha256)
    _require(sample_count <= len(rows), f"ARC sample_count {sample_count} > {len(rows)}")
    indices = sorted(random.Random(seed).sample(range(len(rows)), sample_count))
    items: list[dict[str, Any]] = []
    for idx in indices:
        r = rows[idx]
        labels = list(r["choices"]["label"])
        texts = list(r["choices"]["text"])
        ak = str(r["answerKey"])
        _require(ak in labels, f"Missing answerKey {ak!r} in ARC labels {labels}")
        g_idx = labels.index(ak)
        items.append(
            {
                "item_id": f"{suite}_{split}_{idx}",
                "suite": suite,
                "family": suite,
                "split": split,
                "question": str(r["question"]),
                "options": [str(t) for t in texts],
                "gold_idx": int(g_idx),
            }
        )
    return items


def _load_wt2_sequences(
    parquet_path: Path,
    *,
    expected_bytes: int,
    expected_sha256: str,
    tok: Any,
    num_seqs: int,
    seq_len: int,
    seed: int,
) -> list[list[int]]:
    rows = _verify_and_read_parquet(parquet_path, expected_bytes, expected_sha256)
    non_empty = [str(r["text"]).strip() for r in rows if str(r["text"]).strip() and not str(r["text"]).strip().startswith("=")]
    all_ids: list[int] = []
    for txt in non_empty:
        all_ids.extend(int(x) for x in tok.encode(txt + "\n", add_special_tokens=False))
        if len(all_ids) >= (num_seqs * 2) * seq_len:
            break
    chunks = [all_ids[i : i + seq_len - 1] for i in range(0, len(all_ids) - (seq_len - 1), seq_len - 1)]
    _require(len(chunks) >= num_seqs, f"Insufficient WT2 chunks: {len(chunks)} < {num_seqs}")
    picks = sorted(random.Random(seed).sample(range(len(chunks)), num_seqs))
    return [[QWEN2_BOS_TOKEN_ID, *chunks[i]] for i in picks]


def load_all_benchmarks(prereg: dict[str, Any], tok: Any) -> dict[str, Any]:
    bm = prereg["benchmarks"]
    arc_root = _arc_snapshot_dir()
    ae, ac, w_cfg = bm["arc_easy"], bm["arc_challenge"], bm["wikitext2"]
    arc_e_cal = _load_arc_subset(
        arc_root / "ARC-Easy" / "validation-00000-of-00001.parquet",
        expected_bytes=int(ae["val_parquet_bytes"]), expected_sha256=str(ae["val_parquet_sha256"]),
        sample_count=int(ae["cal_items"]), seed=int(ae["cal_seed"]), suite="arc_easy", split="cal",
    )
    arc_e_eval = _load_arc_subset(
        arc_root / "ARC-Easy" / "test-00000-of-00001.parquet",
        expected_bytes=int(ae["test_parquet_bytes"]), expected_sha256=str(ae["test_parquet_sha256"]),
        sample_count=int(ae["eval_items"]), seed=int(ae["eval_seed"]), suite="arc_easy", split="eval",
    )
    arc_c_cal = _load_arc_subset(
        arc_root / "ARC-Challenge" / "validation-00000-of-00001.parquet",
        expected_bytes=int(ac["val_parquet_bytes"]), expected_sha256=str(ac["val_parquet_sha256"]),
        sample_count=int(ac["cal_items"]), seed=int(ac["cal_seed"]), suite="arc_challenge", split="cal",
    )
    arc_c_eval = _load_arc_subset(
        arc_root / "ARC-Challenge" / "test-00000-of-00001.parquet",
        expected_bytes=int(ac["test_parquet_bytes"]), expected_sha256=str(ac["test_parquet_sha256"]),
        sample_count=int(ac["eval_items"]), seed=int(ac["eval_seed"]), suite="arc_challenge", split="eval",
    )
    s200 = _build_s200_style_mcq(prereg)
    wt_root = _wt2_snapshot_dir() / "wikitext-2-raw-v1"
    wt_cal = _load_wt2_sequences(
        wt_root / "validation-00000-of-00001.parquet",
        expected_bytes=int(w_cfg["val_parquet_bytes"]), expected_sha256=str(w_cfg["val_parquet_sha256"]),
        tok=tok, num_seqs=int(w_cfg["cal_seqs"]), seq_len=int(w_cfg["seq_len"]), seed=int(w_cfg["cal_seed"]),
    )
    wt_eval = _load_wt2_sequences(
        wt_root / "test-00000-of-00001.parquet",
        expected_bytes=int(w_cfg["test_parquet_bytes"]), expected_sha256=str(w_cfg["test_parquet_sha256"]),
        tok=tok, num_seqs=int(w_cfg["eval_seqs"]), seq_len=int(w_cfg["seq_len"]), seed=int(w_cfg["eval_seed"]),
    )
    cal_items = [*arc_e_cal, *arc_c_cal, *s200["cal"]]
    eval_items = [*arc_e_eval, *arc_c_eval, *s200["eval"]]
    cal_ids = {str(x["item_id"]) for x in cal_items}
    eval_ids = {str(x["item_id"]) for x in eval_items}
    _require(not (cal_ids & eval_ids), "Strict cal/eval item_id leakage detected")
    return {"cal": cal_items, "eval": eval_items, "wt_cal": wt_cal, "wt_eval": wt_eval}


# ---------------------------------------------------------------------------
# BOS Contract, Core Qwen2 Forward, & Parameterized Loop / LCTC / Ortho Ops
# ---------------------------------------------------------------------------

def verify_tokenizer_bos_contract(tok: Any, expected_bos_id: int = QWEN2_BOS_TOKEN_ID) -> None:
    cfg_bos = getattr(tok, "bos_token_id", None)
    if cfg_bos is not None:
        _require(int(cfg_bos) == expected_bos_id, f"Tokenizer bos_token_id mismatch: {cfg_bos} != {expected_bos_id}", BosContractError)
    ids = encode_with_explicit_bos(tok, "Test prompt", bos_id=expected_bos_id)
    validate_bos_guard(ids, bos_id=expected_bos_id, label="preflight")


def validate_bos_guard(ids: Sequence[int], *, bos_id: int = QWEN2_BOS_TOKEN_ID, label: str = "seq") -> None:
    if len(ids) < 2 or int(ids[0]) != int(bos_id):
        raise BosContractError(f"BOS contract violated for {label}: head={ids[:2] if ids else []}")


def encode_with_explicit_bos(tok: Any, text: str, *, bos_id: int = QWEN2_BOS_TOKEN_ID) -> list[int]:
    ids = [int(t) for t in tok.encode(text, add_special_tokens=False)]
    if not ids or ids[0] != int(bos_id):
        ids = [int(bos_id), *ids]
    validate_bos_guard(ids, bos_id=bos_id, label="encode_with_explicit_bos")
    return ids


def encode_prompt_and_suffix(tok: Any, prompt: str, answer: str, *, bos_id: int = QWEN2_BOS_TOKEN_ID) -> tuple[list[int], list[int]]:
    p_ids = encode_with_explicit_bos(tok, prompt, bos_id=bos_id)
    full_ids = encode_with_explicit_bos(tok, f"{prompt} {answer}", bos_id=bos_id)
    if len(full_ids) > len(p_ids) and full_ids[: len(p_ids)] == p_ids:
        a_ids = full_ids[len(p_ids) :]
    else:
        a_ids = [int(t) for t in tok.encode(f" {answer}", add_special_tokens=False)]
        _require(len(a_ids) >= 1, "Empty answer tokenization")
    validate_bos_guard(p_ids, bos_id=bos_id, label="prompt")
    return p_ids, a_ids


def rms_norm_exact(x: Any, weight: Any, eps: float = QWEN2_RMS_NORM_EPS) -> Any:
    import torch

    xf = x.float()
    v = xf.pow(2).mean(-1, keepdim=True)
    y = xf * torch.rsqrt(v + eps)
    return (y * weight.float()).to(x.dtype)


def rms_unit_norm_f32(x_f: Any, eps: float = QWEN2_RMS_NORM_EPS) -> Any:
    import torch

    v = x_f.pow(2).mean(-1, keepdim=True)
    return x_f * torch.rsqrt(v + eps)


def apply_rope_qwen2(x: Any, cos: Any, sin: Any) -> Any:
    import torch

    half = int(x.shape[-1]) // 2
    x1 = x[..., :half]
    x2 = x[..., half:]
    rot = torch.cat((-x2, x1), dim=-1)
    return (x.float() * cos.float() + rot.float() * sin.float()).to(x.dtype)


def build_qwen2_rope_inv_freq(head_dim: int = QWEN2_HEAD_DIM, theta: float = QWEN2_ROPE_THETA) -> Any:
    import torch

    idx = torch.arange(0, head_dim, 2, dtype=torch.float32)
    return 1.0 / (float(theta) ** (idx / float(head_dim)))


def _rope_cos_sin(seq_len: int, inv_freq: Any, batch_sz: int) -> tuple[Any, Any]:
    import torch

    pos = torch.arange(seq_len, device=inv_freq.device, dtype=torch.float32)
    freqs = torch.outer(pos, inv_freq.float())
    emb = torch.cat((freqs, freqs), dim=-1)
    cos = emb.cos().unsqueeze(0).expand(batch_sz, -1, -1)
    sin = emb.sin().unsqueeze(0).expand(batch_sz, -1, -1)
    return cos, sin


def eval_qwen2_layer_fast(
    h_in: Any,
    lw: dict[str, Any],
    cos: Any,
    sin: Any,
    *,
    num_attn_heads: int = QWEN2_NUM_ATTN_HEADS,
    num_kv_heads: int = QWEN2_NUM_KV_HEADS,
    head_dim: int = QWEN2_HEAD_DIM,
) -> Any:
    """Cache-free causal Qwen2 layer using PyTorch SDPA (is_causal=True, enable_gqa=True)."""
    import torch.nn.functional as f_nn

    b_sz, t_len, _ = h_in.shape
    h_norm = rms_norm_exact(h_in, lw["in_nw"])
    q = f_nn.linear(h_norm, lw["q_proj"], lw["q_bias"]).view(b_sz, t_len, num_attn_heads, head_dim).transpose(1, 2)
    k = f_nn.linear(h_norm, lw["k_proj"], lw["k_bias"]).view(b_sz, t_len, num_kv_heads, head_dim).transpose(1, 2)
    v = f_nn.linear(h_norm, lw["v_proj"], lw["v_bias"]).view(b_sz, t_len, num_kv_heads, head_dim).transpose(1, 2)
    q = apply_rope_qwen2(q, cos.unsqueeze(1), sin.unsqueeze(1))
    k = apply_rope_qwen2(k, cos.unsqueeze(1), sin.unsqueeze(1))
    ctx = f_nn.scaled_dot_product_attention(q, k, v, attn_mask=None, is_causal=True, enable_gqa=True)
    attn_flat = ctx.transpose(1, 2).contiguous().view(b_sz, t_len, num_attn_heads * head_dim)
    h_mid = h_in.float() + f_nn.linear(attn_flat, lw["o_proj"]).float()
    h_mlp = rms_norm_exact(h_mid.to(h_in.dtype), lw["pa_nw"])
    g_out = f_nn.silu(f_nn.linear(h_mlp, lw["gate_proj"]).float())
    u_out = f_nn.linear(h_mlp, lw["up_proj"]).float()
    down_in = (g_out * u_out).to(h_in.dtype)
    return (h_mid + f_nn.linear(down_in, lw["down_proj"]).float()).to(h_in.dtype)


def eval_qwen2_layer_with_inputs(
    h_in: Any,
    lw: dict[str, Any],
    cos: Any,
    sin: Any,
    *,
    num_attn_heads: int = QWEN2_NUM_ATTN_HEADS,
    num_kv_heads: int = QWEN2_NUM_KV_HEADS,
    head_dim: int = QWEN2_HEAD_DIM,
) -> tuple[Any, dict[str, Any]]:
    """Run one Qwen2 layer and return (output, input_group_activations) for Hessian accumulation."""
    import torch.nn.functional as f_nn

    b_sz, t_len, _ = h_in.shape
    h_norm = rms_norm_exact(h_in, lw["in_nw"])
    q = f_nn.linear(h_norm, lw["q_proj"], lw["q_bias"]).view(b_sz, t_len, num_attn_heads, head_dim).transpose(1, 2)
    k = f_nn.linear(h_norm, lw["k_proj"], lw["k_bias"]).view(b_sz, t_len, num_kv_heads, head_dim).transpose(1, 2)
    v = f_nn.linear(h_norm, lw["v_proj"], lw["v_bias"]).view(b_sz, t_len, num_kv_heads, head_dim).transpose(1, 2)
    q = apply_rope_qwen2(q, cos.unsqueeze(1), sin.unsqueeze(1))
    k = apply_rope_qwen2(k, cos.unsqueeze(1), sin.unsqueeze(1))
    ctx = f_nn.scaled_dot_product_attention(q, k, v, attn_mask=None, is_causal=True, enable_gqa=True)
    attn_flat = ctx.transpose(1, 2).contiguous().view(b_sz, t_len, num_attn_heads * head_dim)
    h_mid = h_in.float() + f_nn.linear(attn_flat, lw["o_proj"]).float()
    h_mlp = rms_norm_exact(h_mid.to(h_in.dtype), lw["pa_nw"])
    g_out = f_nn.silu(f_nn.linear(h_mlp, lw["gate_proj"]).float())
    u_out = f_nn.linear(h_mlp, lw["up_proj"]).float()
    down_in = (g_out * u_out).to(h_in.dtype)
    out = (h_mid + f_nn.linear(down_in, lw["down_proj"]).float()).to(h_in.dtype)
    return out, {"qkv": h_norm, "o": attn_flat, "gateup": h_mlp, "down": down_in}


def apply_lctc_f32(delta_f: Any, h_in_f: Any, entry: dict[str, Any] | None) -> Any:
    """Apply static FP16-stored LCTC gain/bias + optional reduced-rank transport."""
    if entry is None:
        return delta_f
    out = delta_f * entry["g"].float() + entry["b"].float()
    b_mat = entry.get("B")
    a_mat = entry.get("A")
    if b_mat is not None and a_mat is not None:
        h_u = rms_unit_norm_f32(h_in_f)
        out = out + (h_u @ b_mat.float()) @ a_mat.float().T
    return out


def apply_xllm_ortho_f32(delta2_f: Any, h_prelude_f: Any, ortho_cfg: dict[str, Any] | None) -> Any:
    """Apply strictly non-expansive error-subspace + Gram-Schmidt prelude orthoinj damping."""
    import torch

    if ortho_cfg is None:
        return delta2_f
    v = delta2_f
    alpha_err = float(ortho_cfg.get("alpha_err", 0.0))
    q_basis = ortho_cfg.get("Q")
    if alpha_err > 0.0 and q_basis is not None:
        qf = q_basis.float()
        v = v - alpha_err * ((v @ qf) @ qf.T)
    alpha_pre = float(ortho_cfg.get("alpha_pre", 0.0))
    if alpha_pre > 0.0:
        rand_u = ortho_cfg.get("rand_u")
        if rand_u is not None:
            u = rand_u.float()
            proj = (v @ u).unsqueeze(-1) * u
        else:
            u_norm = torch.linalg.vector_norm(h_prelude_f, dim=-1, keepdim=True).clamp(min=1e-6)
            u = h_prelude_f / u_norm
            proj = (v * u).sum(dim=-1, keepdim=True) * u
        v = v - alpha_pre * proj
    return v


def eval_branch_layer_range(
    h_in: Any,
    layers: Sequence[dict[str, Any]],
    start_l: int,
    end_l: int,
    cos: Any,
    sin: Any,
    *,
    mid_overrides: dict[int, dict[str, Any]] | None = None,
    loop_band: set[int] | None = None,
    eta_1: float = 1.0,
    eta_2: float = 0.0,
    lctc: dict[int, dict[int, Any]] | None = None,
    ortho: dict[int, dict[str, Any]] | None = None,
    capture_layer_idx: int | None = None,
    num_attn_heads: int = QWEN2_NUM_ATTN_HEADS,
    num_kv_heads: int = QWEN2_NUM_KV_HEADS,
    head_dim: int = QWEN2_HEAD_DIM,
) -> tuple[Any, Any | None]:
    """Run layers [start_l .. end_l) with optional middle-band overrides, K=2 loop, LCTC, and xllm-loop."""
    h = h_in
    lband = loop_band or set()
    captured = None
    for l_idx in range(start_l, end_l):
        lw = mid_overrides[l_idx] if (mid_overrides is not None and l_idx in mid_overrides) else layers[l_idx]
        lctc_l = lctc.get(l_idx) if lctc is not None else None
        out1 = eval_qwen2_layer_fast(
            h, lw, cos, sin, num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
        )
        if l_idx in lband:
            d1 = apply_lctc_f32(out1.float() - h.float(), h.float(), lctc_l.get(1) if lctc_l else None)
            h1 = h.float() + float(eta_1) * d1
            out2 = eval_qwen2_layer_fast(
                h1.to(h.dtype), lw, cos, sin, num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
            d2 = apply_lctc_f32(out2.float() - h1, h1, lctc_l.get(2) if lctc_l else None)
            d2 = apply_xllm_ortho_f32(d2, h.float(), ortho.get(l_idx) if ortho is not None else None)
            h = (h1 + float(eta_2) * d2).to(h.dtype)
        elif lctc_l is not None and lctc_l.get(1) is not None:
            d1 = apply_lctc_f32(out1.float() - h.float(), h.float(), lctc_l.get(1))
            h = (h.float() + d1).to(h.dtype)
        else:
            h = out1
        if capture_layer_idx is not None and l_idx == capture_layer_idx:
            captured = h.detach()
    return h, captured


def _load_bf16_layer_from_sf(sf: SafeTensorsPreReader, l_idx: int, dev: Any) -> dict[str, Any]:
    pfx = f"model.layers.{l_idx}"
    return {
        "in_nw": sf.get_tensor(f"{pfx}.input_layernorm.weight").to(dev),
        "pa_nw": sf.get_tensor(f"{pfx}.post_attention_layernorm.weight").to(dev),
        "q_proj": sf.get_tensor(f"{pfx}.self_attn.q_proj.weight").to(dev),
        "q_bias": sf.get_tensor(f"{pfx}.self_attn.q_proj.bias").to(dev),
        "k_proj": sf.get_tensor(f"{pfx}.self_attn.k_proj.weight").to(dev),
        "k_bias": sf.get_tensor(f"{pfx}.self_attn.k_proj.bias").to(dev),
        "v_proj": sf.get_tensor(f"{pfx}.self_attn.v_proj.weight").to(dev),
        "v_bias": sf.get_tensor(f"{pfx}.self_attn.v_proj.bias").to(dev),
        "o_proj": sf.get_tensor(f"{pfx}.self_attn.o_proj.weight").to(dev),
        "gate_proj": sf.get_tensor(f"{pfx}.mlp.gate_proj.weight").to(dev),
        "up_proj": sf.get_tensor(f"{pfx}.mlp.up_proj.weight").to(dev),
        "down_proj": sf.get_tensor(f"{pfx}.mlp.down_proj.weight").to(dev),
    }


def load_all_bf16_weights(sf_path: Path, dev: Any, prereg: dict[str, Any]) -> dict[str, Any]:
    with SafeTensorsPreReader(sf_path) as sf:
        _require(sf.file_bytes == int(prereg["safetensors_bytes"]), f"Safetensors bytes mismatch: {sf.file_bytes}")
        _require(sf.header_sha256 == str(prereg["safetensors_header_sha256"]), "Safetensors header sha256 mismatch")
        w_emb = sf.get_tensor("model.embed_tokens.weight").to(dev)
        final_nw = sf.get_tensor("model.norm.weight").to(dev)
        layers = [_load_bf16_layer_from_sf(sf, l_i, dev) for l_i in range(QWEN2_NUM_LAYERS)]
        inv_freq = build_qwen2_rope_inv_freq().to(dev)
        return {"w_emb": w_emb, "final_nw": final_nw, "layers": layers, "inv_freq": inv_freq, "hdr_sha": sf.header_sha256}


def load_all_slqw_weights(slqw_path: Path, dev: Any, prereg: dict[str, Any]) -> dict[str, Any]:
    import torch

    slqw_info = inspect_slqw_v2_header(slqw_path, verify_payload_crc=True)
    _require(int(slqw_info["bytes"]) == int(prereg["siliqwen2_slqw_bytes"]), "SLQW byte size mismatch")
    _require(str(slqw_info["sha256"]) == str(prereg["siliqwen2_slqw_sha256"]), "SLQW sha256 mismatch")
    rot_h163 = _rot_matrix_torch(dev, torch.float32)
    fd = _open_regular_nofollow(slqw_path, os.O_RDONLY)
    try:
        hdr = struct.unpack("<12I4Q2f10I", _pread_exact(fd, 128, 0))
        num_linears, total_u4, total_mx, total_nb = hdr[9], hdr[12], hdr[13], hdr[14]
        off = 128
        lin_raw = _pread_exact(fd, num_linears * 32, off)
        off += num_linears * 32
        linears = [struct.unpack_from("<6IQ", lin_raw, i * 32) for i in range(num_linears)]
        lay_raw = _pread_exact(fd, QWEN2_NUM_LAYERS * 88, off)
        off += QWEN2_NUM_LAYERS * 88
        layers_meta = [struct.unpack_from("<10I6Q", lay_raw, i * 88) for i in range(QWEN2_NUM_LAYERS)]
        inv_bytes = (QWEN2_HEAD_DIM // 2) * 4
        inv_freq = torch.frombuffer(bytearray(_pread_exact(fd, inv_bytes, off)), dtype=torch.float32).to(dev)
        off += inv_bytes
        nb_bytes = total_nb * 4
        nb_f32 = torch.frombuffer(bytearray(_pread_exact(fd, nb_bytes, off)), dtype=torch.float32).to(dev)
        off += nb_bytes

        u4_base = off
        sc_base = u4_base + total_u4 * 16
        mx_w_base = sc_base + total_u4 * 2
        mx_s_base = mx_w_base + total_mx * 32

        w_emb = _dequant_slqw_linear(fd, u4_base, sc_base, mx_w_base, mx_s_base, linears[QWEN2_LAYER_LINEARS], rot_h163, dev)
        layers: list[dict[str, Any]] = []
        for l_idx in range(QWEN2_NUM_LAYERS):
            lay = layers_meta[l_idx]
            layers.append(
                {
                    "in_nw": nb_f32[lay[10] : lay[10] + QWEN2_HIDDEN_SIZE].to(torch.bfloat16),
                    "pa_nw": nb_f32[lay[11] : lay[11] + QWEN2_HIDDEN_SIZE].to(torch.bfloat16),
                    "q_bias": nb_f32[lay[12] : lay[12] + QWEN2_Q_DIM].to(torch.bfloat16),
                    "k_bias": nb_f32[lay[13] : lay[13] + QWEN2_KV_DIM].to(torch.bfloat16),
                    "v_bias": nb_f32[lay[14] : lay[14] + QWEN2_KV_DIM].to(torch.bfloat16),
                    "q_proj": _dequant_slqw_linear(fd, u4_base, sc_base, mx_w_base, mx_s_base, linears[lay[2]], rot_h163, dev),
                    "k_proj": _dequant_slqw_linear(fd, u4_base, sc_base, mx_w_base, mx_s_base, linears[lay[3]], rot_h163, dev),
                    "v_proj": _dequant_slqw_linear(fd, u4_base, sc_base, mx_w_base, mx_s_base, linears[lay[4]], rot_h163, dev),
                    "o_proj": _dequant_slqw_linear(fd, u4_base, sc_base, mx_w_base, mx_s_base, linears[lay[5]], rot_h163, dev),
                    "gate_proj": _dequant_slqw_linear(fd, u4_base, sc_base, mx_w_base, mx_s_base, linears[lay[6]], rot_h163, dev),
                    "up_proj": _dequant_slqw_linear(fd, u4_base, sc_base, mx_w_base, mx_s_base, linears[lay[7]], rot_h163, dev),
                    "down_proj": _dequant_slqw_linear(fd, u4_base, sc_base, mx_w_base, mx_s_base, linears[lay[8]], rot_h163, dev),
                }
            )
        final_nw = nb_f32[total_nb - QWEN2_HIDDEN_SIZE :].to(torch.bfloat16)
        del rot_h163, nb_f32
        return {"w_emb": w_emb, "final_nw": final_nw, "layers": layers, "inv_freq": inv_freq, "slqw_info": slqw_info}
    finally:
        os.close(fd)


# ---------------------------------------------------------------------------
# LoopQuant (CLDC + Loop-Aware Multi-Step Hessian GPTQ U1_G32 + LCTC)
# ---------------------------------------------------------------------------

def _prepare_gptq_h_inv(
    h_raw: Any,
    d_cldc: Any,
    rot_h163: Any,
    *,
    damp_frac: float = 0.01,
) -> tuple[Any, Any, float]:
    """Compute Cholesky upper inverse factor H_inv_u and rotated diagonal in FP32 on GPU."""
    import torch

    in_f = int(h_raw.shape[0])
    dev = h_raw.device
    d_f = d_cldc.to(device=dev, dtype=torch.float32)
    d_inv = 1.0 / d_f
    h_scaled = h_raw.to(device=dev, dtype=torch.float32) * d_inv.unsqueeze(1) * d_inv.unsqueeze(0)
    rot_w = rot_h163.to(device=dev, dtype=torch.float32)
    h_rot = rotate_symmetric_hessian(h_scaled, rot_w)
    del h_scaled

    diag = torch.diag(h_rot)
    dead = (~torch.isfinite(diag)) | (diag <= 0.0)
    if bool(dead.any().item()):
        h_rot = h_rot.clone()
        h_rot[dead, :] = 0.0
        h_rot[:, dead] = 0.0
        h_rot[dead, dead] = 1.0

    diag_clean = torch.diag(h_rot).clone()
    mean_diag = float(diag_clean.mean().item())
    if not math.isfinite(mean_diag) or mean_diag <= 1e-12:
        mean_diag = 1.0

    eye_idx = torch.arange(in_f, device=dev)
    h_inv_u = None
    used_damp = float(damp_frac)
    for df in (damp_frac, 0.02, 0.05, 0.1, 0.25, 0.5):
        h_try = h_rot.clone()
        h_try[eye_idx, eye_idx] += float(df) * mean_diag
        try:
            l_chol = torch.linalg.cholesky(h_try)
            h_inv = torch.cholesky_inverse(l_chol)
            del l_chol, h_try
            h_inv = 0.5 * (h_inv + h_inv.T)
            h_inv_u = torch.linalg.cholesky(h_inv, upper=True).contiguous()
            del h_inv
            used_damp = float(df)
            break
        except RuntimeError:
            del h_try
            continue
    if h_inv_u is None:
        h_inv_diag = torch.rsqrt(diag_clean.clamp(min=1e-6) + 0.5 * mean_diag)
        h_inv_u = torch.diag(h_inv_diag).contiguous()
        used_damp = 1.0

    h_diag_f32 = diag_clean.clamp(min=1e-8)
    del h_rot, diag_clean
    return h_inv_u, h_diag_f32, used_damp


def _gptq_quantize_single_linear_u1_g32(
    w_bf16: Any,
    h_raw: Any,
    d_cldc: Any,
    rot_h163: Any,
    *,
    group_size: int = 32,
    block_size: int = 128,
    damp_frac: float = 0.01,
    clip_grid: Sequence[float] = (0.8, 0.85, 0.9, 0.95, 1.0),
    precomputed_h: tuple[Any, Any, float] | None = None,
) -> tuple[Any, dict[str, Any]]:
    """Quantize BF16 linear into exact U1_G32 (int4 [-8,7] + FP16 group-32 scale + Had.16.3) via GPTQ."""
    import torch

    out_f, in_f = int(w_bf16.shape[0]), int(w_bf16.shape[1])
    _require(in_f % group_size == 0 and block_size % group_size == 0, "Bad GPTQ group/block geometry")
    dev = w_bf16.device

    owned_h = precomputed_h is None
    if precomputed_h is None:
        h_inv_u, h_diag_f32, used_damp = _prepare_gptq_h_inv(h_raw, d_cldc, rot_h163, damp_frac=damp_frac)
    else:
        h_inv_u, h_diag_f32, used_damp = precomputed_h

    w_scaled = w_bf16.to(torch.float32) * d_cldc.to(device=dev, dtype=torch.float32).unsqueeze(0)
    w_work = rotate_last_dim(w_scaled, rot_h163.to(device=dev, dtype=torch.float32)).clone()
    del w_scaled

    n_groups = in_f // group_size
    q_int8 = torch.empty((out_f, in_f), device=dev, dtype=torch.int8)
    scales_f16 = torch.empty((out_f, n_groups), device=dev, dtype=torch.float16)

    for b0 in range(0, in_f, block_size):
        b1 = min(in_f, b0 + block_size)
        blk_len = b1 - b0
        w_blk = w_work[:, b0:b1].clone()
        err_blk = torch.zeros_like(w_blk)
        h_blk = h_inv_u[b0:b1, b0:b1]
        inv_diag_blk = 1.0 / torch.diag(h_blk).clamp(min=1e-7)

        for g0 in range(b0, b1, group_size):
            g1 = g0 + group_size
            g_idx = g0 // group_size
            w_grp = w_blk[:, g0 - b0 : g1 - b0]
            h_wg = h_diag_f32[g0:g1].unsqueeze(0)
            amax = w_grp.abs().amax(dim=-1, keepdim=True)

            best_s = (amax / 7.0).clamp(min=1e-7).to(torch.float16)
            best_err = torch.full((out_f,), float("inf"), device=dev, dtype=torch.float32)
            for cr in clip_grid:
                s_cand_f16 = (amax * float(cr) / 7.0).clamp(min=1e-7).to(torch.float16)
                s_cand = s_cand_f16.to(torch.float32).clamp(min=1e-7)
                q_cand = torch.clamp(torch.round(w_grp / s_cand), -8.0, 7.0)
                diff = q_cand * s_cand - w_grp
                err_row = (diff * diff * h_wg).sum(dim=-1)
                better = err_row < best_err
                best_err = torch.where(better, err_row, best_err)
                best_s = torch.where(better.unsqueeze(-1), s_cand_f16, best_s)

            scales_f16[:, g_idx] = best_s.squeeze(-1)
            s_f32 = best_s.to(torch.float32).clamp(min=1e-7).squeeze(-1)
            inv_s_f32 = 1.0 / s_f32

            for j in range(g0, g1):
                jb = j - b0
                wj = w_blk[:, jb]
                qj = torch.clamp(torch.round(wj * inv_s_f32), -8.0, 7.0)
                q_int8[:, j] = qj.to(torch.int8)
                ej = (wj - qj * s_f32) * inv_diag_blk[jb]
                err_blk[:, jb] = ej
                if jb + 1 < blk_len:
                    w_blk[:, jb + 1 :].addr_(ej, h_blk[jb, jb + 1 :], alpha=-1.0)

        if b1 < in_f:
            w_work[:, b1:].addmm_(err_blk, h_inv_u[b0:b1, b1:], beta=1.0, alpha=-1.0)
        del w_blk, err_blk, inv_diag_blk

    del w_work
    if owned_h:
        del h_inv_u, h_diag_f32
    q_min = int(q_int8.min().item())
    q_max = int(q_int8.max().item())
    _require(q_min >= -8 and q_max <= 7, f"U1_G32 range violated: [{q_min}, {q_max}]")
    _require(scales_f16.dtype == torch.float16, "U1_G32 scale must be strict FP16")

    w_deq_rot = (q_int8.to(torch.float32).reshape(out_f, n_groups, group_size) * scales_f16.to(torch.float32).unsqueeze(-1)).reshape(out_f, in_f)
    w_deq = (unrotate_last_dim(w_deq_rot, rot_h163.to(device=dev, dtype=torch.float32)) / d_cldc.to(device=dev, dtype=torch.float32).unsqueeze(0)).to(torch.bfloat16)
    del q_int8, scales_f16, w_deq_rot

    meta = {
        "u4_bits": 4,
        "group_size": group_size,
        "used_damp": used_damp,
        "cldc_fp16_bytes": in_f * 2,
    }
    return w_deq, meta


def _functional_mse_from_hessian(w_hat: Any, w_ref: Any, h_raw: Any) -> float:
    import torch

    diff = (w_hat.to(torch.float32) - w_ref.to(torch.float32))
    val = float(torch.sum((diff @ h_raw.to(torch.float32)) * diff).item())
    return _require_finite(val, "functional_mse")


def _build_cldc_scale(h_raw: Any, gamma: float, clamp_min: float, clamp_max: float) -> Any:
    import torch

    dev = h_raw.device
    in_f = int(h_raw.shape[0])
    if gamma == 0.0:
        return torch.ones((in_f,), device=dev, dtype=torch.float32)
    a_rms = torch.sqrt(torch.diag(h_raw).to(torch.float32).clamp(min=1e-12))
    gmean = torch.exp(torch.log(a_rms.clamp(min=1e-8)).mean()).clamp(min=1e-8)
    raw_d = torch.pow((a_rms / gmean).clamp(min=1e-6), float(gamma))
    d_clamped = raw_d.clamp(min=float(clamp_min), max=float(clamp_max))
    return d_clamped.to(torch.float16).to(torch.float32)


def _precompute_z_eigh(h_in_tensor: Any, dev: Any) -> tuple[Any, Any, Any, float]:
    """Compute Z = rms_unit_norm(h_in) and exact spectral decomposition of Z^T Z / N once."""
    import torch

    hf = h_in_tensor.to(device=dev, dtype=torch.float32)
    z = rms_unit_norm_f32(hf)
    n_tok = max(int(z.shape[0]), 1)
    czz = (z.T @ z) / float(n_tok)
    czz = 0.5 * (czz + czz.T)
    z_diag = max(float(torch.diag(czz).mean().item()), 1e-6)
    # Run exact FP64 eigh on CPU (fast LAPACK, avoids slow consumer-GPU FP64)
    eig_cpu, q_cpu = torch.linalg.eigh(czz.to(device="cpu", dtype=torch.float64))
    eig_gpu = eig_cpu.clamp(min=0.0).to(device=dev, dtype=torch.float32)
    q_gpu = q_cpu.to(device=dev, dtype=torch.float32)
    del hf, czz, eig_cpu, q_cpu
    return z, eig_gpu, q_gpu, z_diag


def _top_r_svd_f32(w_r: Any, r_max: int) -> tuple[Any, Any, Any]:
    """Deterministic exact top-r_max SVD of w_r [d, d] via FP32 symmetric Gram eigh on GPU."""
    import torch

    r_eff = min(int(r_max), int(w_r.shape[0]), int(w_r.shape[1]))
    gram = w_r.T @ w_r
    gram = 0.5 * (gram + gram.T)
    evals, evecs = torch.linalg.eigh(gram)
    s_top = torch.sqrt(evals[-r_eff:].flip(0).clamp(min=0.0))
    v_top = evecs[:, -r_eff:].flip(1)
    u_top = (w_r @ v_top) / s_top.clamp(min=1e-8).unsqueeze(0)
    del gram, evals, evecs
    return u_top, s_top, v_top


def _fit_lctc_candidate(
    delta_fit: Any,
    h_in_fit: Any,
    target_fit: Any,
    *,
    ridge_lambda: float,
    rank: int,
    gain_min: float,
    gain_max: float,
    dev: Any,
    z_cache: tuple[Any, Any, Any, float] | None = None,
) -> dict[str, Any]:
    """Fit FP16-stored per-(layer, step) LCTC gain/bias + optional reduced-rank ridge residual."""
    import torch

    df = delta_fit.to(device=dev, dtype=torch.float32)
    tf = target_fit.to(device=dev, dtype=torch.float32)
    n_tok = int(df.shape[0])

    e = tf - df
    dc = df - df.mean(dim=0)
    ec = e - e.mean(dim=0)
    d_var = (dc * dc).mean(dim=0)
    d_var_scale = float(d_var.mean().item())
    lam_g = float(ridge_lambda) * max(d_var_scale, 1e-6)
    g = (1.0 + (dc * ec).mean(dim=0) / (d_var + lam_g)).clamp(float(gain_min), float(gain_max))
    b = (e - (g - 1.0) * df).mean(dim=0) / (1.0 + 0.1 * float(ridge_lambda))

    g_f16 = g.to(torch.float16)
    b_f16 = b.to(torch.float16)

    a_f16 = None
    b_mat_f16 = None
    if rank > 0 and n_tok >= 8:
        res = tf - (df * g_f16.float() + b_f16.float())
        if z_cache is None:
            z, eig_z, q_z, z_diag = _precompute_z_eigh(h_in_fit, dev)
            owned_z = True
        else:
            z, eig_z, q_z, z_diag = z_cache
            owned_z = False
        czr = (z.T @ res) / float(n_tok)
        w_r = q_z @ ((q_z.T @ czr) / (eig_z + float(ridge_lambda) * z_diag).unsqueeze(1))
        u_top, s_top, v_top = _top_r_svd_f32(w_r, int(rank))
        sq = torch.sqrt(s_top.clamp(min=0.0))
        b_mat_f16 = (u_top * sq.unsqueeze(0)).to(torch.float16)
        a_f16 = (v_top * sq.unsqueeze(0)).to(torch.float16)
        del res, czr, w_r, u_top, s_top, v_top, sq
        if owned_z:
            del z, eig_z, q_z

    return {"g": g_f16, "b": b_f16, "B": b_mat_f16, "A": a_f16}


def _lctc_entry_bytes(entry: dict[str, Any] | None) -> int:
    if entry is None:
        return 0
    nb = int(entry["g"].numel() * 2 + entry["b"].numel() * 2)
    if entry.get("B") is not None and entry.get("A") is not None:
        nb += int(entry["B"].numel() * 2 + entry["A"].numel() * 2)
    return nb


def _select_and_fit_lctc(
    delta_all: Any,
    h_in_all: Any,
    target_local_all: Any,
    target_traj_all: Any,
    h_bf16_all: Any,
    fit_mask: Any,
    val_mask: Any,
    *,
    step_scale: float,
    lq_cfg: dict[str, Any],
    dev: Any,
    null_seed: int | None = None,
    forced_spec: dict[str, Any] | None = None,
) -> tuple[dict[str, Any] | None, dict[str, Any]]:
    """Select LCTC (target_mode, rank, ridge_lambda) strictly on cal_val with cached spectral solve."""
    import torch

    g_min = float(lq_cfg["lctc_gain_min"])
    g_max = float(lq_cfg["lctc_gain_max"])

    if forced_spec is not None:
        if not forced_spec.get("active", False):
            return None, {"active": False, "rank": 0, "bytes": 0}
        t_src = target_local_all if forced_spec["target_mode"] == "local_bf16" else target_traj_all
        n_all = int(t_src.shape[0])
        g_cpu = torch.Generator(device="cpu").manual_seed(int(null_seed or 210102))
        perm = torch.randperm(n_all, generator=g_cpu)
        t_shuf = t_src[perm]
        entry = _fit_lctc_candidate(
            delta_all, h_in_all, t_shuf,
            ridge_lambda=float(forced_spec["ridge_lambda"]),
            rank=int(forced_spec["rank"]),
            gain_min=g_min, gain_max=g_max, dev=dev,
        )
        return entry, {
            "active": True,
            "target_mode": str(forced_spec["target_mode"]),
            "rank": int(forced_spec["rank"]),
            "ridge_lambda": float(forced_spec["ridge_lambda"]),
            "bytes": _lctc_entry_bytes(entry),
            "shuffled": True,
        }

    df_val = delta_all[val_mask].to(device=dev, dtype=torch.float32)
    hf_val = h_in_all[val_mask].to(device=dev, dtype=torch.float32)
    bf_val = h_bf16_all[val_mask].to(device=dev, dtype=torch.float32)

    base_pred = hf_val + float(step_scale) * df_val
    base_mse = float(torch.mean((base_pred - bf_val) ** 2).item())
    best_val_mse = base_mse
    best_spec: dict[str, Any] | None = None

    df_fit = delta_all[fit_mask].to(device=dev, dtype=torch.float32)
    hf_fit = h_in_all[fit_mask]
    n_fit = int(df_fit.shape[0])
    rank_grid = sorted(int(r) for r in lq_cfg["lctc_rank_grid"])
    r_max = max(rank_grid)

    # Precompute Z and C_zz spectral decomposition ONCE for the entire cal_val grid!
    z_fit, eig_z, q_z, z_diag = _precompute_z_eigh(hf_fit, dev)
    dc_fit = df_fit - df_fit.mean(dim=0)
    d_var = (dc_fit * dc_fit).mean(dim=0)
    d_var_scale = max(float(d_var.mean().item()), 1e-6)
    h_val_u = rms_unit_norm_f32(hf_val)

    for tmode in lq_cfg["lctc_target_modes"]:
        t_all = target_local_all if tmode == "local_bf16" else target_traj_all
        tf_fit = t_all[fit_mask].to(device=dev, dtype=torch.float32)
        e_fit = tf_fit - df_fit
        ec_fit = e_fit - e_fit.mean(dim=0)
        cov_de = (dc_fit * ec_fit).mean(dim=0)

        for lam in lq_cfg["lctc_ridge_grid"]:
            lam_f = float(lam)
            g = (1.0 + cov_de / (d_var + lam_f * d_var_scale)).clamp(g_min, g_max)
            b = (e_fit - (g - 1.0) * df_fit).mean(dim=0) / (1.0 + 0.1 * lam_f)
            g_f16 = g.to(torch.float16)
            b_f16 = b.to(torch.float16)

            # Compute top-r_max SVD ONCE per (tmode, lam) and evaluate all ranks in rank_grid!
            u_top = s_top = v_top = None
            if r_max > 0 and n_fit >= 8:
                res = tf_fit - (df_fit * g_f16.float() + b_f16.float())
                czr = (z_fit.T @ res) / float(n_fit)
                w_r = q_z @ ((q_z.T @ czr) / (eig_z + lam_f * z_diag).unsqueeze(1))
                u_top, s_top, v_top = _top_r_svd_f32(w_r, r_max)
                del res, czr, w_r

            base_d_val = df_val * g_f16.float() + b_f16.float()
            for r_lq in rank_grid:
                if r_lq == 0 or u_top is None or s_top is None or v_top is None:
                    pred_d = base_d_val
                else:
                    r_eff = min(r_lq, int(s_top.shape[0]))
                    sq = torch.sqrt(s_top[:r_eff].clamp(min=0.0))
                    bm = (u_top[:, :r_eff] * sq.unsqueeze(0)).to(torch.float16)
                    am = (v_top[:, :r_eff] * sq.unsqueeze(0)).to(torch.float16)
                    pred_d = base_d_val + (h_val_u @ bm.float()) @ am.float().T
                    del sq, bm, am
                pred_h = hf_val + float(step_scale) * pred_d
                val_mse = float(torch.mean((pred_h - bf_val) ** 2).item())
                if math.isfinite(val_mse) and val_mse < best_val_mse * (1.0 - 1e-4):
                    best_val_mse = val_mse
                    best_spec = {"active": True, "target_mode": str(tmode), "rank": int(r_lq), "ridge_lambda": lam_f}
                del pred_h
            del base_d_val, g, b, g_f16, b_f16
            if u_top is not None:
                del u_top, s_top, v_top
        del tf_fit, e_fit, ec_fit, cov_de

    del df_val, hf_val, bf_val, base_pred, df_fit, z_fit, eig_z, q_z, dc_fit, d_var, h_val_u
    if best_spec is None:
        return None, {"active": False, "rank": 0, "ridge_lambda": 0.0, "target_mode": "identity_worse_mask", "bytes": 0, "base_val_mse": base_mse, "best_val_mse": base_mse}

    t_full = target_local_all if best_spec["target_mode"] == "local_bf16" else target_traj_all
    final_entry = _fit_lctc_candidate(
        delta_all, h_in_all, t_full,
        ridge_lambda=float(best_spec["ridge_lambda"]),
        rank=int(best_spec["rank"]),
        gain_min=g_min, gain_max=g_max, dev=dev,
    )
    info = {
        **best_spec,
        "bytes": _lctc_entry_bytes(final_entry),
        "base_val_mse": base_mse,
        "best_val_mse": best_val_mse,
        "val_mse_reduction_frac": (base_mse - best_val_mse) / max(base_mse, 1e-12),
    }
    return final_entry, info


def calibrate_loopquant_and_null(
    slqw_weights: dict[str, Any],
    bf16_mid_layers_cpu: dict[int, dict[str, Any]],
    cal_seqs: Sequence[list[int]],
    bf16_cal_refs: dict[str, Any],
    prereg: dict[str, Any],
    dev: Any,
    *,
    eta_cal: float = 0.375,
    batch_seqs: int = 32,
    num_attn_heads: int = QWEN2_NUM_ATTN_HEADS,
    num_kv_heads: int = QWEN2_NUM_KV_HEADS,
    head_dim: int = QWEN2_HEAD_DIM,
) -> dict[str, Any]:
    """Calibrate LoopQuant (CLDC + joint k=1,2 GPTQ U1_G32 + LCTC) & matched R5 null strictly on cal."""
    import torch

    cal_cfg = prereg["calibration"]
    lq_cfg = cal_cfg["loopquant"]
    mid_band = [int(x) for x in cal_cfg["middle_band"]]
    first_mid = min(mid_band)
    val_mod = int(cal_cfg["cal_val_mod"])
    rot_h163 = _rot_matrix_torch(dev, torch.float32)

    w_emb = slqw_weights["w_emb"]
    inv_freq = slqw_weights["inv_freq"]
    layers = slqw_weights["layers"]
    hidden_size = int(w_emb.shape[1])
    interm_size = int(layers[first_mid]["down_proj"].shape[1])

    # Hoist SiliQwen 2.0 prefix outputs entering L_first_mid once on CPU (only cal seqs!)
    seq_batches: list[dict[str, Any]] = []
    with torch.no_grad():
        for b0 in range(0, len(cal_seqs), batch_seqs):
            b_seqs = cal_seqs[b0 : b0 + batch_seqs]
            bsz = len(b_seqs)
            max_len = max(len(s) for s in b_seqs)
            in_mat = torch.full((bsz, max_len), QWEN2_PAD_TOKEN_ID, device=dev, dtype=torch.long)
            valid_mask = torch.zeros((bsz, max_len), dtype=torch.bool)
            val_seq_mask = torch.zeros((bsz, max_len), dtype=torch.bool)
            for ri, seq in enumerate(b_seqs):
                in_mat[ri, : len(seq)] = torch.tensor(seq, device=dev, dtype=torch.long)
                valid_mask[ri, : len(seq)] = True
                if ((b0 + ri) % val_mod) == 0:
                    val_seq_mask[ri, : len(seq)] = True
            cos, sin = _rope_cos_sin(max_len, inv_freq, bsz)
            h = w_emb[in_mat]
            h, _ = eval_branch_layer_range(
                h, layers, 0, first_mid, cos, sin,
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
            seq_batches.append(
                {
                    "h_k1": h.detach().cpu(),
                    "h_k2": h.detach().cpu(),
                    "h_null_k1": h.detach().cpu(),
                    "h_null_k2": h.detach().cpu(),
                    "valid_mask": valid_mask,
                    "val_mask_flat": val_seq_mask[valid_mask],
                    "seq_len": max_len,
                    "bsz": bsz,
                }
            )
            del in_mat, h, cos, sin

    lq_mid_layers: dict[int, dict[str, Any]] = {}
    null_mid_layers: dict[int, dict[str, Any]] = {}
    lq_lctc: dict[int, dict[int, Any]] = {}
    null_lctc: dict[int, dict[int, Any]] = {}
    diag_layers: dict[str, Any] = {}
    total_cldc_bytes = 0
    total_lctc_bytes = 0

    group_dims = {"qkv": hidden_size, "o": hidden_size, "gateup": hidden_size, "down": interm_size}
    lin_to_grp = {
        "q_proj": "qkv", "k_proj": "qkv", "v_proj": "qkv",
        "o_proj": "o", "gate_proj": "gateup", "up_proj": "gateup", "down_proj": "down",
    }

    with torch.no_grad():
        for l_idx in mid_band:
            bf_lw_gpu = {k: v.to(dev) for k, v in bf16_mid_layers_cpu[l_idx].items()}
            sq_lw = layers[l_idx]

            # 1) Accumulate exact joint k=1,2 activation Hessians H_raw on cal trajectories
            h_acc = {g: torch.zeros((d, d), device=dev, dtype=torch.float32) for g, d in group_dims.items()}
            n_tok_k1 = 0
            n_tok_k2 = 0
            w2_weight = float(lq_cfg["gptq_step2_weight"])
            for sb in seq_batches:
                vm = sb["valid_mask"].to(dev)
                cos, sin = _rope_cos_sin(sb["seq_len"], inv_freq, sb["bsz"])
                # Pass 1 on K=2 input h_k2 (identical to K=1 at L12, loop trajectory at L13..L15)
                h0 = sb["h_k2"].to(dev)
                out1, acts1 = eval_qwen2_layer_with_inputs(
                    h0, bf_lw_gpu, cos, sin,
                    num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
                )
                nt1 = int(vm.sum().item())
                n_tok_k1 += nt1
                for g, act in acts1.items():
                    x = act[vm].to(torch.float32)
                    h_acc[g] += x.T @ x
                    del x
                h1 = ((1.0 - float(eta_cal)) * h0.float() + float(eta_cal) * out1.float()).to(h0.dtype)
                _, acts2 = eval_qwen2_layer_with_inputs(
                    h1, bf_lw_gpu, cos, sin,
                    num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
                )
                n_tok_k2 += nt1
                for g, act in acts2.items():
                    x = act[vm].to(torch.float32)
                    h_acc[g] += w2_weight * (x.T @ x)
                    del x
                del h0, out1, h1, acts1, acts2, cos, sin, vm

            denom = float(max(n_tok_k1, 1)) + w2_weight * float(max(n_tok_k2, 1))
            for g in h_acc:
                h_acc[g] = 0.5 * (h_acc[g] + h_acc[g].T) / denom

            # 2) Quantize all 7 linears of layer l_idx into exact U1_G32 via CLDC + GPTQ + matched shuffled-Hessian null
            lq_lw: dict[str, Any] = {
                k: sq_lw[k].clone() for k in ("in_nw", "pa_nw", "q_bias", "k_bias", "v_bias")
            }
            null_lw: dict[str, Any] = {
                k: sq_lw[k].clone() for k in ("in_nw", "pa_nw", "q_bias", "k_bias", "v_bias")
            }
            lin_stats: dict[str, Any] = {}

            # Cache (d_cand, H_inv_u, H_diag, damp) per (input_group, gamma) for shared qkv/gateup
            grp_order = (("qkv", ("q_proj", "k_proj", "v_proj")), ("o", ("o_proj",)), ("gateup", ("gate_proj", "up_proj")), ("down", ("down_proj",)))
            m_idx_map = {n: i for i, n in enumerate(LINEAR_NAMES)}
            for grp, grp_linears in grp_order:
                h_raw = h_acc[grp]
                # Precompute H_inv per gamma ONCE for all linears sharing this input group
                gamma_list = [float(gm) for gm in lq_cfg["cldc_gamma_grid"]]
                best_for_lin: dict[str, dict[str, Any]] = {}
                for lname in grp_linears:
                    w_ref = bf_lw_gpu[lname]
                    w_base = sq_lw[lname]
                    best_for_lin[lname] = {
                        "base_mse": _functional_mse_from_hessian(w_base, w_ref, h_raw),
                        "best_mse": float("inf"),
                        "best_w": None,
                        "best_gamma": 0.0,
                        "best_d": None,
                        "best_meta": {},
                    }

                for gamma in gamma_list:
                    d_cand = _build_cldc_scale(
                        h_raw, gamma, float(lq_cfg["cldc_clamp_min"]), float(lq_cfg["cldc_clamp_max"]),
                    )
                    pre_h = _prepare_gptq_h_inv(h_raw, d_cand, rot_h163, damp_frac=float(lq_cfg["gptq_damp_frac"]))
                    for lname in grp_linears:
                        w_ref = bf_lw_gpu[lname]
                        w_cand, meta_c = _gptq_quantize_single_linear_u1_g32(
                            w_ref, h_raw, d_cand, rot_h163,
                            group_size=int(lq_cfg["gptq_group_size"]),
                            block_size=int(lq_cfg["gptq_block_size"]),
                            damp_frac=float(lq_cfg["gptq_damp_frac"]),
                            clip_grid=lq_cfg["gptq_clip_grid"],
                            precomputed_h=pre_h,
                        )
                        cand_mse = _functional_mse_from_hessian(w_cand, w_ref, h_raw)
                        rec_l = best_for_lin[lname]
                        if cand_mse < rec_l["best_mse"]:
                            rec_l["best_mse"] = cand_mse
                            rec_l["best_w"] = w_cand
                            rec_l["best_gamma"] = gamma
                            rec_l["best_d"] = d_cand
                            rec_l["best_meta"] = meta_c
                        else:
                            del w_cand
                    del pre_h

                for lname in grp_linears:
                    m_idx = m_idx_map[lname]
                    rec_l = best_for_lin[lname]
                    w_ref = bf_lw_gpu[lname]
                    w_base = sq_lw[lname]
                    best_w = rec_l["best_w"]
                    best_d = rec_l["best_d"]
                    _require(best_w is not None and best_d is not None, f"GPTQ failed for L{l_idx}.{lname}")
                    lq_lw[lname] = best_w
                    total_cldc_bytes += int(rec_l["best_meta"]["cldc_fp16_bytes"])

                    # Matched R5 null: symmetrically channel-permuted H_raw and d_cldc (exact same spectrum & bitwidth)
                    in_f = int(w_ref.shape[1])
                    g_cpu = torch.Generator(device="cpu").manual_seed(int(lq_cfg["null_hessian_seed"]) + 100 * l_idx + m_idx)
                    perm = torch.randperm(in_f, generator=g_cpu).to(dev)
                    d_null = best_d[perm]
                    h_null = h_raw.index_select(0, perm).index_select(1, perm)
                    w_null, _ = _gptq_quantize_single_linear_u1_g32(
                        w_ref, h_null, d_null, rot_h163,
                        group_size=int(lq_cfg["gptq_group_size"]),
                        block_size=int(lq_cfg["gptq_block_size"]),
                        damp_frac=float(lq_cfg["gptq_damp_frac"]),
                        clip_grid=lq_cfg["gptq_clip_grid"],
                    )
                    null_mse = _functional_mse_from_hessian(w_null, w_ref, h_raw)
                    null_lw[lname] = w_null
                    del perm, d_null, h_null

                    base_mse = float(rec_l["base_mse"])
                    best_mse = float(rec_l["best_mse"])
                    lin_stats[lname] = {
                        "selected_gamma": float(rec_l["best_gamma"]),
                        "base_sqnr_db": round(compute_sqnr_db_fp64(w_ref, w_base), 3),
                        "lq_sqnr_db": round(compute_sqnr_db_fp64(w_ref, best_w), 3),
                        "null_sqnr_db": round(compute_sqnr_db_fp64(w_ref, w_null), 3),
                        "base_func_mse": base_mse,
                        "lq_func_mse": best_mse,
                        "null_func_mse": null_mse,
                        "func_mse_cut_pct": round(100.0 * (base_mse - best_mse) / max(base_mse, 1e-12), 2),
                    }
                del best_for_lin

            del h_acc
            gc.collect()
            if dev.type == "cuda":
                torch.cuda.empty_cache()

            # 3) Collect cal tokens for LCTC step k=1 (K=1 trajectory) and step k=2 (K=2 trajectory)
            # Step k=1:
            d1_list, h1_in_list, loc1_list, trj1_list, bf1_list, val_m_list = [], [], [], [], [], []
            for bi, sb in enumerate(seq_batches):
                vm = sb["valid_mask"].to(dev)
                cos, sin = _rope_cos_sin(sb["seq_len"], inv_freq, sb["bsz"])
                h0 = sb["h_k1"].to(dev)
                out_lq = eval_qwen2_layer_fast(h0, lq_lw, cos, sin, num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim)
                out_bf_loc = eval_qwen2_layer_fast(h0, bf_lw_gpu, cos, sin, num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim)
                bf_trj = bf16_cal_refs["k1_out"][l_idx][bi].to(dev)
                d1_list.append((out_lq.float() - h0.float())[vm].cpu().to(torch.float16))
                h1_in_list.append(h0.float()[vm].cpu().to(torch.float16))
                loc1_list.append((out_bf_loc.float() - h0.float())[vm].cpu().to(torch.float16))
                trj1_list.append((bf_trj.float() - h0.float())[vm].cpu().to(torch.float16))
                bf1_list.append(bf_trj.float()[vm].cpu().to(torch.float16))
                val_m_list.append(sb["val_mask_flat"])
                del h0, out_lq, out_bf_loc, bf_trj, cos, sin, vm

            val_mask_all = torch.cat(val_m_list, dim=0)
            fit_mask_all = ~val_mask_all
            d1_all = torch.cat(d1_list, dim=0)
            h1_in_all = torch.cat(h1_in_list, dim=0)
            loc1_all = torch.cat(loc1_list, dim=0)
            trj1_all = torch.cat(trj1_list, dim=0)
            bf1_all = torch.cat(bf1_list, dim=0)
            del d1_list, h1_in_list, loc1_list, trj1_list, bf1_list

            lctc1_entry, lctc1_info = _select_and_fit_lctc(
                d1_all, h1_in_all, loc1_all, trj1_all, bf1_all,
                fit_mask_all, val_mask_all,
                step_scale=1.0, lq_cfg=lq_cfg, dev=dev,
            )
            null_lctc1, null_lctc1_info = _select_and_fit_lctc(
                d1_all, h1_in_all, loc1_all, trj1_all, bf1_all,
                fit_mask_all, val_mask_all,
                step_scale=1.0, lq_cfg=lq_cfg, dev=dev,
                null_seed=int(lq_cfg["null_lctc_seed"]) + 100 * l_idx + 1,
                forced_spec=lctc1_info,
            )
            del d1_all, h1_in_all, loc1_all, trj1_all, bf1_all

            # Step k=2 (using LCTC_1 on pass 1, fitting LCTC_2 on pass 2):
            d2_list, h2_in_list, loc2_list, trj2_list, bf2_list = [], [], [], [], []
            for bi, sb in enumerate(seq_batches):
                vm = sb["valid_mask"].to(dev)
                cos, sin = _rope_cos_sin(sb["seq_len"], inv_freq, sb["bsz"])
                h0 = sb["h_k2"].to(dev)
                out1 = eval_qwen2_layer_fast(h0, lq_lw, cos, sin, num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim)
                d1_c = apply_lctc_f32(out1.float() - h0.float(), h0.float(), lctc1_entry)
                h1 = (h0.float() + float(eta_cal) * d1_c).to(h0.dtype)
                out2_lq = eval_qwen2_layer_fast(h1, lq_lw, cos, sin, num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim)
                out2_bf_loc = eval_qwen2_layer_fast(h1, bf_lw_gpu, cos, sin, num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim)
                bf_trj2 = bf16_cal_refs["k2_out"][l_idx][bi].to(dev)
                d2_list.append((out2_lq.float() - h1.float())[vm].cpu().to(torch.float16))
                h2_in_list.append(h1.float()[vm].cpu().to(torch.float16))
                loc2_list.append((out2_bf_loc.float() - h1.float())[vm].cpu().to(torch.float16))
                trj2_list.append(((bf_trj2.float() - h1.float()) / float(eta_cal))[vm].cpu().to(torch.float16))
                bf2_list.append(bf_trj2.float()[vm].cpu().to(torch.float16))
                del h0, out1, d1_c, h1, out2_lq, out2_bf_loc, bf_trj2, cos, sin, vm

            d2_all = torch.cat(d2_list, dim=0)
            h2_in_all = torch.cat(h2_in_list, dim=0)
            loc2_all = torch.cat(loc2_list, dim=0)
            trj2_all = torch.cat(trj2_list, dim=0)
            bf2_all = torch.cat(bf2_list, dim=0)
            del d2_list, h2_in_list, loc2_list, trj2_list, bf2_list

            lctc2_entry, lctc2_info = _select_and_fit_lctc(
                d2_all, h2_in_all, loc2_all, trj2_all, bf2_all,
                fit_mask_all, val_mask_all,
                step_scale=float(eta_cal), lq_cfg=lq_cfg, dev=dev,
            )
            null_lctc2, null_lctc2_info = _select_and_fit_lctc(
                d2_all, h2_in_all, loc2_all, trj2_all, bf2_all,
                fit_mask_all, val_mask_all,
                step_scale=float(eta_cal), lq_cfg=lq_cfg, dev=dev,
                null_seed=int(lq_cfg["null_lctc_seed"]) + 100 * l_idx + 2,
                forced_spec=lctc2_info,
            )
            del d2_all, h2_in_all, loc2_all, trj2_all, bf2_all

            lq_mid_layers[l_idx] = lq_lw
            null_mid_layers[l_idx] = null_lw
            lq_lctc[l_idx] = {1: lctc1_entry, 2: lctc2_entry}
            null_lctc[l_idx] = {1: null_lctc1, 2: null_lctc2}
            total_lctc_bytes += int(lctc1_info["bytes"]) + int(lctc2_info["bytes"])
            diag_layers[f"L{l_idx}"] = {
                "linears": lin_stats,
                "lctc_k1": lctc1_info,
                "lctc_k2": lctc2_info,
                "null_lctc_k1_bytes": int(null_lctc1_info["bytes"]),
                "null_lctc_k2_bytes": int(null_lctc2_info["bytes"]),
            }

            # Advance sequential quantized cal states through layer l_idx for l_idx + 1
            for sb in seq_batches:
                cos, sin = _rope_cos_sin(sb["seq_len"], inv_freq, sb["bsz"])
                hk1 = sb["h_k1"].to(dev)
                out_k1, _ = eval_branch_layer_range(
                    hk1, layers, l_idx, l_idx + 1, cos, sin,
                    mid_overrides={l_idx: lq_lw}, loop_band=set(), lctc={l_idx: lq_lctc[l_idx]},
                    num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
                )
                sb["h_k1"] = out_k1.detach().cpu()

                hk2 = sb["h_k2"].to(dev)
                out_k2, _ = eval_branch_layer_range(
                    hk2, layers, l_idx, l_idx + 1, cos, sin,
                    mid_overrides={l_idx: lq_lw}, loop_band={l_idx}, eta_1=eta_cal, eta_2=eta_cal,
                    lctc={l_idx: lq_lctc[l_idx]},
                    num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
                )
                sb["h_k2"] = out_k2.detach().cpu()
                del hk1, out_k1, hk2, out_k2, cos, sin

            del bf_lw_gpu
            gc.collect()
            if dev.type == "cuda":
                torch.cuda.empty_cache()

    del seq_batches, rot_h163
    total_overhead_bytes = total_cldc_bytes + total_lctc_bytes
    overhead_bpw = (float(total_overhead_bytes) * 8.0) / float(QWEN2_TOTAL_PARAMS)
    return {
        "lq_mid_layers": lq_mid_layers,
        "lq_lctc": lq_lctc,
        "null_mid_layers": null_mid_layers,
        "null_lctc": null_lctc,
        "diagnostics": {
            "layers": diag_layers,
            "cldc_fp16_bytes": int(total_cldc_bytes),
            "lctc_fp16_bytes": int(total_lctc_bytes),
            "total_overhead_bytes": int(total_overhead_bytes),
            "overhead_bpw": overhead_bpw,
            "effective_bpw": float(prereg["immutable_anchors"]["slqw_base_bpw"]) + overhead_bpw,
        },
    }


# ---------------------------------------------------------------------------
# xllm-loop: Signal-Whitened k=1 Quantization-Error Subspace + Prelude orthoinj
# ---------------------------------------------------------------------------

def _double_gs_orthonormalize_fp64(mat: Any) -> tuple[Any, float]:
    """Double QR orthonormalization in FP64 returning (Q, ||Q^T Q - I||_F)."""
    import torch

    q1, _ = torch.linalg.qr(mat.to(torch.float64), mode="reduced")
    q2, _ = torch.linalg.qr(q1, mode="reduced")
    r = int(q2.shape[1])
    eye = torch.eye(r, device=q2.device, dtype=torch.float64)
    err = float(torch.linalg.matrix_norm(q2.T @ q2 - eye, ord="fro").item())
    return q2, _require_finite(err, "ortho_err")


def extract_xllm_error_subspace_cal(
    slqw_weights: dict[str, Any],
    bf16_mid_layers_cpu: dict[int, dict[str, Any]],
    cal_seqs: Sequence[list[int]],
    prereg: dict[str, Any],
    dev: Any,
    *,
    mid_overrides: dict[int, dict[str, Any]] | None = None,
    lctc: dict[int, dict[int, Any]] | None = None,
    eta_cal: float = 0.375,
    batch_seqs: int = 32,
    null_seed: int = 210201,
    num_attn_heads: int = QWEN2_NUM_ATTN_HEADS,
    num_kv_heads: int = QWEN2_NUM_KV_HEADS,
    head_dim: int = QWEN2_HEAD_DIM,
) -> dict[str, Any]:
    """Extract rank-r signal-whitened k=1 quantization-error orthonormal basis Q_l & matched random null."""
    import torch

    cal_cfg = prereg["calibration"]
    x_cfg = cal_cfg["xllm_loop"]
    mid_band = [int(x) for x in cal_cfg["middle_band"]]
    first_mid = min(mid_band)
    r_err = int(x_cfg["subspace_rank"])
    sig_ridge = float(x_cfg["signal_ridge_frac"])

    w_emb = slqw_weights["w_emb"]
    inv_freq = slqw_weights["inv_freq"]
    layers = slqw_weights["layers"]
    d_model = int(w_emb.shape[1])
    r_eff = min(r_err, d_model // 2)

    q_bases: dict[int, Any] = {}
    q_rand_bases: dict[int, Any] = {}
    rand_us: dict[int, Any] = {}
    subspace_diag: dict[str, Any] = {}

    # Track current hidden states entering L_first_mid
    batch_states: list[dict[str, Any]] = []
    with torch.no_grad():
        for b0 in range(0, len(cal_seqs), batch_seqs):
            b_seqs = cal_seqs[b0 : b0 + batch_seqs]
            bsz = len(b_seqs)
            max_len = max(len(s) for s in b_seqs)
            in_mat = torch.full((bsz, max_len), QWEN2_PAD_TOKEN_ID, device=dev, dtype=torch.long)
            vm = torch.zeros((bsz, max_len), dtype=torch.bool)
            for ri, seq in enumerate(b_seqs):
                in_mat[ri, : len(seq)] = torch.tensor(seq, device=dev, dtype=torch.long)
                vm[ri, : len(seq)] = True
            cos, sin = _rope_cos_sin(max_len, inv_freq, bsz)
            h, _ = eval_branch_layer_range(
                w_emb[in_mat], layers, 0, first_mid, cos, sin,
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
            batch_states.append({"h": h.detach().cpu(), "vm": vm, "seq_len": max_len, "bsz": bsz})
            del in_mat, h, cos, sin

        for l_idx in mid_band:
            bf_lw = {k: v.to(dev) for k, v in bf16_mid_layers_cpu[l_idx].items()}
            qlw = mid_overrides[l_idx] if (mid_overrides is not None and l_idx in mid_overrides) else layers[l_idx]
            lctc_l = lctc.get(l_idx) if lctc is not None else None
            sig_e = torch.zeros((d_model, d_model), device=dev, dtype=torch.float32)
            sig_d = torch.zeros((d_model, d_model), device=dev, dtype=torch.float32)
            n_tok = 0

            for sb in batch_states:
                vm = sb["vm"].to(dev)
                cos, sin = _rope_cos_sin(sb["seq_len"], inv_freq, sb["bsz"])
                h0 = sb["h"].to(dev)
                out_q = eval_qwen2_layer_fast(h0, qlw, cos, sin, num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim)
                d_q = apply_lctc_f32(out_q.float() - h0.float(), h0.float(), lctc_l.get(1) if lctc_l else None)
                out_bf = eval_qwen2_layer_fast(h0, bf_lw, cos, sin, num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim)
                d_bf = out_bf.float() - h0.float()

                e_t = (d_q - d_bf)[vm].to(torch.float32)
                d_t = d_bf[vm].to(torch.float32)
                sig_e += e_t.T @ e_t
                sig_d += d_t.T @ d_t
                n_tok += int(e_t.shape[0])

                # Advance state along K=2 pass to next layer
                h_next, _ = eval_branch_layer_range(
                    h0, layers, l_idx, l_idx + 1, cos, sin,
                    mid_overrides=mid_overrides, loop_band={l_idx},
                    eta_1=eta_cal, eta_2=eta_cal, lctc=lctc,
                    num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
                )
                sb["h"] = h_next.detach().cpu()
                del h0, out_q, d_q, out_bf, d_bf, e_t, d_t, h_next, cos, sin, vm

            # Exact FP64 generalized Rayleigh eigh & Double-GS QR on CPU (fast LAPACK, avoids 1/64 GPU FP64)
            sig_e_c = sig_e.to(device="cpu", dtype=torch.float64)
            sig_d_c = sig_d.to(device="cpu", dtype=torch.float64)
            del sig_e, sig_d
            sig_e_c = 0.5 * (sig_e_c + sig_e_c.T) / float(max(n_tok, 1))
            sig_d_c = 0.5 * (sig_d_c + sig_d_c.T) / float(max(n_tok, 1))
            tau = sig_ridge * max(float(torch.diag(sig_d_c).mean().item()), 1e-8)
            eye = torch.eye(d_model, dtype=torch.float64)
            evals_d, evecs_d = torch.linalg.eigh(sig_d_c + tau * eye)
            inv_sqrt = (evecs_d * torch.rsqrt(evals_d.clamp(min=1e-12)).unsqueeze(0)) @ evecs_d.T
            m_mat = inv_sqrt @ sig_e_c @ inv_sqrt
            m_mat = 0.5 * (m_mat + m_mat.T)
            evals_m, evecs_m = torch.linalg.eigh(m_mat)
            w_top = inv_sqrt @ evecs_m[:, -r_eff:]
            q64, ortho_err = _double_gs_orthonormalize_fp64(w_top)
            _require(ortho_err < 1e-10, f"Double-GS failed at L{l_idx}: {ortho_err}")

            # Storage-faithful FP16 roundtrip + exact FP32 re-orthonormalization on load
            q_f16 = q64.to(torch.float16)
            q_exec, exec_err = _double_gs_orthonormalize_fp64(q_f16.to(torch.float64))
            q_bases[l_idx] = q_exec.to(device=dev, dtype=torch.float32)

            # Compute fraction of error energy vs signal energy captured by Q_l
            err_tot = float(torch.trace(sig_e_c).item())
            err_cap = float(torch.trace(q_exec.T @ sig_e_c @ q_exec).item())
            sig_tot = float(torch.trace(sig_d_c).item())
            sig_cap = float(torch.trace(q_exec.T @ sig_d_c @ q_exec).item())

            # Seeded Haar-random orthonormal Q_rand + random unit vector u_rand
            g_cpu = torch.Generator(device="cpu").manual_seed(int(null_seed) + 31 * l_idx)
            g_mat = torch.randn((d_model, r_eff), generator=g_cpu, dtype=torch.float64)
            qr64, qr_err = _double_gs_orthonormalize_fp64(g_mat)
            _require(qr_err < 1e-10, f"Random QR failed at L{l_idx}: {qr_err}")
            q_rand_bases[l_idx] = qr64.to(device=dev, dtype=torch.float32)

            u_raw = torch.randn((d_model,), generator=g_cpu, dtype=torch.float64)
            rand_us[l_idx] = (u_raw / torch.linalg.vector_norm(u_raw).clamp(min=1e-12)).to(device=dev, dtype=torch.float32)

            subspace_diag[f"L{l_idx}"] = {
                "rank": r_eff,
                "fp64_ortho_err": ortho_err,
                "exec_ortho_err": exec_err,
                "err_energy_captured_frac": err_cap / max(err_tot, 1e-12),
                "sig_energy_captured_frac": sig_cap / max(sig_tot, 1e-12),
                "top_rayleigh_ratio": float(evals_m[-1].item()),
                "fp16_bytes": int(d_model * r_eff * 2),
            }
            del bf_lw, sig_e_c, sig_d_c, eye, evals_d, evecs_d, inv_sqrt, m_mat, evals_m, evecs_m, w_top, q64, q_f16, q_exec, g_mat, qr64, u_raw

    del batch_states
    total_q_bytes = sum(int(v["fp16_bytes"]) for v in subspace_diag.values())
    return {
        "Q": q_bases,
        "Q_rand": q_rand_bases,
        "rand_u": rand_us,
        "diagnostics": {
            "layers": subspace_diag,
            "total_fp16_bytes": total_q_bytes,
            "overhead_bpw": (float(total_q_bytes) * 8.0) / float(QWEN2_TOTAL_PARAMS),
        },
    }


# ---------------------------------------------------------------------------
# Task Preparation & Shared-Prefix Multi-Branch Scoring (MCQ + WT2 + H15 Drift)
# ---------------------------------------------------------------------------

def prepare_mcq_tasks(items: Sequence[dict[str, Any]], tok: Any) -> list[dict[str, Any]]:
    """Build tokenized cloze / canonical S200 MCQ tasks strictly matching Track S206."""
    tasks: list[dict[str, Any]] = []
    for item in items:
        suite = str(item["suite"])
        opts = [str(o) for o in item["options"]]
        if suite == "s200_mcq":
            prompt = f"Question: {item['question']}\nA. {opts[0]}\nB. {opts[1]}\nC. {opts[2]}\nD. {opts[3]}\nAnswer:"
        else:
            prompt = f"Question: {item['question']}\nAnswer:"
        p_ids = encode_with_explicit_bos(tok, prompt)
        opt_a_ids: list[list[int]] = []
        opt_chars: list[int] = []
        for opt in opts:
            _, a_ids = encode_prompt_and_suffix(tok, prompt, opt)
            opt_a_ids.append(a_ids)
            opt_chars.append(max(len(opt), 1))
        tasks.append(
            {
                "item_id": str(item["item_id"]),
                "suite": suite,
                "family": str(item["family"]),
                "gold_idx": int(item["gold_idx"]),
                "p_ids": p_ids,
                "opt_a_ids": opt_a_ids,
                "opt_chars": opt_chars,
            }
        )
    return tasks


def build_cal_token_sequences(cal_tasks: Sequence[dict[str, Any]], wt_cal: Sequence[list[int]]) -> list[list[int]]:
    """Combine cal MCQ gold sequences + WT2 cal sequences for LoopQuant/xllm-loop calibration."""
    seqs: list[list[int]] = []
    for t in cal_tasks:
        g_i = int(t["gold_idx"])
        seqs.append([*t["p_ids"], *t["opt_a_ids"][g_i]])
    for ws in wt_cal:
        seqs.append(list(ws))
    return seqs


def _logsumexp_list(vals: Sequence[float]) -> float:
    m = max(vals)
    return m + math.log(sum(math.exp(v - m) for v in vals))


def score_tasks_shared_prefix(
    weights: dict[str, Any],
    tasks: Sequence[dict[str, Any]],
    branches: Sequence[dict[str, Any]],
    dev: Any,
    *,
    shared_prefix_layers: int = 12,
    batch_seqs: int = 64,
    capture_layer_idx: int | None = 15,
    ref_h15_by_item: Any | None = None,
    return_h15_for_branch: str | None = None,
    num_attn_heads: int = QWEN2_NUM_ATTN_HEADS,
    num_kv_heads: int = QWEN2_NUM_KV_HEADS,
    head_dim: int = QWEN2_HEAD_DIM,
) -> tuple[dict[str, list[dict[str, Any]]], dict[str, int], dict[str, float], Any | None]:
    """Evaluate multiple middle-band branches sharing exact L0..L_{prefix-1} computation."""
    import torch
    import torch.nn.functional as f_nn

    w_emb = weights["w_emb"]
    final_nw = weights["final_nw"]
    layers = weights["layers"]
    inv_freq = weights["inv_freq"]
    n_layers = len(layers)
    prefix_l = min(int(shared_prefix_layers), n_layers)

    seq_jobs: list[tuple[int, int, int, list[int]]] = []
    for t_idx, t in enumerate(tasks):
        p_ids = t["p_ids"]
        for o_idx, a_ids in enumerate(t["opt_a_ids"]):
            seq_jobs.append((t_idx, o_idx, len(p_ids), [*p_ids, *a_ids]))

    order = sorted(range(len(seq_jobs)), key=lambda idx: (len(seq_jobs[idx][3]), seq_jobs[idx][0], seq_jobs[idx][1]))
    branch_names = [str(b["name"]) for b in branches]
    task_opt_ll = {bn: [[0.0] * len(t["opt_a_ids"]) for t in tasks] for bn in branch_names}
    task_prompt_nll = {bn: [(0.0, 0) for _ in tasks] for bn in branch_names}
    task_h15_drift = {bn: [0.0 for _ in tasks] for bn in branch_names}
    saved_h15 = (
        torch.zeros((len(tasks), int(w_emb.shape[1])), dtype=torch.float32)
        if return_h15_for_branch is not None
        else None
    )

    tokens_by_branch = {bn: 0 for bn in branch_names}
    elapsed_by_branch = {bn: 0.0 for bn in branch_names}
    prefix_tokens = 0

    with torch.no_grad():
        for start in range(0, len(order), batch_seqs):
            chunk_idxs = order[start : start + batch_seqs]
            bsz = len(chunk_idxs)
            max_len = max(len(seq_jobs[j][3]) for j in chunk_idxs)
            in_mat = torch.full((bsz, max_len), QWEN2_PAD_TOKEN_ID, device=dev, dtype=torch.long)
            chunk_toks = 0
            for row_i, j in enumerate(chunk_idxs):
                seq = seq_jobs[j][3]
                in_mat[row_i, : len(seq)] = torch.tensor(seq, device=dev, dtype=torch.long)
                chunk_toks += len(seq)
            prefix_tokens += chunk_toks
            cos, sin = _rope_cos_sin(max_len, inv_freq, bsz)

            t_pre0 = time.monotonic()
            h_pre, _ = eval_branch_layer_range(
                w_emb[in_mat], layers, 0, prefix_l, cos, sin,
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
            if dev.type == "cuda":
                torch.cuda.synchronize(dev)
            pre_dt = (time.monotonic() - t_pre0) / float(max(len(branches), 1))

            # Prebuild packed flat token indices ONCE per chunk across all branches (40x fewer w_emb reads!)
            flat_h_pos: list[int] = []
            flat_tgt_pos: list[int] = []
            seg_meta: list[tuple[str, int, int, int, int]] = []
            o0_rows: list[tuple[int, int, int]] = []
            cur_off = 0
            for row_i, j in enumerate(chunk_idxs):
                t_idx, o_idx, lp, full = seq_jobs[j]
                la = len(full) - lp
                base_r = row_i * max_len
                for k_pos in range(lp - 1, lp + la - 1):
                    flat_h_pos.append(base_r + k_pos)
                    flat_tgt_pos.append(base_r + k_pos + 1)
                seg_meta.append(("ans", t_idx, o_idx, cur_off, la))
                cur_off += la
                if o_idx == 0:
                    p_len = lp - 1
                    for k_pos in range(0, p_len):
                        flat_h_pos.append(base_r + k_pos)
                        flat_tgt_pos.append(base_r + k_pos + 1)
                    seg_meta.append(("prm", t_idx, 0, cur_off, p_len))
                    cur_off += p_len
                    o0_rows.append((row_i, t_idx, lp - 1))

            h_idx_t = torch.tensor(flat_h_pos, device=dev, dtype=torch.long)
            tgt_t = in_mat.reshape(-1)[torch.tensor(flat_tgt_pos, device=dev, dtype=torch.long)]
            n_flat_tok = int(h_idx_t.shape[0])

            for br in branches:
                bn = str(br["name"])
                tb0 = time.monotonic()
                h_out, h_cap = eval_branch_layer_range(
                    h_pre, layers, prefix_l, n_layers, cos, sin,
                    mid_overrides=br.get("mid_overrides"),
                    loop_band=br.get("loop_band"),
                    eta_1=float(br.get("eta_1", 1.0)),
                    eta_2=float(br.get("eta_2", 0.0)),
                    lctc=br.get("lctc"),
                    ortho=br.get("ortho"),
                    capture_layer_idx=capture_layer_idx,
                    num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
                )
                h_fin_flat = rms_norm_exact(h_out, final_nw).reshape(-1, int(w_emb.shape[1]))
                del h_out

                # Batched chunked vocab projection (<= 512 tokens per matmul -> < 310 MiB logit buffer)
                packed_h = h_fin_flat.index_select(0, h_idx_t)
                del h_fin_flat
                nll_parts: list[Any] = []
                for c0 in range(0, n_flat_tok, 512):
                    c1 = min(n_flat_tok, c0 + 512)
                    lg = f_nn.linear(packed_h[c0:c1], w_emb).float()
                    nll_parts.append(f_nn.cross_entropy(lg, tgt_t[c0:c1], reduction="none"))
                    del lg
                nll_cpu = torch.cat(nll_parts, dim=0).cpu().tolist()
                del packed_h, nll_parts

                for kind, t_idx, o_idx, s0, slen in seg_meta:
                    seg_sum = float(sum(nll_cpu[s0 : s0 + slen]))
                    if kind == "ans":
                        task_opt_ll[bn][t_idx][o_idx] = -seg_sum
                    else:
                        task_prompt_nll[bn][t_idx] = (seg_sum, slen)

                if h_cap is not None and o0_rows:
                    for row_i, t_idx, pos_l in o0_rows:
                        vec = h_cap[row_i, pos_l].detach().float().cpu()
                        if saved_h15 is not None and bn == return_h15_for_branch:
                            saved_h15[t_idx] = vec
                        if ref_h15_by_item is not None:
                            task_h15_drift[bn][t_idx] = compute_cosine_drift_fp64(ref_h15_by_item[t_idx], vec)

                if h_cap is not None:
                    del h_cap
                if dev.type == "cuda":
                    torch.cuda.synchronize(dev)
                elapsed_by_branch[bn] += pre_dt + (time.monotonic() - tb0)
                tokens_by_branch[bn] += chunk_toks
            del in_mat, cos, sin, h_pre, h_idx_t, tgt_t

    records_by_branch: dict[str, list[dict[str, Any]]] = {}
    for bn in branch_names:
        recs: list[dict[str, Any]] = []
        for t_idx, t in enumerate(tasks):
            lls = task_opt_ll[bn][t_idx]
            chars = t["opt_chars"]
            a_lens = [len(a) for a in t["opt_a_ids"]]
            g_i = int(t["gold_idx"])

            norm_char = [ll / float(ch) for ll, ch in zip(lls, chars)]
            norm_tok = [ll / float(al) for ll, al in zip(lls, a_lens)]
            acc_01 = 1 if max(range(len(lls)), key=lambda k: lls[k]) == g_i else 0
            acc_norm = 1 if max(range(len(lls)), key=lambda k: norm_char[k]) == g_i else 0
            ans_acc_tok = 1 if max(range(len(lls)), key=lambda k: norm_tok[k]) == g_i else 0
            l_ans = norm_tok[g_i]
            l_margin = norm_char[g_i] - _logsumexp_list(norm_char)
            p_nll_sum, p_tok_cnt = task_prompt_nll[bn][t_idx]
            gold_nll_sum = p_nll_sum + (-lls[g_i])
            gold_tok_cnt = p_tok_cnt + a_lens[g_i]
            nll_unif = gold_nll_sum / float(gold_tok_cnt)

            recs.append(
                {
                    "item_id": t["item_id"],
                    "suite": t["suite"],
                    "acc_01": acc_01,
                    "acc_norm": acc_norm,
                    "ans_acc_tok": ans_acc_tok,
                    "L_ans": _require_finite(l_ans, "L_ans"),
                    "L_choice_margin": _require_finite(l_margin, "L_choice_margin"),
                    "NLL_unif": _require_finite(nll_unif, "NLL_unif"),
                    "gold_nll_sum": _require_finite(gold_nll_sum, "gold_nll_sum"),
                    "gold_tok_cnt": int(gold_tok_cnt),
                    "h15_cos_drift": _require_finite(task_h15_drift[bn][t_idx], "h15_cos_drift"),
                }
            )
        records_by_branch[bn] = recs
    return records_by_branch, tokens_by_branch, elapsed_by_branch, saved_h15


def score_wt2_shared_prefix(
    weights: dict[str, Any],
    wt_seqs: Sequence[list[int]],
    branches: Sequence[dict[str, Any]],
    dev: Any,
    *,
    shared_prefix_layers: int = 12,
    batch_seqs: int = 16,
    capture_layer_idx: int | None = 15,
    ref_wt_h15: Any | None = None,
    return_h15_for_branch: str | None = None,
    num_attn_heads: int = QWEN2_NUM_ATTN_HEADS,
    num_kv_heads: int = QWEN2_NUM_KV_HEADS,
    head_dim: int = QWEN2_HEAD_DIM,
) -> tuple[dict[str, dict[str, Any]], int, Any | None]:
    """Compute exact WikiText-2 NLL, PPL, and token-level H15 cosine drift across branches."""
    import torch
    import torch.nn.functional as f_nn

    w_emb = weights["w_emb"]
    final_nw = weights["final_nw"]
    layers = weights["layers"]
    inv_freq = weights["inv_freq"]
    n_layers = len(layers)
    prefix_l = min(int(shared_prefix_layers), n_layers)

    branch_names = [str(b["name"]) for b in branches]
    nll_sums = {bn: 0.0 for bn in branch_names}
    tok_cnts = {bn: 0 for bn in branch_names}
    drift_sums = {bn: 0.0 for bn in branch_names}
    drift_cnts = {bn: 0 for bn in branch_names}
    saved_chunks: list[Any] = []
    tot_tokens = 0

    with torch.no_grad():
        for b0 in range(0, len(wt_seqs), batch_seqs):
            b_seqs = wt_seqs[b0 : b0 + batch_seqs]
            bsz = len(b_seqs)
            seq_len = len(b_seqs[0])
            in_mat = torch.tensor(b_seqs, device=dev, dtype=torch.long)
            cos, sin = _rope_cos_sin(seq_len, inv_freq, bsz)
            h_pre, _ = eval_branch_layer_range(
                w_emb[in_mat], layers, 0, prefix_l, cos, sin,
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
            for br in branches:
                bn = str(br["name"])
                h_out, h_cap = eval_branch_layer_range(
                    h_pre, layers, prefix_l, n_layers, cos, sin,
                    mid_overrides=br.get("mid_overrides"),
                    loop_band=br.get("loop_band"),
                    eta_1=float(br.get("eta_1", 1.0)),
                    eta_2=float(br.get("eta_2", 0.0)),
                    lctc=br.get("lctc"),
                    ortho=br.get("ortho"),
                    capture_layer_idx=capture_layer_idx,
                    num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
                )
                h_fin = rms_norm_exact(h_out, final_nw)
                del h_out
                # Chunked vocabulary projection
                flat_h = h_fin[:, :-1, :].reshape(-1, int(w_emb.shape[1]))
                flat_t = in_mat[:, 1:].reshape(-1)
                n_pred = int(flat_t.shape[0])
                for c0 in range(0, n_pred, 256):
                    c1 = min(n_pred, c0 + 256)
                    lg = f_nn.linear(flat_h[c0:c1], w_emb).float()
                    nll_sums[bn] += float(f_nn.cross_entropy(lg, flat_t[c0:c1], reduction="sum").item())
                    del lg
                tok_cnts[bn] += n_pred
                tot_tokens += bsz * seq_len
                if h_cap is not None:
                    if return_h15_for_branch == bn:
                        saved_chunks.append(h_cap.detach().to(torch.float16).cpu())
                    if ref_wt_h15 is not None:
                        ref_blk = ref_wt_h15[b0 : b0 + bsz].to(device=dev, dtype=torch.float64)
                        cur_blk = h_cap.to(torch.float64)
                        num = (ref_blk * cur_blk).sum(dim=-1)
                        den = (torch.linalg.vector_norm(ref_blk, dim=-1) * torch.linalg.vector_norm(cur_blk, dim=-1)).clamp(min=1e-12)
                        cos_t = (num / den).clamp(-1.0, 1.0)
                        drift_sums[bn] += float((1.0 - cos_t).sum().item())
                        drift_cnts[bn] += int(cos_t.numel())
                        del ref_blk, cur_blk, num, den, cos_t
                del h_fin, flat_h, flat_t
                if h_cap is not None:
                    del h_cap
            del in_mat, cos, sin, h_pre

    out: dict[str, dict[str, Any]] = {}
    for bn in branch_names:
        nll = nll_sums[bn] / float(max(tok_cnts[bn], 1))
        ppl = math.exp(min(nll, 40.0))
        entry: dict[str, Any] = {
            "nll": _require_finite(nll, f"wt2_nll_{bn}"),
            "ppl": _require_finite(ppl, f"wt2_ppl_{bn}"),
            "tokens": int(tok_cnts[bn]),
        }
        if drift_cnts[bn] > 0:
            entry["wt2_h15_cos_drift"] = _require_finite(drift_sums[bn] / float(drift_cnts[bn]), f"wt2_drift_{bn}")
        out[bn] = entry
    saved_wt = torch.cat(saved_chunks, dim=0) if saved_chunks else None
    return out, tot_tokens, saved_wt


# ---------------------------------------------------------------------------
# Strict cal-Only Selection & Calibration Orchestration
# ---------------------------------------------------------------------------

def _summarize_recs_quick(recs: Sequence[dict[str, Any]]) -> dict[str, float]:
    n = max(len(recs), 1)
    tot_tok = sum(int(r["gold_tok_cnt"]) for r in recs)
    tot_nll = sum(float(r["gold_nll_sum"]) for r in recs)
    return {
        "acc_01": sum(int(r["acc_01"]) for r in recs) / float(n),
        "acc_norm": sum(int(r["acc_norm"]) for r in recs) / float(n),
        "ans_acc_tok": sum(int(r["ans_acc_tok"]) for r in recs) / float(n),
        "L_ans": sum(float(r["L_ans"]) for r in recs) / float(n),
        "L_choice_margin": sum(float(r["L_choice_margin"]) for r in recs) / float(n),
        "NLL_unif": tot_nll / float(max(tot_tok, 1)),
    }


def select_cal_eta(
    cal_grid: dict[str, dict[str, Any]],
    *,
    max_wt_ppl: float | None = None,
) -> dict[str, Any]:
    """Select optimal eta strictly on cal split using deterministic tie-break tuple."""
    eligible = []
    for k, v in cal_grid.items():
        if max_wt_ppl is not None and "wt_cal_ppl" in v and float(v["wt_cal_ppl"]) > float(max_wt_ppl):
            continue
        eligible.append(k)
    pool = eligible if eligible else list(cal_grid.keys())
    best_k = max(
        sorted(pool, key=lambda s: float(s)),
        key=lambda k: (
            float(cal_grid[k]["acc_norm"]),
            float(cal_grid[k]["L_ans"]),
            -abs(float(k) - 0.5),
        ),
    )
    return {"selected_eta": float(best_k), "selected_key": best_k, "cal_metrics": cal_grid[best_k]}


def run_cal_eta_grid(
    weights: dict[str, Any],
    cal_tasks: Sequence[dict[str, Any]],
    wt_cal: Sequence[list[int]],
    prereg: dict[str, Any],
    dev: Any,
    *,
    mid_overrides: dict[int, dict[str, Any]] | None = None,
    lctc: dict[int, dict[int, Any]] | None = None,
    wt_ppl_cap: float | None = None,
    shared_prefix_layers: int = 12,
    batch_seqs: int = 64,
    num_attn_heads: int = QWEN2_NUM_ATTN_HEADS,
    num_kv_heads: int = QWEN2_NUM_KV_HEADS,
    head_dim: int = QWEN2_HEAD_DIM,
) -> tuple[dict[str, Any], int]:
    """Run all preregistered eta candidates in one shared-prefix pass on cal + wt_cal."""
    mid_band = set(int(x) for x in prereg["calibration"]["middle_band"])
    branches: list[dict[str, Any]] = [
        {
            "name": "k1_ref",
            "mid_overrides": mid_overrides,
            "loop_band": set(),
            "eta_1": 1.0,
            "eta_2": 0.0,
            "lctc": lctc,
        }
    ]
    for eta_v in prereg["calibration"]["eta_grid"]:
        ef = float(eta_v)
        branches.append(
            {
                "name": str(eta_v),
                "mid_overrides": mid_overrides,
                "loop_band": mid_band,
                "eta_1": ef,
                "eta_2": ef,
                "lctc": lctc,
            }
        )
    recs_map, toks_map, el_map, _ = score_tasks_shared_prefix(
        weights, cal_tasks, branches, dev,
        shared_prefix_layers=shared_prefix_layers, batch_seqs=batch_seqs,
        capture_layer_idx=None,
        num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
    )
    wt_map, wt_toks, _ = score_wt2_shared_prefix(
        weights, wt_cal, branches, dev,
        shared_prefix_layers=shared_prefix_layers, batch_seqs=16,
        capture_layer_idx=None,
        num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
    )
    k1_metrics = {**_summarize_recs_quick(recs_map["k1_ref"]), "wt_cal_ppl": float(wt_map["k1_ref"]["ppl"])}
    cal_grid: dict[str, dict[str, Any]] = {}
    for eta_v in prereg["calibration"]["eta_grid"]:
        ek = str(eta_v)
        cal_grid[ek] = {
            **_summarize_recs_quick(recs_map[ek]),
            "wt_cal_ppl": float(wt_map[ek]["ppl"]),
            "tokens_processed": int(toks_map[ek]),
            "elapsed_s": float(el_map[ek]),
        }
    sel = select_cal_eta(cal_grid, max_wt_ppl=wt_ppl_cap)
    tot_tok = sum(int(v) for v in toks_map.values()) + int(wt_toks)
    return {
        "k1_cal_metrics": k1_metrics,
        "cal_grid": cal_grid,
        "selected_eta": float(sel["selected_eta"]),
        "selected_cal_metrics": sel["cal_metrics"],
    }, tot_tok


def select_cal_xllm_config(
    weights: dict[str, Any],
    cal_tasks: Sequence[dict[str, Any]],
    wt_cal: Sequence[list[int]],
    subspace_info: dict[str, Any],
    prereg: dict[str, Any],
    dev: Any,
    *,
    mid_overrides: dict[int, dict[str, Any]] | None = None,
    lctc: dict[int, dict[int, Any]] | None = None,
    base_k1_cal_lans: float,
    wt_ppl_cap: float,
    shared_prefix_layers: int = 12,
    batch_seqs: int = 64,
    num_attn_heads: int = QWEN2_NUM_ATTN_HEADS,
    num_kv_heads: int = QWEN2_NUM_KV_HEADS,
    head_dim: int = QWEN2_HEAD_DIM,
) -> tuple[dict[str, Any], int]:
    """Grid-search xllm-loop (alpha_err, alpha_pre, eta_1, eta_2) strictly on cal + wt_cal."""
    x_cfg = prereg["calibration"]["xllm_loop"]
    mid_band = [int(x) for x in prereg["calibration"]["middle_band"]]
    mid_set = set(mid_band)
    q_bases = subspace_info["Q"]

    branches: list[dict[str, Any]] = []
    specs: dict[str, dict[str, float]] = {}
    for a_err in x_cfg["alpha_err_grid"]:
        for a_pre in x_cfg["alpha_pre_grid"]:
            for e1, e2 in x_cfg["eta_pair_grid"]:
                key = f"ae{a_err}_ap{a_pre}_e1{e1}_e2{e2}"
                ortho_map = {
                    l_idx: {"Q": q_bases[l_idx], "alpha_err": float(a_err), "alpha_pre": float(a_pre), "rand_u": None}
                    for l_idx in mid_band
                }
                branches.append(
                    {
                        "name": key,
                        "mid_overrides": mid_overrides,
                        "loop_band": mid_set,
                        "eta_1": float(e1),
                        "eta_2": float(e2),
                        "lctc": lctc,
                        "ortho": ortho_map,
                    }
                )
                specs[key] = {"alpha_err": float(a_err), "alpha_pre": float(a_pre), "eta_1": float(e1), "eta_2": float(e2)}

    recs_map, toks_map, _, _ = score_tasks_shared_prefix(
        weights, cal_tasks, branches, dev,
        shared_prefix_layers=shared_prefix_layers, batch_seqs=batch_seqs,
        capture_layer_idx=None,
        num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
    )
    wt_map, wt_toks, _ = score_wt2_shared_prefix(
        weights, wt_cal, branches, dev,
        shared_prefix_layers=shared_prefix_layers, batch_seqs=16,
        capture_layer_idx=None,
        num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
    )

    grid_summary: dict[str, dict[str, Any]] = {}
    eligible: list[str] = []
    for key in specs:
        m = _summarize_recs_quick(recs_map[key])
        wppl = float(wt_map[key]["ppl"])
        score = float(m["acc_norm"]) + 0.05 * (float(m["L_ans"]) - float(base_k1_cal_lans))
        grid_summary[key] = {**specs[key], **m, "wt_cal_ppl": wppl, "cal_selection_score": score}
        if wppl <= float(wt_ppl_cap):
            eligible.append(key)

    pool = eligible if eligible else list(specs.keys())
    best_key = max(
        sorted(pool),
        key=lambda k: (
            float(grid_summary[k]["cal_selection_score"]),
            float(grid_summary[k]["L_ans"]),
            -float(grid_summary[k]["wt_cal_ppl"]),
            -(abs(float(grid_summary[k]["eta_1"]) - 0.375) + abs(float(grid_summary[k]["eta_2"]) - 0.375)),
        ),
    )
    tot_tok = sum(int(v) for v in toks_map.values()) + int(wt_toks)
    return {
        "selected_key": best_key,
        "selected_spec": specs[best_key],
        "selected_cal_metrics": grid_summary[best_key],
        "eligible_count": len(eligible),
        "total_grid_count": len(specs),
        "grid_summary": grid_summary,
    }, tot_tok


def select_cal_primary_treatment(cal_treatment_scores: dict[str, dict[str, float]]) -> str:
    """Choose primary gated treatment strictly on cal before touching eval."""
    tie_pref = {"slqw_loopquant_xllm": 3, "slqw_loopquant": 2, "slqw_xllm_loop": 1}
    return max(
        TREATMENTS_ORDER,
        key=lambda t: (
            float(cal_treatment_scores[t]["cal_selection_score"]),
            float(cal_treatment_scores[t]["L_ans"]),
            tie_pref[t],
        ),
    )


def capture_bf16_cal_trajectories(
    bf16_weights: dict[str, Any],
    cal_seqs: Sequence[list[int]],
    prereg: dict[str, Any],
    dev: Any,
    *,
    eta_cal: float,
    batch_seqs: int = 32,
    num_attn_heads: int = QWEN2_NUM_ATTN_HEADS,
    num_kv_heads: int = QWEN2_NUM_KV_HEADS,
    head_dim: int = QWEN2_HEAD_DIM,
) -> dict[str, Any]:
    """Capture BF16 layer outputs across L12..L15 on cal sequences for LoopQuant LCTC distillation."""
    import torch

    mid_band = [int(x) for x in prereg["calibration"]["middle_band"]]
    first_mid = min(mid_band)
    w_emb = bf16_weights["w_emb"]
    inv_freq = bf16_weights["inv_freq"]
    layers = bf16_weights["layers"]

    k1_out: dict[int, list[Any]] = {l_idx: [] for l_idx in mid_band}
    k2_out: dict[int, list[Any]] = {l_idx: [] for l_idx in mid_band}
    tot_tokens = 0

    with torch.no_grad():
        for b0 in range(0, len(cal_seqs), batch_seqs):
            b_seqs = cal_seqs[b0 : b0 + batch_seqs]
            bsz = len(b_seqs)
            max_len = max(len(s) for s in b_seqs)
            in_mat = torch.full((bsz, max_len), QWEN2_PAD_TOKEN_ID, device=dev, dtype=torch.long)
            for ri, seq in enumerate(b_seqs):
                in_mat[ri, : len(seq)] = torch.tensor(seq, device=dev, dtype=torch.long)
                tot_tokens += len(seq)
            cos, sin = _rope_cos_sin(max_len, inv_freq, bsz)
            h_pre, _ = eval_branch_layer_range(
                w_emb[in_mat], layers, 0, first_mid, cos, sin,
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
            h_k1 = h_pre
            h_k2 = h_pre
            for l_idx in mid_band:
                h_k1, _ = eval_branch_layer_range(
                    h_k1, layers, l_idx, l_idx + 1, cos, sin, loop_band=set(),
                    num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
                )
                k1_out[l_idx].append(h_k1.detach().to(torch.float16).cpu())
                h_k2, _ = eval_branch_layer_range(
                    h_k2, layers, l_idx, l_idx + 1, cos, sin,
                    loop_band={l_idx}, eta_1=eta_cal, eta_2=eta_cal,
                    num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
                )
                k2_out[l_idx].append(h_k2.detach().to(torch.float16).cpu())
            del in_mat, cos, sin, h_pre, h_k1, h_k2

    return {"k1_out": k1_out, "k2_out": k2_out, "tokens_processed": tot_tokens}


# ---------------------------------------------------------------------------
# Pure-Stdlib Statistical Primitives & Exact Verdict Derivation
# ---------------------------------------------------------------------------

def _ranks(vals: Sequence[float]) -> list[float]:
    indexed = sorted(enumerate(vals), key=lambda kv: kv[1])
    ranks = [0.0] * len(vals)
    i = 0
    while i < len(indexed):
        j = i + 1
        while j < len(indexed) and indexed[j][1] == indexed[i][1]:
            j += 1
        avg_r = 0.5 * float(i + j - 1) + 1.0
        for k in range(i, j):
            ranks[indexed[k][0]] = avg_r
        i = j
    return ranks


def compute_pearson(xs: Sequence[float], ys: Sequence[float]) -> float:
    _require(len(xs) == len(ys) and len(xs) >= 2, "Need >=2 paired samples for Pearson")
    mx = sum(xs) / float(len(xs))
    my = sum(ys) / float(len(ys))
    num = sum((a - mx) * (b - my) for a, b in zip(xs, ys))
    dx = math.sqrt(sum((a - mx) ** 2 for a in xs))
    dy = math.sqrt(sum((b - my) ** 2 for b in ys))
    if dx <= 0.0 or dy <= 0.0:
        return 0.0
    return _require_finite(num / (dx * dy), "pearson")


def compute_spearman(xs: Sequence[float], ys: Sequence[float]) -> float:
    return compute_pearson(_ranks(xs), _ranks(ys))


def paired_sign_flip_p(
    vals_better: Sequence[float],
    vals_worse: Sequence[float],
    *,
    seed: int,
    n_perm: int = 10000,
) -> dict[str, Any]:
    """One-sided exact paired sign-flip permutation test on diffs (better - worse)."""
    _require(len(vals_better) == len(vals_worse) and len(vals_better) >= 4, "Need >=4 paired values")
    diffs = [float(a) - float(b) for a, b in zip(vals_better, vals_worse)]
    n = len(diffs)
    obs = sum(diffs) / float(n)
    nonzero = [d for d in diffs if d != 0.0]
    gains = sum(1 for d in diffs if d > 0.0)
    losses = sum(1 for d in diffs if d < 0.0)
    if not nonzero:
        return {"n": n, "mean_delta": obs, "gains": gains, "losses": losses, "p_one_sided": 1.0}
    rng = random.Random(int(seed))
    ge_cnt = 0
    obs_thresh = obs * float(n) - 1e-12
    for _ in range(int(n_perm)):
        s = 0.0
        for d in nonzero:
            s += d if (rng.getrandbits(1) == 1) else -d
        if s >= obs_thresh:
            ge_cnt += 1
    p_val = float(ge_cnt + 1) / float(int(n_perm) + 1)
    return {
        "n": n,
        "mean_delta": _require_finite(obs, "mean_delta"),
        "gains": gains,
        "losses": losses,
        "p_one_sided": _require_finite(p_val, "p_one_sided"),
    }


def _summarize_arm_eval_vecs(arm_d: dict[str, Any]) -> dict[str, float]:
    n = len(arm_d["acc_norm"])
    _require(n >= 4, "Empty eval arm vectors")
    out: dict[str, float] = {
        "n": float(n),
        "acc_01": sum(float(x) for x in arm_d["acc_01"]) / float(n),
        "acc_norm": sum(float(x) for x in arm_d["acc_norm"]) / float(n),
        "ans_acc_tok": sum(float(x) for x in arm_d["ans_acc_tok"]) / float(n),
        "L_ans": sum(float(x) for x in arm_d["L_ans"]) / float(n),
        "L_choice_margin": sum(float(x) for x in arm_d["L_choice_margin"]) / float(n),
        "NLL_unif": sum(float(x) for x in arm_d["NLL_unif"]) / float(n),
        "h15_cos_drift": sum(float(x) for x in arm_d["h15_cos_drift"]) / float(n),
    }
    return {k: _require_finite(v, f"arm_summary.{k}") for k, v in out.items()}


def _suite_breakdown(arm_d: dict[str, Any], suites: Sequence[str]) -> dict[str, dict[str, float]]:
    out: dict[str, dict[str, float]] = {}
    for s_name in ("arc_easy", "arc_challenge", "s200_mcq"):
        idxs = [i for i, s in enumerate(suites) if s == s_name]
        if not idxs:
            continue
        k = float(len(idxs))
        out[s_name] = {
            "n": float(len(idxs)),
            "acc_norm": sum(float(arm_d["acc_norm"][i]) for i in idxs) / k,
            "L_ans": sum(float(arm_d["L_ans"][i]) for i in idxs) / k,
            "L_choice_margin": sum(float(arm_d["L_choice_margin"][i]) for i in idxs) / k,
            "h15_cos_drift": sum(float(arm_d["h15_cos_drift"][i]) for i in idxs) / k,
        }
    return out


def derive_verdict_from_outcomes(
    prereg: dict[str, Any],
    prereg_sha: str,
    outcomes: dict[str, Any],
    outcomes_sha: str,
    *,
    sqnr_summary: dict[str, Any],
    calibration_summary: dict[str, Any],
    nvml_telemetry: dict[str, Any],
    runtime_stats: dict[str, Any],
    hygiene_status: dict[str, Any],
    sanity_checks: dict[str, Any],
) -> dict[str, Any]:
    """Deterministically derive KG-1..KG-4 and final Stage-1 verdict from locked outcomes."""
    suites = list(outcomes["suites"])
    n_eval = len(suites)
    kg_cfg = prereg["kill_gates"]
    kg1_c = kg_cfg["KG-1"]
    kg2_c = kg_cfg["KG-2"]
    kg3_c = kg_cfg["KG-3"]
    kg4_c = kg_cfg["KG-4"]

    n_perm_1 = int(kg1_c["n_perm"])
    p_thr_1 = float(kg1_c["p_threshold"])
    min_gain = float(kg1_c["min_acc_norm_gain_pp"]) / 100.0
    max_k1_drop = float(kg2_c["max_k1_acc_norm_drop_pp"]) / 100.0
    max_wt_delta = float(kg2_c["max_wt2_ppl_delta"])
    min_drift_cut = float(kg3_c["min_cosine_drift_reduction_frac"])
    n_perm_3 = int(kg3_c["n_perm"])
    p_thr_3 = float(kg3_c["p_threshold"])

    eval_arms = outcomes["eval_arms"]
    wt2_arms = outcomes["wt2_arms"]

    arm_summaries: dict[str, dict[str, Any]] = {}
    for aname, avec in eval_arms.items():
        s = _summarize_arm_eval_vecs(avec)
        s["wt2_ppl"] = float(wt2_arms[aname]["ppl"])
        s["wt2_nll"] = float(wt2_arms[aname]["nll"])
        if "wt2_h15_cos_drift" in wt2_arms[aname]:
            s["wt2_h15_cos_drift"] = float(wt2_arms[aname]["wt2_h15_cos_drift"])
        s["suites"] = _suite_breakdown(avec, suites)
        arm_summaries[aname] = s

    # Reference BF16 & SiliQwen 2.0 Baseline K=2 vs K=1 paired tests
    ref_tests = {
        "bf16_k2_vs_k1_acc_norm": paired_sign_flip_p(eval_arms["bf16_k2"]["acc_norm"], eval_arms["bf16_k1"]["acc_norm"], seed=int(kg1_c["perm_seed_base"]) + 1, n_perm=n_perm_1),
        "bf16_k2_vs_k1_L_ans": paired_sign_flip_p(eval_arms["bf16_k2"]["L_ans"], eval_arms["bf16_k1"]["L_ans"], seed=int(kg1_c["perm_seed_base"]) + 2, n_perm=n_perm_3),
        "bf16_k2_vs_k1_L_margin": paired_sign_flip_p(eval_arms["bf16_k2"]["L_choice_margin"], eval_arms["bf16_k1"]["L_choice_margin"], seed=int(kg1_c["perm_seed_base"]) + 3, n_perm=n_perm_3),
        "slqw_base_k2_vs_k1_acc_norm": paired_sign_flip_p(eval_arms["slqw_base_k2"]["acc_norm"], eval_arms["slqw_base_k1"]["acc_norm"], seed=int(kg1_c["perm_seed_base"]) + 4, n_perm=n_perm_1),
        "slqw_base_k2_vs_k1_L_ans": paired_sign_flip_p(eval_arms["slqw_base_k2"]["L_ans"], eval_arms["slqw_base_k1"]["L_ans"], seed=int(kg1_c["perm_seed_base"]) + 5, n_perm=n_perm_3),
    }

    base_drift = float(arm_summaries["slqw_base_k2"]["h15_cos_drift"])
    base_k1_acc = float(arm_summaries["slqw_base_k1"]["acc_norm"])
    base_k1_wt2 = float(arm_summaries["slqw_base_k1"]["wt2_ppl"])
    base_k2_wt2 = float(arm_summaries["slqw_base_k2"]["wt2_ppl"])
    bf16_gain = float(arm_summaries["bf16_k2"]["acc_norm"]) - float(arm_summaries["bf16_k1"]["acc_norm"])

    tmap = prereg["arms"]["treatment_null_map"]
    treatment_evals: dict[str, Any] = {}
    for t_idx, tname in enumerate(TREATMENTS_ORDER):
        cfg_t = tmap[tname]
        k1_a = str(cfg_t["k1_arm"])
        k2_a = str(cfg_t["k2_arm"])
        nk2_a = str(cfg_t["null_k2_arm"])
        sbase = int(kg1_c["perm_seed_base"]) + 10 * (t_idx + 1)

        p_k2_k1_acc = paired_sign_flip_p(eval_arms[k2_a]["acc_norm"], eval_arms[k1_a]["acc_norm"], seed=sbase + 1, n_perm=n_perm_1)
        p_k2_base_acc = paired_sign_flip_p(eval_arms[k2_a]["acc_norm"], eval_arms["slqw_base_k2"]["acc_norm"], seed=sbase + 2, n_perm=n_perm_1)
        p_k2_null_acc = paired_sign_flip_p(eval_arms[k2_a]["acc_norm"], eval_arms[nk2_a]["acc_norm"], seed=sbase + 3, n_perm=n_perm_1)

        s3base = int(kg3_c["perm_seed_base"]) + 10 * (t_idx + 1)
        p_k2_k1_lans = paired_sign_flip_p(eval_arms[k2_a]["L_ans"], eval_arms[k1_a]["L_ans"], seed=s3base + 1, n_perm=n_perm_3)
        p_k2_k1_margin = paired_sign_flip_p(eval_arms[k2_a]["L_choice_margin"], eval_arms[k1_a]["L_choice_margin"], seed=s3base + 2, n_perm=n_perm_3)
        p_drift_cut = paired_sign_flip_p(eval_arms["slqw_base_k2"]["h15_cos_drift"], eval_arms[k2_a]["h15_cos_drift"], seed=s3base + 3, n_perm=n_perm_3)

        t_drift = float(arm_summaries[k2_a]["h15_cos_drift"])
        drift_cut_frac = (base_drift - t_drift) / max(base_drift, 1e-12)
        k1_acc_delta = float(arm_summaries[k1_a]["acc_norm"]) - base_k1_acc
        k1_wt2_delta = float(arm_summaries[k1_a]["wt2_ppl"]) - base_k1_wt2
        k2_wt2_delta = float(arm_summaries[k2_a]["wt2_ppl"]) - base_k2_wt2

        kg1_pass = bool(
            float(p_k2_k1_acc["mean_delta"]) >= min_gain
            and float(p_k2_k1_acc["p_one_sided"]) < p_thr_1
            and float(p_k2_base_acc["mean_delta"]) > 0.0
            and float(p_k2_base_acc["p_one_sided"]) < p_thr_1
            and float(p_k2_null_acc["mean_delta"]) > 0.0
            and float(p_k2_null_acc["p_one_sided"]) < p_thr_1
        )
        kg2_pass = bool(
            k1_acc_delta >= -max_k1_drop
            and k1_wt2_delta <= max_wt_delta
            and k2_wt2_delta <= max_wt_delta
        )
        kg3_pass = bool(
            drift_cut_frac >= min_drift_cut
            and float(p_k2_k1_lans["mean_delta"]) > 0.0
            and float(p_k2_k1_lans["p_one_sided"]) < p_thr_3
        )

        spear_bf16 = compute_spearman(eval_arms[k2_a]["L_ans"], eval_arms["bf16_k2"]["L_ans"])
        pears_bf16 = compute_pearson(eval_arms[k2_a]["L_ans"], eval_arms["bf16_k2"]["L_ans"])
        gap_recovery_ratio = (float(p_k2_k1_acc["mean_delta"]) / bf16_gain) if abs(bf16_gain) > 1e-9 else 0.0

        treatment_evals[tname] = {
            "k1_arm": k1_a,
            "k2_arm": k2_a,
            "null_k2_arm": nk2_a,
            "kg1_pass": kg1_pass,
            "kg2_pass": kg2_pass,
            "kg3_pass": kg3_pass,
            "delta_k2_vs_k1_acc_norm": float(p_k2_k1_acc["mean_delta"]),
            "gap_recovery_ratio_vs_bf16": gap_recovery_ratio,
            "k1_acc_norm_delta_vs_base": k1_acc_delta,
            "k1_wt2_ppl_delta_vs_base": k1_wt2_delta,
            "k2_wt2_ppl_delta_vs_base": k2_wt2_delta,
            "h15_cos_drift": t_drift,
            "h15_cos_drift_reduction_frac": drift_cut_frac,
            "spearman_L_ans_vs_bf16_k2": spear_bf16,
            "pearson_L_ans_vs_bf16_k2": pears_bf16,
            "tests": {
                "k2_vs_k1_acc_norm": {**p_k2_k1_acc, "p_bonf_3x": min(1.0, 3.0 * float(p_k2_k1_acc["p_one_sided"]))},
                "k2_vs_base_k2_acc_norm": {**p_k2_base_acc, "p_bonf_3x": min(1.0, 3.0 * float(p_k2_base_acc["p_one_sided"]))},
                "k2_vs_null_k2_acc_norm": {**p_k2_null_acc, "p_bonf_3x": min(1.0, 3.0 * float(p_k2_null_acc["p_one_sided"]))},
                "k2_vs_k1_L_ans": {**p_k2_k1_lans, "p_bonf_3x": min(1.0, 3.0 * float(p_k2_k1_lans["p_one_sided"]))},
                "k2_vs_k1_L_choice_margin": {**p_k2_k1_margin, "p_bonf_3x": min(1.0, 3.0 * float(p_k2_k1_margin["p_one_sided"]))},
                "drift_vs_base_k2": p_drift_cut,
            },
        }

    primary_t = str(calibration_summary["cal_selected_treatment"])
    _require(primary_t in treatment_evals, f"Unknown cal_selected_treatment: {primary_t}")
    pt = treatment_evals[primary_t]

    # KG-4 Hardware / NVML / Hygiene
    nvml_ok = bool(
        nvml_telemetry.get("provenance_tag") == prereg["immutable_anchors"]["energy_power_status"]
        and nvml_telemetry.get("disclaimer") == NVML_DISCLAIMER
        and int(nvml_telemetry.get("nvml_samples", 0)) >= int(prereg["immutable_anchors"]["nvml_min_samples"])
        and float(nvml_telemetry.get("nvml_hz", 0.0)) >= float(prereg["immutable_anchors"]["nvml_min_hz"])
        and float(nvml_telemetry.get("nvml_avg_power_w", 0.0)) > 0.0
        and float(nvml_telemetry.get("energy_j_per_tok", 0.0)) > 0.0
        and float(nvml_telemetry.get("energy_tok_per_j", 0.0)) > 0.0
        and float(nvml_telemetry.get("energy_wh_run", 0.0)) > 0.0
    )
    hyg_ok = bool(
        hygiene_status.get("py_ast_clean") is True
        and int(hygiene_status.get("ast_dup_def_count", -1)) == 0
        and hygiene_status.get("zero_bare_asserts") is True
        and hygiene_status.get("zero_backprop_calls") is True
        and hygiene_status.get("zero_home_leaks_py") is True
        and hygiene_status.get("zero_home_leaks_dir") is True
        and hygiene_status.get("zero_crlf_py") is True
        and hygiene_status.get("zero_crlf_dir") is True
        and hygiene_status.get("zero_pycache") is True
    )
    kg4_pass = bool(
        float(runtime_stats["peak_vram_gib"]) < float(kg4_c["max_vram_gib"])
        and int(runtime_stats["cuda_alloc_after_bytes"]) == 0
        and nvml_ok
        and hyg_ok
        and n_eval >= int(kg1_c["min_eval_items"])
    )

    kill_gates = {
        "KG-1": bool(pt["kg1_pass"]),
        "KG-2": bool(pt["kg2_pass"]),
        "KG-3": bool(pt["kg3_pass"]),
        "KG-4": bool(kg4_pass),
    }

    any_bonf_win = any(
        float(te["tests"]["k2_vs_base_k2_acc_norm"]["mean_delta"]) > 0.0
        and float(te["tests"]["k2_vs_base_k2_acc_norm"]["p_bonf_3x"]) < 0.05
        and float(te["tests"]["k2_vs_null_k2_acc_norm"]["mean_delta"]) > 0.0
        and float(te["tests"]["k2_vs_null_k2_acc_norm"]["p_bonf_3x"]) < 0.05
        for te in treatment_evals.values()
    )
    any_drift_win = any(
        float(te["h15_cos_drift_reduction_frac"]) >= min_drift_cut for te in treatment_evals.values()
    )

    if all(kill_gates.values()):
        decision = "PROMOTE_TO_STAGE2"
        overall_pass = True
    elif kill_gates["KG-4"] and kill_gates["KG-2"] and (
        kill_gates["KG-1"] or kill_gates["KG-3"] or any_drift_win or any_bonf_win
    ):
        decision = "PARTIAL_UNLOCK"
        overall_pass = False
    else:
        decision = "FALSIFIED"
        overall_pass = False

    best_eval_t = max(
        TREATMENTS_ORDER,
        key=lambda t: (float(arm_summaries[tmap[t]["k2_arm"]]["acc_norm"]), float(arm_summaries[tmap[t]["k2_arm"]]["L_ans"])),
    )

    return {
        "schema": "aletheia.verdict.w25.s210_loopquant_siliqwen.v1",
        "track": TRACK_NAME,
        "experiment": EXPERIMENT_ID,
        "model": str(prereg["model"]),
        "model_snapshot": str(prereg["model_snapshot"]),
        "siliqwen2_slqw_filename": str(prereg["siliqwen2_slqw_filename"]),
        "siliqwen2_slqw_sha256": str(prereg["siliqwen2_slqw_sha256"]),
        "prereg_sha256": prereg_sha,
        "paired_outcomes_sha256": outcomes_sha,
        "eval_item_count": n_eval,
        "decision": decision,
        "overall_pass": overall_pass,
        "cal_selected_treatment": primary_t,
        "eval_best_treatment": best_eval_t,
        "kill_gates": kill_gates,
        "gate_verification_scope": {
            "check_mode_verified": [
                "preregistration_md_sha256_pin",
                "paired_outcomes_sha256_integrity",
                "exact_paired_permutation_pvalues_10000",
                "kill_gates_kg1_kg2_kg3_kg4_rederivation",
                "stage1_report_md_exact_parity",
                "ast_dup_def_and_track_hygiene",
            ],
            "live_gpu_measured_immutable": [
                "bf16_and_siliqwen2_model_forward_scores",
                "cal_only_loopquant_and_xllm_loop_calibration",
                "eval_h15_cosine_drift_fp64",
                "wt2_eval_perplexity",
                "nvml_live_power_and_energy_telemetry",
                "peak_vram_and_post_teardown_zero_cuda_alloc",
            ],
            "offline_pure_stdlib_check": True,
        },
        "arm_summaries": arm_summaries,
        "reference_tests": ref_tests,
        "treatment_evaluations": treatment_evals,
        "calibration_summary": calibration_summary,
        "sqnr_summary": sqnr_summary,
        "sanity_checks": sanity_checks,
        "nvml_telemetry": nvml_telemetry,
        "runtime_stats": runtime_stats,
        "hygiene_status": hygiene_status,
    }


def render_stage1_report(v: dict[str, Any]) -> str:
    """Deterministically render STAGE1_REPORT.md directly from STAGE1_VERDICT.json."""
    kg = v["kill_gates"]
    arms = v["arm_summaries"]
    te_all = v["treatment_evaluations"]
    pt_name = v["cal_selected_treatment"]
    pt = te_all[pt_name]
    nv = v["nvml_telemetry"]
    rt = v["runtime_stats"]
    cal = v["calibration_summary"]
    ref = v["reference_tests"]

    lines: list[str] = [
        f"# Track S210 Stage-1 Report (`{v['experiment']}`: `LoopQuant` + `xllm-loop` on `SiliQwen 2.0`)",
        "",
        f"- **Models:** BF16 `{v['model']}` (`{v['model_snapshot']}`) & quantized `SiliQwen 2.0` (`{v['siliqwen2_slqw_filename']}`, `rot_mode=1`, `4.7304 bpw`)",
        f"- **PREREGISTRATION.md SHA-256:** `{v['prereg_sha256']}` | **Paired Outcomes SHA-256:** `{v['paired_outcomes_sha256']}`",
        f"- **Decision:** `{v['decision']}` (`overall_pass={v['overall_pass']}`)",
        f"- **Primary (`cal`-selected) Treatment:** `{pt_name}` (eval-best: `{v['eval_best_treatment']}`)",
        f"- **Kill Gates:** `KG-1={kg['KG-1']}`, `KG-2={kg['KG-2']}`, `KG-3={kg['KG-3']}`, `KG-4={kg['KG-4']}`",
        f"- **Bitwidth / Storage Budget:** `LoopQuant` overhead `+{cal['loopquant_diagnostics']['overhead_bpw']:.5f} bpw` (`{cal['loopquant_diagnostics']['total_overhead_bytes']:,} B`), `xllm-loop` `Q_l` overhead `+{cal['xllm_base_subspace']['overhead_bpw']:.5f} bpw` (`{cal['xllm_base_subspace']['total_fp16_bytes']:,} B`); exact `U1_G32` 4-bit weights on `L12..L15`, `backprop_bytes=0 B`.",
        "",
        f"## 1. Held-Out Eval Summary (`N_eval={v['eval_item_count']}`: ARC-Easy `800` + ARC-Challenge `300` + S200 `64` + WT2 `32x128`)",
        "",
        "| Arm | `acc_norm` | `acc_01` | `L_ans` | `L_margin` | `NLL_unif` | `WT2 PPL` | `H15 Cos Drift` |",
        "|---|---:|---:|---:|---:|---:|---:|---:|",
    ]
    arm_order = (
        "bf16_k1", "bf16_k2",
        "slqw_base_k1", "slqw_base_k2",
        "slqw_loopquant_k1", "slqw_loopquant_k2",
        "slqw_xllm_loop_k2", "slqw_loopquant_xllm_k2",
        "null_shuffled_hessian_k1", "null_shuffled_hessian_k2",
        "null_random_ortho_k2", "null_combined_k2",
    )
    for aname in arm_order:
        a = arms[aname]
        lines.append(
            f"| `{aname}` | `{a['acc_norm']:.4f}` | `{a['acc_01']:.4f}` | `{a['L_ans']:.4f}` | `{a['L_choice_margin']:.4f}` | `{a['NLL_unif']:.4f}` | `{a['wt2_ppl']:.3f}` | `{a['h15_cos_drift']:.6f}` |"
        )

    lines.extend([
        "",
        "## 2. Reference Baselines & Treatment Kill-Gate Tests (`10,000` Paired Permutations)",
        "",
        f"- **BF16 Reference Ceiling:** `K=1 -> K=2` `acc_norm` `{arms['bf16_k1']['acc_norm']:.4f} -> {arms['bf16_k2']['acc_norm']:.4f}` (`{ref['bf16_k2_vs_k1_acc_norm']['mean_delta']*100:+.2f} pp`, `p={ref['bf16_k2_vs_k1_acc_norm']['p_one_sided']:.5f}`), `L_ans` `{ref['bf16_k2_vs_k1_L_ans']['mean_delta']:+.4f}` (`p={ref['bf16_k2_vs_k1_L_ans']['p_one_sided']:.5f}`), `L_margin` `{ref['bf16_k2_vs_k1_L_margin']['mean_delta']:+.4f}` (`p={ref['bf16_k2_vs_k1_L_margin']['p_one_sided']:.5f}`).",
        f"- **SiliQwen 2.0 Baseline Obstruction:** `K=1 -> K=2` `acc_norm` `{arms['slqw_base_k1']['acc_norm']:.4f} -> {arms['slqw_base_k2']['acc_norm']:.4f}` (`{ref['slqw_base_k2_vs_k1_acc_norm']['mean_delta']*100:+.2f} pp`, `p={ref['slqw_base_k2_vs_k1_acc_norm']['p_one_sided']:.5f}`), `L_ans` `{ref['slqw_base_k2_vs_k1_L_ans']['mean_delta']:+.4f}` (`p={ref['slqw_base_k2_vs_k1_L_ans']['p_one_sided']:.5f}`).",
        "",
        "| Treatment | `KG-1/2/3` | `d_acc(K2-K1)` (`p`) | `vs Base K2` (`p`) | `vs Matched Null` (`p`) | `K1 d_acc` / `WT2 dPPL (K1/K2)` | `H15 Drift Cut` | `d_L_ans (K2-K1)` (`p`) | `rho(L_ans)` |",
        "|---|---|---|---|---|---|---|---|---:|",
    ])
    for tname in TREATMENTS_ORDER:
        t = te_all[tname]
        ts = t["tests"]
        tag = f"**{tname}**" if tname == pt_name else tname
        lines.append(
            f"| `{tag}` | `{t['kg1_pass']}/{t['kg2_pass']}/{t['kg3_pass']}` "
            f"| `{ts['k2_vs_k1_acc_norm']['mean_delta']*100:+.2f} pp` (`{ts['k2_vs_k1_acc_norm']['p_one_sided']:.5f}`) "
            f"| `{ts['k2_vs_base_k2_acc_norm']['mean_delta']*100:+.2f} pp` (`{ts['k2_vs_base_k2_acc_norm']['p_one_sided']:.5f}`) "
            f"| `{ts['k2_vs_null_k2_acc_norm']['mean_delta']*100:+.2f} pp` (`{ts['k2_vs_null_k2_acc_norm']['p_one_sided']:.5f}`) "
            f"| `{t['k1_acc_norm_delta_vs_base']*100:+.2f} pp` / `{t['k1_wt2_ppl_delta_vs_base']:+.3f}` / `{t['k2_wt2_ppl_delta_vs_base']:+.3f}` "
            f"| `{t['h15_cos_drift_reduction_frac']*100:+.2f}%` "
            f"| `{ts['k2_vs_k1_L_ans']['mean_delta']:+.4f}` (`{ts['k2_vs_k1_L_ans']['p_one_sided']:.5f}`) "
            f"| `{t['spearman_L_ans_vs_bf16_k2']:.4f}` |"
        )

    lines.extend([
        "",
        "## 3. Suite Breakdown & Calibration Diagnostics",
        "",
        "| Arm | `ARC-Easy acc_norm` | `ARC-Chal acc_norm` | `S200 acc_norm` | `WT2 H15 Drift` |",
        "|---|---:|---:|---:|---:|",
    ])
    for aname in ("bf16_k1", "bf16_k2", "slqw_base_k1", "slqw_base_k2", "slqw_loopquant_k1", "slqw_loopquant_k2", "slqw_xllm_loop_k2", "slqw_loopquant_xllm_k2", "null_shuffled_hessian_k2", "null_random_ortho_k2", "null_combined_k2"):
        a = arms[aname]
        su = a["suites"]
        ae = su.get("arc_easy", {}).get("acc_norm", 0.0)
        ac = su.get("arc_challenge", {}).get("acc_norm", 0.0)
        s2 = su.get("s200_mcq", {}).get("acc_norm", 0.0)
        wd = a.get("wt2_h15_cos_drift", 0.0)
        lines.append(f"| `{aname}` | `{ae:.4f}` | `{ac:.4f}` | `{s2:.4f}` | `{wd:.6f}` |")

    lines.extend([
        "",
        "## 4. Hardware Resources, Live NVML Telemetry (`KG-4`), & Scope",
        "",
        f"- **Primary Treatment Summary (`{pt_name}`):** `K=2 - K=1` = `{pt['delta_k2_vs_k1_acc_norm']*100:+.2f} pp` (BF16 gap recovery ratio = `{pt['gap_recovery_ratio_vs_bf16']:.3f}`), `H15` cosine drift cut = `{pt['h15_cos_drift_reduction_frac']*100:+.2f}%` (`p={pt['tests']['drift_vs_base_k2']['p_one_sided']:.5f}`), `L_choice_margin(K2-K1)` = `{pt['tests']['k2_vs_k1_L_choice_margin']['mean_delta']:+.4f}` (`p={pt['tests']['k2_vs_k1_L_choice_margin']['p_one_sided']:.5f}`).",
        f"- **Selected `cal` Hyperparameters:** `eta_bf16={cal['eta_bf16']}`, `eta_base={cal['eta_base']}`, `eta_lq={cal['eta_lq']}`, `xllm_base={cal['xllm_base_selected']}`, `xllm_lq={cal['xllm_lq_selected']}`.",
        f"- **Resources:** `peak_vram_gib={rt['peak_vram_gib']:.3f}`, `cuda_alloc_after_bytes={rt['cuda_alloc_after_bytes']} B`, `total_tokens={rt['total_tokens_processed']}`.",
        f"- **Live NVML (`{nv['provenance_tag']}`):** `{nv['nvml_avg_power_w']:.2f} W`, `{nv['energy_j_per_tok']:.5f} J/tok`, `{nv['energy_tok_per_j']:.2f} tok/J`, `{nv['energy_wh_run']:.6f} Wh`, `peak={nv['gpu_temp_c']:.1f} C` (`{nv['nvml_samples']}` samples @ `{nv['nvml_hz']:.1f} Hz`) — {nv['disclaimer']}",
        "- **Verification Scope:** `--check` verifies `PREREGISTRATION.md` SHA-256, `paired_outcomes.json` SHA-256, 10,000-perm `KG-1..KG-4` re-derivation, `STAGE1_REPORT.md` exact parity, and AST/text hygiene offline in pure stdlib; GPU forward scores, calibration, drift, WT2, VRAM, and NVML are immutable live-GPU measurements.",
        "",
    ])
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# CPU Selftest (Pure Stdlib) & Torch Selftest (Mock Model, 0 VRAM Leak)
# ---------------------------------------------------------------------------

def run_cpu_selftest() -> int:
    tdir = _track_dir()
    prereg, prereg_sha = load_prereg_from_markdown(tdir / PREREG_FILENAME)
    _require(prereg_sha == PINNED_PREREG_SHA256, f"PREREGISTRATION.md SHA mismatch: {prereg_sha}")
    hyg_py = scan_python_ast_and_hygiene(Path(__file__).resolve())
    hyg_dir = scan_track_text_hygiene(tdir)

    # 1) Exact rational Had.16.3 orthogonality H * H^T = I and H^T * H = I
    hq = had163_matrix_q()
    for i in range(16):
        for j in range(16):
            dot_r = sum(hq[i][k] * hq[j][k] for k in range(16))
            dot_c = sum(hq[k][i] * hq[k][j] for k in range(16))
            exp = Fraction(1, 1) if i == j else Fraction(0, 1)
            _require(dot_r == exp and dot_c == exp, f"Had.16.3 non-orthogonal at ({i},{j})")

    # 2) Exact paired permutation tests (10,000 perms)
    p_sig = paired_sign_flip_p([1.0] * 16, [0.0] * 16, seed=210001, n_perm=10000)
    _require(p_sig["mean_delta"] == 1.0 and p_sig["p_one_sided"] < 0.001, f"Bad strong signal p: {p_sig}")
    p_zero = paired_sign_flip_p([0.5] * 12, [0.5] * 12, seed=210002, n_perm=10000)
    _require(p_zero["mean_delta"] == 0.0 and p_zero["p_one_sided"] == 1.0, f"Bad zero diff p: {p_zero}")
    p_neg = paired_sign_flip_p([0.0] * 16, [1.0] * 16, seed=210003, n_perm=10000)
    _require(p_neg["mean_delta"] == -1.0 and p_neg["p_one_sided"] > 0.99, f"Bad neg signal p: {p_neg}")

    # 3) Spearman / Pearson exactness
    _require(abs(compute_spearman([1.0, 2.0, 3.0, 4.0], [10.0, 20.0, 30.0, 40.0]) - 1.0) < 1e-12, "Bad Spearman +1")
    _require(abs(compute_spearman([1.0, 2.0, 3.0, 4.0], [40.0, 30.0, 20.0, 10.0]) + 1.0) < 1e-12, "Bad Spearman -1")

    # 4) Negative controls on strict JSON parser & verdict kill-gate fail-closed transitions
    bad_dup = False
    try:
        parse_json_bytes_strict(b'{"a":1,"a":2}', "dup_test")
    except GateFailureError:
        bad_dup = True
    _require(bad_dup, "Strict JSON failed to reject duplicate key")

    bad_nan = False
    try:
        parse_json_bytes_strict(b'{"a":NaN}', "nan_test")
    except GateFailureError:
        bad_nan = True
    _require(bad_nan, "Strict JSON failed to reject NaN")

    # Synthetic verdict gate check (PROMOTE_TO_STAGE2 vs PARTIAL_UNLOCK vs FALSIFIED)
    n_syn = 1164
    suites_syn = ["arc_easy"] * 800 + ["arc_challenge"] * 300 + ["s200_mcq"] * 64

    def _mk_arm(acc_cnt: int, lans: float, drift: float) -> dict[str, Any]:
        acc = [1] * acc_cnt + [0] * (n_syn - acc_cnt)
        return {
            "acc_01": acc,
            "acc_norm": acc,
            "ans_acc_tok": acc,
            "L_ans": [lans] * n_syn,
            "L_choice_margin": [lans * 0.5] * n_syn,
            "NLL_unif": [2.5] * n_syn,
            "h15_cos_drift": [drift] * n_syn,
        }

    def _run_syn_verdict(lq_k2_acc: int, lq_k2_lans: float, lq_k2_drift: float, peak_vram: float) -> dict[str, Any]:
        ev = {
            "bf16_k1": _mk_arm(740, -2.80, 0.0),
            "bf16_k2": _mk_arm(780, -2.82, 0.0),
            "slqw_base_k1": _mk_arm(745, -2.83, 0.020),
            "slqw_base_k2": _mk_arm(747, -2.84, 0.020),
            "slqw_loopquant_k1": _mk_arm(745, -2.83, 0.015),
            "slqw_loopquant_k2": _mk_arm(lq_k2_acc, lq_k2_lans, lq_k2_drift),
            "slqw_xllm_loop_k2": _mk_arm(750, -2.84, 0.019),
            "slqw_loopquant_xllm_k2": _mk_arm(lq_k2_acc, lq_k2_lans, lq_k2_drift),
            "null_shuffled_hessian_k1": _mk_arm(740, -2.85, 0.021),
            "null_shuffled_hessian_k2": _mk_arm(744, -2.86, 0.021),
            "null_random_ortho_k2": _mk_arm(745, -2.85, 0.021),
            "null_combined_k2": _mk_arm(744, -2.86, 0.021),
        }
        wt = {k: {"nll": 3.2, "ppl": 24.5, "tokens": 4064, "wt2_h15_cos_drift": 0.01} for k in ev}
        out_syn = {"suites": suites_syn, "eval_arms": ev, "wt2_arms": wt}
        cal_syn = {
            "cal_selected_treatment": "slqw_loopquant_xllm",
            "eta_bf16": 0.375, "eta_base": 0.375, "eta_lq": 0.375,
            "xllm_base_selected": {"alpha_err": 0.5, "alpha_pre": 0.25, "eta_1": 0.375, "eta_2": 0.375},
            "xllm_lq_selected": {"alpha_err": 0.5, "alpha_pre": 0.25, "eta_1": 0.375, "eta_2": 0.375},
            "loopquant_diagnostics": {"overhead_bpw": 0.005, "total_overhead_bytes": 960000},
            "xllm_base_subspace": {"overhead_bpw": 0.002, "total_fp16_bytes": 393216},
        }
        nv_syn = {
            "provenance_tag": "UNCONTROLLED_LAPTOP_NOT_CLAIMED", "disclaimer": NVML_DISCLAIMER,
            "duration_s": 100.0, "tokens_processed": 100000, "nvml_samples": 10000, "nvml_hz": 100.0,
            "nvml_avg_power_w": 75.0, "energy_j_total": 7500.0, "energy_j_per_tok": 0.075,
            "energy_tok_per_j": 13.33, "energy_wh_run": 2.083, "gpu_temp_c": 70.0, "gpu_temp_mean_c": 65.0,
        }
        rt_syn = {"peak_vram_gib": peak_vram, "cuda_alloc_after_bytes": 0, "total_tokens_processed": 100000}
        return derive_verdict_from_outcomes(
            prereg, prereg_sha, out_syn, "0" * 64,
            sqnr_summary={}, calibration_summary=cal_syn,
            nvml_telemetry=nv_syn, runtime_stats=rt_syn,
            hygiene_status={**hyg_py, **hyg_dir}, sanity_checks={},
        )

    v_prom = _run_syn_verdict(780, -2.75, 0.010, 4.2)
    _require(v_prom["decision"] == "PROMOTE_TO_STAGE2" and v_prom["overall_pass"] is True, f"Expected PROMOTE: {v_prom['decision']}")
    v_part = _run_syn_verdict(780, -2.85, 0.010, 4.2)
    _require(v_part["decision"] == "PARTIAL_UNLOCK" and v_part["kill_gates"]["KG-1"] is True and v_part["kill_gates"]["KG-3"] is False, f"Expected PARTIAL: {v_part['decision']}")
    v_fail = _run_syn_verdict(745, -2.85, 0.019, 4.2)
    _require(v_fail["decision"] == "FALSIFIED" and v_fail["overall_pass"] is False, f"Expected FALSIFIED: {v_fail['decision']}")
    v_vram = _run_syn_verdict(780, -2.75, 0.010, 7.9)
    _require(v_vram["decision"] == "FALSIFIED" and v_vram["kill_gates"]["KG-4"] is False, "KG-4 failed to catch VRAM overflow")

    # Verify S200 benchmark builder determinism
    s200_a = _build_s200_style_mcq(prereg)
    s200_b = _build_s200_style_mcq(prereg)
    _require(_strict_json_eq(s200_a, s200_b), "S200 MCQ builder non-deterministic")

    print(json.dumps({
        "cpu_selftest": "PASS",
        "prereg_sha256": prereg_sha,
        "hygiene": {**hyg_py, **hyg_dir},
        "had163_exact_q_orthogonal": True,
        "negative_controls": "PASS",
    }, indent=2, sort_keys=True))
    return 0


def run_torch_selftest() -> int:
    """Verify exact math, U1_G32 GPTQ, LCTC, xllm-loop, shared-prefix parity, and 0 VRAM leak on mock tiny model."""
    import torch

    tdir = _track_dir()
    prereg, prereg_sha = load_prereg_from_markdown(tdir / PREREG_FILENAME)
    _require(prereg_sha == PINNED_PREREG_SHA256, f"PREREG SHA mismatch: {prereg_sha}")

    dev = torch.device("cuda:0") if torch.cuda.is_available() else torch.device("cpu")
    if dev.type == "cuda":
        torch.cuda.set_device(dev)
        _w = torch.empty((1,), device=dev)
        del _w
        torch.cuda.reset_peak_memory_stats(dev)

    def _run_mock_body() -> dict[str, Any]:
        g_cpu = torch.Generator(device="cpu").manual_seed(210777)
        rot = _rot_matrix_torch(dev, torch.float32)

        # 1) Had.16.3 rotate/unrotate & Hessian similarity exactness
        x_test = torch.randn((16, 64), generator=g_cpu, dtype=torch.float32).to(dev)
        x_rt = unrotate_last_dim(rotate_last_dim(x_test, rot), rot)
        rot_err = float((x_rt - x_test).abs().max().item())
        _require(rot_err < 1e-5, f"Had.16.3 roundtrip error too high: {rot_err}")

        h_raw = (x_test.T @ x_test) / 16.0
        h_rot = rotate_symmetric_hessian(h_raw, rot)
        x_r = rotate_last_dim(x_test, rot)
        h_rot_direct = (x_r.T @ x_r) / 16.0
        hess_rot_err = float((h_rot - h_rot_direct).abs().max().item())
        _require(hess_rot_err < 1e-4, f"rotate_symmetric_hessian mismatch: {hess_rot_err}")
        del x_test, x_rt, h_raw, h_rot, x_r, h_rot_direct

        # 2) Build mock tiny 6-layer Qwen2 model (d=64, interm=128, vocab=256, heads=4, kv=2, hdim=16)
        n_layers, d, interm, vocab, n_h, n_kv, hdim = 6, 64, 128, 256, 4, 2, 16
        kv_d = n_kv * hdim

        def _mk_layer() -> dict[str, Any]:
            return {
                "in_nw": torch.ones((d,), dtype=torch.bfloat16, device=dev),
                "pa_nw": torch.ones((d,), dtype=torch.bfloat16, device=dev),
                "q_bias": (torch.randn((d,), generator=g_cpu) * 0.02).to(dev, torch.bfloat16),
                "k_bias": (torch.randn((kv_d,), generator=g_cpu) * 0.02).to(dev, torch.bfloat16),
                "v_bias": (torch.randn((kv_d,), generator=g_cpu) * 0.02).to(dev, torch.bfloat16),
                "q_proj": (torch.randn((d, d), generator=g_cpu) * 0.08).to(dev, torch.bfloat16),
                "k_proj": (torch.randn((kv_d, d), generator=g_cpu) * 0.08).to(dev, torch.bfloat16),
                "v_proj": (torch.randn((kv_d, d), generator=g_cpu) * 0.08).to(dev, torch.bfloat16),
                "o_proj": (torch.randn((d, d), generator=g_cpu) * 0.08).to(dev, torch.bfloat16),
                "gate_proj": (torch.randn((interm, d), generator=g_cpu) * 0.08).to(dev, torch.bfloat16),
                "up_proj": (torch.randn((interm, d), generator=g_cpu) * 0.08).to(dev, torch.bfloat16),
                "down_proj": (torch.randn((d, interm), generator=g_cpu) * 0.08).to(dev, torch.bfloat16),
            }

        w_bf = {
            "w_emb": (torch.randn((vocab, d), generator=g_cpu) * 0.1).to(dev, torch.bfloat16),
            "final_nw": torch.ones((d,), dtype=torch.bfloat16, device=dev),
            "inv_freq": build_qwen2_rope_inv_freq(head_dim=hdim).to(dev),
            "layers": [_mk_layer() for _ in range(n_layers)],
        }

        # Create RTN-quantized mock SiliQwen copy (with quantization noise on middle layers)
        def _rtn_u1_g32(w: Any) -> Any:
            out_f, in_f = int(w.shape[0]), int(w.shape[1])
            wr = rotate_last_dim(w.float(), rot).reshape(out_f, in_f // 32, 32)
            sc = (wr.abs().amax(dim=-1, keepdim=True) / 7.0).clamp(min=1e-7).to(torch.float16).to(torch.float32)
            q = torch.clamp(torch.round(wr / sc), -8.0, 7.0)
            return unrotate_last_dim((q * sc).reshape(out_f, in_f), rot).to(torch.bfloat16)

        w_sq = {
            "w_emb": w_bf["w_emb"].clone(),
            "final_nw": w_bf["final_nw"].clone(),
            "inv_freq": w_bf["inv_freq"].clone(),
            "layers": [
                {
                    k: (_rtn_u1_g32(v) if k in LINEAR_NAMES else v.clone())
                    for k, v in lw.items()
                }
                for lw in w_bf["layers"]
            ],
        }

        mock_prereg = json.loads(json.dumps(prereg))
        mock_prereg["calibration"]["middle_band"] = [2, 3]
        mock_prereg["calibration"]["loopquant"]["gptq_block_size"] = 64
        mock_prereg["calibration"]["xllm_loop"]["subspace_rank"] = 8

        # Build mock cal & eval tasks and wt seqs
        rng_m = random.Random(210888)
        def _mk_tasks(n_t: int, pfx: str) -> list[dict[str, Any]]:
            out_t = []
            for i in range(n_t):
                p = [1] + [rng_m.randint(2, vocab - 1) for _ in range(10)]
                opts = [[rng_m.randint(2, vocab - 1), rng_m.randint(2, vocab - 1)] for _ in range(4)]
                out_t.append({
                    "item_id": f"{pfx}_{i}", "suite": "arc_easy", "family": "arc_easy",
                    "gold_idx": i % 4, "p_ids": p, "opt_a_ids": opts, "opt_chars": [5, 5, 5, 5],
                })
            return out_t

        cal_t = _mk_tasks(8, "cal")
        eval_t = _mk_tasks(8, "eval")
        wt_c = [[1] + [rng_m.randint(2, vocab - 1) for _ in range(15)] for _ in range(4)]
        cal_seqs = build_cal_token_sequences(cal_t, wt_c)

        # 3) Shared-prefix parity check (prefix=2 vs prefix=0 must match identically)
        br_test = [{"name": "k2", "loop_band": {2, 3}, "eta_1": 0.375, "eta_2": 0.375}]
        r_pre2, _, _, h_pre2 = score_tasks_shared_prefix(
            w_bf, eval_t, br_test, dev, shared_prefix_layers=2, batch_seqs=8, capture_layer_idx=3,
            return_h15_for_branch="k2", num_attn_heads=n_h, num_kv_heads=n_kv, head_dim=hdim,
        )
        r_pre0, _, _, h_pre0 = score_tasks_shared_prefix(
            w_bf, eval_t, br_test, dev, shared_prefix_layers=0, batch_seqs=8, capture_layer_idx=3,
            return_h15_for_branch="k2", num_attn_heads=n_h, num_kv_heads=n_kv, head_dim=hdim,
        )
        max_lans_diff = max(abs(a["L_ans"] - b["L_ans"]) for a, b in zip(r_pre2["k2"], r_pre0["k2"]))
        max_h_diff = float((h_pre2 - h_pre0).abs().max().item())
        _require(max_lans_diff == 0.0 and max_h_diff == 0.0, f"Shared-prefix parity failed: {max_lans_diff}/{max_h_diff}")

        # 4) Full LoopQuant + xllm-loop + matched R5 nulls pipeline on mock model
        bf_cal_refs = capture_bf16_cal_trajectories(
            w_bf, cal_seqs, mock_prereg, dev, eta_cal=0.375, batch_seqs=8,
            num_attn_heads=n_h, num_kv_heads=n_kv, head_dim=hdim,
        )
        bf_mid_cpu = {li: {k: v.detach().cpu() for k, v in w_bf["layers"][li].items()} for li in (2, 3)}
        lq_res = calibrate_loopquant_and_null(
            w_sq, bf_mid_cpu, cal_seqs, bf_cal_refs, mock_prereg, dev, eta_cal=0.375, batch_seqs=8,
            num_attn_heads=n_h, num_kv_heads=n_kv, head_dim=hdim,
        )
        sub_base = extract_xllm_error_subspace_cal(
            w_sq, bf_mid_cpu, cal_seqs, mock_prereg, dev, eta_cal=0.375, batch_seqs=8,
            null_seed=210201, num_attn_heads=n_h, num_kv_heads=n_kv, head_dim=hdim,
        )
        sub_lq = extract_xllm_error_subspace_cal(
            w_sq, bf_mid_cpu, cal_seqs, mock_prereg, dev,
            mid_overrides=lq_res["lq_mid_layers"], lctc=lq_res["lq_lctc"],
            eta_cal=0.375, batch_seqs=8, null_seed=210202,
            num_attn_heads=n_h, num_kv_heads=n_kv, head_dim=hdim,
        )

        # Verify strict non-expansiveness of apply_xllm_ortho_f32
        d2_probe = torch.randn((4, 8, d), generator=g_cpu, dtype=torch.float32).to(dev)
        h_pre_probe = torch.randn((4, 8, d), generator=g_cpu, dtype=torch.float32).to(dev)
        d2_proj = apply_xllm_ortho_f32(d2_probe, h_pre_probe, {"Q": sub_base["Q"][2], "alpha_err": 1.0, "alpha_pre": 0.5, "rand_u": None})
        norm_before = torch.linalg.vector_norm(d2_probe, dim=-1)
        norm_after = torch.linalg.vector_norm(d2_proj, dim=-1)
        _require(bool((norm_after <= norm_before + 1e-5).all().item()), "xllm-loop ortho operator violated contraction!")

        # Score all 10 SiliQwen arms on mock eval & WT2
        ortho_base = {li: {"Q": sub_base["Q"][li], "alpha_err": 0.5, "alpha_pre": 0.25, "rand_u": None} for li in (2, 3)}
        ortho_rand = {li: {"Q": sub_base["Q_rand"][li], "alpha_err": 0.5, "alpha_pre": 0.25, "rand_u": sub_base["rand_u"][li]} for li in (2, 3)}
        ortho_lq = {li: {"Q": sub_lq["Q"][li], "alpha_err": 0.5, "alpha_pre": 0.25, "rand_u": None} for li in (2, 3)}
        ortho_comb_null = {li: {"Q": sub_lq["Q_rand"][li], "alpha_err": 0.5, "alpha_pre": 0.25, "rand_u": sub_lq["rand_u"][li]} for li in (2, 3)}

        all_branches = [
            {"name": "slqw_base_k1", "loop_band": set(), "eta_1": 1.0, "eta_2": 0.0},
            {"name": "slqw_base_k2", "loop_band": {2, 3}, "eta_1": 0.375, "eta_2": 0.375},
            {"name": "slqw_loopquant_k1", "mid_overrides": lq_res["lq_mid_layers"], "lctc": lq_res["lq_lctc"], "loop_band": set(), "eta_1": 1.0, "eta_2": 0.0},
            {"name": "slqw_loopquant_k2", "mid_overrides": lq_res["lq_mid_layers"], "lctc": lq_res["lq_lctc"], "loop_band": {2, 3}, "eta_1": 0.375, "eta_2": 0.375},
            {"name": "slqw_xllm_loop_k2", "loop_band": {2, 3}, "eta_1": 0.375, "eta_2": 0.375, "ortho": ortho_base},
            {"name": "slqw_loopquant_xllm_k2", "mid_overrides": lq_res["lq_mid_layers"], "lctc": lq_res["lq_lctc"], "loop_band": {2, 3}, "eta_1": 0.375, "eta_2": 0.375, "ortho": ortho_lq},
            {"name": "null_shuffled_hessian_k1", "mid_overrides": lq_res["null_mid_layers"], "lctc": lq_res["null_lctc"], "loop_band": set(), "eta_1": 1.0, "eta_2": 0.0},
            {"name": "null_shuffled_hessian_k2", "mid_overrides": lq_res["null_mid_layers"], "lctc": lq_res["null_lctc"], "loop_band": {2, 3}, "eta_1": 0.375, "eta_2": 0.375},
            {"name": "null_random_ortho_k2", "loop_band": {2, 3}, "eta_1": 0.375, "eta_2": 0.375, "ortho": ortho_rand},
            {"name": "null_combined_k2", "mid_overrides": lq_res["null_mid_layers"], "lctc": lq_res["null_lctc"], "loop_band": {2, 3}, "eta_1": 0.375, "eta_2": 0.375, "ortho": ortho_comb_null},
        ]
        recs_all, _, _, _ = score_tasks_shared_prefix(
            w_sq, eval_t, all_branches, dev, shared_prefix_layers=2, batch_seqs=8,
            capture_layer_idx=3, ref_h15_by_item=h_pre2,
            num_attn_heads=n_h, num_kv_heads=n_kv, head_dim=hdim,
        )
        wt_all, _, _ = score_wt2_shared_prefix(
            w_sq, wt_c, all_branches, dev, shared_prefix_layers=2, batch_seqs=4,
            capture_layer_idx=3, num_attn_heads=n_h, num_kv_heads=n_kv, head_dim=hdim,
        )
        _require(len(recs_all) == 10 and len(wt_all) == 10, "Missing mock arm outputs")
        # Ensure treatments and nulls produce strictly distinct L_ans
        diff_lq_null = max(abs(a["L_ans"] - b["L_ans"]) for a, b in zip(recs_all["slqw_loopquant_k2"], recs_all["null_shuffled_hessian_k2"]))
        diff_xl_null = max(abs(a["L_ans"] - b["L_ans"]) for a, b in zip(recs_all["slqw_xllm_loop_k2"], recs_all["null_random_ortho_k2"]))
        _require(diff_lq_null > 1e-6 and diff_xl_null > 1e-6, f"Treatment identical to null: {diff_lq_null}/{diff_xl_null}")

        return {
            "device": str(dev),
            "rot_err": rot_err,
            "hess_rot_err": hess_rot_err,
            "shared_prefix_parity": "EXACT_0.0",
            "ortho_contraction_verified": True,
            "diff_lq_vs_null": diff_lq_null,
            "diff_xllm_vs_null": diff_xl_null,
            "arms_verified": len(recs_all),
        }

    res = _run_mock_body()
    gc.collect()
    alloc_after = 0
    if dev.type == "cuda":
        torch.cuda.empty_cache()
        alloc_after = int(torch.cuda.memory_allocated(dev))
    _require(alloc_after == 0, f"VRAM leak in torch-selftest: {alloc_after} B")
    print(json.dumps({"torch_selftest": "PASS", **res, "cuda_alloc_after_bytes": alloc_after}, indent=2, sort_keys=True))
    return 0


# ---------------------------------------------------------------------------
# Guarded Single-Pass Live GPU Execution & Pure-Stdlib --check
# ---------------------------------------------------------------------------

def _pack_eval_arm_compact(recs: Sequence[dict[str, Any]]) -> dict[str, Any]:
    return {
        "acc_01": [int(r["acc_01"]) for r in recs],
        "acc_norm": [int(r["acc_norm"]) for r in recs],
        "ans_acc_tok": [int(r["ans_acc_tok"]) for r in recs],
        "L_ans": [round(float(r["L_ans"]), 7) for r in recs],
        "L_choice_margin": [round(float(r["L_choice_margin"]), 7) for r in recs],
        "NLL_unif": [round(float(r["NLL_unif"]), 7) for r in recs],
        "h15_cos_drift": [round(float(r["h15_cos_drift"]), 7) for r in recs],
    }


def _verify_live_sanity(weights: dict[str, Any], tok: Any, prereg: dict[str, Any], dev: Any) -> dict[str, float]:
    import torch
    import torch.nn.functional as f_nn

    mid_band = set(int(x) for x in prereg["calibration"]["middle_band"])
    ids = encode_with_explicit_bos(tok, "Question: What is 2 + 2?\nAnswer:")
    x = torch.tensor([ids], device=dev, dtype=torch.long)
    cos, sin = _rope_cos_sin(len(ids), weights["inv_freq"], 1)
    with torch.no_grad():
        h1, _ = eval_branch_layer_range(weights["w_emb"][x], weights["layers"], 0, QWEN2_NUM_LAYERS, cos, sin, loop_band=set())
        lg1 = f_nn.linear(rms_norm_exact(h1[:, -1, :], weights["final_nw"]), weights["w_emb"]).float()
        h2, _ = eval_branch_layer_range(weights["w_emb"][x], weights["layers"], 0, QWEN2_NUM_LAYERS, cos, sin, loop_band=mid_band, eta_1=0.375, eta_2=0.375)
        lg2 = f_nn.linear(rms_norm_exact(h2[:, -1, :], weights["final_nw"]), weights["w_emb"]).float()
        _require(bool(torch.isfinite(lg1).all().item()) and bool(torch.isfinite(lg2).all().item()), "Non-finite sanity logits")
        max_d = float((lg2 - lg1).abs().max().item())
        _require(max_d > 1e-4, f"Zero/tiny K=2 vs K=1 logit delta: {max_d}")
        del h1, lg1, h2, lg2, x, cos, sin
    return {"max_logit_delta_k2_vs_k1": max_d}


def run_live_gpu() -> int:
    import torch
    from transformers import AutoTokenizer

    _require(os.environ.get("ALETHEIA_RESOURCE_GUARD_ACTIVE") == "1", "Must execute under host_resource_guard.py --exec")
    _require(torch.cuda.is_available(), "CUDA GPU required")

    tdir = _track_dir()
    prereg, prereg_sha = load_prereg_from_markdown(tdir / PREREG_FILENAME)
    _require(prereg_sha == PINNED_PREREG_SHA256, f"PREREGISTRATION.md SHA mismatch: {prereg_sha}")

    hyg_py = scan_python_ast_and_hygiene(Path(__file__).resolve())
    hyg_dir = scan_track_text_hygiene(tdir)

    snap = _model_snapshot_dir()
    tok = AutoTokenizer.from_pretrained(str(snap), local_files_only=True)
    verify_tokenizer_bos_contract(tok, QWEN2_BOS_TOKEN_ID)

    bm = load_all_benchmarks(prereg, tok)
    cal_tasks = prepare_mcq_tasks(bm["cal"], tok)
    eval_tasks = prepare_mcq_tasks(bm["eval"], tok)
    cal_seqs = build_cal_token_sequences(cal_tasks, bm["wt_cal"])
    suites = [str(t["suite"]) for t in eval_tasks]
    mid_band = [int(x) for x in prereg["calibration"]["middle_band"]]
    mid_set = set(mid_band)
    first_mid = min(mid_band)
    last_mid = max(mid_band)

    dev = torch.device("cuda:0")
    torch.cuda.set_device(dev)
    _warm = torch.empty((1,), device=dev)
    del _warm
    torch.cuda.reset_peak_memory_stats(dev)

    t_live0 = time.monotonic()

    def _prog(msg: str) -> None:
        sys.stderr.write(f"[S210 +{time.monotonic() - t_live0:6.1f}s] {msg}\n")
        sys.stderr.flush()

    def _run_all_guarded() -> dict[str, Any]:
        tot_tokens = 0
        eval_arms_packed: dict[str, Any] = {}
        wt2_arms_out: dict[str, Any] = {}
        sanity_out: dict[str, Any] = {}

        # ---------------- Phase 1: BF16 Reference Ceiling ----------------
        def _phase_bf16() -> dict[str, Any]:
            _prog("Phase 1: loading BF16 Qwen2.5-1.5B-Instruct")
            w_bf = load_all_bf16_weights(snap / "model.safetensors", dev, prereg)
            san_bf = _verify_live_sanity(w_bf, tok, prereg, dev)
            bf_cal_eta, tk_eta = run_cal_eta_grid(
                w_bf, cal_tasks, bm["wt_cal"], prereg, dev,
                shared_prefix_layers=first_mid, batch_seqs=64,
            )
            eta_bf = float(bf_cal_eta["selected_eta"])
            _prog(f"Phase 1: BF16 cal eta*={eta_bf}; running BF16 eval & WT2")

            bf_branches = [
                {"name": "bf16_k1", "loop_band": set(), "eta_1": 1.0, "eta_2": 0.0},
                {"name": "bf16_k2", "loop_band": mid_set, "eta_1": eta_bf, "eta_2": eta_bf},
            ]
            bf_recs, bf_toks, _, bf_eval_h15 = score_tasks_shared_prefix(
                w_bf, eval_tasks, bf_branches, dev,
                shared_prefix_layers=first_mid, batch_seqs=64,
                capture_layer_idx=last_mid, return_h15_for_branch="bf16_k2",
            )
            bf_wt, tk_wt, bf_wt_h15 = score_wt2_shared_prefix(
                w_bf, bm["wt_eval"], bf_branches, dev,
                shared_prefix_layers=first_mid, batch_seqs=16,
                capture_layer_idx=last_mid, return_h15_for_branch="bf16_k2",
            )
            bf_cal_refs = capture_bf16_cal_trajectories(
                w_bf, cal_seqs, prereg, dev, eta_cal=eta_bf, batch_seqs=32,
            )
            bf_mid_cpu = {li: {k: v.detach().cpu() for k, v in w_bf["layers"][li].items()} for li in mid_band}
            ref_sqnr = {
                "w_emb_512": w_bf["w_emb"][:512].detach().cpu(),
                "l0_q": w_bf["layers"][0]["q_proj"].detach().cpu(),
                "l12_q": w_bf["layers"][12]["q_proj"].detach().cpu(),
                "l27_down": w_bf["layers"][27]["down_proj"].detach().cpu(),
            }
            phase_toks = tk_eta + sum(int(v) for v in bf_toks.values()) + tk_wt + int(bf_cal_refs["tokens_processed"])
            del w_bf
            _prog("Phase 1: BF16 complete, freed GPU weights")
            return {
                "sanity": san_bf,
                "cal_eta": bf_cal_eta,
                "eta_bf": eta_bf,
                "recs": bf_recs,
                "wt": bf_wt,
                "eval_h15": bf_eval_h15,
                "wt_h15": bf_wt_h15,
                "cal_refs": bf_cal_refs,
                "mid_cpu": bf_mid_cpu,
                "ref_sqnr": ref_sqnr,
                "tokens": phase_toks,
            }

        p1 = _phase_bf16()
        gc.collect()
        torch.cuda.empty_cache()

        tot_tokens += int(p1["tokens"])
        sanity_out["bf16"] = p1["sanity"]
        for bn in ("bf16_k1", "bf16_k2"):
            eval_arms_packed[bn] = _pack_eval_arm_compact(p1["recs"][bn])
            wt2_arms_out[bn] = p1["wt"][bn]

        # ---------------- Phase 2: SiliQwen 2.0 + LoopQuant + xllm-loop + Nulls ----------------
        def _phase_slqw() -> dict[str, Any]:
            _prog("Phase 2: loading SiliQwen 2.0 (.slqw v2)")
            w_sq = load_all_slqw_weights(_siliqwen2_slqw_path(), dev, prereg)
            san_sq = _verify_live_sanity(w_sq, tok, prereg, dev)
            sqnrs = {
                "w_emb_512_sqnr_db": round(compute_sqnr_db_fp64(p1["ref_sqnr"]["w_emb_512"], w_sq["w_emb"][:512]), 3),
                "l0_q_mxfp8_sqnr_db": round(compute_sqnr_db_fp64(p1["ref_sqnr"]["l0_q"], w_sq["layers"][0]["q_proj"]), 3),
                "l12_q_base_had163_sqnr_db": round(compute_sqnr_db_fp64(p1["ref_sqnr"]["l12_q"], w_sq["layers"][12]["q_proj"]), 3),
                "l27_down_mxfp8_sqnr_db": round(compute_sqnr_db_fp64(p1["ref_sqnr"]["l27_down"], w_sq["layers"][27]["down_proj"]), 3),
            }
            p2_toks = 0

            # 1) SiliQwen 2.0 Baseline cal eta grid
            base_cal_eta, tk = run_cal_eta_grid(
                w_sq, cal_tasks, bm["wt_cal"], prereg, dev,
                shared_prefix_layers=first_mid, batch_seqs=64,
            )
            p2_toks += tk
            eta_base = float(base_cal_eta["selected_eta"])
            wt_cal_base_k2_ppl = float(base_cal_eta["selected_cal_metrics"]["wt_cal_ppl"])
            wt_cal_cap = wt_cal_base_k2_ppl + float(prereg["calibration"]["wt_cal_max_ppl_delta"])
            base_k1_cal_lans = float(base_cal_eta["k1_cal_metrics"]["L_ans"])
            _prog(f"Phase 2.1: SiliQwen baseline eta*={eta_base}; calibrating LoopQuant + null")

            # 2) LoopQuant + matched shuffled-Hessian null calibration strictly on cal
            lq_bundle = calibrate_loopquant_and_null(
                w_sq, p1["mid_cpu"], cal_seqs, p1["cal_refs"], prereg, dev,
                eta_cal=float(p1["eta_bf"]), batch_seqs=32,
            )
            sqnrs["l12_q_loopquant_had163_sqnr_db"] = round(
                compute_sqnr_db_fp64(p1["ref_sqnr"]["l12_q"], lq_bundle["lq_mid_layers"][12]["q_proj"]), 3,
            )
            sqnrs["l12_q_null_shuffled_sqnr_db"] = round(
                compute_sqnr_db_fp64(p1["ref_sqnr"]["l12_q"], lq_bundle["null_mid_layers"][12]["q_proj"]), 3,
            )
            _prog("Phase 2.2: LoopQuant calibration complete; running LoopQuant cal eta grid")

            # 3) LoopQuant cal eta grid
            lq_cal_eta, tk = run_cal_eta_grid(
                w_sq, cal_tasks, bm["wt_cal"], prereg, dev,
                mid_overrides=lq_bundle["lq_mid_layers"], lctc=lq_bundle["lq_lctc"],
                wt_ppl_cap=wt_cal_cap, shared_prefix_layers=first_mid, batch_seqs=64,
            )
            p2_toks += tk
            eta_lq = float(lq_cal_eta["selected_eta"])
            lq_k1_cal_lans = float(lq_cal_eta["k1_cal_metrics"]["L_ans"])
            _prog(f"Phase 2.3: LoopQuant eta*={eta_lq}; calibrating xllm-loop (base & LoopQuant)")

            # 4) xllm-loop subspace + cal grid on SiliQwen 2.0 Baseline (Arm 4)
            x_cfg = prereg["calibration"]["xllm_loop"]
            sub_base = extract_xllm_error_subspace_cal(
                w_sq, p1["mid_cpu"], cal_seqs, prereg, dev,
                eta_cal=eta_base, batch_seqs=32, null_seed=int(x_cfg["null_ortho_seed"]),
            )
            xllm_base_cal, tk = select_cal_xllm_config(
                w_sq, cal_tasks, bm["wt_cal"], sub_base, prereg, dev,
                base_k1_cal_lans=base_k1_cal_lans, wt_ppl_cap=wt_cal_cap,
                shared_prefix_layers=first_mid, batch_seqs=64,
            )
            p2_toks += tk

            # 5) xllm-loop subspace + cal grid on LoopQuant (Arm 5)
            sub_lq = extract_xllm_error_subspace_cal(
                w_sq, p1["mid_cpu"], cal_seqs, prereg, dev,
                mid_overrides=lq_bundle["lq_mid_layers"], lctc=lq_bundle["lq_lctc"],
                eta_cal=eta_lq, batch_seqs=32, null_seed=int(x_cfg["null_combined_ortho_seed"]),
            )
            xllm_lq_cal, tk = select_cal_xllm_config(
                w_sq, cal_tasks, bm["wt_cal"], sub_lq, prereg, dev,
                mid_overrides=lq_bundle["lq_mid_layers"], lctc=lq_bundle["lq_lctc"],
                base_k1_cal_lans=lq_k1_cal_lans, wt_ppl_cap=wt_cal_cap,
                shared_prefix_layers=first_mid, batch_seqs=64,
            )
            p2_toks += tk
            _prog("Phase 2.5: xllm-loop calibration complete; evaluating all 10 SiliQwen arms on held-out eval + WT2")

            # Select primary treatment strictly on cal before touching eval!
            lq_m = lq_cal_eta["selected_cal_metrics"]
            cal_t_scores = {
                "slqw_loopquant": {
                    "acc_norm": float(lq_m["acc_norm"]),
                    "L_ans": float(lq_m["L_ans"]),
                    "cal_selection_score": float(lq_m["acc_norm"]) + 0.05 * (float(lq_m["L_ans"]) - lq_k1_cal_lans),
                },
                "slqw_xllm_loop": {
                    "acc_norm": float(xllm_base_cal["selected_cal_metrics"]["acc_norm"]),
                    "L_ans": float(xllm_base_cal["selected_cal_metrics"]["L_ans"]),
                    "cal_selection_score": float(xllm_base_cal["selected_cal_metrics"]["cal_selection_score"]),
                },
                "slqw_loopquant_xllm": {
                    "acc_norm": float(xllm_lq_cal["selected_cal_metrics"]["acc_norm"]),
                    "L_ans": float(xllm_lq_cal["selected_cal_metrics"]["L_ans"]),
                    "cal_selection_score": float(xllm_lq_cal["selected_cal_metrics"]["cal_selection_score"]),
                },
            }
            cal_selected_treatment = select_cal_primary_treatment(cal_t_scores)

            # 6) Build all 10 SiliQwen 2.0 held-out eval branches sharing exact L0..L11
            xb_s = xllm_base_cal["selected_spec"]
            xl_s = xllm_lq_cal["selected_spec"]
            ortho_base = {li: {"Q": sub_base["Q"][li], "alpha_err": xb_s["alpha_err"], "alpha_pre": xb_s["alpha_pre"], "rand_u": None} for li in mid_band}
            ortho_rand = {li: {"Q": sub_base["Q_rand"][li], "alpha_err": xb_s["alpha_err"], "alpha_pre": xb_s["alpha_pre"], "rand_u": sub_base["rand_u"][li]} for li in mid_band}
            ortho_lq = {li: {"Q": sub_lq["Q"][li], "alpha_err": xl_s["alpha_err"], "alpha_pre": xl_s["alpha_pre"], "rand_u": None} for li in mid_band}
            ortho_comb_null = {li: {"Q": sub_lq["Q_rand"][li], "alpha_err": xl_s["alpha_err"], "alpha_pre": xl_s["alpha_pre"], "rand_u": sub_lq["rand_u"][li]} for li in mid_band}

            slqw_branches = [
                {"name": "slqw_base_k1", "loop_band": set(), "eta_1": 1.0, "eta_2": 0.0},
                {"name": "slqw_base_k2", "loop_band": mid_set, "eta_1": eta_base, "eta_2": eta_base},
                {"name": "slqw_loopquant_k1", "mid_overrides": lq_bundle["lq_mid_layers"], "lctc": lq_bundle["lq_lctc"], "loop_band": set(), "eta_1": 1.0, "eta_2": 0.0},
                {"name": "slqw_loopquant_k2", "mid_overrides": lq_bundle["lq_mid_layers"], "lctc": lq_bundle["lq_lctc"], "loop_band": mid_set, "eta_1": eta_lq, "eta_2": eta_lq},
                {"name": "slqw_xllm_loop_k2", "loop_band": mid_set, "eta_1": xb_s["eta_1"], "eta_2": xb_s["eta_2"], "ortho": ortho_base},
                {"name": "slqw_loopquant_xllm_k2", "mid_overrides": lq_bundle["lq_mid_layers"], "lctc": lq_bundle["lq_lctc"], "loop_band": mid_set, "eta_1": xl_s["eta_1"], "eta_2": xl_s["eta_2"], "ortho": ortho_lq},
                {"name": "null_shuffled_hessian_k1", "mid_overrides": lq_bundle["null_mid_layers"], "lctc": lq_bundle["null_lctc"], "loop_band": set(), "eta_1": 1.0, "eta_2": 0.0},
                {"name": "null_shuffled_hessian_k2", "mid_overrides": lq_bundle["null_mid_layers"], "lctc": lq_bundle["null_lctc"], "loop_band": mid_set, "eta_1": eta_lq, "eta_2": eta_lq},
                {"name": "null_random_ortho_k2", "loop_band": mid_set, "eta_1": xb_s["eta_1"], "eta_2": xb_s["eta_2"], "ortho": ortho_rand},
                {"name": "null_combined_k2", "mid_overrides": lq_bundle["null_mid_layers"], "lctc": lq_bundle["null_lctc"], "loop_band": mid_set, "eta_1": xl_s["eta_1"], "eta_2": xl_s["eta_2"], "ortho": ortho_comb_null},
            ]

            sq_recs, sq_toks, _, _ = score_tasks_shared_prefix(
                w_sq, eval_tasks, slqw_branches, dev,
                shared_prefix_layers=first_mid, batch_seqs=64,
                capture_layer_idx=last_mid, ref_h15_by_item=p1["eval_h15"],
            )
            sq_wt, tk_wt, _ = score_wt2_shared_prefix(
                w_sq, bm["wt_eval"], slqw_branches, dev,
                shared_prefix_layers=first_mid, batch_seqs=16,
                capture_layer_idx=last_mid, ref_wt_h15=p1["wt_h15"],
            )
            p2_toks += sum(int(v) for v in sq_toks.values()) + int(tk_wt)

            cal_summary = {
                "cal_selected_treatment": cal_selected_treatment,
                "cal_treatment_scores": cal_t_scores,
                "eta_bf16": float(p1["eta_bf"]),
                "eta_base": eta_base,
                "eta_lq": eta_lq,
                "bf16_cal_grid": p1["cal_eta"]["cal_grid"],
                "base_cal_grid": base_cal_eta["cal_grid"],
                "lq_cal_grid": lq_cal_eta["cal_grid"],
                "loopquant_diagnostics": lq_bundle["diagnostics"],
                "xllm_base_subspace": sub_base["diagnostics"],
                "xllm_lq_subspace": sub_lq["diagnostics"],
                "xllm_base_selected": xb_s,
                "xllm_base_cal_metrics": xllm_base_cal["selected_cal_metrics"],
                "xllm_lq_selected": xl_s,
                "xllm_lq_cal_metrics": xllm_lq_cal["selected_cal_metrics"],
            }

            del w_sq, lq_bundle, sub_base, sub_lq, ortho_base, ortho_rand, ortho_lq, ortho_comb_null, slqw_branches
            return {
                "sanity": san_sq,
                "sqnrs": sqnrs,
                "recs": sq_recs,
                "wt": sq_wt,
                "cal_summary": cal_summary,
                "tokens": p2_toks,
            }

        p2 = _phase_slqw()
        del p1
        gc.collect()
        torch.cuda.empty_cache()

        tot_tokens += int(p2["tokens"])
        sanity_out["siliqwen2"] = p2["sanity"]
        for bn in ALL_SLQW_ARMS:
            eval_arms_packed[bn] = _pack_eval_arm_compact(p2["recs"][bn])
            wt2_arms_out[bn] = p2["wt"][bn]

        alloc_after = int(torch.cuda.memory_allocated(dev))
        return {
            "eval_arms": eval_arms_packed,
            "wt2_arms": wt2_arms_out,
            "sqnr_summary": p2["sqnrs"],
            "calibration_summary": p2["cal_summary"],
            "sanity_checks": sanity_out,
            "total_tokens": tot_tokens,
            "alloc_after": alloc_after,
        }

    with NvmlEnergyMonitor(device_index=0, sample_hz=100.0) as nvml:
        run_res = _run_all_guarded()

    peak_vram_gib = float(torch.cuda.max_memory_allocated(dev)) / float(1 << 30)
    alloc_after = int(run_res["alloc_after"])
    _require(alloc_after == 0, f"Non-zero post-teardown CUDA allocation: {alloc_after}")
    nvml_telemetry = nvml.summary(tokens=int(run_res["total_tokens"]))

    outcomes = {
        "suites": suites,
        "eval_arms": run_res["eval_arms"],
        "wt2_arms": run_res["wt2_arms"],
    }
    outcomes_bytes = compact_json_bytes(outcomes)
    outcomes_sha = _sha256_bytes(outcomes_bytes)
    atomic_write_bytes(tdir / OUTCOMES_FILENAME, outcomes_bytes)

    runtime_stats = {
        "peak_vram_gib": peak_vram_gib,
        "cuda_alloc_after_bytes": alloc_after,
        "backprop_bytes": 0,
        "rot_mode": 1,
        "total_tokens_processed": int(run_res["total_tokens"]),
        "paired_outcomes_bytes": len(outcomes_bytes),
    }

    verdict = derive_verdict_from_outcomes(
        prereg, prereg_sha, outcomes, outcomes_sha,
        sqnr_summary=run_res["sqnr_summary"],
        calibration_summary=run_res["calibration_summary"],
        nvml_telemetry=nvml_telemetry,
        runtime_stats=runtime_stats,
        hygiene_status={**hyg_py, **hyg_dir},
        sanity_checks=run_res["sanity_checks"],
    )
    report_txt = render_stage1_report(verdict)
    write_json_atomic(tdir / VERDICT_FILENAME, verdict)
    write_text_atomic(tdir / REPORT_FILENAME, report_txt)

    print(json.dumps({
        "live_gpu": "COMPLETE",
        "decision": verdict["decision"],
        "cal_selected_treatment": verdict["cal_selected_treatment"],
        "kill_gates": verdict["kill_gates"],
        "peak_vram_gib": round(peak_vram_gib, 3),
        "cuda_alloc_after_bytes": alloc_after,
        "paired_outcomes_bytes": len(outcomes_bytes),
        "verdict_sha256": _file_sha256(tdir / VERDICT_FILENAME),
        "report_sha256": _file_sha256(tdir / REPORT_FILENAME),
    }, indent=2, sort_keys=True))
    return 0


def run_check_verdict() -> int:
    """Pure-stdlib deterministic re-derivation check (3x -I bit-identical)."""
    tdir = _track_dir()
    prereg, prereg_sha = load_prereg_from_markdown(tdir / PREREG_FILENAME)
    _require(prereg_sha == PINNED_PREREG_SHA256, f"PREREGISTRATION.md SHA mismatch: {prereg_sha}")

    verdict = read_json_strict(tdir / VERDICT_FILENAME)
    report_txt = _read_regular_bytes_nofollow(tdir / REPORT_FILENAME).decode("utf-8")
    outcomes = read_json_strict(tdir / OUTCOMES_FILENAME)
    outcomes_sha = _file_sha256(tdir / OUTCOMES_FILENAME)

    _require(verdict["prereg_sha256"] == prereg_sha, "Verdict PREREG SHA-256 mismatch")
    _require(verdict["paired_outcomes_sha256"] == outcomes_sha, "Verdict outcomes SHA-256 mismatch")

    hyg_py = scan_python_ast_and_hygiene(Path(__file__).resolve())
    hyg_dir = scan_track_text_hygiene(tdir)

    rederived = derive_verdict_from_outcomes(
        prereg, prereg_sha, outcomes, outcomes_sha,
        sqnr_summary=verdict["sqnr_summary"],
        calibration_summary=verdict["calibration_summary"],
        nvml_telemetry=verdict["nvml_telemetry"],
        runtime_stats=verdict["runtime_stats"],
        hygiene_status={**hyg_py, **hyg_dir},
        sanity_checks=verdict["sanity_checks"],
    )
    _require(_strict_json_eq(rederived, verdict), "Re-derived verdict != STAGE1_VERDICT.json")
    rendered = render_stage1_report(rederived)
    _require(rendered == report_txt, "Rendered report != STAGE1_REPORT.md")

    print(json.dumps({
        "check_status": "PASS",
        "decision": rederived["decision"],
        "cal_selected_treatment": rederived["cal_selected_treatment"],
        "kill_gates": rederived["kill_gates"],
        "prereg_sha256": prereg_sha,
        "outcomes_sha256": outcomes_sha,
        "verdict_sha256": _file_sha256(tdir / VERDICT_FILENAME),
        "report_sha256": _file_sha256(tdir / REPORT_FILENAME),
        "hygiene": {**hyg_py, **hyg_dir},
    }, indent=2, sort_keys=True))
    return 0


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Track S210 (EXP-Q105a): LoopQuant + xllm-loop on SiliQwen 2.0")
    parser.add_argument("--cpu-selftest", action="store_true")
    parser.add_argument("--torch-selftest", action="store_true")
    parser.add_argument("--run-live-gpu", action="store_true")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args(argv)
    modes = [args.cpu_selftest, args.torch_selftest, args.run_live_gpu, args.check]
    _require(sum(1 for m in modes if m) == 1, "Specify exactly one mode flag")
    if args.cpu_selftest:
        return run_cpu_selftest()
    if args.torch_selftest:
        return run_torch_selftest()
    if args.run_live_gpu:
        return run_live_gpu()
    return run_check_verdict()


if __name__ == "__main__":
    raise SystemExit(main())
