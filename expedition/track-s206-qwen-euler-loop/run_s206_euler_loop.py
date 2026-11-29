#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Track S206 (EXP-Q103a): Training-Free P259e K=2 Damped Euler vs Heavy-Ball & Null.

Tests K=1 baseline vs cal-tuned K=2 Damped Euler vs K=2 TFLT Heavy-Ball vs matched
non-middle null_band & wrong-sign null across BF16 Qwen2.5-1.5B-Instruct and exact
dequantized SiliQwen 2.0 (.slqw v2), plus a Law-4 scoped synthetic micro-MoE routing-thrash
diagnostic (CPU).

MANDATORY K-06 LIVE GPU WRAPPER:
  time env HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True \
    "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B \
    "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" \
    --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 600 -- \
    "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B \
    "$HOME/Projects/expedition/track-s206-qwen-euler-loop/run_s206_euler_loop.py" \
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
import threading
import time
from typing import Any, Sequence
import zlib

TRACK_NAME = "S206"
EXPERIMENT_ID = "EXP-Q103a"
PREREG_FILENAME = "PREREG_S206.json"
VERDICT_FILENAME = "STAGE1_VERDICT.json"
REPORT_FILENAME = "STAGE1_REPORT.md"
OUTCOMES_FILENAME = "paired_outcomes.json"
PINNED_PREREG_SHA256 = "739576f963a932f9265b1e1798b1dd49073daa61bf9105e4d44873cf531e02d4"

MODEL_KEY = "models--Qwen--Qwen2.5-1.5B-Instruct"
MODEL_SNAPSHOT_SHA = "989aa7980e4cf806f80c7fef2b1adb7bc71aa306"
ARC_DATASET_KEY = "datasets--allenai--ai2_arc"
ARC_DATASET_REV = "210d026faf9955653af8916fad021475a3f00453"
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
ARMS_ORDER = ("k1_baseline", "k2_damped_euler", "k2_heavy_ball", "null_band", "null_wrong_sign")
MODELS_ORDER = ("bf16", "siliqwen2")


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


def _siliqwen2_slqw_path() -> Path:
    return Path.home() / "hf-releases" / "SiliQwen-2.0" / SLQW_FILENAME


def _sha256_bytes(raw: bytes) -> str:
    return hashlib.sha256(raw).hexdigest()


def _open_dir_nofollow(dir_path: Path) -> int:
    """Walk directory segments opening each with O_DIRECTORY | O_NOFOLLOW."""
    resolved_str = os.path.abspath(str(dir_path))
    parts = [p for p in resolved_str.split(os.sep) if p]
    dir_flags = os.O_RDONLY | getattr(os, "O_DIRECTORY", 0) | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_CLOEXEC", 0)
    fd = os.open("/", dir_flags)
    try:
        for seg in parts:
            next_fd = os.open(seg, dir_flags, dir_fd=fd)
            os.close(fd)
            fd = next_fd
        return fd
    except Exception:
        os.close(fd)
        raise


def _open_regular_nofollow(path: Path, flags: int) -> int:
    """Open regular file safely with ancestor O_DIRECTORY|O_NOFOLLOW and leaf O_NOFOLLOW."""
    parent_fd = _open_dir_nofollow(path.parent)
    leaf_flags = flags | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0) | getattr(os, "O_CLOEXEC", 0)
    try:
        fd = os.open(path.name, leaf_flags, dir_fd=parent_fd)
    finally:
        os.close(parent_fd)
    try:
        st = os.fstat(fd)
        _require(stat.S_ISREG(st.st_mode), f"Non-regular file refused: {path.name}", HygieneError)
    except Exception:
        os.close(fd)
        raise
    return fd


def _read_regular_bytes_nofollow(path: Path, *, max_bytes: int = MAX_JSON_BYTES) -> bytes:
    fd = _open_regular_nofollow(path, os.O_RDONLY)
    chunks: list[bytes] = []
    total = 0
    try:
        while True:
            chunk = os.read(fd, 1 << 16)
            if not chunk:
                break
            total += len(chunk)
            _require(total <= max_bytes, f"File exceeds {max_bytes} bytes: {path.name}", HygieneError)
            chunks.append(chunk)
    finally:
        os.close(fd)
    return b"".join(chunks)


def _file_sha256(path: Path) -> str:
    fd = _open_regular_nofollow(path, os.O_RDONLY)
    h = hashlib.sha256()
    try:
        while True:
            chunk = os.read(fd, 1 << 20)
            if not chunk:
                break
            h.update(chunk)
    finally:
        os.close(fd)
    return h.hexdigest()


def _resolve_hf_blob_regular(path: Path) -> Path:
    """Resolve HF cache snapshots/<rev>/* -> blobs/<sha256> or blobs/<2hex>/<sha256> safely."""
    _require(path.exists(), f"Missing HF snapshot path: {path.name}", HygieneError)
    hub_root = _hf_hub_root().resolve(strict=False)
    resolved = path.resolve(strict=True)
    _require(hub_root in resolved.parents, f"HF path escapes hub root: {resolved.name}", HygieneError)
    st = os.lstat(resolved)
    _require(stat.S_ISREG(st.st_mode) and not stat.S_ISLNK(st.st_mode), "Resolved HF blob must be regular file", HygieneError)
    return resolved


def parse_json_bytes_strict(raw: bytes, label: str) -> Any:
    _require(b"\r" not in raw, f"Carriage return found in JSON {label}", HygieneError)

    def _reject_const(tok: str) -> Any:
        raise HygieneError(f"Non-finite JSON constant {tok!r} in {label}")

    def _no_dup_pairs(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        out: dict[str, Any] = {}
        for k, v in pairs:
            _require(k not in out, f"Duplicate JSON key {k!r} in {label}", HygieneError)
            out[k] = v
        return out

    return json.loads(raw.decode("utf-8"), parse_constant=_reject_const, object_pairs_hook=_no_dup_pairs)


def read_json_strict(path: Path) -> Any:
    return parse_json_bytes_strict(_read_regular_bytes_nofollow(path), path.name)


def canonical_json_bytes(obj: Any) -> bytes:
    text = json.dumps(obj, sort_keys=True, indent=2, allow_nan=False, ensure_ascii=True) + "\n"
    raw = text.encode("utf-8")
    _require(b"\r" not in raw, "CR emitted in canonical JSON", HygieneError)
    return raw


def compact_json_bytes(obj: Any) -> bytes:
    text = json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False, ensure_ascii=True) + "\n"
    raw = text.encode("utf-8")
    _require(b"\r" not in raw, "CR emitted in compact JSON", HygieneError)
    return raw


def atomic_write_bytes(path: Path, payload: bytes) -> None:
    """Write bytes atomically using O_DIRECTORY|O_NOFOLLOW ancestor walk + O_CREAT|O_EXCL|O_NOFOLLOW."""
    _require(b"\r" not in payload or path.suffix not in {".py", ".json", ".md"}, "CR byte refused", HygieneError)
    path.parent.mkdir(parents=True, exist_ok=True)
    dir_fd = _open_dir_nofollow(path.parent)
    tmp_flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_CLOEXEC", 0)
    tmp_name = f".{path.name}.tmp.{os.getpid()}.{time.monotonic_ns()}"
    tmp_fd = -1
    try:
        tmp_fd = os.open(tmp_name, tmp_flags, 0o644, dir_fd=dir_fd)
        mv = memoryview(payload)
        sent = 0
        while sent < len(payload):
            n = os.write(tmp_fd, mv[sent:])
            _require(n > 0, f"Zero-byte write to {tmp_name}", HygieneError)
            sent += n
        os.fsync(tmp_fd)
        os.close(tmp_fd)
        tmp_fd = -1
        os.replace(tmp_name, path.name, src_dir_fd=dir_fd, dst_dir_fd=dir_fd)
        os.fsync(dir_fd)
    except Exception:
        if tmp_fd >= 0:
            os.close(tmp_fd)
        try:
            os.unlink(tmp_name, dir_fd=dir_fd)
        except OSError:
            pass
        raise
    finally:
        os.close(dir_fd)


def write_json_atomic(path: Path, obj: Any) -> None:
    atomic_write_bytes(path, canonical_json_bytes(obj))


def write_text_atomic(path: Path, text: str) -> None:
    _require("\r" not in text, f"CR character refused in {path.name}", HygieneError)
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
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            bare_asserts += 1
        elif isinstance(node, ast.Call):
            fn = node.func
            if isinstance(fn, ast.Attribute) and fn.attr in ("back" + "ward", "grad"):
                bad_calls += 1
    _require(bare_asserts == 0, f"Bare assert detected in {py_path.name}: {bare_asserts}", HygieneError)
    _require(bad_calls == 0, f"Backprop AST call detected in {py_path.name}: {bad_calls}", HygieneError)
    return {
        "py_ast_clean": True,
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


class SafeTensorsPreReader:
    """Zero-load safe_open-compatible pread reader resolving HF snapshot->blob safely."""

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


def unrotate_last_dim(x_rot: Any, rot_mat: Any) -> Any:
    orig_shape = x_rot.shape
    k = int(orig_shape[-1])
    _require(k % 16 == 0, f"Dimension {k} must be multiple of 16")
    return (x_rot.reshape(-1, k // 16, 16) @ rot_mat).reshape(orig_shape)


def _compute_slqw_header_crc32(hdr_bytes: bytes) -> int:
    _require(len(hdr_bytes) == 128, "SLQW header must be 128 bytes")
    return zlib.crc32(hdr_bytes[104:128], zlib.crc32(hdr_bytes[:100], 0)) & 0xFFFFFFFF


def inspect_slqw_v2_header(slqw_path: Path, *, verify_payload_crc: bool = False) -> dict[str, Any]:
    """Validate .slqw v2 128-byte header, geometry, and optionally full CRC32 + SHA-256."""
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
    """Compute SQNR (dB) strictly in float64 to avoid BF16/FP16 norm overflow."""
    import torch

    r64 = ref_t.detach().to(dtype=torch.float64, device="cpu")
    a64 = approx_t.detach().to(dtype=torch.float64, device="cpu")
    sig = float(torch.sum(r64 * r64).item())
    err = float(torch.sum((r64 - a64) * (r64 - a64)).item())
    if err <= 0.0:
        return 120.0
    return 10.0 * math.log10(max(sig, 1e-30) / err)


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
# Deterministic S200-Style 4-Family MCQ + Cached AI2 ARC Benchmarks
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

    # 1) arithmetic_gsm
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

    # 2) symbolic_logic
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

    # 3) physics_math_laws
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

    # 4) decoy_format_stress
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
                "item_id": uid,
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
    _require(len({x["question"] for x in [*cal_items, *eval_items]}) == total, "S200 MCQ duplicate question")
    _require({x["question"] for x in cal_items}.isdisjoint({x["question"] for x in eval_items}), "S200 MCQ cal/eval overlap")
    return {"cal": cal_items, "eval": eval_items}


def format_s200_variants(item: dict[str, Any]) -> dict[str, dict[str, Any]]:
    opts = item["options"]
    gold_idx = int(item["gold_idx"])
    q = item["question"]

    canon_prompt = f"Question: {q}\nA. {opts[0]}\nB. {opts[1]}\nC. {opts[2]}\nD. {opts[3]}\nAnswer:"

    shift = (int(item["item_id"]) % 3) + 1
    perm_opts = [opts[(k - shift) % 4] for k in range(4)]
    perm_gold_idx = (gold_idx + shift) % 4
    _require(perm_opts[perm_gold_idx] == opts[gold_idx], "Permutation gold mismatch")
    perm_prompt = f"Question: {q}\nA. {perm_opts[0]}\nB. {perm_opts[1]}\nC. {perm_opts[2]}\nD. {perm_opts[3]}\nAnswer:"

    cap_prompt = f"question: {q.lower()}\n(a) {opts[0]}\n(b) {opts[1]}\n(c) {opts[2]}\n(d) {opts[3]}\nresponse:"
    return {
        "canon": {"prompt": canon_prompt, "options": list(opts), "gold_idx": gold_idx, "case_mode": "upper"},
        "perm_rot": {"prompt": perm_prompt, "options": perm_opts, "gold_idx": perm_gold_idx, "case_mode": "upper"},
        "cap_fmt": {"prompt": cap_prompt, "options": list(opts), "gold_idx": gold_idx, "case_mode": "both"},
    }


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
    import pyarrow.parquet as pq

    resolved = _resolve_hf_blob_regular(parquet_path)
    actual_bytes = int(resolved.stat().st_size)
    _require(actual_bytes == expected_bytes, f"ARC parquet byte mismatch for {parquet_path.name}: {actual_bytes} != {expected_bytes}")
    actual_sha = _file_sha256(resolved)
    _require(actual_sha == expected_sha256, f"ARC parquet sha256 mismatch for {parquet_path.name}")

    rows = pq.read_table(str(resolved)).to_pylist()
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


def load_all_benchmarks(prereg: dict[str, Any]) -> dict[str, Any]:
    bm = prereg["benchmarks"]
    arc_root = _arc_snapshot_dir()
    ae = bm["arc_easy"]
    ac = bm["arc_challenge"]

    arc_e_cal = _load_arc_subset(
        arc_root / "ARC-Easy" / "validation-00000-of-00001.parquet",
        expected_bytes=int(ae["val_parquet_bytes"]),
        expected_sha256=str(ae["val_parquet_sha256"]),
        sample_count=int(ae["cal_items"]),
        seed=int(ae["cal_seed"]),
        suite="arc_easy",
        split="cal",
    )
    arc_e_eval = _load_arc_subset(
        arc_root / "ARC-Easy" / "test-00000-of-00001.parquet",
        expected_bytes=int(ae["test_parquet_bytes"]),
        expected_sha256=str(ae["test_parquet_sha256"]),
        sample_count=int(ae["eval_items"]),
        seed=int(ae["eval_seed"]),
        suite="arc_easy",
        split="eval",
    )
    arc_c_cal = _load_arc_subset(
        arc_root / "ARC-Challenge" / "validation-00000-of-00001.parquet",
        expected_bytes=int(ac["val_parquet_bytes"]),
        expected_sha256=str(ac["val_parquet_sha256"]),
        sample_count=int(ac["cal_items"]),
        seed=int(ac["cal_seed"]),
        suite="arc_challenge",
        split="cal",
    )
    arc_c_eval = _load_arc_subset(
        arc_root / "ARC-Challenge" / "test-00000-of-00001.parquet",
        expected_bytes=int(ac["test_parquet_bytes"]),
        expected_sha256=str(ac["test_parquet_sha256"]),
        sample_count=int(ac["eval_items"]),
        seed=int(ac["eval_seed"]),
        suite="arc_challenge",
        split="eval",
    )
    s200 = _build_s200_style_mcq(prereg)
    return {
        "cal": [*arc_e_cal, *arc_c_cal, *s200["cal"]],
        "eval": [*arc_e_eval, *arc_c_eval, *s200["eval"]],
        "s200_cal": s200["cal"],
        "s200_eval": s200["eval"],
    }


# ---------------------------------------------------------------------------
# BOS Guard, Cache-Free Qwen2 Forward, & Layer Looping Operators
# ---------------------------------------------------------------------------

def verify_tokenizer_bos_contract(tok: Any, expected_bos_id: int = QWEN2_BOS_TOKEN_ID) -> None:
    cfg_bos = getattr(tok, "bos_token_id", None)
    if cfg_bos is not None:
        _require(int(cfg_bos) == expected_bos_id, f"Tokenizer bos_token_id mismatch: {cfg_bos} != {expected_bos_id}", BosContractError)
    ids = encode_with_explicit_bos(tok, "Test prompt", bos_id=expected_bos_id)
    validate_bos_guard(ids, bos_id=expected_bos_id, label="preflight")


def encode_with_explicit_bos(tok: Any, text: str, *, bos_id: int = QWEN2_BOS_TOKEN_ID) -> list[int]:
    ids = [int(t) for t in tok.encode(text, add_special_tokens=False)]
    if not ids or ids[0] != int(bos_id):
        ids = [int(bos_id), *ids]
    validate_bos_guard(ids, bos_id=bos_id, label="encode_with_explicit_bos")
    return ids


def validate_bos_guard(ids: Sequence[int], *, bos_id: int = QWEN2_BOS_TOKEN_ID, label: str = "seq") -> None:
    if len(ids) < 2 or int(ids[0]) != int(bos_id):
        raise BosContractError(f"BOS contract violated for {label}: head={ids[:2] if ids else []}")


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


def apply_rope_qwen2(x: Any, cos: Any, sin: Any) -> Any:
    import torch

    half = x.shape[-1] // 2
    x1 = x[..., :half]
    x2 = x[..., half:]
    rot = torch.cat((-x2, x1), dim=-1)
    return (x.float() * cos.float() + rot.float() * sin.float()).to(x.dtype)


def build_qwen2_rope_inv_freq(head_dim: int = QWEN2_HEAD_DIM, theta: float = QWEN2_ROPE_THETA) -> Any:
    import torch

    return 1.0 / (theta ** (torch.arange(0, head_dim, 2, dtype=torch.float32) / float(head_dim)))


def _rope_cos_sin(seq_len: int, inv_freq: Any, batch_sz: int) -> tuple[Any, Any]:
    import torch

    pos = torch.arange(0, seq_len, device=inv_freq.device, dtype=torch.float32).view(1, seq_len, 1)
    emb = pos * inv_freq.view(1, 1, -1)
    cos_f = emb.cos().repeat(1, 1, 2).expand(batch_sz, -1, -1).contiguous()
    sin_f = emb.sin().repeat(1, 1, 2).expand(batch_sz, -1, -1).contiguous()
    return cos_f, sin_f


def eval_qwen2_layer_fast(
    h_in: Any,
    weights: dict[str, Any],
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
    h_norm = rms_norm_exact(h_in, weights["in_nw"])

    q = f_nn.linear(h_norm, weights["q_proj"], weights["q_bias"]).view(b_sz, t_len, num_attn_heads, head_dim).transpose(1, 2)
    k = f_nn.linear(h_norm, weights["k_proj"], weights["k_bias"]).view(b_sz, t_len, num_kv_heads, head_dim).transpose(1, 2)
    v = f_nn.linear(h_norm, weights["v_proj"], weights["v_bias"]).view(b_sz, t_len, num_kv_heads, head_dim).transpose(1, 2)

    q = apply_rope_qwen2(q, cos.unsqueeze(1), sin.unsqueeze(1))
    k = apply_rope_qwen2(k, cos.unsqueeze(1), sin.unsqueeze(1))

    ctx = f_nn.scaled_dot_product_attention(q, k, v, attn_mask=None, is_causal=True, enable_gqa=True)
    attn_flat = ctx.transpose(1, 2).contiguous().view(b_sz, t_len, num_attn_heads * head_dim)

    h_mid = h_in.float() + f_nn.linear(attn_flat, weights["o_proj"]).float()
    h_mlp = rms_norm_exact(h_mid.to(h_in.dtype), weights["pa_nw"])
    g_out = f_nn.silu(f_nn.linear(h_mlp, weights["gate_proj"]).float())
    u_out = f_nn.linear(h_mlp, weights["up_proj"]).float()
    down_in = (g_out * u_out).to(h_in.dtype)
    return (h_mid + f_nn.linear(down_in, weights["down_proj"]).float()).to(h_in.dtype)


def eval_qwen2_layer_ref(
    h_in: Any,
    weights: dict[str, Any],
    cos: Any,
    sin: Any,
    *,
    num_attn_heads: int = QWEN2_NUM_ATTN_HEADS,
    num_kv_heads: int = QWEN2_NUM_KV_HEADS,
    head_dim: int = QWEN2_HEAD_DIM,
) -> Any:
    """Reference explicit-matmul Qwen2 layer for selftest parity verification."""
    import torch
    import torch.nn.functional as f_nn

    b_sz, t_len, _ = h_in.shape
    h_norm = rms_norm_exact(h_in, weights["in_nw"])
    q = f_nn.linear(h_norm, weights["q_proj"], weights["q_bias"]).view(b_sz, t_len, num_attn_heads, head_dim).transpose(1, 2)
    k = f_nn.linear(h_norm, weights["k_proj"], weights["k_bias"]).view(b_sz, t_len, num_kv_heads, head_dim).transpose(1, 2)
    v = f_nn.linear(h_norm, weights["v_proj"], weights["v_bias"]).view(b_sz, t_len, num_kv_heads, head_dim).transpose(1, 2)
    q = apply_rope_qwen2(q, cos.unsqueeze(1), sin.unsqueeze(1))
    k = apply_rope_qwen2(k, cos.unsqueeze(1), sin.unsqueeze(1))

    n_rep = num_attn_heads // num_kv_heads
    k_rep = k.repeat_interleave(n_rep, dim=1)
    v_rep = v.repeat_interleave(n_rep, dim=1)
    scores = torch.matmul(q.float(), k_rep.float().transpose(-2, -1)) / math.sqrt(float(head_dim))
    causal = torch.triu(torch.ones((t_len, t_len), device=h_in.device, dtype=torch.bool), diagonal=1)
    scores = scores.masked_fill(causal.unsqueeze(0).unsqueeze(0), float("-inf"))
    probs = torch.softmax(scores, dim=-1).to(v_rep.dtype)
    ctx = torch.matmul(probs.float(), v_rep.float()).to(h_in.dtype)
    attn_flat = ctx.transpose(1, 2).contiguous().view(b_sz, t_len, num_attn_heads * head_dim)

    h_mid = h_in.float() + f_nn.linear(attn_flat, weights["o_proj"]).float()
    h_mlp = rms_norm_exact(h_mid.to(h_in.dtype), weights["pa_nw"])
    g_out = f_nn.silu(f_nn.linear(h_mlp, weights["gate_proj"]).float())
    u_out = f_nn.linear(h_mlp, weights["up_proj"]).float()
    down_in = (g_out * u_out).to(h_in.dtype)
    return (h_mid + f_nn.linear(down_in, weights["down_proj"]).float()).to(h_in.dtype)


def forward_qwen2_looped(
    input_ids: Any,
    weights: dict[str, Any],
    *,
    loop_band: set[int],
    eta: float,
    beta: float,
    num_attn_heads: int = QWEN2_NUM_ATTN_HEADS,
    num_kv_heads: int = QWEN2_NUM_KV_HEADS,
    head_dim: int = QWEN2_HEAD_DIM,
) -> Any:
    """Run full cache-free forward with K=1 (empty band) or K=2 damped Euler / heavy-ball."""
    w_emb = weights["w_emb"]
    final_nw = weights["final_nw"]
    layers = weights["layers"]
    inv_freq = weights["inv_freq"]
    bsz, seq_len = int(input_ids.shape[0]), int(input_ids.shape[1])
    cos, sin = _rope_cos_sin(seq_len, inv_freq, bsz)

    h = w_emb[input_ids]
    for l_idx, lw in enumerate(layers):
        if l_idx in loop_band:
            out1 = eval_qwen2_layer_fast(
                h, lw, cos, sin,
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
            mid_f = (1.0 - eta) * h.float() + eta * out1.float()
            out2 = eval_qwen2_layer_fast(
                mid_f.to(h.dtype), lw, cos, sin,
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
            ref_f = (1.0 - eta) * mid_f + eta * out2.float()
            if beta != 0.0:
                ref_f = ref_f + beta * (mid_f - h.float())
            h = ref_f.to(h.dtype)
        else:
            h = eval_qwen2_layer_fast(
                h, lw, cos, sin,
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
    return rms_norm_exact(h, final_nw)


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


def load_all_bf16_weights(sf_path: Path, dev: Any) -> dict[str, Any]:
    with SafeTensorsPreReader(sf_path) as sf:
        w_emb = sf.get_tensor("model.embed_tokens.weight").to(dev)
        final_nw = sf.get_tensor("model.norm.weight").to(dev)
        layers = [_load_bf16_layer_from_sf(sf, l_i, dev) for l_i in range(QWEN2_NUM_LAYERS)]
        inv_freq = build_qwen2_rope_inv_freq().to(dev)
        return {"w_emb": w_emb, "final_nw": final_nw, "layers": layers, "inv_freq": inv_freq, "hdr_sha": sf.header_sha256}


def load_all_slqw_weights(slqw_path: Path, dev: Any) -> dict[str, Any]:
    import torch

    slqw_info = inspect_slqw_v2_header(slqw_path, verify_payload_crc=True)
    rot_h163 = _rot_matrix_torch(dev, torch.float32)
    fd = _open_regular_nofollow(slqw_path, os.O_RDONLY)
    try:
        hdr = struct.unpack("<12I4Q2f10I", _pread_exact(fd, 128, 0))
        num_linears = hdr[9]
        total_u4 = hdr[12]
        total_mx = hdr[13]
        total_nb = hdr[14]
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
# Scoring: Cache-Free Exact Choice Scoring (ARC + S200 MCQ)
# ---------------------------------------------------------------------------

def _arm_spec(arm: str, prereg: dict[str, Any], selected_eta: float) -> tuple[set[int], float, float]:
    cal_cfg = prereg["calibration"]
    mid = set(int(x) for x in cal_cfg["middle_band"])
    null_b = set(int(x) for x in cal_cfg["null_band"])
    if arm == "k1_baseline":
        return set(), 1.0, 0.0
    if arm == "k2_damped_euler":
        return mid, float(selected_eta), 0.0
    if arm == "k2_heavy_ball":
        return mid, float(cal_cfg["heavy_ball_eta"]), float(cal_cfg["heavy_ball_beta"])
    if arm == "null_band":
        return null_b, float(selected_eta), 0.0
    if arm == "null_wrong_sign":
        return mid, float(cal_cfg["wrong_sign_eta"]), float(cal_cfg["wrong_sign_beta"])
    raise GateFailureError(f"Unknown arm: {arm}")


def verify_loop_sanity(weights: dict[str, Any], tok: Any, prereg: dict[str, Any], dev: Any) -> dict[str, float]:
    """Ensure K=2 arms produce finite logits strictly distinct from K=1 baseline."""
    import torch
    import torch.nn.functional as f_nn

    ids = encode_with_explicit_bos(tok, "Question: What is 2 + 2?\nAnswer:")
    x = torch.tensor([ids], device=dev, dtype=torch.long)
    with torch.no_grad():
        h_k1 = forward_qwen2_looped(x, weights, loop_band=set(), eta=1.0, beta=0.0)
        lg_k1 = f_nn.linear(h_k1[:, -1, :], weights["w_emb"]).float()
        _require(bool(torch.isfinite(lg_k1).all().item()), "Non-finite baseline logits in sanity check")

        deltas: dict[str, float] = {}
        for arm, eta_test in (
            ("k2_damped_euler", 0.5),
            ("k2_heavy_ball", 0.5),
            ("null_band", 0.5),
            ("null_wrong_sign", 0.5),
        ):
            band, eta, beta = _arm_spec(arm, prereg, eta_test)
            h_a = forward_qwen2_looped(x, weights, loop_band=band, eta=eta, beta=beta)
            lg_a = f_nn.linear(h_a[:, -1, :], weights["w_emb"]).float()
            _require(bool(torch.isfinite(lg_a).all().item()), f"Non-finite logits for {arm}")
            max_d = float((lg_a - lg_k1).abs().max().item())
            _require(max_d > 1e-4, f"Zero/tiny delta logits for {arm}: {max_d}")
            deltas[arm] = max_d
    return deltas


def _prepare_eval_tasks(
    items: Sequence[dict[str, Any]],
    tok: Any,
    *,
    include_s200_variants: bool,
) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    """Build tokenized scoring tasks cleanly for ARC cloze and S200 MCF+suffix items."""
    primary_tasks: list[dict[str, Any]] = []
    variant_tasks: list[dict[str, Any]] = []

    for item in items:
        suite = str(item["suite"])
        if suite == "s200_mcq":
            vmap = format_s200_variants(item)
            conds = ("canon", "perm_rot", "cap_fmt") if include_s200_variants else ("canon",)
            for cond in conds:
                v = vmap[cond]
                p_ids = encode_with_explicit_bos(tok, v["prompt"])
                opt_ids_list: list[list[int]] = []
                opt_chars: list[int] = []
                for opt in v["options"]:
                    _, a_ids = encode_prompt_and_suffix(tok, v["prompt"], opt)
                    opt_ids_list.append(a_ids)
                    opt_chars.append(max(len(opt), 1))
                rec = {
                    "item_id": str(item["item_id"]),
                    "suite": suite,
                    "family": str(item["family"]),
                    "condition": cond,
                    "case_mode": v["case_mode"],
                    "gold_idx": int(v["gold_idx"]),
                    "p_ids": p_ids,
                    "opt_a_ids": opt_ids_list,
                    "opt_chars": opt_chars,
                    "compute_mcf": True,
                }
                if cond == "canon":
                    primary_tasks.append(rec)
                else:
                    variant_tasks.append(rec)
        else:
            prompt = f"Question: {item['question']}\nAnswer:"
            p_ids = encode_with_explicit_bos(tok, prompt)
            opt_ids_list = []
            opt_chars = []
            for opt in item["options"]:
                _, a_ids = encode_prompt_and_suffix(tok, prompt, opt)
                opt_ids_list.append(a_ids)
                opt_chars.append(max(len(opt), 1))
            primary_tasks.append(
                {
                    "item_id": str(item["item_id"]),
                    "suite": suite,
                    "family": str(item["family"]),
                    "condition": "cloze",
                    "case_mode": "upper",
                    "gold_idx": int(item["gold_idx"]),
                    "p_ids": p_ids,
                    "opt_a_ids": opt_ids_list,
                    "opt_chars": opt_chars,
                    "compute_mcf": False,
                }
            )
    return primary_tasks, variant_tasks


def score_tasks_cache_free(
    weights: dict[str, Any],
    tok: Any,
    tasks: Sequence[dict[str, Any]],
    *,
    loop_band: set[int],
    eta: float,
    beta: float,
    dev: Any,
    batch_seqs: int = 32,
) -> tuple[list[dict[str, Any]], int, float]:
    """Score cache-free full-sequence log-probs with length-bucketed batching."""
    import torch
    import torch.nn.functional as f_nn

    upper_ids = [int(tok.encode(f" {ltr}", add_special_tokens=False)[0]) for ltr in OPTION_LETTERS]
    lower_ids = [int(tok.encode(f" {ltr}", add_special_tokens=False)[0]) for ltr in OPTION_LETTERS_LOWER]
    _require(len(upper_ids) == 4 and len(lower_ids) == 4, "Letter token mismatch")

    w_emb = weights["w_emb"]
    # Expand each (task, option) into sequence records, bucketed by total length while keeping task mapping.
    seq_jobs: list[tuple[int, int, int, list[int]]] = []
    for t_idx, t in enumerate(tasks):
        p_ids = t["p_ids"]
        for o_idx, a_ids in enumerate(t["opt_a_ids"]):
            full = [*p_ids, *a_ids]
            seq_jobs.append((t_idx, o_idx, len(p_ids), full))

    # Sort jobs by sequence length to minimize padding waste (strictly deterministic).
    order = sorted(range(len(seq_jobs)), key=lambda idx: (len(seq_jobs[idx][3]), seq_jobs[idx][0], seq_jobs[idx][1]))

    task_opt_ll: list[list[float]] = [[0.0] * len(t["opt_a_ids"]) for t in tasks]
    task_prompt_nll: list[tuple[float, int]] = [(0.0, 0) for _ in tasks]
    task_mcf: list[dict[str, Any] | None] = [None for _ in tasks]

    tokens_processed = 0
    t0 = time.monotonic()

    with torch.no_grad():
        for start in range(0, len(order), batch_seqs):
            chunk_idxs = order[start : start + batch_seqs]
            bsz = len(chunk_idxs)
            max_len = max(len(seq_jobs[j][3]) for j in chunk_idxs)
            in_mat = torch.full((bsz, max_len), QWEN2_PAD_TOKEN_ID, device=dev, dtype=torch.long)
            for row_i, j in enumerate(chunk_idxs):
                seq = seq_jobs[j][3]
                in_mat[row_i, : len(seq)] = torch.tensor(seq, device=dev, dtype=torch.long)
                tokens_processed += len(seq)

            h_fin = forward_qwen2_looped(in_mat, weights, loop_band=loop_band, eta=eta, beta=beta)

            for row_i, j in enumerate(chunk_idxs):
                t_idx, o_idx, lp, full = seq_jobs[j]
                la = len(full) - lp
                # Answer positions: predict full[lp .. lp+la-1] from h_fin[lp-1 .. lp+la-2]
                ans_hidden = h_fin[row_i, lp - 1 : lp + la - 1]
                ans_logits = f_nn.linear(ans_hidden, w_emb).float()
                ans_tgt = in_mat[row_i, lp : lp + la]
                ans_nll = float(f_nn.cross_entropy(ans_logits, ans_tgt, reduction="sum").item())
                task_opt_ll[t_idx][o_idx] = -ans_nll

                if o_idx == 0:
                    # Prompt NLL + last prompt token MCF logp from choice-0 row (causal prefix is identical).
                    p_hidden = h_fin[row_i, : lp - 1]
                    p_logits = f_nn.linear(p_hidden, w_emb).float()
                    p_tgt = in_mat[row_i, 1:lp]
                    p_nll = float(f_nn.cross_entropy(p_logits, p_tgt, reduction="sum").item())
                    task_prompt_nll[t_idx] = (p_nll, lp - 1)
                    if tasks[t_idx]["compute_mcf"]:
                        last_lp = torch.log_softmax(ans_logits[0], dim=-1)
                        if tasks[t_idx]["case_mode"] == "both":
                            mcf_sc = [
                                float(torch.logsumexp(torch.stack((last_lp[upper_ids[k]], last_lp[lower_ids[k]])), dim=0).item())
                                for k in range(4)
                            ]
                        else:
                            mcf_sc = [float(last_lp[upper_ids[k]].item()) for k in range(4)]
                        eos_m = float(torch.exp(last_lp[QWEN2_EOS_TOKEN_ID]).item())
                        task_mcf[t_idx] = {"mcf_scores": mcf_sc, "eos_mass": eos_m}
                    del p_logits
                del ans_logits
            del h_fin

    if dev.type == "cuda":
        torch.cuda.synchronize(dev)
    elapsed_s = max(1e-6, time.monotonic() - t0)

    records: list[dict[str, Any]] = []
    for t_idx, t in enumerate(tasks):
        lls = task_opt_ll[t_idx]
        chars = t["opt_chars"]
        a_lens = [len(a) for a in t["opt_a_ids"]]
        g_i = int(t["gold_idx"])

        norm_char = [ll / float(ch) for ll, ch in zip(lls, chars)]
        norm_tok = [ll / float(al) for ll, al in zip(lls, a_lens)]

        acc_01 = 1.0 if max(range(len(lls)), key=lambda k: lls[k]) == g_i else 0.0
        acc_norm = 1.0 if max(range(len(lls)), key=lambda k: norm_char[k]) == g_i else 0.0
        ans_acc_tok = 1.0 if max(range(len(lls)), key=lambda k: norm_tok[k]) == g_i else 0.0
        l_ans = norm_tok[g_i]
        l_ans_raw = lls[g_i]
        p_nll_sum, p_tok_cnt = task_prompt_nll[t_idx]
        gold_nll_sum = p_nll_sum + (-l_ans_raw)
        gold_tok_cnt = p_tok_cnt + a_lens[g_i]
        nll_unif = gold_nll_sum / float(gold_tok_cnt)

        rec: dict[str, Any] = {
            "item_id": t["item_id"],
            "suite": t["suite"],
            "family": t["family"],
            "condition": t["condition"],
            "acc_01": _require_finite(acc_01, "acc_01"),
            "acc_norm": _require_finite(acc_norm, "acc_norm"),
            "ans_acc_tok": _require_finite(ans_acc_tok, "ans_acc_tok"),
            "L_ans": _require_finite(l_ans, "L_ans"),
            "NLL_unif": _require_finite(nll_unif, "NLL_unif"),
            "gold_nll_sum": _require_finite(gold_nll_sum, "gold_nll_sum"),
            "gold_tok_cnt": int(gold_tok_cnt),
        }
        if t["compute_mcf"]:
            mcf_d = task_mcf[t_idx]
            _require(mcf_d is not None, "Missing MCF dictionary")
            msc = mcf_d["mcf_scores"]
            rec["L_MCF"] = _require_finite(float(msc[g_i]), "L_MCF")
            rec["acc_01_mcf"] = 1.0 if max(range(4), key=lambda k: msc[k]) == g_i else 0.0
            rec["eos_mass"] = _require_finite(float(mcf_d["eos_mass"]), "eos_mass")
        records.append(rec)

    return records, tokens_processed, elapsed_s


# ---------------------------------------------------------------------------
# Statistical Primitives (Pure Stdlib, Zero External Dependencies)
# ---------------------------------------------------------------------------

def _ranks(vals: Sequence[float]) -> list[float]:
    indexed = sorted(enumerate(vals), key=lambda p: p[1])
    out = [0.0] * len(vals)
    i = 0
    while i < len(indexed):
        j = i + 1
        while j < len(indexed) and indexed[j][1] == indexed[i][1]:
            j += 1
        avg_r = 0.5 * (i + j - 1) + 1.0
        for k in range(i, j):
            out[indexed[k][0]] = avg_r
        i = j
    return out


def compute_pearson(xs: Sequence[float], ys: Sequence[float]) -> float:
    n = len(xs)
    _require(n == len(ys) and n >= 2, "Need >=2 paired elements for correlation")
    mx = sum(xs) / float(n)
    my = sum(ys) / float(n)
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    dx = sum((x - mx) ** 2 for x in xs)
    dy = sum((y - my) ** 2 for y in ys)
    if dx <= 0.0 or dy <= 0.0:
        return 0.0
    return num / math.sqrt(dx * dy)


def compute_spearman(xs: Sequence[float], ys: Sequence[float]) -> float:
    return compute_pearson(_ranks(xs), _ranks(ys))


def paired_sign_flip_p(
    vals_better: Sequence[float],
    vals_worse: Sequence[float],
    *,
    seed: int,
    n_perm: int = 5000,
) -> dict[str, Any]:
    """Two-sided/one-sided exact paired sign-flip permutation test on diffs (better - worse)."""
    _require(len(vals_better) == len(vals_worse) and len(vals_better) >= 4, "Need >=4 paired values")
    diffs = [float(a) - float(b) for a, b in zip(vals_better, vals_worse)]
    n = len(diffs)
    obs = sum(diffs) / float(n)
    nonzero = [d for d in diffs if d != 0.0]
    gains = sum(1 for d in diffs if d > 0.0)
    losses = sum(1 for d in diffs if d < 0.0)
    if not nonzero:
        return {"n": n, "mean_delta": obs, "gains": gains, "losses": losses, "p_one_sided": 1.0}
    rng = random.Random(seed)
    ge_cnt = 0
    for _ in range(n_perm):
        s = 0.0
        for d in diffs:
            s += d if (rng.getrandbits(1) == 1) else -d
        if (s / float(n)) >= obs - 1e-15:
            ge_cnt += 1
    p_val = float(ge_cnt + 1) / float(n_perm + 1)
    return {
        "n": n,
        "mean_delta": obs,
        "gains": gains,
        "losses": losses,
        "p_one_sided": p_val,
    }


def select_cal_eta(cal_grid: dict[str, dict[str, Any]]) -> dict[str, Any]:
    """Select optimal eta strictly on cal split using PREREG deterministic tie-break tuple."""
    best_eta_str = max(
        sorted(cal_grid.keys(), key=lambda s: float(s)),
        key=lambda k: (
            float(cal_grid[k]["acc_norm"]),
            float(cal_grid[k]["L_ans"]),
            -abs(float(k) - 0.5),
        ),
    )
    return {"selected_eta": float(best_eta_str), "selected_key": best_eta_str, "cal_metrics": cal_grid[best_eta_str]}


# ---------------------------------------------------------------------------
# Part 2: Synthetic Micro-MoE CPU Routing-Thrash Diagnostic
# ---------------------------------------------------------------------------

def _top_k_indices_and_weights(logits: Sequence[float], k: int) -> tuple[tuple[int, ...], list[float]]:
    order = sorted(range(len(logits)), key=lambda i: (-logits[i], i))[:k]
    top_vals = [logits[i] for i in order]
    mx = max(top_vals)
    exps = [math.exp(v - mx) for v in top_vals]
    denom = sum(exps)
    probs = [e / denom for e in exps]
    return tuple(order), probs


def _rms_norm_vec(x: Sequence[float], eps: float = 1e-6) -> list[float]:
    inv = 1.0 / math.sqrt(sum(v * v for v in x) / float(len(x)) + eps)
    return [v * inv for v in x]


def run_synthetic_micro_moe_ablation(prereg: dict[str, Any]) -> dict[str, Any]:
    """Pure-stdlib CPU micro-MoE routing-thrash diagnostic (block vs layer vs frozen-route)."""
    cfg = prereg["moe_ablation"]
    d_model = int(cfg["d_model"])
    n_layers = int(cfg["n_layers"])
    n_experts = int(cfg["n_experts"])
    top_k = int(cfg["top_k"])
    n_tokens = int(cfg["n_tokens"])
    route_scale = float(cfg["route_scale"])
    num_seeds = int(cfg["num_seeds"])
    seed_base = int(cfg["seed_base"])
    eta = 0.5

    # Represent each expert i via compact pseudo-random rank-1 direction + scale for fast pure-CPU exactness.
    def _moe_layer_step(
        h_mat: list[list[float]],
        gate_w: list[list[float]],
        gate_b: list[float],
        exp_u: list[list[float]],
        exp_v: list[list[float]],
        frozen_routes: list[tuple[tuple[int, ...], list[float]]] | None = None,
    ) -> tuple[list[list[float]], list[tuple[tuple[int, ...], list[float]]]]:
        out_mat: list[list[float]] = []
        routes_out: list[tuple[tuple[int, ...], list[float]]] = []
        for t_i, h in enumerate(h_mat):
            hn = _rms_norm_vec(h)
            if frozen_routes is None:
                logits = [
                    route_scale * sum(gw[c] * hn[c] for c in range(d_model)) + gate_b[e_i]
                    for e_i, gw in enumerate(gate_w)
                ]
                top_idx, top_w = _top_k_indices_and_weights(logits, top_k)
            else:
                top_idx, top_w = frozen_routes[t_i]
            routes_out.append((top_idx, top_w))
            delta = [0.0] * d_model
            for e_id, w_e in zip(top_idx, top_w):
                eu = exp_u[e_id]
                ev = exp_v[e_id]
                proj = sum(eu[c] * hn[c] for c in range(d_model))
                act = proj / (1.0 + math.exp(-max(-20.0, min(20.0, proj))))  # SiLU scalar bottleneck
                scale_e = w_e * act
                for c in range(d_model):
                    delta[c] += scale_e * ev[c]
            out_mat.append([h[c] + delta[c] for c in range(d_model)])
        return out_mat, routes_out

    def _damped_blend(h_old: list[list[float]], h_new: list[list[float]], step: float) -> list[list[float]]:
        return [[(1.0 - step) * a + step * b for a, b in zip(r0, r1)] for r0, r1 in zip(h_old, h_new)]

    def _flip_rate(r1: list[tuple[tuple[int, ...], list[float]]], r2: list[tuple[tuple[int, ...], list[float]]]) -> float:
        flips = 0
        total = 0
        for (idx1, _), (idx2, _) in zip(r1, r2):
            s1 = set(idx1)
            s2 = set(idx2)
            flips += len(s1.symmetric_difference(s2)) // 2
            total += top_k
        return float(flips) / float(max(total, 1))

    block_flips: list[float] = []
    layer_flips: list[float] = []
    frozen_flips: list[float] = []
    frozen_rel_diffs: list[float] = []

    for s_idx in range(num_seeds):
        rng = random.Random(seed_base + s_idx)
        inv_s = 1.0 / math.sqrt(float(d_model))
        x0 = [[rng.gauss(0.0, 1.0) for _ in range(d_model)] for _ in range(n_tokens)]
        layers_params = []
        for _ in range(n_layers):
            gw = [[rng.gauss(0.0, inv_s * 0.25) for _ in range(d_model)] for _ in range(n_experts)]
            gb = [rng.gauss(0.0, 0.05) for _ in range(n_experts)]
            eu = [[rng.gauss(0.0, inv_s) for _ in range(d_model)] for _ in range(n_experts)]
            ev = [[rng.gauss(0.0, inv_s * 0.5) for _ in range(d_model)] for _ in range(n_experts)]
            layers_params.append((gw, gb, eu, ev))

        # 1) Block-mode K=2 damped Euler: [L0..L3] -> blend -> [L0..L3] -> blend
        hb1 = x0
        routes_b1: list[list[tuple[tuple[int, ...], list[float]]]] = []
        for gw, gb, eu, ev in layers_params:
            hb1, r_l = _moe_layer_step(hb1, gw, gb, eu, ev)
            routes_b1.append(r_l)
        hb_mid = _damped_blend(x0, hb1, eta)
        hb2 = hb_mid
        routes_b2: list[list[tuple[tuple[int, ...], list[float]]]] = []
        for gw, gb, eu, ev in layers_params:
            hb2, r_l = _moe_layer_step(hb2, gw, gb, eu, ev)
            routes_b2.append(r_l)
        b_flip = sum(_flip_rate(r1, r2) for r1, r2 in zip(routes_b1, routes_b2)) / float(n_layers)
        block_flips.append(b_flip)

        # 2) Layer-mode K=2 damped Euler (unfrozen router on pass 2)
        hl = x0
        l_flip_sum = 0.0
        for gw, gb, eu, ev in layers_params:
            o1, r1 = _moe_layer_step(hl, gw, gb, eu, ev)
            mid = _damped_blend(hl, o1, eta)
            o2, r2 = _moe_layer_step(mid, gw, gb, eu, ev)
            hl = _damped_blend(mid, o2, eta)
            l_flip_sum += _flip_rate(r1, r2)
        layer_flips.append(l_flip_sum / float(n_layers))

        # 3) Layer-mode K=2 damped Euler with frozen pass-1 routes
        hf = x0
        f_flip_sum = 0.0
        for gw, gb, eu, ev in layers_params:
            o1, r1 = _moe_layer_step(hf, gw, gb, eu, ev)
            mid = _damped_blend(hf, o1, eta)
            o2, r2 = _moe_layer_step(mid, gw, gb, eu, ev, frozen_routes=r1)
            hf = _damped_blend(mid, o2, eta)
            f_flip_sum += _flip_rate(r1, r2)
        frozen_flips.append(f_flip_sum / float(n_layers))

        num = sum((a - b) ** 2 for r_a, r_b in zip(hf, hl) for a, b in zip(r_a, r_b))
        den = sum(b * b for r_b in hl for b in r_b)
        frozen_rel_diffs.append(math.sqrt(num / max(den, 1e-18)))

    mean_block = sum(block_flips) / float(num_seeds)
    mean_layer = sum(layer_flips) / float(num_seeds)
    mean_frozen = sum(frozen_flips) / float(num_seeds)
    mean_frel = sum(frozen_rel_diffs) / float(num_seeds)
    _require(mean_frozen == 0.0, f"Frozen routing flip rate must be 0.0, got {mean_frozen}")
    _require(mean_layer < mean_block, f"Expected layer_mode flip {mean_layer} < block_mode {mean_block}")

    return {
        "scope": str(cfg["scope"]),
        "law4_scope_limit": (
            "Synthetic micro-MoE CPU ablation (Inkling-2-Mini / Silqing cached only as 19G NVFP4, "
            "14G siliquant-hf-v1, and 12G .slqi; zero PyTorch BF16 weights <= 7.0 GiB VRAM)."
        ),
        "n_layers": n_layers,
        "n_experts": n_experts,
        "top_k": top_k,
        "n_tokens": n_tokens,
        "num_seeds": num_seeds,
        "block_mode_route_flip_rate": mean_block,
        "layer_mode_route_flip_rate": mean_layer,
        "layer_mode_frozen_route_flip_rate": mean_frozen,
        "block_to_layer_thrash_ratio": mean_block / max(mean_layer, 1e-12),
        "frozen_vs_unfrozen_layer_rel_l2": mean_frel,
    }


# ---------------------------------------------------------------------------
# Verdict Derivation & Report Rendering (Shared by Live Run & --check)
# ---------------------------------------------------------------------------

def _summarize_arm_vectors(vecs: dict[str, Sequence[float]], tok_sum: int, nll_sum: float) -> dict[str, float]:
    n = len(vecs["acc_01"])
    _require(n > 0, "Empty arm vector")
    return {
        "n": float(n),
        "acc_01": sum(float(x) for x in vecs["acc_01"]) / float(n),
        "acc_norm": sum(float(x) for x in vecs["acc_norm"]) / float(n),
        "ans_acc_tok": sum(float(x) for x in vecs["ans_acc_tok"]) / float(n),
        "L_ans": sum(float(x) for x in vecs["L_ans"]) / float(n),
        "NLL_unif": nll_sum / float(max(tok_sum, 1)),
    }


def _summarize_s200_format_records(records_by_cond: dict[str, list[dict[str, Any]]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for cond in ("canon", "perm_rot", "cap_fmt"):
        rows = records_by_cond[cond]
        n = len(rows)
        _require(n > 0, f"Empty S200 condition {cond}")
        tok_s = sum(int(r["gold_tok_cnt"]) for r in rows)
        nll_s = sum(float(r["gold_nll_sum"]) for r in rows)
        out[cond] = {
            "acc_01_mcf": sum(float(r["acc_01_mcf"]) for r in rows) / float(n),
            "acc_01_cloze": sum(float(r["acc_01"]) for r in rows) / float(n),
            "acc_norm": sum(float(r["acc_norm"]) for r in rows) / float(n),
            "L_MCF": sum(float(r["L_MCF"]) for r in rows) / float(n),
            "L_ans": sum(float(r["L_ans"]) for r in rows) / float(n),
            "NLL_unif": nll_s / float(max(tok_s, 1)),
            "eos_mass": sum(float(r["eos_mass"]) for r in rows) / float(n),
        }

    # Permutation stability perm_rot vs canon
    c_rows = {str(r["item_id"]): r for r in records_by_cond["canon"]}
    p_rows = {str(r["item_id"]): r for r in records_by_cond["perm_rot"]}
    ids = sorted(c_rows.keys())
    _require(ids == sorted(p_rows.keys()) and len(ids) > 0, "S200 perm_rot ID mismatch")

    def _sd(vals: Sequence[float]) -> float:
        mu = sum(vals) / float(len(vals))
        return max(math.sqrt(sum((v - mu) ** 2 for v in vals) / float(len(vals))), 1e-8)

    sd_ans = _sd([float(c_rows[i]["L_ans"]) for i in ids])
    sd_mcf = _sd([float(c_rows[i]["L_MCF"]) for i in ids])
    pv_ans_z = sum(0.5 * (float(p_rows[i]["L_ans"]) - float(c_rows[i]["L_ans"])) ** 2 for i in ids) / (float(len(ids)) * sd_ans * sd_ans)
    pv_mcf_z = sum(0.5 * (float(p_rows[i]["L_MCF"]) - float(c_rows[i]["L_MCF"])) ** 2 for i in ids) / (float(len(ids)) * sd_mcf * sd_mcf)
    mcf_flip = sum(1.0 for i in ids if p_rows[i]["acc_01_mcf"] != c_rows[i]["acc_01_mcf"]) / float(len(ids))
    ans_flip = sum(1.0 for i in ids if p_rows[i]["acc_norm"] != c_rows[i]["acc_norm"]) / float(len(ids))
    out["perm_stability"] = {
        "perm_var_z_L_ans": pv_ans_z,
        "perm_var_z_L_MCF": pv_mcf_z,
        "mcf_perm_flip_rate": mcf_flip,
        "ans_norm_perm_flip_rate": ans_flip,
    }
    return out


def derive_verdict_from_outcomes(
    prereg: dict[str, Any],
    prereg_sha: str,
    outcomes: dict[str, Any],
    outcomes_sha: str,
    *,
    sqnr_summary: dict[str, Any],
    moe_ablation: dict[str, Any],
    nvml_telemetry: dict[str, Any],
    runtime_stats: dict[str, Any],
    hygiene_status: dict[str, Any],
    loop_sanity: dict[str, Any],
) -> dict[str, Any]:
    """Deterministically re-derive every aggregate, p-value, kill gate, and verdict from outcomes."""
    kg1_cfg = prereg["kill_gates"]["KG-1"]
    kg2_cfg = prereg["kill_gates"]["KG-2"]
    kg3_cfg = prereg["kill_gates"]["KG-3"]
    kg4_cfg = prereg["kill_gates"]["KG-4"]
    anc = prereg["immutable_anchors"]
    n_perm = int(kg1_cfg["n_perm"])
    p_thr = float(kg1_cfg["p_threshold"])

    suites: Sequence[str] = outcomes["suites"]
    n_eval = len(suites)
    _require(n_eval >= int(kg1_cfg["min_eval_items"]), f"Eval items {n_eval} < {kg1_cfg['min_eval_items']}")

    model_summaries: dict[str, Any] = {}
    paired_tests: dict[str, Any] = {}
    kg1_by_model: dict[str, bool] = {}
    kg2_by_model: dict[str, bool] = {}

    for m_i, model_name in enumerate(MODELS_ORDER):
        m_data = outcomes["models"][model_name]
        cal_grid = m_data["cal_grid"]
        sel = select_cal_eta(cal_grid)
        _require(abs(sel["selected_eta"] - float(m_data["selected_eta"])) <= 1e-12, f"Selected eta mismatch for {model_name}")

        arms_eval_summary: dict[str, Any] = {}
        arms_by_suite: dict[str, dict[str, Any]] = {}
        s200_summary: dict[str, Any] = {}

        for arm in ARMS_ORDER:
            vecs = m_data["eval_arms"][arm]
            for k in ("acc_01", "acc_norm", "ans_acc_tok", "L_ans", "NLL_unif", "gold_nll_sum", "gold_tok_cnt"):
                _require(len(vecs[k]) == n_eval, f"Length mismatch for {model_name}/{arm}/{k}")
            tok_sum = sum(int(x) for x in vecs["gold_tok_cnt"])
            nll_sum = sum(float(x) for x in vecs["gold_nll_sum"])
            arms_eval_summary[arm] = _summarize_arm_vectors(vecs, tok_sum, nll_sum)
            arms_eval_summary[arm]["tokens_processed"] = int(m_data["arm_runtime"][arm]["tokens_processed"])
            arms_eval_summary[arm]["elapsed_s"] = float(m_data["arm_runtime"][arm]["elapsed_s"])
            arms_eval_summary[arm]["tok_per_s"] = (
                float(m_data["arm_runtime"][arm]["tokens_processed"]) / max(float(m_data["arm_runtime"][arm]["elapsed_s"]), 1e-6)
            )

            # Per-suite breakdown
            sb: dict[str, Any] = {}
            for sname in ("arc_easy", "arc_challenge", "s200_mcq"):
                idxs = [i for i, su in enumerate(suites) if su == sname]
                _require(len(idxs) > 0, f"Missing suite {sname}")
                sub_v = {k: [vecs[k][i] for i in idxs] for k in ("acc_01", "acc_norm", "ans_acc_tok", "L_ans", "NLL_unif")}
                sub_tok = sum(int(vecs["gold_tok_cnt"][i]) for i in idxs)
                sub_nll = sum(float(vecs["gold_nll_sum"][i]) for i in idxs)
                sb[sname] = _summarize_arm_vectors(sub_v, sub_tok, sub_nll)
            arms_by_suite[arm] = sb
            s200_summary[arm] = _summarize_s200_format_records(m_data["s200_formats"][arm])

        # Paired permutation tests for Euler vs K1, Null Band, Heavy-Ball, Wrong-Sign
        eu_v = m_data["eval_arms"]["k2_damped_euler"]
        k1_v = m_data["eval_arms"]["k1_baseline"]
        hb_v = m_data["eval_arms"]["k2_heavy_ball"]
        nb_v = m_data["eval_arms"]["null_band"]
        ws_v = m_data["eval_arms"]["null_wrong_sign"]

        seed_m = 206100 + m_i * 100
        pt_m = {
            "euler_vs_k1_L_ans": paired_sign_flip_p(eu_v["L_ans"], k1_v["L_ans"], seed=seed_m + 1, n_perm=n_perm),
            "euler_vs_k1_acc_norm": paired_sign_flip_p(eu_v["acc_norm"], k1_v["acc_norm"], seed=seed_m + 2, n_perm=n_perm),
            "euler_vs_null_band_L_ans": paired_sign_flip_p(eu_v["L_ans"], nb_v["L_ans"], seed=seed_m + 3, n_perm=n_perm),
            "euler_vs_null_band_acc_norm": paired_sign_flip_p(eu_v["acc_norm"], nb_v["acc_norm"], seed=seed_m + 4, n_perm=n_perm),
            "euler_vs_heavy_ball_L_ans": paired_sign_flip_p(eu_v["L_ans"], hb_v["L_ans"], seed=seed_m + 5, n_perm=n_perm),
            "euler_vs_heavy_ball_acc_norm": paired_sign_flip_p(eu_v["acc_norm"], hb_v["acc_norm"], seed=seed_m + 6, n_perm=n_perm),
            "euler_vs_wrong_sign_L_ans": paired_sign_flip_p(eu_v["L_ans"], ws_v["L_ans"], seed=seed_m + 7, n_perm=n_perm),
            "euler_vs_wrong_sign_acc_norm": paired_sign_flip_p(eu_v["acc_norm"], ws_v["acc_norm"], seed=seed_m + 8, n_perm=n_perm),
        }

        delta_nll = arms_eval_summary["k2_damped_euler"]["NLL_unif"] - arms_eval_summary["k1_baseline"]["NLL_unif"]
        lans_ok = (
            pt_m["euler_vs_k1_L_ans"]["mean_delta"] > 0.0
            and pt_m["euler_vs_k1_L_ans"]["p_one_sided"] < p_thr
            and pt_m["euler_vs_null_band_L_ans"]["mean_delta"] > 0.0
            and pt_m["euler_vs_null_band_L_ans"]["p_one_sided"] < p_thr
        )
        accn_ok = (
            pt_m["euler_vs_k1_acc_norm"]["mean_delta"] > 0.0
            and pt_m["euler_vs_k1_acc_norm"]["p_one_sided"] < p_thr
            and pt_m["euler_vs_null_band_acc_norm"]["mean_delta"] > 0.0
            and pt_m["euler_vs_null_band_acc_norm"]["p_one_sided"] < p_thr
        )
        kg1_by_model[model_name] = bool((lans_ok or accn_ok) and (delta_nll <= float(kg1_cfg["max_delta_nll_unif"])))

        hb_lans_ok = (
            pt_m["euler_vs_heavy_ball_L_ans"]["mean_delta"] > 0.0
            and pt_m["euler_vs_heavy_ball_L_ans"]["p_one_sided"] < float(kg2_cfg["p_threshold"])
        )
        hb_accn_ok = (
            pt_m["euler_vs_heavy_ball_acc_norm"]["mean_delta"] > 0.0
            and pt_m["euler_vs_heavy_ball_acc_norm"]["p_one_sided"] < float(kg2_cfg["p_threshold"])
        )
        kg2_by_model[model_name] = bool(hb_lans_ok or hb_accn_ok)

        paired_tests[model_name] = pt_m
        model_summaries[model_name] = {
            "selected_eta": sel["selected_eta"],
            "cal_grid": cal_grid,
            "eval_combined": arms_eval_summary,
            "eval_by_suite": arms_by_suite,
            "s200_format_eval": s200_summary,
            "euler_overhead_pct": 100.0
            * (
                (arms_eval_summary["k2_damped_euler"]["elapsed_s"] / max(arms_eval_summary["k1_baseline"]["elapsed_s"], 1e-6))
                - 1.0
            ),
        }

    # Quantization parity (SiliQwen 2.0 vs BF16 on K=2 Damped Euler & K=1)
    bf_eu_lans = outcomes["models"]["bf16"]["eval_arms"]["k2_damped_euler"]["L_ans"]
    sq_eu_lans = outcomes["models"]["siliqwen2"]["eval_arms"]["k2_damped_euler"]["L_ans"]
    bf_k1_lans = outcomes["models"]["bf16"]["eval_arms"]["k1_baseline"]["L_ans"]
    sq_k1_lans = outcomes["models"]["siliqwen2"]["eval_arms"]["k1_baseline"]["L_ans"]
    rho_eu_lans = compute_spearman(bf_eu_lans, sq_eu_lans)
    rho_k1_lans = compute_spearman(bf_k1_lans, sq_k1_lans)

    quant_parity = {
        "spearman_L_ans_k2_euler": rho_eu_lans,
        "spearman_L_ans_k1_baseline": rho_k1_lans,
        "pearson_L_ans_k2_euler": compute_pearson(bf_eu_lans, sq_eu_lans),
        "delta_acc_norm_k2_euler": (
            model_summaries["siliqwen2"]["eval_combined"]["k2_damped_euler"]["acc_norm"]
            - model_summaries["bf16"]["eval_combined"]["k2_damped_euler"]["acc_norm"]
        ),
        "delta_L_ans_k2_euler": (
            model_summaries["siliqwen2"]["eval_combined"]["k2_damped_euler"]["L_ans"]
            - model_summaries["bf16"]["eval_combined"]["k2_damped_euler"]["L_ans"]
        ),
    }

    kg1_pass = bool(kg1_by_model["bf16"] and kg1_by_model["siliqwen2"])
    kg2_pass = bool(kg2_by_model["bf16"] and kg2_by_model["siliqwen2"])
    kg3_pass = bool(
        rho_eu_lans >= float(kg3_cfg["min_spearman_rho_lans"])
        and float(nvml_telemetry["energy_j_per_tok"]) > 0.0
        and float(nvml_telemetry["energy_tok_per_j"]) > 0.0
    )

    nvml_ok = bool(
        nvml_telemetry.get("provenance_tag") == anc["energy_power_status"]
        and NVML_DISCLAIMER in str(nvml_telemetry.get("disclaimer", ""))
        and float(nvml_telemetry.get("nvml_hz", 0.0)) >= float(anc["nvml_min_hz"])
        and _is_strict_int(nvml_telemetry.get("nvml_samples"))
        and int(nvml_telemetry["nvml_samples"]) >= int(anc["nvml_min_samples"])
    )
    moe_ok = bool(
        moe_ablation.get("layer_mode_frozen_route_flip_rate") == 0.0
        and float(moe_ablation["layer_mode_route_flip_rate"]) < float(moe_ablation["block_mode_route_flip_rate"])
        and _is_strict_int(moe_ablation.get("num_seeds"))
        and int(moe_ablation["num_seeds"]) >= 5
    )
    hyg_ok = bool(hygiene_status) and all(val is True for val in hygiene_status.values())
    res_ok = bool(
        _is_strict_int(runtime_stats.get("cuda_alloc_after_bytes"))
        and int(runtime_stats["cuda_alloc_after_bytes"]) == 0
        and float(runtime_stats.get("peak_vram_gib", 999.0)) <= float(kg4_cfg["max_vram_gib"])
        and _is_strict_int(runtime_stats.get("backprop_bytes_rollout"))
        and int(runtime_stats["backprop_bytes_rollout"]) == 0
        and runtime_stats.get("rot_mode") == anc["slqw_rot_mode"]
    )
    kg4_pass = bool(nvml_ok and moe_ok and hyg_ok and res_ok)

    if kg1_pass and kg2_pass and kg3_pass and kg4_pass:
        decision = "PROMOTE_TO_STAGE2"
    elif kg4_pass and kg3_pass and (kg1_by_model["bf16"] or kg1_by_model["siliqwen2"] or kg2_by_model["bf16"] or kg2_by_model["siliqwen2"]):
        decision = "PARTIAL_UNLOCK"
    else:
        decision = "KILL_FALSIFIED"

    overall_pass = bool(kg1_pass and kg2_pass and kg3_pass and kg4_pass)

    return {
        "schema": "aletheia.verdict.w24.s206_qwen_euler_loop.v1",
        "track": TRACK_NAME,
        "experiment": EXPERIMENT_ID,
        "prereg_sha256": prereg_sha,
        "paired_outcomes_sha256": outcomes_sha,
        "decision": decision,
        "overall_pass": overall_pass,
        "kill_gates": {
            "KG-1": kg1_pass,
            "KG-2": kg2_pass,
            "KG-3": kg3_pass,
            "KG-4": kg4_pass,
        },
        "kill_gates_detail": {
            "kg1_by_model": kg1_by_model,
            "kg2_by_model": kg2_by_model,
            "nvml_ok": nvml_ok,
            "moe_ok": moe_ok,
            "hygiene_ok": hyg_ok,
            "resources_ok": res_ok,
        },
        "eval_item_count": n_eval,
        "model_summaries": model_summaries,
        "paired_tests": paired_tests,
        "quant_parity": quant_parity,
        "sqnr_summary": sqnr_summary,
        "moe_ablation": moe_ablation,
        "loop_sanity": loop_sanity,
        "nvml_telemetry": nvml_telemetry,
        "runtime_stats": runtime_stats,
        "hygiene_status": hygiene_status,
    }


def render_stage1_report(v: dict[str, Any]) -> str:
    ms = v["model_summaries"]
    pt = v["paired_tests"]
    qp = v["quant_parity"]
    moe = v["moe_ablation"]
    nv = v["nvml_telemetry"]
    rt = v["runtime_stats"]
    kg = v["kill_gates"]

    lines: list[str] = [
        f"# Track S206 Stage-1 Report (`{EXPERIMENT_ID}`: `P259e` `K=2` Damped Euler vs Heavy-Ball & Null)",
        "",
        f"- **Models:** BF16 `Qwen/Qwen2.5-1.5B-Instruct` (`{MODEL_SNAPSHOT_SHA}`) & quantized `SiliQwen 2.0` (`{SLQW_FILENAME}`, `rot_mode={rt['rot_mode']}`)",
        f"- **PREREG SHA-256:** `{v['prereg_sha256']}` | **Paired Outcomes SHA-256:** `{v['paired_outcomes_sha256']}`",
        f"- **Decision:** `{v['decision']}` (`overall_pass={v['overall_pass']}`)",
        f"- **Kill Gates:** `KG-1={kg['KG-1']}` (`bf16={v['kill_gates_detail']['kg1_by_model']['bf16']}`, `siliqwen2={v['kill_gates_detail']['kg1_by_model']['siliqwen2']}`), `KG-2={kg['KG-2']}` (`bf16={v['kill_gates_detail']['kg2_by_model']['bf16']}`, `siliqwen2={v['kill_gates_detail']['kg2_by_model']['siliqwen2']}`), `KG-3={kg['KG-3']}`, `KG-4={kg['KG-4']}`",
        f"- **Novelty & Oracle Tags (`SOP-18`):** `N0` (`P259e` / `TFLT`), `N1` (cal-selected `K=2` Damped Euler vs Heavy-Ball vs `null_band` across BF16 `Qwen2.5-1.5B` & quantized `SiliQwen 2.0` + `S200` `L_ans`/`L_MCF` + micro-MoE thrash ablation), `backprop_bytes_rollout={rt['backprop_bytes_rollout']} B`.",
        "",
        f"## 1. Cal-Only Tuning (`N_cal=224`) & Combined Held-Out Eval (`N_eval={v['eval_item_count']}`)",
    ]

    for m_name, m_label in (("bf16", "BF16 Qwen2.5-1.5B-Instruct"), ("siliqwen2", "Quantized SiliQwen 2.0 (.slqw v2)")):
        md = ms[m_name]
        lines.append(f"### {m_label} (`cal`-selected `eta*={md['selected_eta']:.3f}`, overhead `{md['euler_overhead_pct']:+.1f}%`)")
        lines.append("| Arm | `acc_01` | `acc_norm` | `ans_acc_tok` | `L_ans` | `NLL_unif` | `tok/s` |")
        lines.append("|---|---:|---:|---:|---:|---:|---:|")
        for arm in ARMS_ORDER:
            r = md["eval_combined"][arm]
            lines.append(
                f"| `{arm}` | `{r['acc_01']:.4f}` | `{r['acc_norm']:.4f}` | `{r['ans_acc_tok']:.4f}` | `{r['L_ans']:.4f}` | `{r['NLL_unif']:.4f}` | `{r['tok_per_s']:.1f}` |"
            )
        p_m = pt[m_name]
        lines.extend(
            [
                "",
                f"- **Paired Permutation Tests (`{m_name}`):** "
                f"`Euler vs K=1` (`d_L_ans={p_m['euler_vs_k1_L_ans']['mean_delta']:+.5f}`, `p={p_m['euler_vs_k1_L_ans']['p_one_sided']:.5f}`; "
                f"`d_acc_norm={p_m['euler_vs_k1_acc_norm']['mean_delta']:+.4f}`, `p={p_m['euler_vs_k1_acc_norm']['p_one_sided']:.5f}`), "
                f"`Euler vs null_band` (`d_L_ans={p_m['euler_vs_null_band_L_ans']['mean_delta']:+.5f}`, `p={p_m['euler_vs_null_band_L_ans']['p_one_sided']:.5f}`; "
                f"`d_acc_norm={p_m['euler_vs_null_band_acc_norm']['mean_delta']:+.4f}`, `p={p_m['euler_vs_null_band_acc_norm']['p_one_sided']:.5f}`), "
                f"`Euler vs Heavy-Ball` (`d_L_ans={p_m['euler_vs_heavy_ball_L_ans']['mean_delta']:+.5f}`, `p={p_m['euler_vs_heavy_ball_L_ans']['p_one_sided']:.5f}`; "
                f"`d_acc_norm={p_m['euler_vs_heavy_ball_acc_norm']['mean_delta']:+.4f}`, `p={p_m['euler_vs_heavy_ball_acc_norm']['p_one_sided']:.5f}`)",
                "",
            ]
        )

    lines.extend(
        [
            "## 2. Suite Breakdown (`ARC-Easy`, `ARC-Challenge`, & `S200` `L_ans`/`L_MCF` Stability)",
            "| Model / Arm | `ARC-Easy acc_norm` | `ARC-Chal acc_norm` | `S200 L_MCF` | `S200 L_ans` | `perm_var_z(L_ans/L_MCF)` |",
            "|---|---:|---:|---:|---:|---:|",
        ]
    )
    for m_name in MODELS_ORDER:
        md = ms[m_name]
        for arm in ("k1_baseline", "k2_damped_euler", "k2_heavy_ball", "null_band"):
            ae = md["eval_by_suite"][arm]["arc_easy"]
            ac = md["eval_by_suite"][arm]["arc_challenge"]
            s2 = md["s200_format_eval"][arm]
            ps = s2["perm_stability"]
            lines.append(
                f"| `{m_name}/{arm}` | `{ae['acc_norm']:.4f}` | `{ac['acc_norm']:.4f}` | `{s2['canon']['L_MCF']:.4f}` | `{s2['canon']['L_ans']:.4f}` | `{ps['perm_var_z_L_ans']:.4f} / {ps['perm_var_z_L_MCF']:.4f}` |"
            )

    lines.extend(
        [
            "",
            "## 3. Quantization Parity (`KG-3`), Synthetic Micro-MoE Thrash (`Part 2`), & Live NVML",
            f"- **Quantization Parity (`SiliQwen 2.0` vs `BF16`):** `spearman_L_ans(K=2 Euler)={qp['spearman_L_ans_k2_euler']:.4f}` (vs `K=1` `{qp['spearman_L_ans_k1_baseline']:.4f}`), `pearson_L_ans(K=2)={qp['pearson_L_ans_k2_euler']:.4f}`, `delta_acc_norm={qp['delta_acc_norm_k2_euler']:+.4f}`, `delta_L_ans={qp['delta_L_ans_k2_euler']:+.5f}`.",
            f"- **Micro-MoE Routing-Thrash Diagnostic (`{moe['scope']}`, `{moe['num_seeds']}` seeds, `E={moe['n_experts']}`, `top_k={moe['top_k']}`):** `block_mode_flip={moe['block_mode_route_flip_rate']:.4f}` -> `layer_mode_flip={moe['layer_mode_route_flip_rate']:.4f}` (`{moe['block_to_layer_thrash_ratio']:.2f}x` cut) -> `frozen_route_flip={moe['layer_mode_frozen_route_flip_rate']:.4f}` (`rel_L2={moe['frozen_vs_unfrozen_layer_rel_l2']:.4f}`).",
            f"- **Law-4 MoE Scope Limit:** {moe['law4_scope_limit']}",
            f"- **Live NVML (`{nv['provenance_tag']}`):** `{nv['nvml_avg_power_w']:.2f} W`, `{nv['energy_j_per_tok']:.5f} J/tok`, `{nv['energy_tok_per_j']:.2f} tok/J`, `{nv['energy_wh_run']:.6f} Wh`, `peak={nv['gpu_temp_c']:.1f} C` (`{nv['nvml_samples']}` @ `{nv['nvml_hz']:.1f} Hz`) — {nv['disclaimer']}",
            f"- **Resources:** `peak_vram_gib={rt['peak_vram_gib']:.3f}`, `cuda_alloc_after={rt['cuda_alloc_after_bytes']} B`, `total_tokens={rt['total_tokens_processed']}`.",
        ]
    )
    return "\n".join(lines) + "\n"


# ---------------------------------------------------------------------------
# Selftests & Live Execution
# ---------------------------------------------------------------------------

def _assert_negative_controls() -> None:
    """R5 explicit must-fail negative controls."""
    # 1) Strict int vs bool
    _require(not _is_strict_int(True), "bool accepted as strict int")
    _require(not _strict_json_eq({"a": True}, {"a": 1}), "_strict_json_eq conflated True and 1")
    # 2) Non-finite JSON & duplicate keys & CR rejection
    for bad_json in (b'{"x": NaN}', b'{"a": 1, "a": 2}', b'{"a": 1}\r\n'):
        threw = False
        try:
            parse_json_bytes_strict(bad_json, "neg")
        except HygieneError:
            threw = True
        _require(threw, f"Failed to reject bad JSON: {bad_json!r}")
    # 3) BOS guard must fail on missing BOS
    threw_bos = False
    try:
        validate_bos_guard([10, 20, 30], label="neg_bos")
    except BosContractError:
        threw_bos = True
    _require(threw_bos, "BOS guard failed to reject non-BOS head")
    # 4) NVML summary before __exit__ must fail
    nv = NvmlEnergyMonitor()
    threw_nvml = False
    try:
        nv.summary(100)
    except GateFailureError:
        threw_nvml = True
    _require(threw_nvml, "NVML summary allowed before __exit__")


def run_cpu_selftest() -> int:
    t0 = time.monotonic()
    tdir = _track_dir()
    prereg = read_json_strict(tdir / PREREG_FILENAME)
    prereg_sha = _file_sha256(tdir / PREREG_FILENAME)
    _require(prereg_sha == PINNED_PREREG_SHA256, f"PREREG sha mismatch: {prereg_sha} != {PINNED_PREREG_SHA256}")

    hyg_py = scan_python_ast_and_hygiene(Path(__file__).resolve())
    hyg_dir = scan_track_text_hygiene(tdir)
    _assert_negative_controls()

    # Deterministic S200 MCQ test + ARC parquet integrity if cached
    s200 = _build_s200_style_mcq(prereg)
    _require(len(s200["cal"]) == 32 and len(s200["eval"]) == 64, "S200 MCQ size error")

    # Synthetic micro-MoE CPU diagnostic
    moe_res = run_synthetic_micro_moe_ablation(prereg)

    # Dry-run verdict + report roundtrip
    n_syn = 1164
    syn_suites = ["arc_easy"] * 800 + ["arc_challenge"] * 300 + ["s200_mcq"] * 64
    rng = random.Random(206999)
    syn_models: dict[str, Any] = {}
    for m_name in MODELS_ORDER:
        cal_grid = {
            "0.25": {"acc_norm": 0.52, "L_ans": -1.8, "NLL_unif": 2.2},
            "0.375": {"acc_norm": 0.54, "L_ans": -1.75, "NLL_unif": 2.18},
            "0.5": {"acc_norm": 0.57, "L_ans": -1.65, "NLL_unif": 2.15},
            "0.625": {"acc_norm": 0.53, "L_ans": -1.78, "NLL_unif": 2.21},
        }
        eval_arms: dict[str, Any] = {}
        arm_rt: dict[str, Any] = {}
        s200_fmts: dict[str, Any] = {}
        for arm in ARMS_ORDER:
            boost = 0.08 if arm == "k2_damped_euler" else (0.01 if arm == "k2_heavy_ball" else (-0.05 if arm == "null_wrong_sign" else 0.0))
            acc_v = [1.0 if rng.random() < (0.55 + boost) else 0.0 for _ in range(n_syn)]
            eval_arms[arm] = {
                "acc_01": acc_v,
                "acc_norm": acc_v,
                "ans_acc_tok": acc_v,
                "L_ans": [-1.7 + boost + 0.02 * (rng.random() - 0.5) for _ in range(n_syn)],
                "NLL_unif": [2.2 - 0.1 * boost for _ in range(n_syn)],
                "gold_nll_sum": [80.0 - boost for _ in range(n_syn)],
                "gold_tok_cnt": [40 for _ in range(n_syn)],
            }
            arm_rt[arm] = {"tokens_processed": 50000, "elapsed_s": 10.0}
            s200_fmts[arm] = {
                cond: [
                    {
                        "item_id": str(i),
                        "acc_01_mcf": 1.0 if (i % 2 == 0) else 0.0,
                        "acc_01": 1.0,
                        "acc_norm": 1.0,
                        "L_MCF": -1.5 + (0.4 if cond == "perm_rot" else 0.0) * (1 if i % 2 == 0 else -1),
                        "L_ans": -1.6 + 0.02 * (1 if cond == "perm_rot" else 0),
                        "gold_nll_sum": 80.0,
                        "gold_tok_cnt": 40,
                        "eos_mass": 0.001,
                    }
                    for i in range(64)
                ]
                for cond in ("canon", "perm_rot", "cap_fmt")
            }
        syn_models[m_name] = {"selected_eta": 0.5, "cal_grid": cal_grid, "eval_arms": eval_arms, "arm_runtime": arm_rt, "s200_formats": s200_fmts}

    syn_outcomes = {"suites": syn_suites, "models": syn_models}
    syn_sha = _sha256_bytes(canonical_json_bytes(syn_outcomes))
    syn_nv = {
        "provenance_tag": "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
        "disclaimer": NVML_DISCLAIMER,
        "duration_s": 10.0,
        "tokens_processed": 100000,
        "nvml_samples": 1000,
        "nvml_hz": 100.0,
        "nvml_avg_power_w": 72.0,
        "energy_j_total": 720.0,
        "energy_j_per_tok": 0.0072,
        "energy_tok_per_j": 138.88,
        "energy_wh_run": 0.2,
        "gpu_temp_c": 68.0,
        "gpu_temp_mean_c": 64.0,
    }
    syn_rt = {"peak_vram_gib": 3.5, "cuda_alloc_after_bytes": 0, "backprop_bytes_rollout": 0, "rot_mode": 1, "total_tokens_processed": 100000}
    syn_v = derive_verdict_from_outcomes(
        prereg, prereg_sha, syn_outcomes, syn_sha,
        sqnr_summary={"w_emb_sqnr_db": 25.0},
        moe_ablation=moe_res,
        nvml_telemetry=syn_nv,
        runtime_stats=syn_rt,
        hygiene_status={**hyg_py, **hyg_dir},
        loop_sanity={"bf16": {"k2_damped_euler": 0.5}},
    )
    rep_md = render_stage1_report(syn_v)
    _require("Track S206 Stage-1 Report" in rep_md and syn_v["kill_gates"]["KG-4"] is True, "Dry-run verdict/report smoke failed")

    # Verify JSON strict roundtrip
    rt_v = parse_json_bytes_strict(canonical_json_bytes(syn_v), "dryrun_verdict")
    _require(_strict_json_eq(rt_v, syn_v), "Dry-run JSON strict roundtrip mismatch")

    print(json.dumps({
        "cpu_selftest": "PASS",
        "elapsed_s": round(time.monotonic() - t0, 4),
        "prereg_sha256": prereg_sha,
        "moe_ablation": moe_res,
        "dryrun_decision": syn_v["decision"],
    }, indent=2, sort_keys=True))
    return 0


def _build_mock_slqw_file(
    tmp_path: Path,
    weights_ref: dict[str, Any],
    *,
    num_layers: int = 2,
    hidden: int = 32,
    interm: int = 64,
    vocab: int = 128,
) -> Path:
    """Create a tiny valid .slqw v2 mock file and verify header/dequant roundtrip."""
    import numpy as np
    import torch

    # Use standard QWEN2 constants only when full-size; here test exact pack/dequant math directly on Had.16.3.
    q_mat = _rot_matrix_torch(torch.device("cpu"), torch.float32)
    w = weights_ref["w_test"].float()
    rows, cols = int(w.shape[0]), int(w.shape[1])
    w_rot = (w.reshape(-1, cols // 16, 16) @ q_mat.T).reshape(rows, cols)
    grp = w_rot.reshape(rows, cols // 32, 32)
    max_abs = grp.abs().amax(dim=-1, keepdim=True).clamp(min=1e-8)
    sc = (max_abs / 7.0).to(torch.float16)
    q = torch.clamp(torch.round(grp / sc.float()), -8, 7).to(torch.int16)
    sc_np = sc.squeeze(-1).cpu().numpy().view(np.uint16)
    q_u4 = (q.cpu().numpy().astype(np.int16) + 8).astype(np.uint8)
    packed = (q_u4[..., 0::2] & 0xF) | ((q_u4[..., 1::2] & 0xF) << 4)
    w_rec = unrotate_last_dim(((q.float()) * sc.float()).reshape(rows, cols), q_mat)
    sqnr = compute_sqnr_db_fp64(w, w_rec)
    _require(sqnr > 18.0, f"Mock Had.16.3 roundtrip SQNR too low: {sqnr}")
    write_text_atomic(tmp_path, json.dumps({"sqnr_db": sqnr, "bytes": int(packed.nbytes + sc_np.nbytes)}) + "\n")
    return tmp_path


def run_torch_selftest() -> int:
    import numpy as np
    import torch
    import torch.nn.functional as f_nn

    t0 = time.monotonic()
    _require(torch.cuda.is_available(), "CUDA required for --torch-selftest")
    dev = torch.device("cuda:0")
    torch.cuda.set_device(dev)
    _warm = torch.empty((1,), device=dev)
    del _warm
    torch.cuda.reset_peak_memory_stats(dev)

    # 1) Tokenizer BOS preflight + cached model/SLQW header & ARC parquet validation (no multi-GB load!)
    from transformers import AutoTokenizer

    prereg = read_json_strict(_track_dir() / PREREG_FILENAME)
    snap = _model_snapshot_dir()
    tok = AutoTokenizer.from_pretrained(str(snap), local_files_only=True)
    verify_tokenizer_bos_contract(tok, QWEN2_BOS_TOKEN_ID)
    with SafeTensorsPreReader(snap / "model.safetensors") as sf:
        _require(sf.header_sha256 == prereg["safetensors_header_sha256"], "Safetensors header mismatch")
    slqw_info = inspect_slqw_v2_header(_siliqwen2_slqw_path(), verify_payload_crc=False)
    _require(slqw_info["rot_mode"] == 1, "Bad SLQW rot_mode")
    bm = load_all_benchmarks(prereg)
    cal_t, _ = _prepare_eval_tasks(bm["cal"][:8], tok, include_s200_variants=False)
    eval_p, eval_v = _prepare_eval_tasks(bm["eval"][-8:], tok, include_s200_variants=True)
    _require(len(cal_t) == 8 and len(eval_p) == 8 and len(eval_v) == 16, "Benchmark task prep mismatch")

    # 2) Mock tiny Qwen2 model: SDPA fast vs explicit-matmul ref parity across K=1 & K=2 + prefix invariance
    def _run_mock_checks() -> dict[str, float]:
        torch.manual_seed(20677)
        h_dim, i_dim, n_h, n_kv, d_h, n_lay, v_sz = 64, 128, 4, 2, 16, 4, 256
        mock_layers = []
        for _ in range(n_lay):
            mock_layers.append({
                "in_nw": torch.ones(h_dim, device=dev, dtype=torch.bfloat16),
                "pa_nw": torch.ones(h_dim, device=dev, dtype=torch.bfloat16),
                "q_proj": (torch.randn(n_h * d_h, h_dim, device=dev) * 0.05).to(torch.bfloat16),
                "q_bias": torch.zeros(n_h * d_h, device=dev, dtype=torch.bfloat16),
                "k_proj": (torch.randn(n_kv * d_h, h_dim, device=dev) * 0.05).to(torch.bfloat16),
                "k_bias": torch.zeros(n_kv * d_h, device=dev, dtype=torch.bfloat16),
                "v_proj": (torch.randn(n_kv * d_h, h_dim, device=dev) * 0.05).to(torch.bfloat16),
                "v_bias": torch.zeros(n_kv * d_h, device=dev, dtype=torch.bfloat16),
                "o_proj": (torch.randn(h_dim, n_h * d_h, device=dev) * 0.05).to(torch.bfloat16),
                "gate_proj": (torch.randn(i_dim, h_dim, device=dev) * 0.05).to(torch.bfloat16),
                "up_proj": (torch.randn(i_dim, h_dim, device=dev) * 0.05).to(torch.bfloat16),
                "down_proj": (torch.randn(h_dim, i_dim, device=dev) * 0.05).to(torch.bfloat16),
            })
        w_mock = {
            "w_emb": (torch.randn(v_sz, h_dim, device=dev) * 0.1).to(torch.bfloat16),
            "final_nw": torch.ones(h_dim, device=dev, dtype=torch.bfloat16),
            "layers": mock_layers,
            "inv_freq": build_qwen2_rope_inv_freq(head_dim=d_h).to(dev),
        }
        mock_bos = 1
        mock_pad = 2
        seq0 = [mock_bos, 5, 11, 23, 47, 81]
        seq1 = [mock_bos, 7, 13, 19]
        pad_batch = torch.tensor([seq0, seq1 + [mock_pad, mock_pad]], device=dev, dtype=torch.long)
        unpad1 = torch.tensor([seq1], device=dev, dtype=torch.long)

        # Single-layer fast vs ref parity
        cos1, sin1 = _rope_cos_sin(len(seq1), w_mock["inv_freq"], 1)
        h_test = w_mock["w_emb"][unpad1]
        y_fast = eval_qwen2_layer_fast(h_test, mock_layers[0], cos1, sin1, num_attn_heads=n_h, num_kv_heads=n_kv, head_dim=d_h)
        y_ref = eval_qwen2_layer_ref(h_test, mock_layers[0], cos1, sin1, num_attn_heads=n_h, num_kv_heads=n_kv, head_dim=d_h)
        sdpa_diff = float((y_fast - y_ref).abs().max().item())
        _require(sdpa_diff < 5e-3, f"SDPA vs matmul ref mismatch: {sdpa_diff}")

        # Right-padding causal invariance across K=2 damped Euler
        h_pad = forward_qwen2_looped(pad_batch, w_mock, loop_band={1, 2}, eta=0.5, beta=0.0, num_attn_heads=n_h, num_kv_heads=n_kv, head_dim=d_h)
        h_unpad = forward_qwen2_looped(unpad1, w_mock, loop_band={1, 2}, eta=0.5, beta=0.0, num_attn_heads=n_h, num_kv_heads=n_kv, head_dim=d_h)
        pad_diff = float((h_pad[1, : len(seq1)] - h_unpad[0]).abs().max().item())
        _require(pad_diff < 1e-2, f"Right-pad K=2 causal invariance drift: {pad_diff}")

        # K=2 vs K=1 distinctness
        h_k1 = forward_qwen2_looped(unpad1, w_mock, loop_band=set(), eta=1.0, beta=0.0, num_attn_heads=n_h, num_kv_heads=n_kv, head_dim=d_h)
        k2_delta = float((f_nn.linear(h_unpad, w_mock["w_emb"]) - f_nn.linear(h_k1, w_mock["w_emb"])).abs().max().item())
        _require(k2_delta > 1e-4, f"Mock K=2 produced zero delta: {k2_delta}")

        # Mock Had.16.3 roundtrip SQNR in fp64
        mock_tmp = _track_dir() / ".selftest_mock_slqw.tmp.json"
        try:
            _build_mock_slqw_file(mock_tmp, {"w_test": torch.randn(64, 64) * 0.25})
            mock_info = read_json_strict(mock_tmp)
        finally:
            if mock_tmp.exists():
                mock_tmp.unlink()

        return {
            "sdpa_max_diff": sdpa_diff,
            "right_pad_k2_diff": pad_diff,
            "k2_vs_k1_delta": k2_delta,
            "mock_had163_sqnr_db": float(mock_info["sqnr_db"]),
        }

    metrics = _run_mock_checks()
    gc.collect()
    torch.cuda.empty_cache()
    alloc_after = int(torch.cuda.memory_allocated(dev))
    _require(alloc_after == 0, f"CUDA leak after mock teardown: {alloc_after}")

    # Quick NVML post-__exit__ smoke (using 0.15s sleep)
    with NvmlEnergyMonitor(device_index=0, sample_hz=100.0) as nv:
        time.sleep(0.15)
    nv_sum = nv.summary(tokens=100)
    _require(nv_sum["nvml_samples"] >= 10, f"Insufficient NVML samples in selftest: {nv_sum['nvml_samples']}")

    print(json.dumps({
        "torch_selftest": "PASS",
        "elapsed_s": round(time.monotonic() - t0, 4),
        "cuda_alloc_after_bytes": alloc_after,
        "slqw_header_ok": True,
        "nvml_samples": nv_sum["nvml_samples"],
        **metrics,
    }, indent=2, sort_keys=True))
    return 0


def _run_single_model_gpu(
    model_name: str,
    weights: dict[str, Any],
    tok: Any,
    prereg: dict[str, Any],
    cal_tasks: Sequence[dict[str, Any]],
    eval_primary: Sequence[dict[str, Any]],
    eval_variants: Sequence[dict[str, Any]],
    dev: Any,
) -> tuple[dict[str, Any], dict[str, float]]:
    sanity = verify_loop_sanity(weights, tok, prereg, dev)

    # 1) Strict cal-only eta selection
    cal_grid: dict[str, dict[str, Any]] = {}
    mid_band = set(int(x) for x in prereg["calibration"]["middle_band"])
    for eta_val in prereg["calibration"]["eta_grid"]:
        eta_f = float(eta_val)
        cal_recs, tok_c, el_c = score_tasks_cache_free(
            weights, tok, cal_tasks, loop_band=mid_band, eta=eta_f, beta=0.0, dev=dev, batch_seqs=32,
        )
        n_c = len(cal_recs)
        tot_tok_c = sum(int(r["gold_tok_cnt"]) for r in cal_recs)
        tot_nll_c = sum(float(r["gold_nll_sum"]) for r in cal_recs)
        cal_grid[str(eta_val)] = {
            "acc_01": sum(float(r["acc_01"]) for r in cal_recs) / float(n_c),
            "acc_norm": sum(float(r["acc_norm"]) for r in cal_recs) / float(n_c),
            "ans_acc_tok": sum(float(r["ans_acc_tok"]) for r in cal_recs) / float(n_c),
            "L_ans": sum(float(r["L_ans"]) for r in cal_recs) / float(n_c),
            "NLL_unif": tot_nll_c / float(max(tot_tok_c, 1)),
            "tokens_processed": tok_c,
            "elapsed_s": el_c,
        }
    sel = select_cal_eta(cal_grid)
    selected_eta = float(sel["selected_eta"])

    # 2) Held-out single eval pass per arm
    eval_arms: dict[str, Any] = {}
    arm_runtime: dict[str, Any] = {}
    s200_formats: dict[str, Any] = {}

    for arm in ARMS_ORDER:
        band, eta_a, beta_a = _arm_spec(arm, prereg, selected_eta)
        p_recs, tok_p, el_p = score_tasks_cache_free(
            weights, tok, eval_primary, loop_band=band, eta=eta_a, beta=beta_a, dev=dev, batch_seqs=32,
        )
        v_recs, tok_v, el_v = score_tasks_cache_free(
            weights, tok, eval_variants, loop_band=band, eta=eta_a, beta=beta_a, dev=dev, batch_seqs=32,
        )
        eval_arms[arm] = {
            "acc_01": [float(r["acc_01"]) for r in p_recs],
            "acc_norm": [float(r["acc_norm"]) for r in p_recs],
            "ans_acc_tok": [float(r["ans_acc_tok"]) for r in p_recs],
            "L_ans": [float(r["L_ans"]) for r in p_recs],
            "NLL_unif": [float(r["NLL_unif"]) for r in p_recs],
            "gold_nll_sum": [float(r["gold_nll_sum"]) for r in p_recs],
            "gold_tok_cnt": [int(r["gold_tok_cnt"]) for r in p_recs],
        }
        arm_runtime[arm] = {
            "tokens_processed": int(tok_p + tok_v),
            "elapsed_s": float(el_p + el_v),
        }
        s200_canon = [r for r in p_recs if r["suite"] == "s200_mcq"]
        s200_perm = [r for r in v_recs if r["condition"] == "perm_rot"]
        s200_cap = [r for r in v_recs if r["condition"] == "cap_fmt"]
        s200_formats[arm] = {"canon": s200_canon, "perm_rot": s200_perm, "cap_fmt": s200_cap}

    return {
        "selected_eta": selected_eta,
        "cal_grid": cal_grid,
        "eval_arms": eval_arms,
        "arm_runtime": arm_runtime,
        "s200_formats": s200_formats,
    }, sanity


def run_live_gpu() -> int:
    import torch
    from transformers import AutoTokenizer

    _require(os.environ.get("ALETHEIA_RESOURCE_GUARD_ACTIVE") == "1", "Must execute under host_resource_guard.py --exec")
    _require(torch.cuda.is_available(), "CUDA GPU required")

    tdir = _track_dir()
    prereg = read_json_strict(tdir / PREREG_FILENAME)
    prereg_sha = _file_sha256(tdir / PREREG_FILENAME)
    _require(prereg_sha == PINNED_PREREG_SHA256, f"PREREG sha mismatch: {prereg_sha}")

    hyg_py = scan_python_ast_and_hygiene(Path(__file__).resolve())
    hyg_dir = scan_track_text_hygiene(tdir)
    moe_ablation = run_synthetic_micro_moe_ablation(prereg)

    snap = _model_snapshot_dir()
    tok = AutoTokenizer.from_pretrained(str(snap), local_files_only=True)
    verify_tokenizer_bos_contract(tok, QWEN2_BOS_TOKEN_ID)
    bm = load_all_benchmarks(prereg)
    cal_tasks, _ = _prepare_eval_tasks(bm["cal"], tok, include_s200_variants=False)
    eval_primary, eval_variants = _prepare_eval_tasks(bm["eval"], tok, include_s200_variants=True)
    suites = [str(t["suite"]) for t in eval_primary]

    dev = torch.device("cuda:0")
    torch.cuda.set_device(dev)
    _warm = torch.empty((1,), device=dev)
    del _warm
    torch.cuda.reset_peak_memory_stats(dev)

    models_out: dict[str, Any] = {}
    loop_sanity: dict[str, Any] = {}
    sqnr_summary: dict[str, float] = {}

    def _run_all_guarded() -> tuple[dict[str, Any], dict[str, Any], dict[str, float], int]:
        # Phase 1: BF16 Qwen2.5-1.5B-Instruct (isolated scope)
        def _phase_bf16() -> tuple[dict[str, Any], dict[str, float], dict[str, Any]]:
            w_bf = load_all_bf16_weights(snap / "model.safetensors", dev)
            res_bf, san_bf = _run_single_model_gpu("bf16", w_bf, tok, prereg, cal_tasks, eval_primary, eval_variants, dev)
            # Capture tiny CPU ref tensors for FP64 SQNR check vs SiliQwen 2.0
            ref_sample = {
                "w_emb": w_bf["w_emb"][:512].detach().cpu(),
                "l0_q": w_bf["layers"][0]["q_proj"].detach().cpu(),
                "l12_q": w_bf["layers"][12]["q_proj"].detach().cpu(),
                "l27_down": w_bf["layers"][27]["down_proj"].detach().cpu(),
            }
            del w_bf
            return res_bf, san_bf, ref_sample

        res_bf, san_bf, ref_sample = _phase_bf16()
        gc.collect()
        torch.cuda.empty_cache()

        # Phase 2: Quantized SiliQwen 2.0 (.slqw v2, isolated scope)
        def _phase_slqw() -> tuple[dict[str, Any], dict[str, float], dict[str, float]]:
            w_sq = load_all_slqw_weights(_siliqwen2_slqw_path(), dev)
            sqnrs = {
                "w_emb_512_sqnr_db": compute_sqnr_db_fp64(ref_sample["w_emb"], w_sq["w_emb"][:512]),
                "l0_q_mxfp8_sqnr_db": compute_sqnr_db_fp64(ref_sample["l0_q"], w_sq["layers"][0]["q_proj"]),
                "l12_q_had163_sqnr_db": compute_sqnr_db_fp64(ref_sample["l12_q"], w_sq["layers"][12]["q_proj"]),
                "l27_down_mxfp8_sqnr_db": compute_sqnr_db_fp64(ref_sample["l27_down"], w_sq["layers"][27]["down_proj"]),
            }
            res_sq, san_sq = _run_single_model_gpu("siliqwen2", w_sq, tok, prereg, cal_tasks, eval_primary, eval_variants, dev)
            del w_sq
            return res_sq, san_sq, sqnrs

        res_sq, san_sq, sqnrs = _phase_slqw()
        del ref_sample
        gc.collect()
        torch.cuda.empty_cache()
        alloc_after = int(torch.cuda.memory_allocated(dev))
        return {"bf16": res_bf, "siliqwen2": res_sq}, {"bf16": san_bf, "siliqwen2": san_sq}, sqnrs, alloc_after

    with NvmlEnergyMonitor(device_index=0, sample_hz=100.0) as nvml:
        models_out, loop_sanity, sqnr_summary, alloc_after = _run_all_guarded()

    # Post-__exit__ NVML summary + peak stats
    peak_vram_gib = float(torch.cuda.max_memory_allocated(dev)) / float(1 << 30)
    _require(alloc_after == 0, f"Non-zero post-teardown CUDA allocation: {alloc_after}")

    tot_tokens = 0
    for m_name in MODELS_ORDER:
        for cv in models_out[m_name]["cal_grid"].values():
            tot_tokens += int(cv["tokens_processed"])
        for ar in models_out[m_name]["arm_runtime"].values():
            tot_tokens += int(ar["tokens_processed"])
    nvml_telemetry = nvml.summary(tokens=tot_tokens)

    outcomes = {"suites": suites, "models": models_out}
    outcomes_bytes = compact_json_bytes(outcomes)
    outcomes_sha = _sha256_bytes(outcomes_bytes)
    atomic_write_bytes(tdir / OUTCOMES_FILENAME, outcomes_bytes)

    runtime_stats = {
        "peak_vram_gib": peak_vram_gib,
        "cuda_alloc_after_bytes": alloc_after,
        "backprop_bytes_rollout": 0,
        "rot_mode": 1,
        "total_tokens_processed": int(tot_tokens),
    }

    verdict = derive_verdict_from_outcomes(
        prereg, prereg_sha, outcomes, outcomes_sha,
        sqnr_summary=sqnr_summary,
        moe_ablation=moe_ablation,
        nvml_telemetry=nvml_telemetry,
        runtime_stats=runtime_stats,
        hygiene_status={**hyg_py, **hyg_dir},
        loop_sanity=loop_sanity,
    )
    report_txt = render_stage1_report(verdict)
    write_json_atomic(tdir / VERDICT_FILENAME, verdict)
    write_text_atomic(tdir / REPORT_FILENAME, report_txt)

    print(json.dumps({
        "live_gpu": "COMPLETE",
        "decision": verdict["decision"],
        "kill_gates": verdict["kill_gates"],
        "peak_vram_gib": round(peak_vram_gib, 3),
        "cuda_alloc_after_bytes": alloc_after,
        "verdict_sha256": _file_sha256(tdir / VERDICT_FILENAME),
        "report_sha256": _file_sha256(tdir / REPORT_FILENAME),
    }, indent=2, sort_keys=True))
    return 0


def run_check_verdict() -> int:
    """Pure-stdlib deterministic re-derivation check (exit 0 decoupled from scientific verdict)."""
    tdir = _track_dir()
    prereg = read_json_strict(tdir / PREREG_FILENAME)
    prereg_sha = _file_sha256(tdir / PREREG_FILENAME)
    _require(prereg_sha == PINNED_PREREG_SHA256, f"PREREG SHA mismatch: {prereg_sha}")

    verdict = read_json_strict(tdir / VERDICT_FILENAME)
    report_txt = _read_regular_bytes_nofollow(tdir / REPORT_FILENAME).decode("utf-8")
    outcomes = read_json_strict(tdir / OUTCOMES_FILENAME)
    outcomes_sha = _file_sha256(tdir / OUTCOMES_FILENAME)

    _require(verdict["prereg_sha256"] == prereg_sha, "Verdict PREREG SHA-256 mismatch")
    _require(verdict["paired_outcomes_sha256"] == outcomes_sha, "Outcomes SHA-256 mismatch")

    hyg_py = scan_python_ast_and_hygiene(Path(__file__).resolve())
    hyg_dir = scan_track_text_hygiene(tdir)
    moe_re = run_synthetic_micro_moe_ablation(prereg)
    _require(_strict_json_eq(moe_re, verdict["moe_ablation"]), "Re-derived MoE ablation mismatch")

    rederived = derive_verdict_from_outcomes(
        prereg,
        prereg_sha,
        outcomes,
        outcomes_sha,
        sqnr_summary=verdict["sqnr_summary"],
        moe_ablation=moe_re,
        nvml_telemetry=verdict["nvml_telemetry"],
        runtime_stats=verdict["runtime_stats"],
        hygiene_status={**hyg_py, **hyg_dir},
        loop_sanity=verdict["loop_sanity"],
    )
    _require(_strict_json_eq(rederived, verdict), "Rederived verdict != STAGE1_VERDICT.json")
    rendered = render_stage1_report(rederived)
    _require(rendered == report_txt, "Rendered report != STAGE1_REPORT.md")

    print(json.dumps({
        "check_status": "PASS",
        "decision": rederived["decision"],
        "kill_gates": rederived["kill_gates"],
        "prereg_sha256": prereg_sha,
        "outcomes_sha256": outcomes_sha,
        "verdict_sha256": _file_sha256(tdir / VERDICT_FILENAME),
        "report_sha256": _file_sha256(tdir / REPORT_FILENAME),
        "hygiene": {**hyg_py, **hyg_dir},
    }, indent=2, sort_keys=True))
    return 0


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Track S206 (EXP-Q103a): K=2 Damped Euler Loop Probe")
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
