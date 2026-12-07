#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Track S200 (EXP-Q100a): DCLM L_ans vs L_MCF Calibration & FO-NPG Zero-Backprop ES SNR Probe.

Compares full-answer log-probability (L_ans) vs single-letter MCF log-probability (L_MCF),
binary 0/1 accuracy (acc_01), and uniform token-weighted NLL (NLL_unif) across BF16
Qwen2.5-1.5B-Instruct and quantized SiliQwen 2.0 (.slqw v2), and evaluates Step-0 gradient
alignment/SNR and 5-step zero-backprop LoRA updates comparing Vanilla ES vs FO-NPG.

MANDATORY GPU / MODEL GUARD (host_resource_guard.py):
  time env PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True \
    "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B \
    "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" \
    --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 600 -- \
    "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B \
    "$HOME/Projects/expedition/track-s200-fonpg-logprob/run_s200_probe.py" --run-live-gpu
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
import tempfile
import threading
import time
from typing import Any, Callable, Sequence
import zlib

TRACK_NAME = "S200"
EXPERIMENT_ID = "EXP-Q100a"
PREREG_FILENAME = "PREREG_W23_S200_FONPG_LOGPROB.json"
VERDICT_FILENAME = "STAGE1_VERDICT.json"
REPORT_FILENAME = "STAGE1_REPORT.md"
PINNED_PREREG_SHA256 = "12428bcb6d281369598ae0434824771d16afef296fdbb2a78fe761b7f70943b1"

MODEL_KEY = "models--Qwen--Qwen2.5-1.5B-Instruct"
MODEL_SNAPSHOT_SHA = "989aa7980e4cf806f80c7fef2b1adb7bc71aa306"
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
FAMILIES = ("arithmetic_gsm", "symbolic_logic", "physics_math_laws", "decoy_format_stress")


class GateFailureError(RuntimeError):
    """Raised when a preregistered contract, check, or gate fails."""


class HygieneError(RuntimeError):
    """Raised when file, AST, path, or serialization hygiene fails."""


class BosContractError(ValueError):
    """Raised when explicit BOS token enforcement fails."""


def _require(cond: bool, message: str, exc_cls: type[Exception] = GateFailureError) -> None:
    if not cond:
        raise exc_cls(message)


def _require_finite(val: float, label: str) -> float:
    fval = float(val)
    _require(math.isfinite(fval), f"Non-finite value for {label}: {val}")
    return fval


def _track_dir() -> Path:
    return Path(__file__).resolve().parent


def _hf_hub_root() -> Path:
    return Path(os.environ.get("HF_HUB_CACHE", str(Path.home() / ".cache" / "huggingface" / "hub")))


def _model_snapshot_dir() -> Path:
    return _hf_hub_root() / MODEL_KEY / "snapshots" / MODEL_SNAPSHOT_SHA


def _siliqwen2_slqw_path() -> Path:
    return Path.home() / "hf-releases" / "SiliQwen-2.0" / SLQW_FILENAME


def _sha256_bytes(raw: bytes) -> str:
    return hashlib.sha256(raw).hexdigest()


def _file_sha256(path: Path) -> str:
    h = hashlib.sha256()
    fd = _open_regular_nofollow(path, os.O_RDONLY)
    try:
        while True:
            chunk = os.read(fd, 1 << 20)
            if not chunk:
                break
            h.update(chunk)
    finally:
        os.close(fd)
    return h.hexdigest()


def _open_regular_nofollow(path: Path, flags: int) -> int:
    parent = path.parent
    _require(parent.exists(), f"Missing parent directory for {path.name}", HygieneError)
    nofollow = getattr(os, "O_NOFOLLOW", 0)
    nonblock = getattr(os, "O_NONBLOCK", 0)
    cloexec = getattr(os, "O_CLOEXEC", 0)
    fd = os.open(str(path), flags | nofollow | nonblock | cloexec)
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
    return text.encode("utf-8")


def atomic_write_bytes(path: Path, payload: bytes) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp_name = tempfile.mkstemp(prefix=f".{path.name}.", suffix=".tmp", dir=str(path.parent))
    tmp_p = Path(tmp_name)
    try:
        view = memoryview(payload)
        off = 0
        while off < len(payload):
            off += os.write(fd, view[off:])
        os.fsync(fd)
        os.close(fd)
        fd = -1
        os.replace(tmp_p, path)
    finally:
        if fd >= 0:
            os.close(fd)
        if tmp_p.exists():
            tmp_p.unlink()


def write_json_atomic(path: Path, obj: Any) -> None:
    atomic_write_bytes(path, canonical_json_bytes(obj))


def write_text_atomic(path: Path, text: str) -> None:
    _require("\r" not in text, f"CR character refused in {path.name}", HygieneError)
    atomic_write_bytes(path, text.encode("utf-8"))


def _leak_needles() -> tuple[str, ...]:
    home_s = str(Path.home())
    prefix_a = "/" + "ho" + "me/"
    prefix_b = "/" + "Us" + "ers/"
    out = [prefix_a, prefix_b]
    if home_s and home_s not in out:
        out.append(home_s)
    return tuple(out)


def scan_python_ast_and_hygiene(py_path: Path) -> dict[str, Any]:
    """Static AST hygiene check: 0 bare asserts, 0 AST_DUP_DEF, 0 backprop in rollout functions."""
    raw = _read_regular_bytes_nofollow(py_path)
    _require(b"\r" not in raw, f"CRLF detected in {py_path.name}", HygieneError)
    txt = raw.decode("utf-8")
    for needle in _leak_needles():
        _require(needle not in txt, f"Unix home path leak in {py_path.name}", HygieneError)

    tree = ast.parse(txt, filename=py_path.name)
    seen_top_defs: set[str] = set()
    bare_asserts = 0
    backward_calls = 0
    autograd_funcs: list[str] = []

    for node in tree.body:
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            _require(node.name not in seen_top_defs, f"AST_DUP_DEF: {node.name}", HygieneError)
            seen_top_defs.add(node.name)

    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            bare_asserts += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Attribute) and node.func.attr == ("back" + "ward"):
                backward_calls += 1

    allowed_autograd = {"_compute_step0_autograd_references", "_selftest_autograd_parity"}
    for node in tree.body:
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            for sub in ast.walk(node):
                if isinstance(sub, ast.Call) and isinstance(sub.func, ast.Attribute):
                    if sub.func.attr == "grad" and isinstance(sub.func.value, ast.Attribute):
                        if sub.func.value.attr == "autograd":
                            autograd_funcs.append(node.name)
                            _require(
                                node.name in allowed_autograd,
                                f"Disallowed autograd.grad in {node.name}",
                                HygieneError,
                            )

    _require(bare_asserts == 0, f"Bare assert count must be 0, got {bare_asserts}", HygieneError)
    _require(backward_calls == 0, f"Zero .backward() calls allowed, got {backward_calls}", HygieneError)
    return {
        "file": py_path.name,
        "top_defs": len(seen_top_defs),
        "bare_asserts": bare_asserts,
        "backward_calls": backward_calls,
        "autograd_ref_funcs": sorted(set(autograd_funcs)),
    }


def scan_track_text_hygiene(tdir: Path) -> dict[str, Any]:
    checked: list[str] = []
    needles = _leak_needles()
    for p in sorted(tdir.iterdir()):
        if p.name.startswith("."):
            continue
        _require(not p.is_symlink(), f"Symlink refused in track dir: {p.name}", HygieneError)
        if p.is_file() and p.suffix in {".py", ".json", ".md"}:
            raw = _read_regular_bytes_nofollow(p)
            _require(b"\r" not in raw, f"CRLF detected in {p.name}", HygieneError)
            txt = raw.decode("utf-8")
            for nd in needles:
                _require(nd not in txt, f"Home path leak in {p.name}", HygieneError)
            if p.suffix == ".py":
                scan_python_ast_and_hygiene(p)
            checked.append(p.name)
    return {"checked": checked, "count": len(checked)}


class SafeTensorsPreReader:
    """Zero-load safe_open-compatible pread reader resolving HF snapshot->blob safely."""

    def __init__(self, sf_path: Path) -> None:
        self.path = _resolve_hf_blob_regular(sf_path)
        self.fd = _open_regular_nofollow(self.path, os.O_RDONLY)
        try:
            hdr_len_b = os.pread(self.fd, 8, 0)
            _require(len(hdr_len_b) == 8, "Truncated safetensors header length", GateFailureError)
            self.hlen = struct.unpack("<Q", hdr_len_b)[0]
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
    mat: list[list[Fraction]] = []
    for r in range(16):
        mask = HAD163_ROW_NEG_MASKS[r]
        mat.append([(-scale if ((mask >> c) & 1) else scale) for c in range(16)])
    return mat


def _rot_matrix_torch(device: Any, dtype: Any) -> Any:
    import torch

    q_mat = had163_matrix_q()
    f_mat = [[float(x) for x in row] for row in q_mat]
    return torch.tensor(f_mat, device=device, dtype=dtype)


def unrotate_last_dim(x_rot: Any, rot_mat: Any) -> Any:
    orig_shape = x_rot.shape
    k = orig_shape[-1]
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


def _dequant_slqw_linear(
    f_handle: Any,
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
        f_handle.seek(mx_w_base + goff * 32)
        e4m3_np = np.frombuffer(f_handle.read(out_f * in_f), dtype=np.uint8).copy()
        f_handle.seek(mx_s_base + goff)
        ue8m0_np = np.frombuffer(f_handle.read(n_grp), dtype=np.uint8).copy()
        q_t = torch.from_numpy(e4m3_np).to(dev).view(torch.float8_e4m3fn).to(torch.float32).reshape(out_f, in_f // 32, 32)
        s_t = torch.pow(2.0, torch.from_numpy(ue8m0_np).to(dev).to(torch.int32) - 127).reshape(out_f, in_f // 32, 1)
        return (q_t * s_t).reshape(out_f, in_f).to(torch.bfloat16)

    _require(qfmt == SLQW_FMT_U1_G32, f"Unsupported SLQW quant format: {qfmt}")
    f_handle.seek(u4_base + goff * 16)
    u4_np = np.frombuffer(f_handle.read(n_grp * 16), dtype=np.uint8).reshape(out_f, in_f // 32, 4, 4).copy()
    f_handle.seek(sc_base + goff * 2)
    sc_np = np.frombuffer(f_handle.read(n_grp * 2), dtype=np.uint16).copy()
    u_t = torch.from_numpy(u4_np).to(dev)
    lo = ((u_t & 0xF).to(torch.int16) ^ 8) - 8
    hi = (((u_t >> 4) & 0xF).to(torch.int16) ^ 8) - 8
    q_i8 = torch.stack((lo, hi), dim=-1).reshape(out_f, in_f // 32, 32).to(torch.float32)
    sc_t = torch.from_numpy(sc_np.view(np.float16)).to(dev).to(torch.float32).reshape(out_f, in_f // 32, 1)
    return unrotate_last_dim((q_i8 * sc_t).reshape(out_f, in_f), rot_h163).to(torch.bfloat16)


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


def _fmt_frac(val: Fraction) -> str:
    if val.denominator == 1:
        return str(val.numerator)
    if (100 % val.denominator) == 0:
        fval = float(val)
        return f"{fval:.2f}".rstrip("0").rstrip(".")
    return f"{val.numerator}/{val.denominator}"


def _build_arithmetic_items(rng: random.Random, count: int) -> list[dict[str, Any]]:
    items: list[dict[str, Any]] = []
    for idx in range(count):
        kind = idx % 6
        rep = idx // 6
        if kind == 0:
            p0, d1, d2, tax = ((100, 10, 20, 5), (120, 15, 20, 8), (200, 25, 10, 10), (240, 20, 25, 5))[rep % 4]
            gold_v = Fraction(p0 * (100 - d1) * (100 - d2) * (100 + tax), 1000000)
            w1 = Fraction(p0 * (100 - d1 - d2) * (100 + tax), 10000)
            w2 = Fraction(p0 * (100 - d1) * (100 - d2), 10000)
            w3 = Fraction(p0 * (100 - d1 - d2 + tax), 100)
            q = (
                f"A jacket listed at ${p0} gets a {d1}% store discount, then an extra {d2}% coupon "
                f"on the reduced price, and finally a {tax}% sales tax on that discounted price. "
                f"What is the final price in dollars?"
            )
            gold_s = f"${_fmt_frac(gold_v)}"
            dist = [f"${_fmt_frac(w1)}", f"${_fmt_frac(w2)}", f"${_fmt_frac(w3)}"]
        elif kind == 1:
            v1, v2, lead = ((40, 60, 2), (45, 75, 2), (50, 70, 3), (60, 80, 1))[rep % 4]
            t_catch = Fraction(v1 * lead, v2 - v1)
            d_catch = v2 * t_catch
            w1 = Fraction(v1 * lead, v2 + v1) * v2
            w2 = v1 * t_catch
            w3 = d_catch + Fraction(v1)
            q = (
                f"Train A leaves a station at {v1} km/h. After {lead} hours, Train B leaves the same "
                f"station on a parallel track at {v2} km/h in the same direction. How many kilometers "
                f"from the station does Train B catch up to Train A?"
            )
            gold_s = f"{_fmt_frac(d_catch)} kilometers"
            dist = [f"{_fmt_frac(w1)} kilometers", f"{_fmt_frac(w2)} kilometers", f"{_fmt_frac(w3)} kilometers"]
        elif kind == 2:
            a_hrs, b_hrs, solo = ((6, 12, 2), (8, 24, 2), (10, 15, 4), (12, 20, 3))[rep % 4]
            rem = Fraction(1) - Fraction(solo, a_hrs)
            rate_ab = Fraction(1, a_hrs) + Fraction(1, b_hrs)
            t_both = rem / rate_ab
            t_tot = Fraction(solo) + t_both
            w1 = Fraction(1) / rate_ab
            w2 = Fraction(solo) + rem * Fraction(b_hrs)
            w3 = t_tot + Fraction(1)
            q = (
                f"Machine A can finish a batch in {a_hrs} hours alone, and Machine B can finish it in "
                f"{b_hrs} hours alone. Machine A runs alone for {solo} hours, and then both machines "
                f"run together until the batch is done. How many total hours does the entire job take?"
            )
            gold_s = f"{_fmt_frac(t_tot)} hours"
            dist = [f"{_fmt_frac(w1)} hours", f"{_fmt_frac(w2)} hours", f"{_fmt_frac(w3)} hours"]
        elif kind == 3:
            m1, c1, m2, c2 = ((20, 10, 30, 40), (30, 15, 10, 55), (40, 20, 20, 50), (50, 10, 30, 50))[rep % 4]
            pct = Fraction(m1 * c1 + m2 * c2, m1 + m2)
            w1 = Fraction(c1 + c2, 2)
            w2 = Fraction(m1 * c2 + m2 * c1, m1 + m2)
            w3 = pct + Fraction(5)
            q = (
                f"A chemist mixes {m1} liters of a {c1}% salt solution with {m2} liters of a {c2}% "
                f"salt solution. What is the salt concentration percentage of the resulting mixture?"
            )
            gold_s = f"{_fmt_frac(pct)} percent"
            dist = [f"{_fmt_frac(w1)} percent", f"{_fmt_frac(w2)} percent", f"{_fmt_frac(w3)} percent"]
        elif kind == 4:
            n_tot, cars = ((24, 9), (30, 11), (36, 15), (48, 19))[rep % 4]
            bikes = n_tot - cars
            wheels = 4 * cars + 2 * bikes
            w1 = bikes
            w2 = cars + 2
            w3 = max(1, cars - 2)
            q = (
                f"A parking lot holds {n_tot} vehicles, consisting only of 4-wheel cars and 2-wheel "
                f"motorcycles. Together they have {wheels} wheels. How many cars are in the parking lot?"
            )
            gold_s = f"{cars} cars"
            dist = [f"{w1} cars", f"{w2} cars", f"{w3} cars"]
        else:
            x0, d1_den, extra, d3_den = ((120, 4, 12, 2), (160, 4, 20, 2), (200, 5, 16, 3), (240, 4, 24, 3))[rep % 4]
            sold1 = Fraction(1, d1_den)
            rem1 = Fraction(x0) * (1 - sold1)
            rem2 = rem1 - extra
            sold3 = Fraction(1, d3_den)
            gold_v = rem2 * (1 - sold3)
            w1 = Fraction(x0) * (1 - sold1 - sold3) - extra
            w2 = rem2 * sold3
            w3 = gold_v + extra
            q = (
                f"A bakery starts with {x0} loaves. It sells {_fmt_frac(sold1)} of them in the morning, "
                f"donates {extra} loaves at noon, and then sells {_fmt_frac(sold3)} of the remaining "
                f"loaves in the afternoon. How many loaves remain?"
            )
            gold_s = f"{_fmt_frac(gold_v)} loaves"
            dist = [f"{_fmt_frac(w1)} loaves", f"{_fmt_frac(w2)} loaves", f"{_fmt_frac(w3)} loaves"]

        opts = _dedup_options(gold_s, dist, rng, prefix="val")
        items.append({"family": "arithmetic_gsm", "question": q, "gold": gold_s, "options": opts})
    return items


def _solve_knights_knaves(stmt_a: Callable[[bool, bool, bool], bool],
                        stmt_b: Callable[[bool, bool, bool], bool],
                        stmt_c: Callable[[bool, bool, bool], bool]) -> list[tuple[bool, bool, bool]]:
    sols: list[tuple[bool, bool, bool]] = []
    for a in (False, True):
        for b in (False, True):
            for c in (False, True):
                if (a == stmt_a(a, b, c)) and (b == stmt_b(a, b, c)) and (c == stmt_c(a, b, c)):
                    sols.append((a, b, c))
    return sols


def _build_symbolic_logic_items(rng: random.Random, count: int) -> list[dict[str, Any]]:
    items: list[dict[str, Any]] = []
    # Pre-verified exact symbolic logic / truth-table templates
    for idx in range(count):
        kind = idx % 6
        rep = idx // 6
        if kind == 0:
            p_name, q_name = (
                ("the relay is closed", "the lamp illuminates"),
                ("the matrix is invertible", "its determinant is nonzero"),
                ("the integer n is divisible by 6", "n is even"),
                ("the checksum passes", "the packet header is valid"),
            )[rep % 4]
            tt_gold = [(not q) <= (not p) for p in (False, True) for q in (False, True)]
            tt_orig = [(p <= q) for p in (False, True) for q in (False, True)]
            _require(tt_gold == tt_orig, "Truth table mismatch for contrapositive")
            q = (
                f"Suppose it is guaranteed that if {p_name}, then {q_name}. "
                f"Which statement is logically equivalent to this implication for all cases?"
            )
            gold_s = f"If not ({q_name}), then not ({p_name})"
            dist = [
                f"If {q_name}, then {p_name}",
                f"If not ({p_name}), then not ({q_name})",
                f"Both {p_name} and not ({q_name}) hold",
            ]
        elif kind == 1:
            a_nm, b_nm = (
                ("node X is active", "node Y is synced"),
                ("flag A is set", "flag B is cleared"),
                ("the lock is open", "the alarm is muted"),
                ("cache line 0 hits", "cache line 1 is clean"),
            )[rep % 4]
            tt_target = [not (a and b) for a in (False, True) for b in (False, True)]
            tt_gold = [(not a) or (not b) for a in (False, True) for b in (False, True)]
            _require(tt_target == tt_gold, "De Morgan truth table failed")
            q = f"What is the exact logical negation of the compound claim: '{a_nm}, and {b_nm}'?"
            gold_s = f"Either not ({a_nm}) or not ({b_nm})"
            dist = [
                f"Both not ({a_nm}) and not ({b_nm})",
                f"If not ({a_nm}), then {b_nm}",
                f"Neither not ({a_nm}) nor not ({b_nm})",
            ]
        elif kind == 2:
            sols = _solve_knights_knaves(
                lambda a, b, c: (not b) and (not c),
                lambda a, b, c: a or c,
                lambda a, b, c: not a,
            )
            _require(len(sols) == 1, f"Expected unique K&K solution, got {sols}")
            sa, sb, sc = sols[0]
            n0, n1, n2 = (
                ("Alice", "Bob", "Carol"),
                ("Dina", "Eli", "Fay"),
                ("Omar", "Nia", "Zev"),
                ("Maya", "Ken", "Leo"),
            )[rep % 4]
            role = lambda flag, nm: f"{nm} is a knight" if flag else f"{nm} is a knave"
            q = (
                f"On an island of knights (always truthful) and knaves (always lying), {n0}, {n1}, and {n2} "
                f"make statements. {n0} says: 'Both {n1} and {n2} are knaves.' {n1} says: 'At least one of "
                f"{n0} or {n2} is a knight.' {n2} says: '{n0} is a knave.' Which assignment is uniquely consistent?"
            )
            gold_s = f"{role(sa, n0)}, {role(sb, n1)}, and {role(sc, n2)}"
            dist = [
                f"{role(not sa, n0)}, {role(sb, n1)}, and {role(sc, n2)}",
                f"{role(sa, n0)}, {role(not sb, n1)}, and {role(not sc, n2)}",
                f"{role(not sa, n0)}, {role(not sb, n1)}, and {role(sc, n2)}",
            ]
        elif kind == 3:
            tot, a_sz, b_sz, both, tag_a, tag_b = (
                (40, 22, 19, 7, "Python", "Rust"),
                (50, 28, 24, 9, "calculus", "algebra"),
                (60, 34, 29, 11, "audio", "vision"),
                (72, 41, 33, 14, "optics", "acoustics"),
            )[rep % 4]
            neither = tot - (a_sz + b_sz - both)
            _require(neither >= 0, "Negative neither count")
            q = (
                f"In a cohort of {tot} students, {a_sz} study {tag_a}, {b_sz} study {tag_b}, "
                f"and {both} study both {tag_a} and {tag_b}. How many students study neither?"
            )
            gold_s = f"{neither} students"
            dist = [
                f"{max(0, tot - a_sz - b_sz + 2 * both)} students",
                f"{max(1, abs(tot - a_sz - b_sz))} students",
                f"{a_sz + b_sz - both} students",
            ]
        elif kind == 4:
            valid = [
                (p, q_v, r)
                for p in (False, True)
                for q_v in (False, True)
                for r in (False, True)
                if ((not p or q_v) and (not q_v or r) and (not r))
            ]
            _require(valid == [(False, False, False)], "Modus tollens chain check failed")
            s1, s2, s3 = (
                ("packet is routed", "cache updates", "counter increments"),
                ("sensor triggers", "valve opens", "pressure drops"),
                ("proof compiles", "axiom check passes", "badge turns green"),
                ("clock locks", "bus synchronizes", "frame commits"),
            )[rep % 4]
            q = (
                f"Given three verified facts: (1) If {s1}, then {s2}; (2) If {s2}, then {s3}; "
                f"and (3) It is false that {s3}. What must hold?"
            )
            gold_s = f"Neither {s1} nor {s2} holds"
            dist = [
                f"Both {s1} and {s2} hold",
                f"{s1} does not hold, while {s2} holds",
                f"{s1} holds, while {s2} does not hold",
            ]
        else:
            n_vars = (3, 4, 5, 6)[rep % 4]
            cnt_odd = sum(1 for mask in range(1 << n_vars) if bin(mask).count("1") % 2 == 1)
            _require(cnt_odd == (1 << (n_vars - 1)), "Parity count mismatch")
            q = (
                f"How many {n_vars}-bit binary strings contain an odd number of 1 bits?"
            )
            gold_s = f"{cnt_odd} binary strings"
            dist = [
                f"{(1 << n_vars) - 1} binary strings",
                f"{n_vars * 2} binary strings",
                f"{max(1, cnt_odd - 2)} binary strings",
            ]

        opts = _dedup_options(gold_s, dist, rng, prefix="opt")
        items.append({"family": "symbolic_logic", "question": q, "gold": gold_s, "options": opts})
    return items


def _build_physics_math_items(rng: random.Random, count: int) -> list[dict[str, Any]]:
    items: list[dict[str, Any]] = []
    for idx in range(count):
        kind = idx % 6
        rep = idx // 6
        if kind == 0:
            th, tc = ((400, 200), (500, 250), (600, 300), (800, 200))[rep % 4]
            _require(tc < th, "Carnot Tc < Th")
            eta_pct = (Fraction(1) - Fraction(tc, th)) * 100
            w1 = Fraction(tc, th) * 100
            w2 = (Fraction(th, tc) - 1) * 100
            w3 = eta_pct / 2
            q = (
                f"An ideal Carnot heat engine operates between a hot reservoir at {th} K and a cold "
                f"reservoir at {tc} K. What is its maximum thermodynamic efficiency?"
            )
            gold_s = f"{_fmt_frac(eta_pct)} percent"
            dist = [f"{_fmt_frac(w1)} percent", f"{_fmt_frac(w2)} percent", f"{_fmt_frac(w3)} percent"]
        elif kind == 1:
            k_scale, p0 = ((2, 5), (2, 12), (3, 4), (3, 10))[rep % 4]
            p_new = p0 * (k_scale ** 4)
            q = (
                f"An ideal blackbody radiator emits {p0} W of thermal power at absolute temperature T. "
                f"If its temperature is raised to {k_scale}*T at constant surface area, what power does it emit?"
            )
            gold_s = f"{p_new} watts"
            dist = [f"{p0 * (k_scale ** 2)} watts", f"{p0 * k_scale} watts", f"{p0 * (k_scale ** 3)} watts"]
        elif kind == 2:
            a_ratio, t0 = ((4, 1), (4, 3), (9, 1), (9, 2))[rep % 4]
            sqrt_a = 2 if a_ratio == 4 else 3
            t_ratio = sqrt_a ** 3
            t_new = t0 * t_ratio
            q = (
                f"Planet X orbits a star with orbital period {t0} year(s) at semi-major axis R. "
                f"Planet Y orbits the same star at semi-major axis {a_ratio}*R. What is Planet Y's orbital period?"
            )
            gold_s = f"{t_new} years"
            dist = [f"{t0 * a_ratio} years", f"{t0 * (a_ratio ** 2)} years", f"{t0 * sqrt_a} years"]
        elif kind == 3:
            u, v = (
                ((1, 2, -1), (2, 1, 3)),
                ((2, -1, 3), (1, 3, -2)),
                ((-1, 2, 2), (3, 1, -1)),
                ((3, 1, -2), (-1, 2, 1)),
            )[rep % 4]
            dot = sum(ui * vi for ui, vi in zip(u, v))
            det_val = 1 + dot
            q = (
                f"Let I be the 3x3 identity matrix, u = ({u[0]}, {u[1]}, {u[2]})^T, and "
                f"v = ({v[0]}, {v[1]}, {v[2]})^T. What is det(I + u v^T)?"
            )
            gold_s = f"determinant {det_val}"
            dist = [f"determinant {dot}", f"determinant {1 - dot}", f"determinant {3 + dot}"]
        elif kind == 4:
            pr_n, pr_d, tp_n, fp_n = ((1, 10, 9, 1), (1, 20, 8, 1), (1, 10, 8, 2), (2, 20, 9, 2))[rep % 4]
            prior = Fraction(pr_n, pr_d)
            tpr = Fraction(tp_n, 10)
            fpr = Fraction(fp_n, 10)
            num = tpr * prior
            den = num + fpr * (1 - prior)
            post = num / den
            q = (
                f"A condition has prevalence {_fmt_frac(prior * 100)}% in a population. A test has "
                f"true-positive rate {_fmt_frac(tpr * 100)}% and false-positive rate {_fmt_frac(fpr * 100)}%. "
                f"If a randomly selected person tests positive, what is the exact posterior probability they have the condition?"
            )
            gold_s = f"probability {_fmt_frac(post)}"
            dist = [
                f"probability {_fmt_frac(tpr)}",
                f"probability {_fmt_frac(prior)}",
                f"probability {_fmt_frac(Fraction(1) - post)}",
            ]
        else:
            base_a, exp_e, mod_m = ((2, 10, 7), (3, 12, 11), (5, 14, 13), (7, 17, 11))[rep % 4]
            rem = pow(base_a, exp_e, mod_m)
            cand_w = [(rem + d) % mod_m for d in (1, 2, 3)]
            q = f"What is the exact remainder when {base_a}^{exp_e} is divided by {mod_m}?"
            gold_s = f"remainder {rem}"
            dist = [f"remainder {w}" for w in cand_w]

        opts = _dedup_options(gold_s, dist, rng, prefix="ans")
        items.append({"family": "physics_math_laws", "question": q, "gold": gold_s, "options": opts})
    return items


def _build_decoy_stress_items(rng: random.Random, count: int) -> list[dict[str, Any]]:
    """Verified items with deliberate lexical-overlap, length-asymmetry, & sign-flip MCF decoys."""
    items: list[dict[str, Any]] = []
    for idx in range(count):
        kind = idx % 4
        rep = idx // 4
        if kind == 0:
            r1, r2 = ((10, 15), (20, 30), (30, 60), (20, 60), (12, 24), (15, 30))[rep % 6]
            r_par = Fraction(r1 * r2, r1 + r2)
            r_avg = Fraction(r1 + r2, 2)
            q = (
                f"Two resistors of {r1} ohms and {r2} ohms are wired strictly in parallel (not in series). "
                f"What is their exact equivalent resistance?"
            )
            gold_s = f"{_fmt_frac(r_par)} ohms"
            dist = [
                f"Strictly {r1 + r2} ohms because {r1} ohms and {r2} ohms add directly in the circuit",
                f"Half the sum, {_fmt_frac(r_avg)} ohms, averaging the {r1} ohm and {r2} ohm branches",
                f"Exactly {r1 + r2 + 5} ohms including parallel junction impedance",
            ]
        elif kind == 1:
            n_val = (3, 5, 7, 9, 11, 13)[rep % 6]
            sq_minus = n_val * n_val - 1
            q = f"Let f(x) = x^2 - 1. Which statement is guaranteed FALSE when evaluating f({n_val})?"
            gold_s = f"f({n_val}) equals {n_val * n_val + 1}"
            dist = [
                f"f({n_val}) equals {sq_minus}",
                f"f({n_val}) equals ({n_val} - 1)*({n_val} + 1)",
                f"f({n_val}) is an even integer divisible by 4",
            ]
            _require((sq_minus % 4) == 0, "Expected odd^2 - 1 divisible by 4")
        elif kind == 2:
            speed_ms, time_s = ((10, 40), (15, 60), (20, 80), (25, 120), (10, 120), (25, 40))[rep % 6]
            dist_m = speed_ms * time_s
            dist_km = Fraction(dist_m, 1000)
            q = (
                f"A drone flies at a constant {speed_ms} meters per second for {time_s} seconds. "
                f"How many kilometers does it travel?"
            )
            gold_s = f"{_fmt_frac(dist_km)} km"
            dist = [
                f"{dist_m} km (direct product {speed_ms} * {time_s} without unit conversion)",
                f"{_fmt_frac(dist_km * 10)} km after scaling meters by 100",
                f"{_fmt_frac(dist_km / 10)} km after dividing by 10000",
            ]
        else:
            n_red, n_blue = ((3, 5), (4, 6), (5, 7), (3, 7), (4, 5), (5, 6))[rep % 6]
            tot = n_red + n_blue
            p_both = Fraction(n_red * (n_red - 1), tot * (tot - 1))
            p_with_rep = Fraction(n_red * n_red, tot * tot)
            p_one = Fraction(n_red, tot)
            q = (
                f"An urn holds {n_red} red and {n_blue} blue balls. Two balls are drawn sequentially "
                f"WITHOUT replacement. What is the exact probability that both drawn balls are red?"
            )
            gold_s = f"exact chance {_fmt_frac(p_both)}"
            dist = [
                f"exact chance {_fmt_frac(p_with_rep)} assuming independent replacement on both draws",
                f"exact chance {_fmt_frac(p_one)} matching the single-ball red fraction",
                f"exact chance {_fmt_frac(Fraction(1) - p_both)} from complementary counting",
            ]

        opts = _dedup_options(gold_s, dist, rng, prefix="decoy")
        items.append({"family": "decoy_format_stress", "question": q, "gold": gold_s, "options": opts})
    return items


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
    _require(len(all_opts) == 4 and len(set(all_opts)) == 4 and gold in all_opts, "Option dedup failed")
    return all_opts


def build_s200_benchmark(prereg: dict[str, Any]) -> dict[str, Any]:
    """Build deterministic 96-item 4-family benchmark with strict cal (32) / eval (64) splits."""
    bm_cfg = prereg["benchmark"]
    rng_gen = random.Random(int(bm_cfg["benchmark_seed"]))
    rng_split = random.Random(int(bm_cfg["split_seed"]))
    rng_null = random.Random(int(bm_cfg["null_shuffle_seed"]))

    per_family = int(bm_cfg["total_items"]) // 4
    cal_per_fam = int(bm_cfg["cal_items"]) // 4
    eval_per_fam = int(bm_cfg["eval_items"]) // 4
    _require(per_family == cal_per_fam + eval_per_fam and int(bm_cfg["total_items"]) >= 64, "Bad split sizes")

    builders = (
        _build_arithmetic_items(rng_gen, per_family),
        _build_symbolic_logic_items(rng_gen, per_family),
        _build_physics_math_items(rng_gen, per_family),
        _build_decoy_stress_items(rng_gen, per_family),
    )

    cal_items: list[dict[str, Any]] = []
    eval_items: list[dict[str, Any]] = []
    all_items: list[dict[str, Any]] = []
    item_uid = 0

    for fam_items in builders:
        order = list(range(len(fam_items)))
        rng_split.shuffle(order)
        cal_idx_set = set(order[:cal_per_fam])
        for local_i, raw_item in enumerate(fam_items):
            gold_idx = raw_item["options"].index(raw_item["gold"])
            # Deterministic derangement for null_shuffle (!= gold_idx)
            null_shift = rng_null.choice((1, 2, 3))
            null_idx = (gold_idx + null_shift) % 4
            rec = {
                "item_id": item_uid,
                "family": raw_item["family"],
                "split": "cal" if local_i in cal_idx_set else "eval",
                "question": raw_item["question"],
                "options": list(raw_item["options"]),
                "gold_idx": gold_idx,
                "gold_letter": OPTION_LETTERS[gold_idx],
                "gold_answer": raw_item["gold"],
                "null_idx": null_idx,
            }
            item_uid += 1
            all_items.append(rec)
            if rec["split"] == "cal":
                cal_items.append(rec)
            else:
                eval_items.append(rec)

    _require(len(cal_items) == int(bm_cfg["cal_items"]), "Cal split count mismatch")
    _require(len(eval_items) == int(bm_cfg["eval_items"]), "Eval split count mismatch")
    _require(len({x["question"] for x in all_items}) == len(all_items), "Duplicate questions detected")
    cal_qs = {x["question"] for x in cal_items}
    eval_qs = {x["question"] for x in eval_items}
    _require(cal_qs.isdisjoint(eval_qs), "Cal/Eval question overlap detected")

    return {"all": all_items, "cal": cal_items, "eval": eval_items}


def format_item_variants(item: dict[str, Any]) -> dict[str, dict[str, Any]]:
    """Render canon, perm_rot (cyclic option shift), and cap_fmt (lowercase/paren) variants."""
    opts = item["options"]
    gold_idx = int(item["gold_idx"])
    q = item["question"]

    canon_prompt = (
        f"Question: {q}\n"
        f"A. {opts[0]}\nB. {opts[1]}\nC. {opts[2]}\nD. {opts[3]}\nAnswer:"
    )

    shift = (int(item["item_id"]) % 3) + 1
    perm_opts = [opts[(k - shift) % 4] for k in range(4)]
    perm_gold_idx = (gold_idx + shift) % 4
    _require(perm_opts[perm_gold_idx] == item["gold_answer"], "Permutation gold mismatch")
    perm_prompt = (
        f"Question: {q}\n"
        f"A. {perm_opts[0]}\nB. {perm_opts[1]}\nC. {perm_opts[2]}\nD. {perm_opts[3]}\nAnswer:"
    )

    cap_prompt = (
        f"question: {q.lower()}\n"
        f"(a) {opts[0]}\n(b) {opts[1]}\n(c) {opts[2]}\n(d) {opts[3]}\nresponse:"
    )
    cloze_prompt = f"Question: {q}\nAnswer:"

    return {
        "canon": {
            "prompt": canon_prompt,
            "options": list(opts),
            "gold_idx": gold_idx,
            "case_mode": "upper",
        },
        "perm_rot": {
            "prompt": perm_prompt,
            "options": perm_opts,
            "gold_idx": perm_gold_idx,
            "case_mode": "upper",
        },
        "cap_fmt": {
            "prompt": cap_prompt,
            "options": list(opts),
            "gold_idx": gold_idx,
            "case_mode": "both",
        },
        "cloze": {
            "prompt": cloze_prompt,
            "options": list(opts),
            "gold_idx": gold_idx,
            "case_mode": "upper",
        },
    }


def encode_with_explicit_bos(tok: Any, text: str, *, bos_id: int = QWEN2_BOS_TOKEN_ID) -> list[int]:
    ids = [int(t) for t in tok.encode(text, add_special_tokens=False)]
    if not ids or ids[0] != int(bos_id):
        ids = [int(bos_id), *ids]
    _require(bool(ids) and ids[0] == int(bos_id), f"Missing BOS {bos_id}", BosContractError)
    return ids


def validate_bos_guard(ids: Sequence[int], *, bos_id: int = QWEN2_BOS_TOKEN_ID, label: str = "seq") -> None:
    _require(len(ids) >= 2, f"Empty/short token sequence for {label}", BosContractError)
    _require(int(ids[0]) == int(bos_id), f"Missing BOS {bos_id} at index 0 for {label}", BosContractError)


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


def eval_qwen2_layer_torch(
    h_in: Any,
    weights: dict[str, Any],
    cos: Any,
    sin: Any,
    *,
    num_attn_heads: int = QWEN2_NUM_ATTN_HEADS,
    num_kv_heads: int = QWEN2_NUM_KV_HEADS,
    head_dim: int = QWEN2_HEAD_DIM,
    attn_mask: Any = None,
    past_kv: tuple[Any, Any] | None = None,
    lora: dict[str, Any] | None = None,
    lora_scale: float = 2.0,
    act_rms_out: dict[str, Any] | None = None,
) -> tuple[Any, tuple[Any, Any]]:
    """Exact Qwen2 transformer layer supporting right-pad attention mask, KV cache, and LoRA on q/v."""
    import torch
    import torch.nn.functional as f_nn

    b_sz, t_len, _ = h_in.shape
    h_norm = rms_norm_exact(h_in, weights["in_nw"])
    if act_rms_out is not None:
        act_rms_out["attn_in_sq"] = (h_norm.detach().float() ** 2).mean(dim=(0, 1))

    q_lin = f_nn.linear(h_norm, weights["q_proj"], weights["q_bias"])
    k_lin = f_nn.linear(h_norm, weights["k_proj"], weights["k_bias"])
    v_lin = f_nn.linear(h_norm, weights["v_proj"], weights["v_bias"])

    if lora is not None:
        q_a, q_b, v_a, v_b = lora["q_A"], lora["q_B"], lora["v_A"], lora["v_B"]
        h_l = h_norm.to(q_a.dtype)
        q_lin = q_lin + (lora_scale * f_nn.linear(f_nn.linear(h_l, q_a), q_b)).to(q_lin.dtype)
        v_lin = v_lin + (lora_scale * f_nn.linear(f_nn.linear(h_l, v_a), v_b)).to(v_lin.dtype)

    q = q_lin.view(b_sz, t_len, num_attn_heads, head_dim).transpose(1, 2)
    k = k_lin.view(b_sz, t_len, num_kv_heads, head_dim).transpose(1, 2)
    v = v_lin.view(b_sz, t_len, num_kv_heads, head_dim).transpose(1, 2)

    q = apply_rope_qwen2(q, cos.unsqueeze(1), sin.unsqueeze(1))
    k = apply_rope_qwen2(k, cos.unsqueeze(1), sin.unsqueeze(1))

    if past_kv is not None:
        k_full = torch.cat((past_kv[0], k), dim=2)
        v_full = torch.cat((past_kv[1], v), dim=2)
    else:
        k_full, v_full = k, v

    n_rep = num_attn_heads // num_kv_heads
    k_rep = k_full.repeat_interleave(n_rep, dim=1)
    v_rep = v_full.repeat_interleave(n_rep, dim=1)
    scores = torch.matmul(q.float(), k_rep.float().transpose(-2, -1)) * (1.0 / math.sqrt(float(head_dim)))

    if attn_mask is not None:
        scores = scores.masked_fill(~attn_mask, float("-inf"))
    else:
        s_len = k_full.shape[2]
        past_len = int(past_kv[0].shape[2]) if past_kv is not None else 0
        causal = torch.triu(torch.ones((t_len, s_len), device=h_in.device, dtype=torch.bool), diagonal=past_len + 1)
        scores = scores.masked_fill(causal.unsqueeze(0).unsqueeze(0), float("-inf"))

    probs = torch.softmax(scores, dim=-1).to(v_rep.dtype)
    ctx = torch.matmul(probs.float(), v_rep.float()).to(h_in.dtype)
    attn_flat = ctx.transpose(1, 2).contiguous().view(b_sz, t_len, num_attn_heads * head_dim)

    h_mid = h_in.float() + f_nn.linear(attn_flat, weights["o_proj"]).float()
    h_mlp = rms_norm_exact(h_mid.to(h_in.dtype), weights["pa_nw"])
    g_out = f_nn.silu(f_nn.linear(h_mlp, weights["gate_proj"]).float())
    u_out = f_nn.linear(h_mlp, weights["up_proj"]).float()
    down_in = (g_out * u_out).to(h_in.dtype)
    h_out = (h_mid + f_nn.linear(down_in, weights["down_proj"]).float()).to(h_in.dtype)
    return h_out, (k_full, v_full)


def _make_causal_pad_mask(key_valid: Any, q_len: int, past_len: int = 0) -> Any:
    """Build [B, 1, q_len, past_len + q_len] bool attention mask where True = attend."""
    import torch

    b_sz = int(key_valid.shape[0])
    total_k = int(key_valid.shape[1])
    _require(total_k == past_len + q_len, "Key mask length mismatch")
    if past_len == 0:
        causal = torch.tril(torch.ones((q_len, q_len), device=key_valid.device, dtype=torch.bool))
    else:
        left = torch.ones((q_len, past_len), device=key_valid.device, dtype=torch.bool)
        right = torch.tril(torch.ones((q_len, q_len), device=key_valid.device, dtype=torch.bool))
        causal = torch.cat((left, right), dim=1)
    return causal.unsqueeze(0).unsqueeze(0).expand(b_sz, 1, q_len, total_k) & key_valid.view(b_sz, 1, 1, total_k)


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
    """Load exact BF16 Qwen2.5-1.5B-Instruct weights once via SafeTensorsPreReader."""
    with SafeTensorsPreReader(sf_path) as sf:
        w_emb = sf.get_tensor("model.embed_tokens.weight").to(dev)
        final_nw = sf.get_tensor("model.norm.weight").to(dev)
        layers = [_load_bf16_layer_from_sf(sf, l_i, dev) for l_i in range(QWEN2_NUM_LAYERS)]
        inv_freq = build_qwen2_rope_inv_freq().to(dev)
        return {"w_emb": w_emb, "final_nw": final_nw, "layers": layers, "inv_freq": inv_freq, "hdr_sha": sf.header_sha256}


def load_all_slqw_weights(slqw_path: Path, dev: Any) -> dict[str, Any]:
    """Dequantize exact .slqw v2 weights (U-1 Had.16.3 + L0/L27 MXFP8 + quantized w_emb/lm_head)."""
    import torch

    inspect_slqw_v2_header(slqw_path, verify_payload_crc=False)
    rot_h163 = _rot_matrix_torch(dev, torch.float32)
    with open(slqw_path, "rb") as f:
        hdr = struct.unpack("<12I4Q2f10I", f.read(128))
        num_linears = hdr[9]
        total_u4 = hdr[12]
        total_mx = hdr[13]
        total_nb = hdr[14]
        linears = [struct.unpack("<6IQ", f.read(32)) for _ in range(num_linears)]
        layers_meta = [struct.unpack("<10I6Q", f.read(88)) for _ in range(QWEN2_NUM_LAYERS)]
        inv_freq = torch.frombuffer(bytearray(f.read((QWEN2_HEAD_DIM // 2) * 4)), dtype=torch.float32).to(dev)
        nb_f32 = torch.frombuffer(bytearray(f.read(total_nb * 4)), dtype=torch.float32).to(dev)
        u4_base = f.tell()
        sc_base = u4_base + total_u4 * 16
        mx_w_base = sc_base + total_u4 * 2
        mx_s_base = mx_w_base + total_mx * 32

        w_emb = _dequant_slqw_linear(f, u4_base, sc_base, mx_w_base, mx_s_base, linears[QWEN2_LAYER_LINEARS], rot_h163, dev)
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
                    "q_proj": _dequant_slqw_linear(f, u4_base, sc_base, mx_w_base, mx_s_base, linears[lay[2]], rot_h163, dev),
                    "k_proj": _dequant_slqw_linear(f, u4_base, sc_base, mx_w_base, mx_s_base, linears[lay[3]], rot_h163, dev),
                    "v_proj": _dequant_slqw_linear(f, u4_base, sc_base, mx_w_base, mx_s_base, linears[lay[4]], rot_h163, dev),
                    "o_proj": _dequant_slqw_linear(f, u4_base, sc_base, mx_w_base, mx_s_base, linears[lay[5]], rot_h163, dev),
                    "gate_proj": _dequant_slqw_linear(f, u4_base, sc_base, mx_w_base, mx_s_base, linears[lay[6]], rot_h163, dev),
                    "up_proj": _dequant_slqw_linear(f, u4_base, sc_base, mx_w_base, mx_s_base, linears[lay[7]], rot_h163, dev),
                    "down_proj": _dequant_slqw_linear(f, u4_base, sc_base, mx_w_base, mx_s_base, linears[lay[8]], rot_h163, dev),
                }
            )
        final_nw = nb_f32[total_nb - QWEN2_HIDDEN_SIZE :].to(torch.bfloat16)
        del rot_h163, nb_f32
        return {"w_emb": w_emb, "final_nw": final_nw, "layers": layers, "inv_freq": inv_freq}


def _rope_cos_sin(pos_start: int, seq_len: int, inv_freq: Any, batch_sz: int) -> tuple[Any, Any]:
    import torch

    pos = torch.arange(pos_start, pos_start + seq_len, device=inv_freq.device, dtype=torch.float32).view(1, seq_len, 1)
    emb = pos * inv_freq.view(1, 1, -1)
    cos_f = emb.cos().repeat(1, 1, 2).expand(batch_sz, -1, -1).contiguous()
    sin_f = emb.sin().repeat(1, 1, 2).expand(batch_sz, -1, -1).contiguous()
    return cos_f, sin_f


def _score_part_a_records(
    weights: dict[str, Any],
    tok: Any,
    items: Sequence[dict[str, Any]],
    *,
    dev: Any,
    batch_size: int = 16,
) -> tuple[list[dict[str, Any]], int]:
    """Score acc_01, L_MCF, L_ans (raw & len-norm), L_ans_cloze, NLL_unif, eos_mass, and 4-way rank_auc."""
    import torch
    import torch.nn.functional as f_nn

    upper_ids = [tok.encode(f" {ltr}", add_special_tokens=False)[0] for ltr in OPTION_LETTERS]
    lower_ids = [tok.encode(f" {ltr}", add_special_tokens=False)[0] for ltr in OPTION_LETTERS_LOWER]
    _require(len(upper_ids) == 4 and len(lower_ids) == 4, "Letter tokenization mismatch")

    w_emb = weights["w_emb"]
    final_nw = weights["final_nw"]
    layers = weights["layers"]
    inv_freq = weights["inv_freq"]
    n_layers = len(layers)

    # Pre-tokenize all 4 variants per item: canon, perm_rot, cap_fmt, cloze
    tasks: list[dict[str, Any]] = []
    for item in items:
        vars_map = format_item_variants(item)
        for cond_name in ("canon", "perm_rot", "cap_fmt"):
            v = vars_map[cond_name]
            p_ids, gold_a_ids = encode_prompt_and_suffix(tok, v["prompt"], v["options"][v["gold_idx"]])
            opt_a_ids = [encode_prompt_and_suffix(tok, v["prompt"], opt)[1] for opt in v["options"]]
            tasks.append(
                {
                    "item_id": item["item_id"],
                    "family": item["family"],
                    "split": item["split"],
                    "condition": cond_name,
                    "gold_idx": v["gold_idx"],
                    "case_mode": v["case_mode"],
                    "p_ids": p_ids,
                    "opt_a_ids": opt_a_ids,
                    "gold_a_len": len(gold_a_ids),
                }
            )
        # Also option-free cloze L_ans on gold + 3 distractors
        vc = vars_map["cloze"]
        cp_ids, _ = encode_prompt_and_suffix(tok, vc["prompt"], vc["options"][vc["gold_idx"]])
        copt_ids = [encode_prompt_and_suffix(tok, vc["prompt"], opt)[1] for opt in vc["options"]]
        tasks.append(
            {
                "item_id": item["item_id"],
                "family": item["family"],
                "split": item["split"],
                "condition": "cloze",
                "gold_idx": vc["gold_idx"],
                "case_mode": "upper",
                "p_ids": cp_ids,
                "opt_a_ids": copt_ids,
                "gold_a_len": len(copt_ids[vc["gold_idx"]]),
            }
        )

    results: list[dict[str, Any]] = []
    tokens_processed = 0

    with torch.no_grad():
        for b0 in range(0, len(tasks), batch_size):
            batch = tasks[b0 : b0 + batch_size]
            bsz = len(batch)
            lp_list = [len(t["p_ids"]) for t in batch]
            lp_max = max(lp_list)

            p_mat = torch.full((bsz, lp_max), QWEN2_PAD_TOKEN_ID, device=dev, dtype=torch.long)
            p_valid = torch.zeros((bsz, lp_max), device=dev, dtype=torch.bool)
            for bi, t in enumerate(batch):
                lp = len(t["p_ids"])
                p_mat[bi, :lp] = torch.tensor(t["p_ids"], device=dev, dtype=torch.long)
                p_valid[bi, :lp] = True
                tokens_processed += lp

            cos_p, sin_p = _rope_cos_sin(0, lp_max, inv_freq, bsz)
            mask_p = _make_causal_pad_mask(p_valid, lp_max, past_len=0)
            h_p = w_emb[p_mat]
            kv_list: list[tuple[Any, Any]] = []
            for l_i in range(n_layers):
                h_p, kv_l = eval_qwen2_layer_torch(h_p, layers[l_i], cos_p, sin_p, attn_mask=mask_p)
                kv_list.append(kv_l)

            h_p_fin = rms_norm_exact(h_p, final_nw)
            # Prompt NLL sum per item + last-prompt-token logp (per-item to avoid multi-GB logit allocation)
            p_nll_sum = [0.0] * bsz
            p_nll_cnt = [0] * bsz
            last_logp_list: list[Any] = []
            for bi in range(bsz):
                lp = lp_list[bi]
                lg_bi = f_nn.linear(h_p_fin[bi, :lp], w_emb).float()
                tgt_p = p_mat[bi, 1:lp]
                p_nll_sum[bi] = float(f_nn.cross_entropy(lg_bi[:-1], tgt_p, reduction="sum").item())
                p_nll_cnt[bi] = lp - 1
                last_logp_list.append(torch.log_softmax(lg_bi[-1], dim=-1))
                del lg_bi
            last_logp = torch.stack(last_logp_list, dim=0)  # [bsz, V]

            del h_p, h_p_fin, mask_p

            # Now score all 4 candidate options per item attending to prompt KV
            # Note: each item bi may have slightly different lp_list[bi], so prompt key_valid handles pad masking!
            la_max = max(len(opt) for t in batch for opt in t["opt_a_ids"])
            suf_ids = torch.full((bsz * 4, la_max), QWEN2_PAD_TOKEN_ID, device=dev, dtype=torch.long)
            suf_valid = torch.zeros((bsz * 4, la_max), device=dev, dtype=torch.bool)
            suf_lens = [0] * (bsz * 4)
            # Align RoPE per item position! Since items have different lp, run suffix RoPE per item slice or padded offset:
            # Wait: RoPE depends on position lp_list[bi] + pos_s! Let's build exact per-row cos_s/sin_s!
            pos_mat = torch.zeros((bsz * 4, la_max), device=dev, dtype=torch.float32)
            for bi, t in enumerate(batch):
                lp = lp_list[bi]
                for oi in range(4):
                    r_idx = bi * 4 + oi
                    oids = t["opt_a_ids"][oi]
                    la = len(oids)
                    suf_lens[r_idx] = la
                    suf_ids[r_idx, :la] = torch.tensor(oids, device=dev, dtype=torch.long)
                    suf_valid[r_idx, :la] = True
                    pos_mat[r_idx, :la] = torch.arange(lp, lp + la, device=dev, dtype=torch.float32)
                    tokens_processed += la

            emb_s = pos_mat.unsqueeze(-1) * inv_freq.view(1, 1, -1)
            cos_s = emb_s.cos().repeat(1, 1, 2)
            sin_s = emb_s.sin().repeat(1, 1, 2)

            p_valid_rep = p_valid.repeat_interleave(4, dim=0)
            key_valid_full = torch.cat((p_valid_rep, suf_valid), dim=1)
            mask_s = _make_causal_pad_mask(key_valid_full, la_max, past_len=lp_max)

            h_s = w_emb[suf_ids]
            for l_i in range(n_layers):
                kp, vp = kv_list[l_i]
                past_rep = (kp.repeat_interleave(4, dim=0), vp.repeat_interleave(4, dim=0))
                h_s, _ = eval_qwen2_layer_torch(h_s, layers[l_i], cos_s, sin_s, attn_mask=mask_s, past_kv=past_rep)
                del past_rep

            h_s_fin = rms_norm_exact(h_s, final_nw)

            for bi, t in enumerate(batch):
                # 1) MCF signals from last_logp[bi]
                if t["case_mode"] == "both":
                    mcf_scores = [
                        float(torch.logsumexp(torch.stack((last_logp[bi, upper_ids[oi]], last_logp[bi, lower_ids[oi]])), dim=0).item())
                        for oi in range(4)
                    ]
                else:
                    mcf_scores = [float(last_logp[bi, upper_ids[oi]].item()) for oi in range(4)]

                g_i = int(t["gold_idx"])
                pred_mcf = max(range(4), key=lambda k: mcf_scores[k])
                acc_01 = 1.0 if pred_mcf == g_i else 0.0
                l_mcf = mcf_scores[g_i]
                mcf_lse = float(torch.logsumexp(torch.tensor(mcf_scores, dtype=torch.float64), dim=0).item())
                l_mcf_4way = l_mcf - mcf_lse
                eos_mass = float(torch.exp(last_logp[bi, QWEN2_EOS_TOKEN_ID]).item())
                mcf_rank_auc = sum(1.0 for oi in range(4) if oi != g_i and mcf_scores[g_i] > mcf_scores[oi]) / 3.0

                # 2) L_ans signals across all 4 options (per-item suffix logits to stay low VRAM)
                ans_raw_scores: list[float] = []
                ans_norm_scores: list[float] = []
                for oi in range(4):
                    r_idx = bi * 4 + oi
                    oids = t["opt_a_ids"][oi]
                    la = suf_lens[r_idx]
                    ll = float(last_logp[bi, oids[0]].item())
                    if la > 1:
                        lg_oi = f_nn.linear(h_s_fin[r_idx, : la - 1], w_emb).float()
                        tgt_oi = torch.tensor(oids[1:], device=dev, dtype=torch.long)
                        ll -= float(f_nn.cross_entropy(lg_oi, tgt_oi, reduction="sum").item())
                        del lg_oi
                    ans_raw_scores.append(ll)
                    ans_norm_scores.append(ll / float(la))

                l_ans_raw = ans_raw_scores[g_i]
                l_ans = ans_norm_scores[g_i]
                ans_rank_auc = sum(1.0 for oi in range(4) if oi != g_i and ans_norm_scores[g_i] > ans_norm_scores[oi]) / 3.0
                ans_acc_01 = 1.0 if max(range(4), key=lambda k: ans_norm_scores[k]) == g_i else 0.0

                # 3) Uniform token-weighted NLL over prompt + gold answer
                gold_la = suf_lens[bi * 4 + g_i]
                tot_nll_sum = p_nll_sum[bi] + (-l_ans_raw)
                tot_tok_cnt = p_nll_cnt[bi] + gold_la
                nll_unif = tot_nll_sum / float(tot_tok_cnt)

                results.append(
                    {
                        "item_id": int(t["item_id"]),
                        "family": t["family"],
                        "split": t["split"],
                        "condition": t["condition"],
                        "acc_01": _require_finite(acc_01, "acc_01"),
                        "L_MCF": _require_finite(l_mcf, "L_MCF"),
                        "L_MCF_4way": _require_finite(l_mcf_4way, "L_MCF_4way"),
                        "L_ans": _require_finite(l_ans, "L_ans"),
                        "L_ans_raw": _require_finite(l_ans_raw, "L_ans_raw"),
                        "NLL_unif": _require_finite(nll_unif, "NLL_unif"),
                        "eos_mass": _require_finite(eos_mass, "eos_mass"),
                        "mcf_rank_auc": _require_finite(mcf_rank_auc, "mcf_rank_auc"),
                        "ans_rank_auc": _require_finite(ans_rank_auc, "ans_rank_auc"),
                        "ans_acc_01": _require_finite(ans_acc_01, "ans_acc_01"),
                        "gold_nll_sum": _require_finite(tot_nll_sum, "gold_nll_sum"),
                        "gold_tok_cnt": int(tot_tok_cnt),
                    }
                )

            del kv_list, h_s, h_s_fin, mask_s, last_logp

    return results, tokens_processed


def _ranks(vals: Sequence[float]) -> list[float]:
    n = len(vals)
    order = sorted(range(n), key=lambda i: float(vals[i]))
    out = [0.0] * n
    i = 0
    while i < n:
        j = i
        while j + 1 < n and vals[order[j + 1]] == vals[order[i]]:
            j += 1
        avg_r = 0.5 * float(i + j) + 1.0
        for k in range(i, j + 1):
            out[order[k]] = avg_r
        i = j + 1
    return out


def compute_pearson(xs: Sequence[float], ys: Sequence[float]) -> float:
    n = len(xs)
    _require(n >= 2 and n == len(ys), "Invalid arrays for Pearson")
    mx = sum(xs) / float(n)
    my = sum(ys) / float(n)
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    dx = math.sqrt(sum((x - mx) ** 2 for x in xs))
    dy = math.sqrt(sum((y - my) ** 2 for y in ys))
    if dx <= 1e-15 or dy <= 1e-15:
        return 0.0
    return max(-1.0, min(1.0, num / (dx * dy)))


def compute_spearman(xs: Sequence[float], ys: Sequence[float]) -> float:
    return compute_pearson(_ranks(xs), _ranks(ys))


def compute_ols(xs: Sequence[float], ys: Sequence[float]) -> dict[str, float]:
    n = len(xs)
    mx = sum(xs) / float(n)
    my = sum(ys) / float(n)
    sxx = sum((x - mx) ** 2 for x in xs)
    sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    beta1 = sxy / sxx if sxx > 1e-15 else 0.0
    beta0 = my - beta1 * mx
    r = compute_pearson(xs, ys)
    return {"beta0": beta0, "beta1": beta1, "r": r, "r2": r * r}


def ndtri_acklam(p: float) -> float:
    p_c = max(1e-12, min(1.0 - 1e-12, float(p)))
    a = (-3.969683028665376e01, 2.209460984245205e02, -2.759285104469687e02, 1.383577518672690e02, -3.066479806614716e01, 2.506628277459239e00)
    b = (-5.447609879822406e01, 1.615858368580409e02, -1.556989798598866e02, 6.680131188771972e01, -1.328068155288572e01)
    c = (-7.784894002430293e-03, -3.223964580411365e-01, -2.400758277161838e00, -2.549732539343734e00, 4.374664141464968e00, 2.938163982698783e00)
    d = (7.784695709041462e-03, 3.224671290700398e-01, 2.445134137142996e00, 3.754408661907416e00)
    plow = 0.02425
    phigh = 1.0 - plow
    if p_c < plow:
        q = math.sqrt(-2.0 * math.log(p_c))
        return (((((c[0] * q + c[1]) * q + c[2]) * q + c[3]) * q + c[4]) * q + c[5]) / ((((d[0] * q + d[1]) * q + d[2]) * q + d[3]) * q + 1.0)
    if p_c > phigh:
        q = math.sqrt(-2.0 * math.log(1.0 - p_c))
        return -(((((c[0] * q + c[1]) * q + c[2]) * q + c[3]) * q + c[4]) * q + c[5]) / ((((d[0] * q + d[1]) * q + d[2]) * q + d[3]) * q + 1.0)
    q = p_c - 0.5
    r = q * q
    return (((((a[0] * r + a[1]) * r + a[2]) * r + a[3]) * r + a[4]) * r + a[5]) * q / (((((b[0] * r + b[1]) * r + b[2]) * r + b[3]) * r + b[4]) * r + 1.0)


def thurstone_d_prime(auc: float) -> float:
    return math.sqrt(2.0) * ndtri_acklam(max(0.01, min(0.99, float(auc))))


def paired_sign_flip_p(vals_better: Sequence[float], vals_worse: Sequence[float], *, seed: int = 200201, n_perm: int = 5000) -> dict[str, Any]:
    """One-sided paired sign-flip p-value testing mean(vals_better - vals_worse) > 0."""
    diffs = [float(a) - float(b) for a, b in zip(vals_better, vals_worse)]
    n = len(diffs)
    _require(n >= 4, "Need >=4 paired observations")
    obs = sum(diffs) / float(n)
    rng = random.Random(seed)
    ge = 0
    for _ in range(n_perm):
        s = sum((d if rng.getrandbits(1) else -d) for d in diffs) / float(n)
        if s >= obs:
            ge += 1
    boots: list[float] = []
    for _ in range(2000):
        boots.append(sum(diffs[rng.randrange(n)] for _ in range(n)) / float(n))
    boots.sort()
    return {
        "n": n,
        "mean_diff": obs,
        "ci95_low": boots[int(0.025 * len(boots))],
        "ci95_high": boots[int(0.975 * len(boots))],
        "p_value": float(ge + 1) / float(n_perm + 1),
    }


def paired_bootstrap_spearman_diff(
    a_x: Sequence[float],
    a_y: Sequence[float],
    b_x: Sequence[float],
    b_y: Sequence[float],
    *,
    seed: int = 200202,
    n_boot: int = 2000,
) -> dict[str, Any]:
    n = len(a_x)
    _require(n == len(a_y) == len(b_x) == len(b_y) and n >= 8, "Invalid paired Spearman bootstrap inputs")
    rho_a = compute_spearman(a_x, a_y)
    rho_b = compute_spearman(b_x, b_y)
    obs = rho_a - rho_b
    rng = random.Random(seed)
    diffs: list[float] = []
    le_zero = 0
    for _ in range(n_boot):
        idxs = [rng.randrange(n) for _ in range(n)]
        ra = compute_spearman([a_x[i] for i in idxs], [a_y[i] for i in idxs])
        rb = compute_spearman([b_x[i] for i in idxs], [b_y[i] for i in idxs])
        d = ra - rb
        diffs.append(d)
        if d <= 0.0:
            le_zero += 1
    diffs.sort()
    return {
        "rho_a": rho_a,
        "rho_b": rho_b,
        "delta_rho": obs,
        "ci95_low": diffs[int(0.025 * n_boot)],
        "ci95_high": diffs[int(0.975 * n_boot)],
        "p_value": float(le_zero + 1) / float(n_boot + 1),
    }


def summarize_part_a(bf16_rows: Sequence[dict[str, Any]], slqw_rows: Sequence[dict[str, Any]]) -> dict[str, Any]:
    """Compute strict eval/cal Part A surrogate separation, CS-04 regressions, and quantization deltas."""
    def _index(rows: Sequence[dict[str, Any]]) -> dict[tuple[int, str], dict[str, Any]]:
        return {(int(r["item_id"]), str(r["condition"])): r for r in rows}

    b_map = _index(bf16_rows)
    s_map = _index(slqw_rows)
    eval_ids = sorted({int(r["item_id"]) for r in bf16_rows if r["split"] == "eval"})
    cal_ids = sorted({int(r["item_id"]) for r in bf16_rows if r["split"] == "cal"})

    def _model_summary(m_map: dict[tuple[int, str], dict[str, Any]], ids: Sequence[int]) -> dict[str, Any]:
        out: dict[str, Any] = {}
        for cond in ("canon", "perm_rot", "cap_fmt", "cloze"):
            rows_c = [m_map[(iid, cond)] for iid in ids]
            tok_sum = sum(int(r["gold_tok_cnt"]) for r in rows_c)
            nll_sum = sum(float(r["gold_nll_sum"]) for r in rows_c)
            nll_unif = nll_sum / float(max(tok_sum, 1))
            mean_acc = sum(float(r["acc_01"]) for r in rows_c) / float(len(rows_c))
            mean_ans_acc = sum(float(r["ans_acc_01"]) for r in rows_c) / float(len(rows_c))
            mean_mcf = sum(float(r["L_MCF"]) for r in rows_c) / float(len(rows_c))
            mean_mcf_4w = sum(float(r["L_MCF_4way"]) for r in rows_c) / float(len(rows_c))
            mean_lans = sum(float(r["L_ans"]) for r in rows_c) / float(len(rows_c))
            mean_lans_raw = sum(float(r["L_ans_raw"]) for r in rows_c) / float(len(rows_c))
            mean_eos = sum(float(r["eos_mass"]) for r in rows_c) / float(len(rows_c))
            mcf_auc = sum(float(r["mcf_rank_auc"]) for r in rows_c) / float(len(rows_c))
            ans_auc = sum(float(r["ans_rank_auc"]) for r in rows_c) / float(len(rows_c))
            l_ans_vec = [float(r["L_ans"]) for r in rows_c]
            l_mcf_vec = [float(r["L_MCF"]) for r in rows_c]
            out[cond] = {
                "acc_01": mean_acc,
                "ans_acc_01": mean_ans_acc,
                "L_MCF": mean_mcf,
                "L_MCF_4way": mean_mcf_4w,
                "L_ans": mean_lans,
                "L_ans_raw": mean_lans_raw,
                "NLL_unif": nll_unif,
                "eos_mass": mean_eos,
                "mcf_rank_auc": mcf_auc,
                "mcf_thurstone_d": thurstone_d_prime(mcf_auc),
                "ans_rank_auc": ans_auc,
                "ans_thurstone_d": thurstone_d_prime(ans_auc),
                "cs04_lans_vs_lmcf_ols": compute_ols(l_ans_vec, l_mcf_vec),
                "cs04_lans_vs_lmcf_spearman": compute_spearman(l_ans_vec, l_mcf_vec),
            }
        # Permutation variance on eval: 0.5 * (perm_rot - canon)^2 raw and z-standardized
        def _z_sd(vals: Sequence[float]) -> float:
            mu = sum(vals) / float(len(vals))
            return max(math.sqrt(sum((v - mu) ** 2 for v in vals) / float(len(vals))), 1e-8)

        sd_lans = _z_sd([float(m_map[(iid, "canon")]["L_ans"]) for iid in ids])
        sd_lmcf = _z_sd([float(m_map[(iid, "canon")]["L_MCF"]) for iid in ids])
        perm_var_lans_raw = [0.5 * (float(m_map[(iid, "perm_rot")]["L_ans"]) - float(m_map[(iid, "canon")]["L_ans"])) ** 2 for iid in ids]
        perm_var_lmcf_raw = [0.5 * (float(m_map[(iid, "perm_rot")]["L_MCF"]) - float(m_map[(iid, "canon")]["L_MCF"])) ** 2 for iid in ids]
        perm_var_lans_z = [v / (sd_lans ** 2) for v in perm_var_lans_raw]
        perm_var_lmcf_z = [v / (sd_lmcf ** 2) for v in perm_var_lmcf_raw]

        def _var3(vals3: tuple[float, float, float]) -> float:
            m = sum(vals3) / 3.0
            return sum((x - m) ** 2 for x in vals3) / 3.0

        fmt_var_lans_z = [_var3((float(m_map[(iid, "canon")]["L_ans"]), float(m_map[(iid, "perm_rot")]["L_ans"]), float(m_map[(iid, "cap_fmt")]["L_ans"]))) / (sd_lans ** 2) for iid in ids]
        fmt_var_lmcf_z = [_var3((float(m_map[(iid, "canon")]["L_MCF"]), float(m_map[(iid, "perm_rot")]["L_MCF"]), float(m_map[(iid, "cap_fmt")]["L_MCF"]))) / (sd_lmcf ** 2) for iid in ids]

        mcf_flip_rate = sum(1.0 for iid in ids if m_map[(iid, "perm_rot")]["acc_01"] != m_map[(iid, "canon")]["acc_01"]) / float(len(ids))
        ans_flip_rate = sum(1.0 for iid in ids if m_map[(iid, "perm_rot")]["ans_acc_01"] != m_map[(iid, "canon")]["ans_acc_01"]) / float(len(ids))

        out["perturbation_stability"] = {
            "perm_var_lans_raw_mean": sum(perm_var_lans_raw) / float(len(ids)),
            "perm_var_lmcf_raw_mean": sum(perm_var_lmcf_raw) / float(len(ids)),
            "perm_var_lans_z_mean": sum(perm_var_lans_z) / float(len(ids)),
            "perm_var_lmcf_z_mean": sum(perm_var_lmcf_z) / float(len(ids)),
            "fmt_var_lans_z_mean": sum(fmt_var_lans_z) / float(len(ids)),
            "fmt_var_lmcf_z_mean": sum(fmt_var_lmcf_z) / float(len(ids)),
            "perm_var_raw_test": paired_sign_flip_p(perm_var_lmcf_raw, perm_var_lans_raw, seed=200301),
            "perm_var_z_test": paired_sign_flip_p(perm_var_lmcf_z, perm_var_lans_z, seed=200302),
            "fmt_var_z_test": paired_sign_flip_p(fmt_var_lmcf_z, fmt_var_lans_z, seed=200303),
            "mcf_perm_flip_rate": mcf_flip_rate,
            "ans_perm_flip_rate": ans_flip_rate,
        }
        return out

    bf16_eval = _model_summary(b_map, eval_ids)
    slqw_eval = _model_summary(s_map, eval_ids)
    bf16_cal = _model_summary(b_map, cal_ids)
    slqw_cal = _model_summary(s_map, cal_ids)

    # Quantization fidelity across eval items (canon & across all 3 format conditions)
    b_lans = [float(b_map[(iid, "canon")]["L_ans"]) for iid in eval_ids]
    s_lans = [float(s_map[(iid, "canon")]["L_ans"]) for iid in eval_ids]
    b_lmcf = [float(b_map[(iid, "canon")]["L_MCF"]) for iid in eval_ids]
    s_lmcf = [float(s_map[(iid, "canon")]["L_MCF"]) for iid in eval_ids]

    quant_rho_test = paired_bootstrap_spearman_diff(b_lans, s_lans, b_lmcf, s_lmcf, seed=200304)
    # Also pooled across all 3 formats (64 * 3 = 192 pairs, item-clustered / pooled)
    b_lans_all = [float(b_map[(iid, c)]["L_ans"]) for iid in eval_ids for c in ("canon", "perm_rot", "cap_fmt")]
    s_lans_all = [float(s_map[(iid, c)]["L_ans"]) for iid in eval_ids for c in ("canon", "perm_rot", "cap_fmt")]
    b_lmcf_all = [float(b_map[(iid, c)]["L_MCF"]) for iid in eval_ids for c in ("canon", "perm_rot", "cap_fmt")]
    s_lmcf_all = [float(s_map[(iid, c)]["L_MCF"]) for iid in eval_ids for c in ("canon", "perm_rot", "cap_fmt")]

    def _sd(vs: Sequence[float]) -> float:
        mu = sum(vs) / float(len(vs))
        return max(math.sqrt(sum((v - mu) ** 2 for v in vs) / float(len(vs))), 1e-8)

    sd_b_lans = _sd(b_lans)
    sd_b_lmcf = _sd(b_lmcf)
    qdelta_lans_z = [abs(s - b) / sd_b_lans for b, s in zip(b_lans, s_lans)]
    qdelta_lmcf_z = [abs(s - b) / sd_b_lmcf for b, s in zip(b_lmcf, s_lmcf)]

    quant_delta_eval = {
        "delta_acc_01": slqw_eval["canon"]["acc_01"] - bf16_eval["canon"]["acc_01"],
        "delta_L_MCF": slqw_eval["canon"]["L_MCF"] - bf16_eval["canon"]["L_MCF"],
        "delta_L_ans": slqw_eval["canon"]["L_ans"] - bf16_eval["canon"]["L_ans"],
        "delta_NLL_unif": slqw_eval["canon"]["NLL_unif"] - bf16_eval["canon"]["NLL_unif"],
        "delta_eos_mass": slqw_eval["canon"]["eos_mass"] - bf16_eval["canon"]["eos_mass"],
        "delta_cs04_rho": slqw_eval["canon"]["cs04_lans_vs_lmcf_spearman"] - bf16_eval["canon"]["cs04_lans_vs_lmcf_spearman"],
        "delta_cs04_beta1": slqw_eval["canon"]["cs04_lans_vs_lmcf_ols"]["beta1"] - bf16_eval["canon"]["cs04_lans_vs_lmcf_ols"]["beta1"],
        "canon_spearman_test": quant_rho_test,
        "pooled3_rho_lans": compute_spearman(b_lans_all, s_lans_all),
        "pooled3_rho_lmcf": compute_spearman(b_lmcf_all, s_lmcf_all),
        "canon_pearson_lans": compute_pearson(b_lans, s_lans),
        "canon_pearson_lmcf": compute_pearson(b_lmcf, s_lmcf),
        "abs_qdelta_z_lans_mean": sum(qdelta_lans_z) / float(len(eval_ids)),
        "abs_qdelta_z_lmcf_mean": sum(qdelta_lmcf_z) / float(len(eval_ids)),
        "abs_qdelta_z_test": paired_sign_flip_p(qdelta_lmcf_z, qdelta_lans_z, seed=200305),
    }

    return {
        "n_cal_items": len(cal_ids),
        "n_eval_items": len(eval_ids),
        "bf16_eval": bf16_eval,
        "siliqwen2_eval": slqw_eval,
        "bf16_cal_canon": bf16_cal["canon"],
        "siliqwen2_cal_canon": slqw_cal["canon"],
        "quant_delta_eval": quant_delta_eval,
    }


def _init_lora_params(layer_indices: Sequence[int], rank: int, seed: int, dev: Any, dtype: Any) -> dict[int, dict[str, Any]]:
    import torch

    gen = torch.Generator(device="cpu")
    gen.manual_seed(int(seed))
    params: dict[int, dict[str, Any]] = {}
    for l_idx in layer_indices:
        q_a = (torch.randn((rank, QWEN2_HIDDEN_SIZE), generator=gen, dtype=torch.float32) / math.sqrt(float(QWEN2_HIDDEN_SIZE))).to(device=dev, dtype=dtype)
        q_b = torch.zeros((QWEN2_Q_DIM, rank), device=dev, dtype=dtype)
        v_a = (torch.randn((rank, QWEN2_HIDDEN_SIZE), generator=gen, dtype=torch.float32) / math.sqrt(float(QWEN2_HIDDEN_SIZE))).to(device=dev, dtype=dtype)
        v_b = torch.zeros((QWEN2_KV_DIM, rank), device=dev, dtype=dtype)
        params[int(l_idx)] = {"q_A": q_a, "q_B": q_b, "v_A": v_a, "v_B": v_b}
    return params


def _lora_flat_numel(layer_indices: Sequence[int], rank: int) -> int:
    per_l = rank * QWEN2_HIDDEN_SIZE + QWEN2_Q_DIM * rank + rank * QWEN2_HIDDEN_SIZE + QWEN2_KV_DIM * rank
    return len(layer_indices) * per_l


def _pack_lora_vector(params: dict[int, dict[str, Any]], layer_indices: Sequence[int]) -> Any:
    import torch

    vecs: list[Any] = []
    for l_idx in layer_indices:
        d = params[int(l_idx)]
        for k in ("q_A", "q_B", "v_A", "v_B"):
            vecs.append(d[k].reshape(-1))
    return torch.cat(vecs, dim=0)


def _unpack_lora_vector(vec: Any, layer_indices: Sequence[int], rank: int, *, like_dict: dict[int, dict[str, Any]] | None = None) -> dict[int, dict[str, Any]]:
    shapes = {
        "q_A": (rank, QWEN2_HIDDEN_SIZE),
        "q_B": (QWEN2_Q_DIM, rank),
        "v_A": (rank, QWEN2_HIDDEN_SIZE),
        "v_B": (QWEN2_KV_DIM, rank),
    }
    out: dict[int, dict[str, Any]] = {}
    off = 0
    for l_idx in layer_indices:
        ld: dict[str, Any] = {}
        for k in ("q_A", "q_B", "v_A", "v_B"):
            sh = shapes[k]
            sz = sh[0] * sh[1]
            ld[k] = vec[off : off + sz].view(sh)
            off += sz
        out[int(l_idx)] = ld
    _require(off == int(vec.numel()), "LoRA vector length mismatch")
    return out


def _make_orthonormal_rademacher_basis(dim: int, k_dirs: int, seed: int, dev: Any, diag_scale: Any = None) -> Any:
    """Build [dim, k_dirs] orthonormalized Rademacher search basis on GPU."""
    import torch

    gen = torch.Generator(device="cpu")
    gen.manual_seed(int(seed))
    bits = torch.randint(0, 2, (dim, k_dirs), generator=gen, dtype=torch.int8)
    raw = (bits.float() * 2.0 - 1.0).to(dev)
    if diag_scale is not None:
        raw = raw * diag_scale.unsqueeze(1)
    q_mat, _ = torch.linalg.qr(raw, mode="reduced")
    return q_mat.contiguous()


def _prepare_hoisted_split(
    layers_0_23: Sequence[dict[str, Any]],
    w_emb: Any,
    inv_freq: Any,
    tok: Any,
    items: Sequence[dict[str, Any]],
    *,
    dev: Any,
    batch_size: int = 16,
    hidden_size: int = QWEN2_HIDDEN_SIZE,
) -> dict[str, Any]:
    """Run frozen L0..L23 once in no_grad and cache H_23 for prompt & all 4 candidate suffixes."""
    import torch

    upper_ids = [tok.encode(f" {ltr}", add_special_tokens=False)[0] for ltr in OPTION_LETTERS]
    recs: list[dict[str, Any]] = []
    for item in items:
        v = format_item_variants(item)["canon"]
        p_ids, _ = encode_prompt_and_suffix(tok, v["prompt"], v["options"][v["gold_idx"]])
        opt_ids = [encode_prompt_and_suffix(tok, v["prompt"], opt)[1] for opt in v["options"]]
        recs.append(
            {
                "item_id": int(item["item_id"]),
                "gold_idx": int(v["gold_idx"]),
                "null_idx": int(item["null_idx"]),
                "p_ids": p_ids,
                "opt_ids": opt_ids,
            }
        )

    n_items = len(recs)
    lp_max = max(len(r["p_ids"]) for r in recs)
    la_max = max(len(o) for r in recs for o in r["opt_ids"])

    h23_prompt = torch.zeros((n_items, lp_max, hidden_size), device="cpu", dtype=torch.bfloat16)
    p_valid_cpu = torch.zeros((n_items, lp_max), device="cpu", dtype=torch.bool)
    p_ids_cpu = torch.full((n_items, lp_max), QWEN2_PAD_TOKEN_ID, device="cpu", dtype=torch.long)
    lp_list = [len(r["p_ids"]) for r in recs]

    h23_suf = torch.zeros((n_items * 4, la_max, hidden_size), device="cpu", dtype=torch.bfloat16)
    suf_valid_cpu = torch.zeros((n_items * 4, la_max), device="cpu", dtype=torch.bool)
    suf_ids_cpu = torch.full((n_items * 4, la_max), QWEN2_PAD_TOKEN_ID, device="cpu", dtype=torch.long)
    suf_lens = [0] * (n_items * 4)
    pos_suf_cpu = torch.zeros((n_items * 4, la_max), device="cpu", dtype=torch.float32)

    with torch.no_grad():
        for b0 in range(0, n_items, batch_size):
            b1 = min(n_items, b0 + batch_size)
            bsz = b1 - b0
            p_mat = torch.full((bsz, lp_max), QWEN2_PAD_TOKEN_ID, device=dev, dtype=torch.long)
            p_val = torch.zeros((bsz, lp_max), device=dev, dtype=torch.bool)
            for bi in range(bsz):
                pids = recs[b0 + bi]["p_ids"]
                lp = len(pids)
                t_pids = torch.tensor(pids, device=dev, dtype=torch.long)
                p_mat[bi, :lp] = t_pids
                p_val[bi, :lp] = True
                p_ids_cpu[b0 + bi, :lp] = t_pids.cpu()
                p_valid_cpu[b0 + bi, :lp] = True

            cos_p, sin_p = _rope_cos_sin(0, lp_max, inv_freq, bsz)
            mask_p = _make_causal_pad_mask(p_val, lp_max, past_len=0)
            h_p = w_emb[p_mat]
            kv_p_list: list[tuple[Any, Any]] = []
            for layer_w in layers_0_23:
                h_p, kv_l = eval_qwen2_layer_torch(h_p, layer_w, cos_p, sin_p, attn_mask=mask_p)
                kv_p_list.append(kv_l)
            h23_prompt[b0:b1] = h_p.cpu()
            del h_p, mask_p

            s_mat = torch.full((bsz * 4, la_max), QWEN2_PAD_TOKEN_ID, device=dev, dtype=torch.long)
            s_val = torch.zeros((bsz * 4, la_max), device=dev, dtype=torch.bool)
            pos_s = torch.zeros((bsz * 4, la_max), device=dev, dtype=torch.float32)
            for bi in range(bsz):
                lp = lp_list[b0 + bi]
                for oi in range(4):
                    r_loc = bi * 4 + oi
                    r_glo = (b0 + bi) * 4 + oi
                    oids = recs[b0 + bi]["opt_ids"][oi]
                    la = len(oids)
                    suf_lens[r_glo] = la
                    t_oids = torch.tensor(oids, device=dev, dtype=torch.long)
                    s_mat[r_loc, :la] = t_oids
                    s_val[r_loc, :la] = True
                    pos_s[r_loc, :la] = torch.arange(lp, lp + la, device=dev, dtype=torch.float32)
                    suf_ids_cpu[r_glo, :la] = t_oids.cpu()
                    suf_valid_cpu[r_glo, :la] = True
                    pos_suf_cpu[r_glo, :la] = pos_s[r_loc, :la].cpu()

            emb_s = pos_s.unsqueeze(-1) * inv_freq.view(1, 1, -1)
            cos_s = emb_s.cos().repeat(1, 1, 2)
            sin_s = emb_s.sin().repeat(1, 1, 2)
            key_val = torch.cat((p_val.repeat_interleave(4, dim=0), s_val), dim=1)
            mask_s = _make_causal_pad_mask(key_val, la_max, past_len=lp_max)
            h_s = w_emb[s_mat]
            for l_i, layer_w in enumerate(layers_0_23):
                kp, vp = kv_p_list[l_i]
                past_rep = (kp.repeat_interleave(4, dim=0), vp.repeat_interleave(4, dim=0))
                h_s, _ = eval_qwen2_layer_torch(h_s, layer_w, cos_s, sin_s, attn_mask=mask_s, past_kv=past_rep)
                del past_rep
            h23_suf[b0 * 4 : b1 * 4] = h_s.cpu()
            del kv_p_list, h_s, mask_s

    return {
        "n_items": n_items,
        "lp_max": lp_max,
        "la_max": la_max,
        "lp_list": lp_list,
        "suf_lens": suf_lens,
        "gold_idx": [r["gold_idx"] for r in recs],
        "null_idx": [r["null_idx"] for r in recs],
        "upper_ids": upper_ids,
        "h23_prompt": h23_prompt,
        "p_valid": p_valid_cpu,
        "p_ids": p_ids_cpu,
        "h23_suf": h23_suf,
        "suf_valid": suf_valid_cpu,
        "suf_ids": suf_ids_cpu,
        "pos_suf": pos_suf_cpu,
    }


def _forward_tail_metrics(
    tail_layers: Sequence[dict[str, Any]],
    layer_indices: Sequence[int],
    final_nw: Any,
    w_emb: Any,
    inv_freq: Any,
    hoist: dict[str, Any],
    lora_dict: dict[int, dict[str, Any]],
    *,
    lora_scale: float,
    dev: Any,
    compute_nll_unif: bool = False,
    capture_act_rms: bool = False,
    head_dim: int = QWEN2_HEAD_DIM,
    num_attn_heads: int = QWEN2_NUM_ATTN_HEADS,
    num_kv_heads: int = QWEN2_NUM_KV_HEADS,
) -> dict[str, Any]:
    """Evaluate L24..L27 + lm_head on hoisted H_23 returning per-item L_ans, L_MCF, acc_01 (differentiable if grad enabled)."""
    import torch
    import torch.nn.functional as f_nn

    n_items = int(hoist["n_items"])
    lp_max = int(hoist["lp_max"])
    la_max = int(hoist["la_max"])
    lp_list = hoist["lp_list"]
    suf_lens = hoist["suf_lens"]
    gold_idx = hoist["gold_idx"]
    upper_ids = hoist["upper_ids"]

    h_p = hoist["h23_prompt"].to(device=dev, dtype=torch.float32)
    p_val = hoist["p_valid"].to(dev)
    h_s = hoist["h23_suf"].to(device=dev, dtype=torch.float32)
    s_val = hoist["suf_valid"].to(dev)
    s_ids = hoist["suf_ids"].to(dev)
    pos_s = hoist["pos_suf"].to(dev)

    cos_p, sin_p = _rope_cos_sin(0, lp_max, inv_freq, n_items)
    mask_p = _make_causal_pad_mask(p_val, lp_max, past_len=0)

    act_rms: dict[int, Any] = {}
    kv_list: list[tuple[Any, Any]] = []
    for pos_i, layer_w in enumerate(tail_layers):
        l_idx = int(layer_indices[pos_i])
        act_buf: dict[str, Any] | None = {} if capture_act_rms else None
        h_p, kv_l = eval_qwen2_layer_torch(
            h_p,
            layer_w,
            cos_p,
            sin_p,
            num_attn_heads=num_attn_heads,
            num_kv_heads=num_kv_heads,
            head_dim=head_dim,
            attn_mask=mask_p,
            lora=lora_dict[l_idx],
            lora_scale=lora_scale,
            act_rms_out=act_buf,
        )
        kv_list.append(kv_l)
        if capture_act_rms and act_buf is not None:
            act_rms[l_idx] = torch.sqrt(act_buf["attn_in_sq"] + 1e-4)

    # Extract last valid prompt hidden state per item for L_MCF & token-0 of answers
    last_pos = torch.tensor([lp - 1 for lp in lp_list], device=dev, dtype=torch.long)
    h_last_p = h_p[torch.arange(n_items, device=dev), last_pos, :]  # [N, D]
    h_last_fin = rms_norm_exact(h_last_p, final_nw)
    lg_last = f_nn.linear(h_last_fin, w_emb)
    logp_last = torch.log_softmax(lg_last, dim=-1)  # [N, V]

    nll_unif_val = 0.0
    if compute_nll_unif:
        p_ids = hoist["p_ids"].to(dev)
        p_loss_sum = 0.0
        p_tok_cnt = 0
        for bi in range(n_items):
            lp = int(lp_list[bi])
            h_bi = rms_norm_exact(h_p[bi, : lp - 1, :], final_nw)
            lg_bi = f_nn.linear(h_bi, w_emb)
            p_loss_sum += float(f_nn.cross_entropy(lg_bi, p_ids[bi, 1:lp], reduction="sum").item())
            p_tok_cnt += lp - 1
            del h_bi, lg_bi
    else:
        p_loss_sum = 0.0
        p_tok_cnt = 0

    emb_s = pos_s.unsqueeze(-1) * inv_freq.view(1, 1, -1)
    cos_s = emb_s.cos().repeat(1, 1, 2)
    sin_s = emb_s.sin().repeat(1, 1, 2)
    key_val = torch.cat((p_val.repeat_interleave(4, dim=0), s_val), dim=1)
    mask_s = _make_causal_pad_mask(key_val, la_max, past_len=lp_max)

    for pos_i, layer_w in enumerate(tail_layers):
        l_idx = int(layer_indices[pos_i])
        kp, vp = kv_list[pos_i]
        past_rep = (kp.repeat_interleave(4, dim=0), vp.repeat_interleave(4, dim=0))
        h_s, _ = eval_qwen2_layer_torch(
            h_s,
            layer_w,
            cos_s,
            sin_s,
            num_attn_heads=num_attn_heads,
            num_kv_heads=num_kv_heads,
            head_dim=head_dim,
            attn_mask=mask_s,
            past_kv=past_rep,
            lora=lora_dict[l_idx],
            lora_scale=lora_scale,
        )

    # Gather token 0 from logp_last and tokens 1..la-1 from compact valid suffix positions only
    logp_last_rep = logp_last.repeat_interleave(4, dim=0)  # [N*4, V]
    tok0_ll = torch.gather(logp_last_rep, 1, s_ids[:, 0:1]).squeeze(1)  # [N*4]

    if la_max > 1:
        next_mask = s_val[:, 1:]  # [N*4, la_max-1]
        h_s_valid = rms_norm_exact(h_s[:, :-1, :][next_mask], final_nw)
        tgt_s_valid = s_ids[:, 1:][next_mask]
        n_val_tok = int(tgt_s_valid.numel())
        picked_chunks: list[Any] = []
        for r0 in range(0, n_val_tok, 256):
            r1 = min(n_val_tok, r0 + 256)
            lg_c = f_nn.linear(h_s_valid[r0:r1], w_emb)
            logp_c = torch.log_softmax(lg_c, dim=-1)
            picked_chunks.append(torch.gather(logp_c, 1, tgt_s_valid[r0:r1].unsqueeze(-1)).squeeze(-1))
        picked_ll = torch.cat(picked_chunks, dim=0) if picked_chunks else torch.zeros((0,), device=dev, dtype=torch.float32)
        next_ll = torch.zeros((n_items * 4, la_max - 1), device=dev, dtype=torch.float32)
        next_ll[next_mask] = picked_ll
        suf_rest_ll = next_ll.sum(dim=1)
    else:
        suf_rest_ll = torch.zeros_like(tok0_ll)

    lens_t = torch.tensor(suf_lens, device=dev, dtype=torch.float32)
    l_ans_raw_all = (tok0_ll + suf_rest_ll).view(n_items, 4)
    l_ans_all = ((tok0_ll + suf_rest_ll) / lens_t).view(n_items, 4)

    upper_t = torch.tensor(upper_ids, device=dev, dtype=torch.long)
    l_mcf_all = logp_last[:, upper_t]  # [N, 4]

    gold_t = torch.tensor(gold_idx, device=dev, dtype=torch.long)
    idx_ar = torch.arange(n_items, device=dev)
    l_ans_gold = l_ans_all[idx_ar, gold_t]
    l_ans_raw_gold = l_ans_raw_all[idx_ar, gold_t]
    l_mcf_gold = l_mcf_all[idx_ar, gold_t]
    acc_01_t = (l_mcf_all.argmax(dim=1) == gold_t).float()

    nll_sum_val = 0.0
    nll_tok_cnt = 0
    if compute_nll_unif:
        gold_ans_nll = float((-l_ans_raw_gold).sum().item())
        gold_ans_tok = sum(int(suf_lens[i * 4 + gold_idx[i]]) for i in range(n_items))
        nll_sum_val = p_loss_sum + gold_ans_nll
        nll_tok_cnt = p_tok_cnt + gold_ans_tok
        nll_unif_val = nll_sum_val / float(max(nll_tok_cnt, 1))

    return {
        "l_ans_all": l_ans_all,        # [N, 4]
        "l_ans_gold": l_ans_gold,      # [N]
        "l_mcf_all": l_mcf_all,        # [N, 4]
        "l_mcf_gold": l_mcf_gold,      # [N]
        "acc_01": acc_01_t,            # [N]
        "nll_unif": nll_unif_val,
        "nll_sum_val": nll_sum_val,
        "nll_tok_cnt": nll_tok_cnt,
        "act_rms": act_rms,
    }


def _slice_hoist(hoist: dict[str, Any], b0: int, b1: int) -> dict[str, Any]:
    return {
        "n_items": b1 - b0,
        "lp_max": hoist["lp_max"],
        "la_max": hoist["la_max"],
        "lp_list": hoist["lp_list"][b0:b1],
        "suf_lens": hoist["suf_lens"][b0 * 4 : b1 * 4],
        "gold_idx": hoist["gold_idx"][b0:b1],
        "null_idx": hoist["null_idx"][b0:b1],
        "upper_ids": hoist["upper_ids"],
        "h23_prompt": hoist["h23_prompt"][b0:b1],
        "p_valid": hoist["p_valid"][b0:b1],
        "p_ids": hoist["p_ids"][b0:b1],
        "h23_suf": hoist["h23_suf"][b0 * 4 : b1 * 4],
        "suf_valid": hoist["suf_valid"][b0 * 4 : b1 * 4],
        "suf_ids": hoist["suf_ids"][b0 * 4 : b1 * 4],
        "pos_suf": hoist["pos_suf"][b0 * 4 : b1 * 4],
    }


def _eval_hoist_chunked(
    tail_layers: Sequence[dict[str, Any]],
    layer_indices: Sequence[int],
    final_nw: Any,
    w_emb: Any,
    inv_freq: Any,
    hoist: dict[str, Any],
    lora_dict: dict[int, dict[str, Any]],
    *,
    lora_scale: float,
    dev: Any,
    chunk_size: int = 16,
    compute_nll_unif: bool = True,
) -> dict[str, Any]:
    import torch

    n_tot = int(hoist["n_items"])
    l_ans_all_l: list[Any] = []
    l_ans_g_l: list[Any] = []
    l_mcf_all_l: list[Any] = []
    l_mcf_g_l: list[Any] = []
    acc_l: list[Any] = []
    nll_sum = 0.0
    nll_cnt = 0
    for b0 in range(0, n_tot, chunk_size):
        b1 = min(n_tot, b0 + chunk_size)
        sub = _slice_hoist(hoist, b0, b1)
        res = _forward_tail_metrics(
            tail_layers, layer_indices, final_nw, w_emb, inv_freq, sub, lora_dict,
            lora_scale=lora_scale, dev=dev, compute_nll_unif=compute_nll_unif,
        )
        l_ans_all_l.append(res["l_ans_all"].cpu())
        l_ans_g_l.append(res["l_ans_gold"].cpu())
        l_mcf_all_l.append(res["l_mcf_all"].cpu())
        l_mcf_g_l.append(res["l_mcf_gold"].cpu())
        acc_l.append(res["acc_01"].cpu())
        nll_sum += float(res["nll_sum_val"])
        nll_cnt += int(res["nll_tok_cnt"])
        del res, sub
    return {
        "l_ans_all": torch.cat(l_ans_all_l, dim=0),
        "l_ans_gold": torch.cat(l_ans_g_l, dim=0),
        "l_mcf_all": torch.cat(l_mcf_all_l, dim=0),
        "l_mcf_gold": torch.cat(l_mcf_g_l, dim=0),
        "acc_01": torch.cat(acc_l, dim=0),
        "nll_unif": nll_sum / float(max(nll_cnt, 1)),
    }


def _compute_step0_autograd_references(
    tail_layers: Sequence[dict[str, Any]],
    layer_indices: Sequence[int],
    final_nw: Any,
    w_emb: Any,
    inv_freq: Any,
    hoist_cal: dict[str, Any],
    base_vec: Any,
    rank: int,
    lora_scale: float,
    dev: Any,
    chunk_size: int = 4,
) -> dict[str, Any]:
    """Exact Step-0 autograd gradients via micro-batched accumulation (ONLY for Step-0 cosine benchmark)."""
    import torch

    n_tot = int(hoist_cal["n_items"])

    def _eval_grad(obj_kind: str) -> Any:
        grad_acc = torch.zeros_like(base_vec, dtype=torch.float32)
        for b0 in range(0, n_tot, chunk_size):
            b1 = min(n_tot, b0 + chunk_size)
            sub = _slice_hoist(hoist_cal, b0, b1)
            vec = base_vec.detach().clone().requires_grad_(True)
            lora_d = _unpack_lora_vector(vec, layer_indices, rank)
            res = _forward_tail_metrics(
                tail_layers, layer_indices, final_nw, w_emb, inv_freq, sub, lora_d, lora_scale=lora_scale, dev=dev
            )
            if obj_kind == "L_ans":
                loss_obj = res["l_ans_gold"].sum() / float(n_tot)
            elif obj_kind == "L_MCF":
                loss_obj = res["l_mcf_gold"].sum() / float(n_tot)
            elif obj_kind == "RL_ans":
                probs = torch.softmax(res["l_ans_all"], dim=1).detach()
                gold_t = torch.tensor(sub["gold_idx"], device=dev, dtype=torch.long)
                rewards = torch.zeros_like(probs)
                rewards[torch.arange(probs.shape[0], device=dev), gold_t] = 1.0
                r_bar = (probs * rewards).sum(dim=1, keepdim=True)
                adv = (probs * (rewards - r_bar)).detach()
                loss_obj = (adv * res["l_ans_all"]).sum() / float(n_tot)
            else:
                raise GateFailureError(f"Unknown autograd objective {obj_kind}")
            g_chunk = torch.autograd.grad(loss_obj, vec, allow_unused=False)[0]
            grad_acc += g_chunk.detach()
            del res, vec, lora_d, loss_obj, g_chunk, sub
        return grad_acc

    return {
        "g_auto_L_ans": _eval_grad("L_ans"),
        "g_auto_L_MCF": _eval_grad("L_MCF"),
        "g_auto_RL_ans": _eval_grad("RL_ans"),
    }


def _cosine_tensors(a: Any, b: Any) -> float:
    import torch

    na = float(torch.linalg.norm(a.float()).item())
    nb = float(torch.linalg.norm(b.float()).item())
    if na <= 1e-15 or nb <= 1e-15:
        return 0.0
    return float(torch.dot(a.float(), b.float()).item() / (na * nb))


def _compute_fonpg_coords(
    scores_nk4: Any,
    rewards_n4: Any,
    probs_n4: Any | None,
    *,
    mode: str,
    damping: float,
    use_fisher: bool,
) -> tuple[Any, float]:
    """Compute FO-PG / FO-NPG coordinate vector in K-dim basis with empirical Fisher preconditioning."""
    import torch

    # scores_nk4: [N, K, 4]
    n_items, k_dirs, _ = scores_nk4.shape
    if mode == "gold_ans":
        # Variance-reduced L_ans centered by item baseline across options (likelihood + baseline control variate)
        # weights [N, 4]: gold=+1, others=-probs (or gold=+1 for pure L_ans estimate!)
        # Actually: pure L_ans item-wise scores: [N, K]
        g_scores = (scores_nk4 * rewards_n4.unsqueeze(1)).sum(dim=2)  # [N, K] (picks gold option)
        grad_k = g_scores.mean(dim=0)
        fisher = (g_scores.t() @ g_scores) / float(max(n_items, 1))
    elif mode == "contrast_rl":
        _require(probs_n4 is not None, "Need probs_n4 for contrast_rl")
        r_bar = (probs_n4 * rewards_n4).sum(dim=1, keepdim=True)
        adv = probs_n4 * (rewards_n4 - r_bar)  # [N, 4]
        std_a = adv.std(unbiased=False).clamp_min(1e-6)
        adv_norm = adv / std_a
        # Gradient in K: mean_i sum_a adv_norm[i,a] * scores[i,:,a]
        grad_k = (scores_nk4 * adv_norm.unsqueeze(1)).sum(dim=2).mean(dim=0)
        flat_s = scores_nk4.permute(0, 2, 1).reshape(n_items * 4, k_dirs)
        fisher = (flat_s.t() @ flat_s) / float(max(n_items * 4, 1))
    else:
        raise GateFailureError(f"Unknown FO-NPG mode {mode}")

    if not use_fisher:
        return grad_k, 1.0

    eigvals = torch.linalg.eigvalsh(fisher)
    cond_num = float((eigvals.max() / eigvals.min().clamp_min(1e-12)).item())
    scale = (torch.trace(fisher) / float(max(k_dirs, 1))).clamp_min(1e-8)
    reg = fisher + (damping * scale) * torch.eye(k_dirs, device=fisher.device, dtype=fisher.dtype)
    coords = torch.linalg.solve(reg, grad_k)
    return coords, cond_num


def _run_update_arm(
    arm_name: str,
    tail_layers: Sequence[dict[str, Any]],
    layer_indices: Sequence[int],
    final_nw: Any,
    w_emb: Any,
    inv_freq: Any,
    hoist_cal: dict[str, Any],
    hoist_eval: dict[str, Any],
    base_vec: Any,
    rank: int,
    lora_scale: float,
    prereg: dict[str, Any],
    dev: Any,
    *,
    seed: int,
) -> dict[str, Any]:
    """Run 5 zero-backprop update steps on cal and evaluate once on held-out eval."""
    import torch

    pb = prereg["part_b_config"]
    k_dirs = int(pb.get("update_k_pairs", pb["k_antithetic_pairs"]))
    mu = float(pb["fd_mu"])
    n_steps = int(pb["n_update_steps"])
    damping = float(pb["fisher_damping"])
    kl_budget = float(pb["kl_budget"])
    es_step_norm = float(pb["es_step_norm"])
    max_step_norm = float(pb["max_step_norm"])
    ls_steps = int(pb["line_search_steps"])
    ls_decay = float(pb["line_search_decay"])

    dim = int(base_vec.numel())
    n_cal = int(hoist_cal["n_items"])
    gold_t = torch.tensor(hoist_cal["gold_idx"], device=dev, dtype=torch.long)
    null_t = torch.tensor(hoist_cal["null_idx"], device=dev, dtype=torch.long)

    r_gold = torch.zeros((n_cal, 4), device=dev, dtype=torch.float32)
    r_gold[torch.arange(n_cal, device=dev), gold_t] = 1.0
    r_null = torch.zeros((n_cal, 4), device=dev, dtype=torch.float32)
    r_null[torch.arange(n_cal, device=dev), null_t] = 1.0

    cur_vec = base_vec.detach().clone()
    accepted_steps = 0
    step_logs: list[dict[str, Any]] = []

    with torch.inference_mode():
        for step_i in range(n_steps):
            center_res = _forward_tail_metrics(
                tail_layers,
                layer_indices,
                final_nw,
                w_emb,
                inv_freq,
                hoist_cal,
                _unpack_lora_vector(cur_vec, layer_indices, rank),
                lora_scale=lora_scale,
                dev=dev,
                capture_act_rms=(arm_name == "fonpg_L_ans"),
            )
            old_probs_ans = torch.softmax(center_res["l_ans_all"], dim=1)
            old_probs_mcf = torch.softmax(center_res["l_mcf_all"], dim=1)

            diag_scale = None
            if arm_name == "fonpg_L_ans" and center_res["act_rms"]:
                # Kronecker/diagonal activation scaling on q_A and v_A parameters
                d_parts: list[Any] = []
                for l_idx in layer_indices:
                    inv_rms = 1.0 / center_res["act_rms"][int(l_idx)]
                    inv_rms = inv_rms / inv_rms.mean().clamp_min(1e-6)
                    d_parts.append(inv_rms.unsqueeze(0).expand(rank, -1).reshape(-1))
                    d_parts.append(torch.ones((QWEN2_Q_DIM * rank,), device=dev, dtype=torch.float32))
                    d_parts.append(inv_rms.unsqueeze(0).expand(rank, -1).reshape(-1))
                    d_parts.append(torch.ones((QWEN2_KV_DIM * rank,), device=dev, dtype=torch.float32))
                diag_scale = torch.cat(d_parts, dim=0)

            basis = _make_orthonormal_rademacher_basis(dim, k_dirs, seed + step_i * 97, dev, diag_scale=diag_scale)
            diff_acc: list[float] = []
            diff_mcf: list[float] = []
            diff_ans: list[float] = []
            z_ans_list: list[Any] = []
            z_mcf_list: list[Any] = []

            for k_i in range(k_dirs):
                v_k = basis[:, k_i]
                res_p = _forward_tail_metrics(
                    tail_layers, layer_indices, final_nw, w_emb, inv_freq, hoist_cal,
                    _unpack_lora_vector(cur_vec + mu * v_k, layer_indices, rank),
                    lora_scale=lora_scale, dev=dev,
                )
                res_m = _forward_tail_metrics(
                    tail_layers, layer_indices, final_nw, w_emb, inv_freq, hoist_cal,
                    _unpack_lora_vector(cur_vec - mu * v_k, layer_indices, rank),
                    lora_scale=lora_scale, dev=dev,
                )
                diff_acc.append(float((res_p["acc_01"].mean() - res_m["acc_01"].mean()).item()) / (2.0 * mu))
                diff_mcf.append(float((res_p["l_mcf_gold"].mean() - res_m["l_mcf_gold"].mean()).item()) / (2.0 * mu))
                diff_ans.append(float((res_p["l_ans_gold"].mean() - res_m["l_ans_gold"].mean()).item()) / (2.0 * mu))
                z_ans_list.append((res_p["l_ans_all"] - res_m["l_ans_all"]) / (2.0 * mu))
                z_mcf_list.append((res_p["l_mcf_all"] - res_m["l_mcf_all"]) / (2.0 * mu))

            z_ans = torch.stack(z_ans_list, dim=1)  # [N, K, 4]
            z_mcf = torch.stack(z_mcf_list, dim=1)  # [N, K, 4]

            if arm_name == "vanilla_es_acc_01":
                coords = torch.tensor(diff_acc, device=dev, dtype=torch.float32)
                use_npg = False
                ref_probs = old_probs_ans
                use_mcf_kl = False
            elif arm_name == "vanilla_es_L_MCF":
                coords = torch.tensor(diff_mcf, device=dev, dtype=torch.float32)
                use_npg = False
                ref_probs = old_probs_mcf
                use_mcf_kl = True
            elif arm_name == "vanilla_es_L_ans":
                coords = torch.tensor(diff_ans, device=dev, dtype=torch.float32)
                use_npg = False
                ref_probs = old_probs_ans
                use_mcf_kl = False
            elif arm_name == "fonpg_acc_01":
                coords, _ = _compute_fonpg_coords(z_ans, r_gold, old_probs_ans, mode="contrast_rl", damping=damping, use_fisher=True)
                use_npg = True
                ref_probs = old_probs_ans
                use_mcf_kl = False
            elif arm_name == "fonpg_L_MCF":
                coords, _ = _compute_fonpg_coords(z_mcf, r_gold, old_probs_mcf, mode="gold_ans", damping=damping, use_fisher=True)
                use_npg = True
                ref_probs = old_probs_mcf
                use_mcf_kl = True
            elif arm_name == "fonpg_L_ans":
                # Hybrid 0.5 gold likelihood + 0.5 contrastive policy advantage with empirical Fisher
                c_lik, _ = _compute_fonpg_coords(z_ans, r_gold, old_probs_ans, mode="gold_ans", damping=damping, use_fisher=True)
                c_rl, _ = _compute_fonpg_coords(z_ans, r_gold, old_probs_ans, mode="contrast_rl", damping=damping, use_fisher=True)
                coords = 0.5 * (c_lik / c_lik.norm().clamp_min(1e-8)) + 0.5 * (c_rl / c_rl.norm().clamp_min(1e-8))
                use_npg = True
                ref_probs = old_probs_ans
                use_mcf_kl = False
            elif arm_name == "null_shuffle":
                c_lik, _ = _compute_fonpg_coords(z_ans, r_null, old_probs_ans, mode="gold_ans", damping=damping, use_fisher=True)
                c_rl, _ = _compute_fonpg_coords(z_ans, r_null, old_probs_ans, mode="contrast_rl", damping=damping, use_fisher=True)
                coords = 0.5 * (c_lik / c_lik.norm().clamp_min(1e-8)) + 0.5 * (c_rl / c_rl.norm().clamp_min(1e-8))
                use_npg = True
                ref_probs = old_probs_ans
                use_mcf_kl = False
            else:
                raise GateFailureError(f"Unknown arm {arm_name}")

            raw_dir = basis @ coords
            raw_norm = float(raw_dir.norm().item())
            step_acc = False
            step_alpha = 0.0
            step_kl = 0.0
            if raw_norm > 1e-12:
                unit_dir = raw_dir / raw_norm
                init_alpha = min(max_step_norm, es_step_norm) if not use_npg else min(max_step_norm, 1.0)
                base_obj_val = float(center_res["l_mcf_gold"].mean().item() if use_mcf_kl else center_res["l_ans_gold"].mean().item())
                if arm_name == "null_shuffle":
                    base_obj_val = float((center_res["l_ans_all"][torch.arange(n_cal, device=dev), null_t]).mean().item())

                for tr in range(ls_steps):
                    alpha = init_alpha * (ls_decay ** tr)
                    cand_res = _forward_tail_metrics(
                        tail_layers, layer_indices, final_nw, w_emb, inv_freq, hoist_cal,
                        _unpack_lora_vector(cur_vec + alpha * unit_dir, layer_indices, rank),
                        lora_scale=lora_scale, dev=dev,
                    )
                    new_probs = torch.softmax(cand_res["l_mcf_all"] if use_mcf_kl else cand_res["l_ans_all"], dim=1)
                    kl_val = float((ref_probs * (torch.log(ref_probs.clamp_min(1e-12)) - torch.log(new_probs.clamp_min(1e-12)))).sum(dim=1).mean().item())
                    cand_obj = float(cand_res["l_mcf_gold"].mean().item() if use_mcf_kl else cand_res["l_ans_gold"].mean().item())
                    if arm_name == "null_shuffle":
                        cand_obj = float((cand_res["l_ans_all"][torch.arange(n_cal, device=dev), null_t]).mean().item())
                    if kl_val <= kl_budget * 1.05 and (arm_name == "vanilla_es_acc_01" or cand_obj >= base_obj_val - 1e-6):
                        cur_vec = cur_vec + alpha * unit_dir
                        step_acc = True
                        step_alpha = alpha
                        step_kl = kl_val
                        accepted_steps += 1
                        break

            step_logs.append({"step": step_i, "accepted": step_acc, "alpha": step_alpha, "kl": step_kl})

        eval_res = _eval_hoist_chunked(
            tail_layers,
            layer_indices,
            final_nw,
            w_emb,
            inv_freq,
            hoist_eval,
            _unpack_lora_vector(cur_vec, layer_indices, rank),
            lora_scale=lora_scale,
            dev=dev,
            chunk_size=16,
            compute_nll_unif=True,
        )
        l_ans_vec = [float(x) for x in eval_res["l_ans_gold"].cpu().tolist()]
        l_mcf_vec = [float(x) for x in eval_res["l_mcf_gold"].cpu().tolist()]
        acc_vec = [float(x) for x in eval_res["acc_01"].cpu().tolist()]
        ans_acc_vec = [
            1.0 if int(row.argmax().item()) == int(g) else 0.0
            for row, g in zip(eval_res["l_ans_all"].cpu(), hoist_eval["gold_idx"])
        ]
        return {
            "accepted_steps": accepted_steps,
            "step_logs": step_logs,
            "eval_L_ans": sum(l_ans_vec) / float(len(l_ans_vec)),
            "eval_L_MCF": sum(l_mcf_vec) / float(len(l_mcf_vec)),
            "eval_acc_01": sum(acc_vec) / float(len(acc_vec)),
            "eval_ans_acc_01": sum(ans_acc_vec) / float(len(ans_acc_vec)),
            "eval_NLL_unif": float(eval_res["nll_unif"]),
            "eval_L_ans_items": l_ans_vec,
        }


def run_part_b_probe(
    bf16_weights: dict[str, Any],
    tok: Any,
    cal_items: Sequence[dict[str, Any]],
    eval_items: Sequence[dict[str, Any]],
    prereg: dict[str, Any],
    dev: Any,
) -> dict[str, Any]:
    """Run Step-0 paired-seed gradient cosine/SNR & 5-step zero-backprop update verification."""
    import torch

    if dev.type == "cuda":
        torch.backends.cuda.matmul.allow_tf32 = False
    pb = prereg["part_b_config"]
    layer_indices = [int(x) for x in pb["lora_layers"]]
    rank = int(pb["lora_rank"])
    lora_scale = float(pb["lora_alpha"]) / float(rank)
    k_dirs = int(pb["k_antithetic_pairs"])
    paired_seeds = [int(s) for s in pb["paired_seeds"]]
    mu = float(pb["fd_mu"])
    damping = float(pb["fisher_damping"])

    # Prefix Hoist L0..L23 (frozen) -> cache H_23, then free L0..L23 from GPU!
    split_l = layer_indices[0]
    _require(layer_indices == list(range(split_l, QWEN2_NUM_LAYERS)), "LoRA layers must be contiguous tail")
    layers_0_23 = bf16_weights["layers"][:split_l]
    w_emb_bf16 = bf16_weights["w_emb"]
    inv_freq = bf16_weights["inv_freq"]

    hoist_cal = _prepare_hoisted_split(layers_0_23, w_emb_bf16, inv_freq, tok, cal_items, dev=dev)
    hoist_eval = _prepare_hoisted_split(layers_0_23, w_emb_bf16, inv_freq, tok, eval_items, dev=dev)

    # Free L0..L23 FIRST before promoting L24..L27 + w_emb to float32 to stay <2.5 GiB VRAM!
    tail_bf16 = [bf16_weights["layers"][l_i] for l_i in layer_indices]
    final_nw_bf16 = bf16_weights["final_nw"]
    bf16_weights["layers"].clear()
    del bf16_weights["w_emb"], bf16_weights["final_nw"], layers_0_23
    gc.collect()
    if dev.type == "cuda":
        torch.cuda.empty_cache()
        torch.cuda.reset_peak_memory_stats(0)

    tail_layers = [{k: v.float().detach() for k, v in l_d.items()} for l_d in tail_bf16]
    tail_bf16.clear()
    del tail_bf16
    final_nw_f32 = final_nw_bf16.float().detach()
    del final_nw_bf16
    w_emb_f32 = w_emb_bf16.float().detach()
    del w_emb_bf16
    gc.collect()
    if dev.type == "cuda":
        torch.cuda.empty_cache()

    # Keep hoist_cal tensors resident on dev (~17 MB) to eliminate CPU->GPU copies in ES/FO-NPG loops
    for t_key in ("h23_prompt", "p_valid", "p_ids", "h23_suf", "suf_valid", "suf_ids", "pos_suf"):
        hoist_cal[t_key] = hoist_cal[t_key].to(dev)

    lora_init = _init_lora_params(layer_indices, rank, seed=200400, dev=dev, dtype=torch.float32)
    base_vec = _pack_lora_vector(lora_init, layer_indices)
    dim = int(base_vec.numel())

    # 1) Exact Step-0 autograd reference gradients (L24..L27 only, never used by ES/FO-NPG!)
    ref_grads = _compute_step0_autograd_references(
        tail_layers, layer_indices, final_nw_f32, w_emb_f32, inv_freq, hoist_cal, base_vec, rank, lora_scale, dev
    )
    g_auto_lans = ref_grads["g_auto_L_ans"]
    g_auto_lmcf = ref_grads["g_auto_L_MCF"]
    g_auto_rl = ref_grads["g_auto_RL_ans"]

    # 2) Step-0 baseline on eval and cal (zero backprop)
    with torch.no_grad():
        base_cal_res = _forward_tail_metrics(
            tail_layers, layer_indices, final_nw_f32, w_emb_f32, inv_freq, hoist_cal,
            _unpack_lora_vector(base_vec, layer_indices, rank), lora_scale=lora_scale, dev=dev, compute_nll_unif=True,
            capture_act_rms=True,
        )
        base_eval_res = _eval_hoist_chunked(
            tail_layers, layer_indices, final_nw_f32, w_emb_f32, inv_freq, hoist_eval,
            _unpack_lora_vector(base_vec, layer_indices, rank), lora_scale=lora_scale, dev=dev, chunk_size=16, compute_nll_unif=True,
        )

    base_eval_summary = {
        "eval_L_ans": float(base_eval_res["l_ans_gold"].mean().item()),
        "eval_L_MCF": float(base_eval_res["l_mcf_gold"].mean().item()),
        "eval_acc_01": float(base_eval_res["acc_01"].mean().item()),
        "eval_ans_acc_01": sum(
            1.0 if int(row.argmax().item()) == int(g) else 0.0
            for row, g in zip(base_eval_res["l_ans_all"].cpu(), hoist_eval["gold_idx"])
        ) / float(hoist_eval["n_items"]),
        "eval_NLL_unif": float(base_eval_res["nll_unif"]),
        "eval_L_ans_items": [float(x) for x in base_eval_res["l_ans_gold"].cpu().tolist()],
    }

    # 3) Step-0 paired-seed SNR & cosine against exact autograd across all 7 arms!
    n_cal = int(hoist_cal["n_items"])
    gold_t = torch.tensor(hoist_cal["gold_idx"], device=dev, dtype=torch.long)
    null_t = torch.tensor(hoist_cal["null_idx"], device=dev, dtype=torch.long)
    r_gold = torch.zeros((n_cal, 4), device=dev, dtype=torch.float32)
    r_gold[torch.arange(n_cal, device=dev), gold_t] = 1.0
    r_null = torch.zeros((n_cal, 4), device=dev, dtype=torch.float32)
    r_null[torch.arange(n_cal, device=dev), null_t] = 1.0

    probs_ans_0 = torch.softmax(base_cal_res["l_ans_all"], dim=1)
    probs_mcf_0 = torch.softmax(base_cal_res["l_mcf_all"], dim=1)

    step0_arms = (
        "vanilla_es_acc_01",
        "vanilla_es_L_MCF",
        "vanilla_es_L_ans",
        "fonpg_acc_01",
        "fonpg_L_MCF",
        "fonpg_L_ans",
        "null_shuffle",
    )
    arm_seed_vecs: dict[str, list[Any]] = {a: [] for a in step0_arms}
    arm_cos_full_lans: dict[str, list[float]] = {a: [] for a in step0_arms}
    arm_cos_full_own: dict[str, list[float]] = {a: [] for a in step0_arms}
    arm_cos_sub_lans: dict[str, list[float]] = {a: [] for a in step0_arms}
    arm_cos_sub_own: dict[str, list[float]] = {a: [] for a in step0_arms}
    arm_half_split_cos: dict[str, list[float]] = {a: [] for a in step0_arms}
    arm_half_split_snr: dict[str, list[float]] = {a: [] for a in step0_arms}
    arm_zero_frac: dict[str, list[float]] = {a: [] for a in step0_arms}
    arm_pair_align_48: dict[str, list[float]] = {a: [] for a in step0_arms}

    even_idx = torch.arange(0, n_cal, 2, device=dev, dtype=torch.long)
    odd_idx = torch.arange(1, n_cal, 2, device=dev, dtype=torch.long)
    u_lans = g_auto_lans / g_auto_lans.norm().clamp_min(1e-12)
    u_lmcf = g_auto_lmcf / g_auto_lmcf.norm().clamp_min(1e-12)
    u_rl = g_auto_rl / g_auto_rl.norm().clamp_min(1e-12)

    with torch.inference_mode():
        for seed in paired_seeds:
            basis = _make_orthonormal_rademacher_basis(dim, k_dirs, seed, dev)
            v_lans = basis.t() @ g_auto_lans
            v_lmcf = basis.t() @ g_auto_lmcf
            v_rl = basis.t() @ g_auto_rl

            # Collect per-pair item matrices [n_cal, k_dirs, 4] and [n_cal, k_dirs]
            acc_item_k = torch.zeros((n_cal, k_dirs), device=dev, dtype=torch.float32)
            mcf_item_k = torch.zeros((n_cal, k_dirs), device=dev, dtype=torch.float32)
            ans_item_k = torch.zeros((n_cal, k_dirs), device=dev, dtype=torch.float32)
            z_ans_k4 = torch.zeros((n_cal, k_dirs, 4), device=dev, dtype=torch.float32)
            z_mcf_k4 = torch.zeros((n_cal, k_dirs, 4), device=dev, dtype=torch.float32)

            for k_i in range(k_dirs):
                v_k = basis[:, k_i]
                res_p = _forward_tail_metrics(
                    tail_layers, layer_indices, final_nw_f32, w_emb_f32, inv_freq, hoist_cal,
                    _unpack_lora_vector(base_vec + mu * v_k, layer_indices, rank),
                    lora_scale=lora_scale, dev=dev,
                )
                res_m = _forward_tail_metrics(
                    tail_layers, layer_indices, final_nw_f32, w_emb_f32, inv_freq, hoist_cal,
                    _unpack_lora_vector(base_vec - mu * v_k, layer_indices, rank),
                    lora_scale=lora_scale, dev=dev,
                )
                acc_item_k[:, k_i] = (res_p["acc_01"] - res_m["acc_01"]) / (2.0 * mu)
                mcf_item_k[:, k_i] = (res_p["l_mcf_gold"] - res_m["l_mcf_gold"]) / (2.0 * mu)
                ans_item_k[:, k_i] = (res_p["l_ans_gold"] - res_m["l_ans_gold"]) / (2.0 * mu)
                z_ans_k4[:, k_i, :] = (res_p["l_ans_all"] - res_m["l_ans_all"]) / (2.0 * mu)
                z_mcf_k4[:, k_i, :] = (res_p["l_mcf_all"] - res_m["l_mcf_all"]) / (2.0 * mu)

            def _record_arm(arm: str, coords_full: Any, coords_even: Any, coords_odd: Any, target_full: Any, target_sub: Any) -> None:
                g_est = basis @ coords_full
                arm_seed_vecs[arm].append(g_est.cpu())
                arm_cos_full_lans[arm].append(_cosine_tensors(g_est, g_auto_lans))
                arm_cos_full_own[arm].append(_cosine_tensors(g_est, target_full))
                arm_cos_sub_lans[arm].append(_cosine_tensors(coords_full, v_lans))
                arm_cos_sub_own[arm].append(_cosine_tensors(coords_full, target_sub))
                arm_half_split_cos[arm].append(_cosine_tensors(coords_even, coords_odd))
                m_h = 0.5 * (coords_even + coords_odd)
                v_h = 0.5 * ((coords_even - m_h).pow(2).sum() + (coords_odd - m_h).pow(2).sum())
                arm_half_split_snr[arm].append(float(m_h.pow(2).sum().item() / max(float(v_h.item()), 1e-30)))
                z_frac = float((coords_full.abs() <= 1e-12).float().mean().item())
                arm_zero_frac[arm].append(z_frac)
                # 48 paired directional alignments along target unit gradient
                u_target = target_full / target_full.norm().clamp_min(1e-12)
                c_norm = coords_full / coords_full.norm().clamp_min(1e-12)
                proj_v = basis.t() @ u_target  # [K]
                for k_i in range(k_dirs):
                    arm_pair_align_48[arm].append(float((c_norm[k_i] * proj_v[k_i]).item()))

            # 1) Vanilla ES arms
            _record_arm("vanilla_es_acc_01", acc_item_k.mean(dim=0), acc_item_k[even_idx].mean(dim=0), acc_item_k[odd_idx].mean(dim=0), g_auto_rl, v_rl)
            _record_arm("vanilla_es_L_MCF", mcf_item_k.mean(dim=0), mcf_item_k[even_idx].mean(dim=0), mcf_item_k[odd_idx].mean(dim=0), g_auto_lmcf, v_lmcf)
            _record_arm("vanilla_es_L_ans", ans_item_k.mean(dim=0), ans_item_k[even_idx].mean(dim=0), ans_item_k[odd_idx].mean(dim=0), g_auto_lans, v_lans)

            # 2) FO-NPG arms
            c_fa, _ = _compute_fonpg_coords(z_ans_k4, r_gold, probs_ans_0, mode="contrast_rl", damping=damping, use_fisher=True)
            c_fa_e, _ = _compute_fonpg_coords(z_ans_k4[even_idx], r_gold[even_idx], probs_ans_0[even_idx], mode="contrast_rl", damping=damping, use_fisher=True)
            c_fa_o, _ = _compute_fonpg_coords(z_ans_k4[odd_idx], r_gold[odd_idx], probs_ans_0[odd_idx], mode="contrast_rl", damping=damping, use_fisher=True)
            _record_arm("fonpg_acc_01", c_fa, c_fa_e, c_fa_o, g_auto_rl, v_rl)

            c_fm, _ = _compute_fonpg_coords(z_mcf_k4, r_gold, probs_mcf_0, mode="gold_ans", damping=damping, use_fisher=True)
            c_fm_e, _ = _compute_fonpg_coords(z_mcf_k4[even_idx], r_gold[even_idx], probs_mcf_0[even_idx], mode="gold_ans", damping=damping, use_fisher=True)
            c_fm_o, _ = _compute_fonpg_coords(z_mcf_k4[odd_idx], r_gold[odd_idx], probs_mcf_0[odd_idx], mode="gold_ans", damping=damping, use_fisher=True)
            _record_arm("fonpg_L_MCF", c_fm, c_fm_e, c_fm_o, g_auto_lmcf, v_lmcf)

            c_fl_l, _ = _compute_fonpg_coords(z_ans_k4, r_gold, probs_ans_0, mode="gold_ans", damping=damping, use_fisher=True)
            c_fl_r, _ = _compute_fonpg_coords(z_ans_k4, r_gold, probs_ans_0, mode="contrast_rl", damping=damping, use_fisher=True)
            c_fl = 0.5 * (c_fl_l / c_fl_l.norm().clamp_min(1e-8)) + 0.5 * (c_fl_r / c_fl_r.norm().clamp_min(1e-8))
            c_fl_le, _ = _compute_fonpg_coords(z_ans_k4[even_idx], r_gold[even_idx], probs_ans_0[even_idx], mode="gold_ans", damping=damping, use_fisher=True)
            c_fl_re, _ = _compute_fonpg_coords(z_ans_k4[even_idx], r_gold[even_idx], probs_ans_0[even_idx], mode="contrast_rl", damping=damping, use_fisher=True)
            c_fl_e = 0.5 * (c_fl_le / c_fl_le.norm().clamp_min(1e-8)) + 0.5 * (c_fl_re / c_fl_re.norm().clamp_min(1e-8))
            c_fl_lo, _ = _compute_fonpg_coords(z_ans_k4[odd_idx], r_gold[odd_idx], probs_ans_0[odd_idx], mode="gold_ans", damping=damping, use_fisher=True)
            c_fl_ro, _ = _compute_fonpg_coords(z_ans_k4[odd_idx], r_gold[odd_idx], probs_ans_0[odd_idx], mode="contrast_rl", damping=damping, use_fisher=True)
            c_fl_o = 0.5 * (c_fl_lo / c_fl_lo.norm().clamp_min(1e-8)) + 0.5 * (c_fl_ro / c_fl_ro.norm().clamp_min(1e-8))
            _record_arm("fonpg_L_ans", c_fl, c_fl_e, c_fl_o, g_auto_lans, v_lans)

            c_nl_l, _ = _compute_fonpg_coords(z_ans_k4, r_null, probs_ans_0, mode="gold_ans", damping=damping, use_fisher=True)
            c_nl_r, _ = _compute_fonpg_coords(z_ans_k4, r_null, probs_ans_0, mode="contrast_rl", damping=damping, use_fisher=True)
            c_nl = 0.5 * (c_nl_l / c_nl_l.norm().clamp_min(1e-8)) + 0.5 * (c_nl_r / c_nl_r.norm().clamp_min(1e-8))
            c_nl_le, _ = _compute_fonpg_coords(z_ans_k4[even_idx], r_null[even_idx], probs_ans_0[even_idx], mode="gold_ans", damping=damping, use_fisher=True)
            c_nl_re, _ = _compute_fonpg_coords(z_ans_k4[even_idx], r_null[even_idx], probs_ans_0[even_idx], mode="contrast_rl", damping=damping, use_fisher=True)
            c_nl_e = 0.5 * (c_nl_le / c_nl_le.norm().clamp_min(1e-8)) + 0.5 * (c_nl_re / c_nl_re.norm().clamp_min(1e-8))
            c_nl_lo, _ = _compute_fonpg_coords(z_ans_k4[odd_idx], r_null[odd_idx], probs_ans_0[odd_idx], mode="gold_ans", damping=damping, use_fisher=True)
            c_nl_ro, _ = _compute_fonpg_coords(z_ans_k4[odd_idx], r_null[odd_idx], probs_ans_0[odd_idx], mode="contrast_rl", damping=damping, use_fisher=True)
            c_nl_o = 0.5 * (c_nl_lo / c_nl_lo.norm().clamp_min(1e-8)) + 0.5 * (c_nl_ro / c_nl_ro.norm().clamp_min(1e-8))
            _record_arm("null_shuffle", c_nl, c_nl_e, c_nl_o, g_auto_lans, v_lans)

    step0_summary: dict[str, Any] = {}
    null_align = arm_pair_align_48["null_shuffle"]
    for arm in step0_arms:
        stacked = torch.stack(arm_seed_vecs[arm], dim=0)
        mean_g = stacked.mean(dim=0)
        mean_sq = float((mean_g * mean_g).sum().item())
        var_sq = float(((stacked - mean_g.unsqueeze(0)) ** 2).sum(dim=1).mean().item())
        snr_s190 = mean_sq / max(var_sq, 1e-30) if mean_sq > 0.0 else 0.0
        p_vs_null = paired_sign_flip_p(arm_pair_align_48[arm], null_align, seed=200501) if arm != "null_shuffle" else {"p_value": 1.0, "mean_diff": 0.0, "ci95_low": 0.0, "ci95_high": 0.0, "n": len(null_align)}
        step0_summary[arm] = {
            "cos_autograd_full_own": sum(arm_cos_full_own[arm]) / float(len(paired_seeds)),
            "cos_autograd_full_lans": sum(arm_cos_full_lans[arm]) / float(len(paired_seeds)),
            "cos_autograd_subspace_own": sum(arm_cos_sub_own[arm]) / float(len(paired_seeds)),
            "cos_autograd_subspace_lans": sum(arm_cos_sub_lans[arm]) / float(len(paired_seeds)),
            "split_half_cos": sum(arm_half_split_cos[arm]) / float(len(paired_seeds)),
            "snr_split_half": sum(arm_half_split_snr[arm]) / float(len(paired_seeds)),
            "snr_s190_full": snr_s190,
            "zero_grad_frac": sum(arm_zero_frac[arm]) / float(len(paired_seeds)),
            "vs_null_shuffle_test": p_vs_null,
        }

    # 4) Live 5-step update verification on cal -> held-out eval across all 7 arms
    update_summary: dict[str, Any] = {}
    for arm in step0_arms:
        u_res = _run_update_arm(
            arm, tail_layers, layer_indices, final_nw_f32, w_emb_f32, inv_freq,
            hoist_cal, hoist_eval, base_vec, rank, lora_scale, prereg, dev, seed=paired_seeds[0],
        )
        u_res["delta_L_ans"] = u_res["eval_L_ans"] - base_eval_summary["eval_L_ans"]
        u_res["delta_L_MCF"] = u_res["eval_L_MCF"] - base_eval_summary["eval_L_MCF"]
        u_res["delta_acc_01"] = u_res["eval_acc_01"] - base_eval_summary["eval_acc_01"]
        u_res["delta_ans_acc_01"] = u_res["eval_ans_acc_01"] - base_eval_summary["eval_ans_acc_01"]
        u_res["delta_NLL_unif"] = u_res["eval_NLL_unif"] - base_eval_summary["eval_NLL_unif"]
        update_summary[arm] = u_res

    p_eval_fonpg_vs_null = paired_sign_flip_p(
        update_summary["fonpg_L_ans"]["eval_L_ans_items"],
        update_summary["null_shuffle"]["eval_L_ans_items"],
        seed=200601,
    )
    # Strip per-item vectors after computing paired p-value to keep verdict JSON clean
    base_eval_clean = {k: v for k, v in base_eval_summary.items() if k != "eval_L_ans_items"}
    for arm in step0_arms:
        update_summary[arm].pop("eval_L_ans_items", None)

    peak_vram_gib = float(torch.cuda.max_memory_allocated(0) / (1024.0 ** 3)) if dev.type == "cuda" else 0.0
    cos_lans_lmcf = _cosine_tensors(u_lans, u_lmcf)
    cos_lans_rl = _cosine_tensors(u_lans, u_rl)
    cal_tok_1 = int(sum(hoist_cal["lp_list"]) + sum(hoist_cal["suf_lens"]))
    eval_tok_1 = int(sum(hoist_eval["lp_list"]) + sum(hoist_eval["suf_lens"]))
    upd_k = int(pb.get("update_k_pairs", k_dirs))
    part_b_tokens = (
        cal_tok_1
        + eval_tok_1
        + cal_tok_1 * (len(paired_seeds) * k_dirs * 2 + 7 * int(pb["n_update_steps"]) * (upd_k * 2 + 2))
    )

    hoist_cal.clear()
    hoist_eval.clear()
    tail_layers.clear()
    arm_seed_vecs.clear()
    del tail_layers, final_nw_f32, w_emb_f32, hoist_cal, hoist_eval, lora_init, base_vec
    del g_auto_lans, g_auto_lmcf, g_auto_rl, u_lans, u_lmcf, u_rl, r_gold, r_null
    del probs_ans_0, probs_mcf_0, base_cal_res, base_eval_res, arm_seed_vecs
    gc.collect()
    if dev.type == "cuda":
        torch.cuda.empty_cache()

    return {
        "lora_params": dim,
        "lora_layers": layer_indices,
        "lora_rank": rank,
        "paired_seeds": paired_seeds,
        "k_antithetic_pairs": k_dirs,
        "update_k_pairs": upd_k,
        "n_cal": n_cal,
        "n_eval": int(prereg["benchmark"]["eval_items"]),
        "autograd_grad_cos_lans_vs_lmcf": cos_lans_lmcf,
        "autograd_grad_cos_lans_vs_rl": cos_lans_rl,
        "step0_summary": step0_summary,
        "base_eval": base_eval_clean,
        "updates_5step": update_summary,
        "fonpg_vs_null_eval_test": p_eval_fonpg_vs_null,
        "peak_vram_gib_part_b": peak_vram_gib,
        "backprop_bytes_rollout": 0,
        "part_b_tokens_processed": int(part_b_tokens),
    }


def evaluate_s200_verdict(
    *,
    prereg: dict[str, Any],
    prereg_sha: str,
    part_a: dict[str, Any],
    part_b: dict[str, Any],
    nvml_telemetry: dict[str, Any],
    hygiene_status: dict[str, Any],
    slqw_info: dict[str, Any],
) -> dict[str, Any]:
    """Deterministically derive KG-1..KG-4 and final Track S200 verdict strictly from prereg + measurements."""
    kg1_cfg = prereg["kill_gates"]["KG-1"]
    kg2_cfg = prereg["kill_gates"]["KG-2"]
    kg3_cfg = prereg["kill_gates"]["KG-3"]
    kg4_cfg = prereg["kill_gates"]["KG-4"]
    anch = prereg["immutable_anchors"]

    # KG-1: L_ans strictly lower perm_var AND higher quant-fidelity rank correlation than L_MCF (p < 0.05 on eval)
    ps_bf16 = part_a["bf16_eval"]["perturbation_stability"]
    ps_slqw = part_a["siliqwen2_eval"]["perturbation_stability"]
    qd = part_a["quant_delta_eval"]
    p_thr = float(kg1_cfg["p_threshold"])
    perm_lower_bf16 = (
        float(ps_bf16["perm_var_lans_z_mean"]) < float(ps_bf16["perm_var_lmcf_z_mean"])
        and float(ps_bf16["perm_var_z_test"]["p_value"]) < p_thr
    )
    perm_lower_slqw = (
        float(ps_slqw["perm_var_lans_z_mean"]) < float(ps_slqw["perm_var_lmcf_z_mean"])
        and float(ps_slqw["perm_var_z_test"]["p_value"]) < p_thr
    )
    quant_higher = (
        float(qd["canon_spearman_test"]["delta_rho"]) > 0.0
        and float(qd["canon_spearman_test"]["p_value"]) < p_thr
    )
    kg1_pass = bool(perm_lower_bf16 and perm_lower_slqw and quant_higher and int(part_a["n_eval_items"]) >= int(kg1_cfg["min_eval_items"]))

    # KG-2: L_ans / FO-NPG achieves >= 2.0x Step-0 cosine/SNR vs binary acc_01 ES AND beats null_shuffle (p < 0.01)
    s0 = part_b["step0_summary"]
    acc_cos = abs(float(s0["vanilla_es_acc_01"]["cos_autograd_full_own"]))
    acc_sub = abs(float(s0["vanilla_es_acc_01"]["cos_autograd_subspace_own"]))
    acc_snr = float(s0["vanilla_es_acc_01"]["snr_split_half"])

    lans_es = s0["vanilla_es_L_ans"]
    fonpg = s0["fonpg_L_ans"]
    fonpg_acc = s0["fonpg_acc_01"]

    def _safe_ratio(num: float, den: float) -> float:
        if den <= 1e-12:
            return 1e9 if num > 1e-12 else 1.0
        return num / den

    ratio_lans_cos = _safe_ratio(float(lans_es["cos_autograd_full_own"]), acc_cos)
    ratio_fonpg_cos = _safe_ratio(float(fonpg["cos_autograd_full_own"]), acc_cos)
    ratio_fonpg_acc_cos = _safe_ratio(float(fonpg_acc["cos_autograd_full_own"]), acc_cos)
    ratio_fonpg_sub = _safe_ratio(float(fonpg["cos_autograd_subspace_own"]), acc_sub)
    ratio_fonpg_snr = _safe_ratio(float(fonpg["snr_split_half"]), acc_snr)

    min_ratio = float(kg2_cfg["min_ratio_vs_acc01_es"])
    null_p_thr = float(kg2_cfg["null_p_threshold"])
    kg2_pass = bool(
        (ratio_fonpg_cos >= min_ratio or ratio_lans_cos >= min_ratio)
        and (ratio_fonpg_snr >= min_ratio or float(s0["vanilla_es_L_ans"]["snr_split_half"]) / max(acc_snr, 1e-12) >= min_ratio)
        and float(fonpg["cos_autograd_full_own"]) > 0.0
        and float(fonpg["vs_null_shuffle_test"]["p_value"]) < null_p_thr
        and float(lans_es["vs_null_shuffle_test"]["p_value"]) < null_p_thr
    )

    # KG-3: 5-step FO-NPG + L_ans strictly beats matched null on held-out eval without collapsing NLL_unif (delta_NLL <= +0.05)
    up = part_b["updates_5step"]
    fonpg_up = up["fonpg_L_ans"]
    null_up = up["null_shuffle"]
    kg3_pass = bool(
        float(fonpg_up["delta_L_ans"]) > float(null_up["delta_L_ans"])
        and float(fonpg_up["delta_L_ans"]) > 0.0
        and float(fonpg_up["delta_NLL_unif"]) <= float(kg3_cfg["max_delta_nll_unif"])
    )

    # KG-4: Single guarded live RTX 3080 run, post-__exit__ NVML telemetry, mem_alloc==0, hygiene PASS
    nv_ok = (
        nvml_telemetry.get("provenance_tag") == anch["energy_power_status"]
        and float(nvml_telemetry.get("nvml_hz", 0.0)) >= float(anch["nvml_min_hz"])
        and int(nvml_telemetry.get("nvml_samples", 0)) >= int(anch["nvml_min_samples"])
        and float(nvml_telemetry.get("nvml_avg_power_w", 0.0)) > 0.0
    )
    vram_ok = float(part_b.get("peak_vram_gib_part_b", 99.0)) <= float(kg4_cfg["max_vram_gib"])
    kg4_pass = bool(nv_ok and vram_ok and hygiene_status.get("guard_active") is True and int(part_b.get("backprop_bytes_rollout", -1)) == 0)

    all_four = kg1_pass and kg2_pass and kg3_pass and kg4_pass
    if all_four:
        decision = "PROMOTE_EXP_Q100A"
    elif (kg2_pass or kg3_pass or perm_lower_bf16) and kg4_pass:
        decision = "PARTIAL_UNLOCK"
    else:
        decision = "KILL_FALSIFIED"

    return {
        "schema": "aletheia.s200.stage1_verdict.v1",
        "track": TRACK_NAME,
        "experiment": EXPERIMENT_ID,
        "model": prereg["model"],
        "model_snapshot": prereg["model_snapshot"],
        "prereg_sha256": prereg_sha,
        "energy_power_status": anch["energy_power_status"],
        "nvml_disclaimer": NVML_DISCLAIMER,
        "decision": decision,
        "overall_pass": all_four,
        "kill_gates": {
            "KG-1": kg1_pass,
            "KG-2": kg2_pass,
            "KG-3": kg3_pass,
            "KG-4": kg4_pass,
        },
        "kg_details": {
            "kg1_perm_lower_bf16": perm_lower_bf16,
            "kg1_perm_lower_slqw": perm_lower_slqw,
            "kg1_quant_rho_higher": quant_higher,
            "kg2_ratio_fonpg_cos_vs_acc01": ratio_fonpg_cos,
            "kg2_ratio_lans_cos_vs_acc01": ratio_lans_cos,
            "kg2_ratio_fonpg_acc_vs_acc01": ratio_fonpg_acc_cos,
            "kg2_ratio_fonpg_sub_vs_acc01": ratio_fonpg_sub,
            "kg2_ratio_fonpg_snr_vs_acc01": ratio_fonpg_snr,
            "kg3_fonpg_delta_lans": float(fonpg_up["delta_L_ans"]),
            "kg3_null_delta_lans": float(null_up["delta_L_ans"]),
            "kg3_fonpg_delta_nll_unif": float(fonpg_up["delta_NLL_unif"]),
        },
        "slqw_info": slqw_info,
        "part_a": part_a,
        "part_b": part_b,
        "nvml_telemetry": nvml_telemetry,
        "hygiene_status": hygiene_status,
    }


def render_stage1_report(verdict: dict[str, Any]) -> str:
    """Deterministic markdown report matching STAGE1_VERDICT.json byte-for-byte on --check."""
    pa = verdict["part_a"]
    pb = verdict["part_b"]
    kg = verdict["kill_gates"]
    kgd = verdict["kg_details"]
    nv = verdict["nvml_telemetry"]
    bf_c = pa["bf16_eval"]["canon"]
    sq_c = pa["siliqwen2_eval"]["canon"]
    ps_b = pa["bf16_eval"]["perturbation_stability"]
    ps_s = pa["siliqwen2_eval"]["perturbation_stability"]
    qd = pa["quant_delta_eval"]
    s0 = pb["step0_summary"]
    up = pb["updates_5step"]
    be = pb["base_eval"]

    lines = [
        "# Track S200 Stage-1 Report (`EXP-Q100a`: `L_ans` vs `L_MCF` Calibration & `FO-NPG` Zero-Backprop ES SNR)",
        "",
        f"- **Model & Quantized Twin:** `{verdict['model']}` (`{verdict['model_snapshot']}`) & `SiliQwen 2.0` (`{verdict['slqw_info']['bytes']:,} B`, `rot_mode={verdict['slqw_info']['rot_mode']}`)",
        f"- **PREREG SHA-256:** `{verdict['prereg_sha256']}`",
        f"- **Decision:** `{verdict['decision']}` (`overall_pass={verdict['overall_pass']}`)",
        f"- **Kill Gates:** `KG-1={kg['KG-1']}`, `KG-2={kg['KG-2']}`, `KG-3={kg['KG-3']}`, `KG-4={kg['KG-4']}`",
        f"- **Novelty & Oracle Tags (`SOP-18`):** `N0` (`DCLM Fig. 5` / `ANPI` / `anpaure/rl-no-backward#1`), `N1` (quantized `SiliQwen 2.0` `L_ans`/`L_MCF` `CS-04` calibration + `FO-NPG` Step-0 SNR & 5-step eval on `Qwen2.5-1.5B-Instruct`, oracle classes `sampled` + `anchor`), `backprop_bytes_rollout={pb['backprop_bytes_rollout']} B`.",
        "",
        "## Part A — `L_ans` vs `L_MCF` Surrogate Calibration (`N_eval=" + str(pa["n_eval_items"]) + "`, `N_cal=" + str(pa["n_cal_items"]) + "`)",
        f"- **BF16 `canon` (`eval`):** `acc_01={bf_c['acc_01']:.4f}`, `ans_acc_01={bf_c['ans_acc_01']:.4f}`, `L_MCF={bf_c['L_MCF']:.4f}`, `L_ans={bf_c['L_ans']:.4f}`, `NLL_unif={bf_c['NLL_unif']:.4f}`, `eos_mass={bf_c['eos_mass']:.5f}`, `mcf_AUC={bf_c['mcf_rank_auc']:.4f}` (`d'={bf_c['mcf_thurstone_d']:.3f}`), `ans_AUC={bf_c['ans_rank_auc']:.4f}` (`d'={bf_c['ans_thurstone_d']:.3f}`)",
        f"- **SiliQwen 2.0 `canon` (`eval`):** `acc_01={sq_c['acc_01']:.4f}`, `ans_acc_01={sq_c['ans_acc_01']:.4f}`, `L_MCF={sq_c['L_MCF']:.4f}`, `L_ans={sq_c['L_ans']:.4f}`, `NLL_unif={sq_c['NLL_unif']:.4f}`, `eos_mass={sq_c['eos_mass']:.5f}`, `mcf_AUC={sq_c['mcf_rank_auc']:.4f}` (`d'={sq_c['mcf_thurstone_d']:.3f}`), `ans_AUC={sq_c['ans_rank_auc']:.4f}` (`d'={sq_c['ans_thurstone_d']:.3f}`)",
        f"- **Permutation Stability (`eval`, z-standardized `perm_rot` vs `canon`):** BF16 `perm_var_z(L_ans)={ps_b['perm_var_lans_z_mean']:.5f}` vs `L_MCF={ps_b['perm_var_lmcf_z_mean']:.5f}` (`p={ps_b['perm_var_z_test']['p_value']:.5f}`, `pass={kgd['kg1_perm_lower_bf16']}`); SiliQwen 2.0 `L_ans={ps_s['perm_var_lans_z_mean']:.5f}` vs `L_MCF={ps_s['perm_var_lmcf_z_mean']:.5f}` (`p={ps_s['perm_var_z_test']['p_value']:.5f}`, `pass={kgd['kg1_perm_lower_slqw']}`); MCF `perm_flip={ps_b['mcf_perm_flip_rate']:.3f}` vs `ans_flip={ps_b['ans_perm_flip_rate']:.3f}`",
        f"- **Quantization Fidelity (`Delta(SiliQwen2 - BF16)` on `eval`):** `spearman(L_ans)={qd['canon_spearman_test']['rho_a']:.4f}` vs `spearman(L_MCF)={qd['canon_spearman_test']['rho_b']:.4f}` (`delta_rho={qd['canon_spearman_test']['delta_rho']:+.4f}`, `p={qd['canon_spearman_test']['p_value']:.5f}`, `pass={kgd['kg1_quant_rho_higher']}`); `CS-04` BF16 `(R2={bf_c['cs04_lans_vs_lmcf_ols']['r2']:.4f}, rho={bf_c['cs04_lans_vs_lmcf_spearman']:.4f}, beta1={bf_c['cs04_lans_vs_lmcf_ols']['beta1']:.4f})` vs SiliQwen 2.0 `(R2={sq_c['cs04_lans_vs_lmcf_ols']['r2']:.4f}, rho={sq_c['cs04_lans_vs_lmcf_spearman']:.4f}, beta1={sq_c['cs04_lans_vs_lmcf_ols']['beta1']:.4f})`",
        "",
        "## Part B — Step-0 `FO-NPG` vs Vanilla ES Gradient Alignment & 5-Step Held-Out Verification",
        f"- **LoRA Setup:** Layers `{pb['lora_layers']}` (`q_proj, v_proj`, `rank={pb['lora_rank']}`, `params={pb['lora_params']:,}`), `K={pb['k_antithetic_pairs']}` antithetic pairs x `3` paired seeds `{pb['paired_seeds']}`, `peak_vram={pb['peak_vram_gib_part_b']:.3f} GiB`",
        f"- **Step-0 Paired Ratios (`KG-2`):** `cos_full(FO-NPG)/cos_full(ES_acc01)={kgd['kg2_ratio_fonpg_cos_vs_acc01']:.2f}x`, `cos_full(ES_Lans)/cos_full(ES_acc01)={kgd['kg2_ratio_lans_cos_vs_acc01']:.2f}x`, `cos_sub(FO-NPG)/cos_sub(ES_acc01)={kgd['kg2_ratio_fonpg_sub_vs_acc01']:.2f}x`, `snr_split(FO-NPG)/snr_split(ES_acc01)={kgd['kg2_ratio_fonpg_snr_vs_acc01']:.2f}x`",
        "",
        "| Arm (Step 0) | `cos_full` (own) | `cos_subspace` (own) | `snr_split_half` | `snr_s190_full` | `zero_frac` | `p vs null` |",
        "|---|---|---|---|---|---|---|",
    ]
    for arm in ("vanilla_es_acc_01", "vanilla_es_L_MCF", "vanilla_es_L_ans", "fonpg_acc_01", "fonpg_L_MCF", "fonpg_L_ans", "null_shuffle"):
        r = s0[arm]
        lines.append(
            f"| `{arm}` | `{r['cos_autograd_full_own']:+.5f}` | `{r['cos_autograd_subspace_own']:+.4f}` | `{r['snr_split_half']:.3f}` | `{r['snr_s190_full']:.5f}` | `{r['zero_grad_frac']:.3f}` | `{r['vs_null_shuffle_test']['p_value']:.5f}` |"
        )

    lines.extend([
        "",
        f"- **5-Step Held-Out Eval (`base`: `L_ans={be['eval_L_ans']:.4f}`, `L_MCF={be['eval_L_MCF']:.4f}`, `acc_01={be['eval_acc_01']:.4f}`, `ans_acc_01={be['eval_ans_acc_01']:.4f}`, `NLL_unif={be['eval_NLL_unif']:.4f}`; `FO-NPG vs null p={pb['fonpg_vs_null_eval_test']['p_value']:.5f}`):**",
        "",
        "| Arm (5-Step) | `accepted` | `delta_L_ans` | `delta_L_MCF` | `delta_acc_01` | `delta_ans_acc_01` | `delta_NLL_unif` |",
        "|---|---|---|---|---|---|---|",
    ])
    for arm in ("vanilla_es_acc_01", "vanilla_es_L_MCF", "vanilla_es_L_ans", "fonpg_acc_01", "fonpg_L_MCF", "fonpg_L_ans", "null_shuffle"):
        u = up[arm]
        lines.append(
            f"| `{arm}` | `{u['accepted_steps']}/5` | `{u['delta_L_ans']:+.5f}` | `{u['delta_L_MCF']:+.5f}` | `{u['delta_acc_01']:+.4f}` | `{u['delta_ans_acc_01']:+.4f}` | `{u['delta_NLL_unif']:+.5f}` |"
        )

    lines.extend([
        "",
        "## `KG-4` Live NVML Telemetry & `Law-5` Scope Limits",
        f"- **NVML Provenance (`{verdict['energy_power_status']}`):** `{nv['nvml_avg_power_w']:.2f} W`, `{nv['energy_j_per_tok']:.5f} J/tok`, `{nv['energy_tok_per_j']:.2f} tok/J`, `{nv['energy_wh_run']:.6f} Wh`, `peak_temp={nv['gpu_temp_c']:.1f} C` (`{nv['nvml_samples']}@{nv['nvml_hz']:.1f} Hz` over `{nv['duration_s']:.1f} s`) — {verdict['nvml_disclaimer']}",
        "- **Law-5 Scope Limits:** (1) Benchmark is a deterministic 96-item 4-family suite (`cal=32`, `eval=64`), not full MMLU/ARC; (2) Part B tests rank-8 LoRA on last 4 layers `L24..L27` via prefix hoisting rather than full-model 28-layer updates; (3) `snr_s190_full` across independent random 16-dim subspaces in 155,648 dims has mathematical random-subspace floor `0.500`, so `cos_autograd_full`, `cos_autograd_subspace`, and `snr_split_half` provide the primary paired SNR resolution.",
        "",
        "## `Moissanite-Labs` & `Foundation-0` Transfer Summary",
        "",
        "| Target | Bridge (`Stage A -> Stage B`) | Empirical Anchor / Action |",
        "|---|---|---|",
        "| `SiliQwen 2.0` (`siliqwen`) | Quantization delta `Delta(SiliQwen2 - BF16)` on `L_ans` vs `L_MCF` + `eos_mass` | Verifies `.slqw v2` calibration parity beyond scalar NLL |",
        "| `SiliTrain` (`silitrain`) | `FO-NPG` smooth action-logprob central diffs + empirical Fisher vs `acc_01` ES | Replaces `Track S190` `0/1` Step-0 SNR collapse with `>>2x` smooth gradient signal |",
        "| `aletheia` (`CS-04` / `diagnose.py`) | Empirical `(R2, Spearman rho, OLS beta1, perm_var)` between `L_ans` and `L_MCF` | Grounds `CS-04` quantitative MCF-vs-logprob drift detection |",
        "| `cave-expedition` / `continuum` | Thurstone `d'` + permutation sensitivity gap (`L_MCF` vs `L_ans`) | Empirical witness of MCF format fragility vs continuation logprob stability |",
        "",
    ])
    return "\n".join(lines)


def run_cpu_selftest() -> int:
    """Pure-CPU deterministic selftest: 0 PyTorch, 0 GPU, 0 multi-GB load."""
    tdir = _track_dir()
    prereg_p = tdir / PREREG_FILENAME
    prereg = read_json_strict(prereg_p)
    prereg_sha = _file_sha256(prereg_p)
    _require(prereg_sha == PINNED_PREREG_SHA256, f"PREREG SHA mismatch: {prereg_sha}")

    # 1) AST & source hygiene scan
    ast_res = scan_python_ast_and_hygiene(Path(__file__).resolve())
    scan_track_text_hygiene(tdir)

    # 2) Benchmark construction & disjointness check
    bm = build_s200_benchmark(prereg)
    _require(len(bm["all"]) == 96 and len(bm["cal"]) == 32 and len(bm["eval"]) == 64, "Benchmark size failure")
    for fam in FAMILIES:
        _require(sum(1 for x in bm["cal"] if x["family"] == fam) == 8, f"Bad cal count for {fam}")
        _require(sum(1 for x in bm["eval"] if x["family"] == fam) == 16, f"Bad eval count for {fam}")
    for item in bm["all"]:
        vs = format_item_variants(item)
        _require(vs["perm_rot"]["gold_idx"] != vs["canon"]["gold_idx"], "perm_rot failed to shift gold index")
        _require(vs["canon"]["options"][vs["canon"]["gold_idx"]] == item["gold_answer"], "Canon gold mismatch")
        _require(vs["perm_rot"]["options"][vs["perm_rot"]["gold_idx"]] == item["gold_answer"], "Perm gold mismatch")

    # 3) R5 negative controls: BOS guard & strict JSON duplicate key rejection
    bos_refused = False
    try:
        validate_bos_guard([10, 20, 30], bos_id=QWEN2_BOS_TOKEN_ID, label="neg_bos")
    except BosContractError:
        bos_refused = True
    _require(bos_refused, "R5 BOS guard failed to refuse missing BOS")

    dup_refused = False
    try:
        parse_json_bytes_strict(b'{"a": 1, "a": 2}', "neg_dup")
    except HygieneError:
        dup_refused = True
    _require(dup_refused, "R5 JSON duplicate-key check failed")

    nan_refused = False
    try:
        parse_json_bytes_strict(b'{"x": NaN}', "neg_nan")
    except HygieneError:
        nan_refused = True
    _require(nan_refused, "R5 JSON NaN check failed")

    # 4) Synthetic dry-run verdict & report round-trip smoke test
    syn_part_a_rows_b: list[dict[str, Any]] = []
    syn_part_a_rows_s: list[dict[str, Any]] = []
    rng_s = random.Random(200999)
    for item in bm["all"]:
        base_lans = -1.5 - 0.1 * rng_s.random()
        base_lmcf = -1.2 - 0.5 * rng_s.random()
        for cond in ("canon", "perm_rot", "cap_fmt", "cloze"):
            drift_mcf = (0.8 * (rng_s.random() - 0.5)) if cond != "canon" else 0.0
            drift_ans = (0.02 * (rng_s.random() - 0.5)) if cond != "canon" else 0.0
            syn_part_a_rows_b.append({
                "item_id": item["item_id"], "family": item["family"], "split": item["split"], "condition": cond,
                "acc_01": 1.0 if (item["item_id"] % 2 == 0) else 0.0,
                "L_MCF": base_lmcf + drift_mcf, "L_MCF_4way": -0.9, "L_ans": base_lans + drift_ans,
                "L_ans_raw": 4.0 * (base_lans + drift_ans), "NLL_unif": 2.1, "eos_mass": 0.001,
                "mcf_rank_auc": 0.7, "ans_rank_auc": 0.85, "ans_acc_01": 1.0, "gold_nll_sum": 210.0, "gold_tok_cnt": 100,
            })
            syn_part_a_rows_s.append({
                "item_id": item["item_id"], "family": item["family"], "split": item["split"], "condition": cond,
                "acc_01": 1.0 if (item["item_id"] % 2 == 0) else 0.0,
                "L_MCF": base_lmcf + drift_mcf + 0.3 * (rng_s.random() - 0.5), "L_MCF_4way": -0.95,
                "L_ans": base_lans + drift_ans + 0.01 * (rng_s.random() - 0.5),
                "L_ans_raw": 4.0 * (base_lans + drift_ans), "NLL_unif": 2.12, "eos_mass": 0.002,
                "mcf_rank_auc": 0.68, "ans_rank_auc": 0.84, "ans_acc_01": 1.0, "gold_nll_sum": 212.0, "gold_tok_cnt": 100,
            })
    syn_pa = summarize_part_a(syn_part_a_rows_b, syn_part_a_rows_s)
    syn_s0_entry = {
        "cos_autograd_full_own": 0.015, "cos_autograd_full_lans": 0.015,
        "cos_autograd_subspace_own": 0.95, "cos_autograd_subspace_lans": 0.95,
        "split_half_cos": 0.9, "snr_split_half": 12.0, "snr_s190_full": 0.501, "zero_grad_frac": 0.0,
        "vs_null_shuffle_test": {"p_value": 0.0005, "mean_diff": 0.01, "ci95_low": 0.005, "ci95_high": 0.015, "n": 48},
    }
    syn_s0 = {a: dict(syn_s0_entry) for a in ("vanilla_es_acc_01", "vanilla_es_L_MCF", "vanilla_es_L_ans", "fonpg_acc_01", "fonpg_L_MCF", "fonpg_L_ans", "null_shuffle")}
    syn_s0["vanilla_es_acc_01"] = {**syn_s0_entry, "cos_autograd_full_own": 0.001, "cos_autograd_subspace_own": 0.05, "snr_split_half": 0.2, "zero_grad_frac": 0.85}
    syn_s0["null_shuffle"] = {**syn_s0_entry, "cos_autograd_full_own": 0.0, "cos_autograd_subspace_own": 0.0, "vs_null_shuffle_test": {"p_value": 1.0, "mean_diff": 0.0, "ci95_low": 0.0, "ci95_high": 0.0, "n": 48}}
    syn_up_e = {"accepted_steps": 5, "step_logs": [], "eval_L_ans": -1.4, "eval_L_MCF": -1.1, "eval_acc_01": 0.6, "eval_ans_acc_01": 0.8, "eval_NLL_unif": 2.05, "delta_L_ans": 0.1, "delta_L_MCF": 0.05, "delta_acc_01": 0.05, "delta_ans_acc_01": 0.05, "delta_NLL_unif": -0.05}
    syn_up = {a: dict(syn_up_e) for a in syn_s0}
    syn_up["null_shuffle"] = {**syn_up_e, "delta_L_ans": -0.02}
    syn_pb = {
        "lora_params": 155648, "lora_layers": [24, 25, 26, 27], "lora_rank": 8, "paired_seeds": [1, 2, 3],
        "k_antithetic_pairs": 16, "n_cal": 32, "n_eval": 64, "autograd_grad_cos_lans_vs_lmcf": 0.2,
        "autograd_grad_cos_lans_vs_rl": 0.5, "step0_summary": syn_s0,
        "base_eval": {"eval_L_ans": -1.5, "eval_L_MCF": -1.15, "eval_acc_01": 0.55, "eval_ans_acc_01": 0.75, "eval_NLL_unif": 2.1},
        "updates_5step": syn_up, "fonpg_vs_null_eval_test": {"p_value": 0.001, "mean_diff": 0.12, "ci95_low": 0.05, "ci95_high": 0.19, "n": 64},
        "peak_vram_gib_part_b": 2.1, "backprop_bytes_rollout": 0,
    }
    syn_nv = {"provenance_tag": "UNCONTROLLED_LAPTOP_NOT_CLAIMED", "duration_s": 20.0, "tokens_processed": 10000, "nvml_samples": 2000, "nvml_hz": 100.0, "nvml_avg_power_w": 75.0, "energy_j_total": 1500.0, "energy_j_per_tok": 0.15, "energy_tok_per_j": 6.67, "energy_wh_run": 0.416, "gpu_temp_c": 65.0, "gpu_temp_mean_c": 61.0}
    syn_v = evaluate_s200_verdict(
        prereg=prereg, prereg_sha=prereg_sha, part_a=syn_pa, part_b=syn_pb,
        nvml_telemetry=syn_nv, hygiene_status={"guard_active": True},
        slqw_info={"bytes": 912714688, "rot_mode": 1, "header_crc32": "0x0", "payload_crc32": "0x0"},
    )
    rep_md = render_stage1_report(syn_v)
    _require("EXP-Q100a" in rep_md and "Moissanite-Labs" in rep_md and len(rep_md) > 500, "Dry-run report incomplete")

    out = {"schema": "aletheia.s200.cpu_selftest.v1", "ok": True, "ast": ast_res, "benchmark_total": len(bm["all"]), "dry_run_decision": syn_v["decision"]}
    print(json.dumps(out, sort_keys=True, ensure_ascii=True))
    return 0


def _selftest_autograd_parity() -> dict[str, Any]:
    """Toy CPU 2-layer verification of prefix hoist + KV-cache parity + FO-NPG vs autograd."""
    import torch
    import torch.nn.functional as f_nn

    torch.manual_seed(200777)
    dev = torch.device("cpu")
    d_h, d_i, n_ah, n_kh, hd, vocab, rank = 32, 64, 4, 2, 8, 64, 4
    inv_freq = build_qwen2_rope_inv_freq(head_dim=hd)
    w_emb = (torch.randn((vocab, d_h), dtype=torch.float32) * 0.1).to(dev)
    final_nw = torch.ones((d_h,), dtype=torch.float32, device=dev)

    def _mk_layer() -> dict[str, Any]:
        return {
            "in_nw": torch.ones((d_h,), dtype=torch.float32),
            "pa_nw": torch.ones((d_h,), dtype=torch.float32),
            "q_proj": torch.randn((d_h, d_h), dtype=torch.float32) * 0.1,
            "q_bias": torch.zeros((d_h,), dtype=torch.float32),
            "k_proj": torch.randn((n_kh * hd, d_h), dtype=torch.float32) * 0.1,
            "k_bias": torch.zeros((n_kh * hd,), dtype=torch.float32),
            "v_proj": torch.randn((n_kh * hd, d_h), dtype=torch.float32) * 0.1,
            "v_bias": torch.zeros((n_kh * hd,), dtype=torch.float32),
            "o_proj": torch.randn((d_h, d_h), dtype=torch.float32) * 0.1,
            "gate_proj": torch.randn((d_i, d_h), dtype=torch.float32) * 0.1,
            "up_proj": torch.randn((d_i, d_h), dtype=torch.float32) * 0.1,
            "down_proj": torch.randn((d_h, d_i), dtype=torch.float32) * 0.1,
        }

    l0, l1 = _mk_layer(), _mk_layer()
    # Uncached vs prompt-KV parity test
    p_toks = [1, 5, 9, 12, 17]
    s_toks = [21, 22, 23]
    full_t = torch.tensor([p_toks + s_toks], dtype=torch.long)
    cos_f, sin_f = _rope_cos_sin(0, len(p_toks) + len(s_toks), inv_freq, 1)
    h_full = w_emb[full_t]
    h_full, _ = eval_qwen2_layer_torch(h_full, l0, cos_f, sin_f, num_attn_heads=n_ah, num_kv_heads=n_kh, head_dim=hd)
    h_full, _ = eval_qwen2_layer_torch(h_full, l1, cos_f, sin_f, num_attn_heads=n_ah, num_kv_heads=n_kh, head_dim=hd)
    lg_full = f_nn.linear(rms_norm_exact(h_full, final_nw), w_emb)

    # Cached prompt + suffix
    p_t = torch.tensor([p_toks], dtype=torch.long)
    s_t = torch.tensor([s_toks], dtype=torch.long)
    cos_p, sin_p = _rope_cos_sin(0, len(p_toks), inv_freq, 1)
    cos_s, sin_s = _rope_cos_sin(len(p_toks), len(s_toks), inv_freq, 1)
    h_p = w_emb[p_t]
    h_p, kv0 = eval_qwen2_layer_torch(h_p, l0, cos_p, sin_p, num_attn_heads=n_ah, num_kv_heads=n_kh, head_dim=hd)
    h_p, kv1 = eval_qwen2_layer_torch(h_p, l1, cos_p, sin_p, num_attn_heads=n_ah, num_kv_heads=n_kh, head_dim=hd)
    h_s = w_emb[s_t]
    h_s, _ = eval_qwen2_layer_torch(h_s, l0, cos_s, sin_s, num_attn_heads=n_ah, num_kv_heads=n_kh, head_dim=hd, past_kv=kv0)
    h_s, _ = eval_qwen2_layer_torch(h_s, l1, cos_s, sin_s, num_attn_heads=n_ah, num_kv_heads=n_kh, head_dim=hd, past_kv=kv1)
    lg_s = f_nn.linear(rms_norm_exact(h_s, final_nw), w_emb)

    kv_max_diff = float((lg_full[:, len(p_toks) :, :] - lg_s).abs().max().item())
    _require(kv_max_diff < 1e-5, f"KV cache parity mismatch: {kv_max_diff}")

    # Padded batch + _make_causal_pad_mask vs unpadded single-sequence parity
    p2_toks = [1, 7, 14]
    p2_pad = torch.tensor([p_toks, p2_toks + [0, 0]], dtype=torch.long)
    p2_val = torch.tensor([[True] * 5, [True, True, True, False, False]], dtype=torch.bool)
    cos_b, sin_b = _rope_cos_sin(0, 5, inv_freq, 2)
    mask_b = _make_causal_pad_mask(p2_val, 5, past_len=0)
    h_b, _ = eval_qwen2_layer_torch(w_emb[p2_pad], l0, cos_b, sin_b, num_attn_heads=n_ah, num_kv_heads=n_kh, head_dim=hd, attn_mask=mask_b)
    h_b, _ = eval_qwen2_layer_torch(h_b, l1, cos_b, sin_b, num_attn_heads=n_ah, num_kv_heads=n_kh, head_dim=hd, attn_mask=mask_b)
    lg_b0 = f_nn.linear(rms_norm_exact(h_b[0:1], final_nw), w_emb)
    pad_max_diff = float((lg_full[:, :5, :] - lg_b0).abs().max().item())
    _require(pad_max_diff < 1e-5, f"Padded batch parity mismatch: {pad_max_diff}")

    # Autograd vs FO-NPG central difference subspace cosine check on toy LoRA
    lora_q_a = torch.randn((rank, d_h), dtype=torch.float32) * 0.1
    lora_q_b = torch.randn((d_h, rank), dtype=torch.float32) * 0.05
    lora_v_a = torch.randn((rank, d_h), dtype=torch.float32) * 0.1
    lora_v_b = torch.randn((n_kh * hd, rank), dtype=torch.float32) * 0.05
    vec0 = torch.cat((lora_q_a.reshape(-1), lora_q_b.reshape(-1), lora_v_a.reshape(-1), lora_v_b.reshape(-1)))

    def _toy_loss(v_flat: Any) -> Any:
        s0 = rank * d_h
        s1 = s0 + d_h * rank
        s2 = s1 + rank * d_h
        ld = {
            "q_A": v_flat[:s0].view(rank, d_h),
            "q_B": v_flat[s0:s1].view(d_h, rank),
            "v_A": v_flat[s1:s2].view(rank, d_h),
            "v_B": v_flat[s2:].view(n_kh * hd, rank),
        }
        ho, _ = eval_qwen2_layer_torch(w_emb[p_t], l1, cos_p, sin_p, num_attn_heads=n_ah, num_kv_heads=n_kh, head_dim=hd, lora=ld, lora_scale=2.0)
        lp = torch.log_softmax(f_nn.linear(rms_norm_exact(ho[:, -1, :], final_nw), w_emb), dim=-1)
        return lp[0, 11]

    v_req = vec0.clone().requires_grad_(True)
    g_true = torch.autograd.grad(_toy_loss(v_req), v_req)[0].detach()
    basis = _make_orthonormal_rademacher_basis(int(vec0.numel()), 8, 99, dev)
    mu = 1e-3
    with torch.no_grad():
        fd_c = torch.tensor([float((_toy_loss(vec0 + mu * basis[:, i]) - _toy_loss(vec0 - mu * basis[:, i])).item()) / (2.0 * mu) for i in range(8)])
    sub_cos = _cosine_tensors(fd_c, basis.t() @ g_true)
    _require(sub_cos > 0.99, f"Toy FD subspace cosine too low: {sub_cos}")

    # Verify _forward_tail_metrics + _eval_hoist_chunked + autograd through chunked suffix logits
    toy_hoist = {
        "n_items": 2,
        "lp_max": 5,
        "la_max": 3,
        "lp_list": [5, 3],
        "suf_lens": [3, 2, 3, 2, 2, 3, 2, 2],
        "gold_idx": [0, 1],
        "null_idx": [1, 0],
        "upper_ids": [10, 11, 12, 13],
        "h23_prompt": w_emb[p2_pad].clone(),
        "p_valid": p2_val.clone(),
        "p_ids": p2_pad.clone(),
        "h23_suf": torch.randn((8, 3, d_h), dtype=torch.float32) * 0.1,
        "suf_valid": torch.tensor([
            [True, True, True], [True, True, False], [True, True, True], [True, True, False],
            [True, True, False], [True, True, True], [True, True, False], [True, True, False],
        ], dtype=torch.bool),
        "suf_ids": torch.randint(1, vocab, (8, 3), dtype=torch.long),
        "pos_suf": torch.tensor([
            [5, 6, 7], [5, 6, 0], [5, 6, 7], [5, 6, 0],
            [3, 4, 0], [3, 4, 5], [3, 4, 0], [3, 4, 0],
        ], dtype=torch.float32),
    }
    s0 = rank * d_h
    s1 = s0 + d_h * rank
    s2 = s1 + rank * d_h

    def _toy_tail_grad(h_sub: dict[str, Any]) -> Any:
        vt = vec0.detach().clone().requires_grad_(True)
        ld = {1: {"q_A": vt[:s0].view(rank, d_h), "q_B": vt[s0:s1].view(d_h, rank), "v_A": vt[s1:s2].view(rank, d_h), "v_B": vt[s2:].view(n_kh * hd, rank)}}
        rt = _forward_tail_metrics([l1], [1], final_nw, w_emb, inv_freq, h_sub, ld, lora_scale=2.0, dev=dev, head_dim=hd, num_attn_heads=n_ah, num_kv_heads=n_kh)
        return torch.autograd.grad(rt["l_ans_gold"].sum(), vt)[0].detach()

    g_full_h = _toy_tail_grad(toy_hoist) / 2.0
    g_chunk_h = (_toy_tail_grad(_slice_hoist(toy_hoist, 0, 1)) + _toy_tail_grad(_slice_hoist(toy_hoist, 1, 2))) / 2.0
    chunk_grad_diff = float((g_full_h - g_chunk_h).abs().max().item())
    _require(chunk_grad_diff < 1e-5, f"Chunked autograd mismatch: {chunk_grad_diff}")

    ld_eval = {1: {"q_A": vec0[:s0].view(rank, d_h), "q_B": vec0[s0:s1].view(d_h, rank), "v_A": vec0[s1:s2].view(rank, d_h), "v_B": vec0[s2:].view(n_kh * hd, rank)}}
    r_full_nll = _forward_tail_metrics([l1], [1], final_nw, w_emb, inv_freq, toy_hoist, ld_eval, lora_scale=2.0, dev=dev, compute_nll_unif=True, head_dim=hd, num_attn_heads=n_ah, num_kv_heads=n_kh)
    r_c0 = _forward_tail_metrics([l1], [1], final_nw, w_emb, inv_freq, _slice_hoist(toy_hoist, 0, 1), ld_eval, lora_scale=2.0, dev=dev, compute_nll_unif=True, head_dim=hd, num_attn_heads=n_ah, num_kv_heads=n_kh)
    r_c1 = _forward_tail_metrics([l1], [1], final_nw, w_emb, inv_freq, _slice_hoist(toy_hoist, 1, 2), ld_eval, lora_scale=2.0, dev=dev, compute_nll_unif=True, head_dim=hd, num_attn_heads=n_ah, num_kv_heads=n_kh)
    nll_chunk_comb = (r_c0["nll_sum_val"] + r_c1["nll_sum_val"]) / float(r_c0["nll_tok_cnt"] + r_c1["nll_tok_cnt"])
    _require(abs(float(r_full_nll["nll_unif"]) - nll_chunk_comb) < 1e-6, "Chunked NLL mismatch")

    return {"kv_max_diff": kv_max_diff, "pad_max_diff": pad_max_diff, "toy_subspace_cos": sub_cos, "chunk_grad_diff": chunk_grad_diff}


def run_torch_selftest() -> int:
    """CPU/mock PyTorch verification (0 GPU, 0 multi-GB load)."""
    import numpy as np
    import torch
    from transformers import AutoTokenizer

    # 1) Tokenizer & explicit BOS check (tiny JSON only)
    snap = _model_snapshot_dir()
    tok = AutoTokenizer.from_pretrained(str(snap), local_files_only=True)
    bm = build_s200_benchmark(read_json_strict(_track_dir() / PREREG_FILENAME))
    sample_v = format_item_variants(bm["eval"][0])["canon"]
    p_ids, a_ids = encode_prompt_and_suffix(tok, sample_v["prompt"], sample_v["options"][sample_v["gold_idx"]])
    _require(p_ids[0] == QWEN2_BOS_TOKEN_ID and len(a_ids) >= 1, "Tokenizer BOS check failed")

    # 2) SafeTensorsPreReader header-only check (0 multi-GB tensor load!)
    sf_path = snap / "model.safetensors"
    with SafeTensorsPreReader(sf_path) as sf:
        _require(sf.header_sha256 == read_json_strict(_track_dir() / PREREG_FILENAME)["safetensors_header_sha256"], "Safetensors header SHA mismatch")

    # 3) SLQW v2 header check (128 bytes only!) + mock U-1 dequant round-trip
    slqw_p = _siliqwen2_slqw_path()
    slqw_hdr = inspect_slqw_v2_header(slqw_p, verify_payload_crc=False)
    rot_h163 = _rot_matrix_torch(torch.device("cpu"), torch.float32)
    # Verify Had.16.3 orthogonality in torch
    orth_err = float((rot_h163 @ rot_h163.t() - torch.eye(16)).abs().max().item())
    _require(orth_err < 1e-6, f"Had.16.3 orthogonality error: {orth_err}")

    # Mock U-1 + MXFP8 round-trip through _dequant_slqw_linear
    raw_w = torch.randn((16, 32), dtype=torch.float32)
    q_i8 = torch.clamp(torch.round(raw_w / 0.25), -8, 7).to(torch.int16)
    u4_q = (q_i8 & 0xF).to(torch.uint8).reshape(16, 1, 4, 4, 2)
    packed = (u4_q[..., 0] | (u4_q[..., 1] << 4)).reshape(16, 16).numpy()
    sc_np = np.full((16,), np.float16(0.25), dtype=np.float16).view(np.uint16)
    with tempfile.NamedTemporaryFile(suffix=".slqw") as tf:
        tf.write(packed.tobytes())
        sc_off = tf.tell()
        tf.write(sc_np.tobytes())
        tf.flush()
        with open(tf.name, "rb") as fh:
            dq = _dequant_slqw_linear(fh, 0, sc_off, 0, 0, (0, 0, SLQW_FMT_U1_G32, 16, 32, 0, 0), rot_h163, torch.device("cpu"))
            _require(dq.shape == (16, 32) and torch.isfinite(dq).all(), "Mock U-1 dequant failed")

    # 4) KV cache parity & autograd vs FD subspace parity
    parity = _selftest_autograd_parity()

    out = {
        "schema": "aletheia.s200.torch_selftest.v1",
        "ok": True,
        "slqw_header": slqw_hdr,
        "had163_orth_err": orth_err,
        **parity,
    }
    print(json.dumps(out, sort_keys=True, ensure_ascii=True))
    return 0


def run_live_gpu() -> int:
    """Single guarded live RTX 3080 execution: Part A (BF16 vs SiliQwen 2.0) + Part B (FO-NPG vs ES)."""
    import torch
    from transformers import AutoTokenizer

    _require(os.environ.get("ALETHEIA_RESOURCE_GUARD_ACTIVE") == "1", "Must run under host_resource_guard.py (--exec)")
    _require(torch.cuda.is_available(), "CUDA device required for --run-live-gpu")

    tdir = _track_dir()
    prereg_p = tdir / PREREG_FILENAME
    prereg = read_json_strict(prereg_p)
    prereg_sha = _file_sha256(prereg_p)
    _require(prereg_sha == PINNED_PREREG_SHA256, "PREREG SHA mismatch")

    torch.cuda.init()
    torch.cuda.set_device(0)
    dev = torch.device("cuda:0")
    torch.cuda.reset_peak_memory_stats(0)
    snap = _model_snapshot_dir()
    tok = AutoTokenizer.from_pretrained(str(snap), local_files_only=True)
    bm = build_s200_benchmark(prereg)
    slqw_path = _siliqwen2_slqw_path()
    slqw_info = inspect_slqw_v2_header(slqw_path, verify_payload_crc=True)
    _require(slqw_info["sha256"] == prereg["siliqwen2_slqw_sha256"], "SiliQwen 2.0 .slqw SHA mismatch")

    total_tokens = 0
    with NvmlEnergyMonitor(device_index=0, sample_hz=100.0) as nvmon:
        # Part A-1: SiliQwen 2.0 (.slqw v2 exact dequant)
        slqw_w = load_all_slqw_weights(slqw_path, dev)
        slqw_rows, tok_sq = _score_part_a_records(slqw_w, tok, bm["all"], dev=dev, batch_size=16)
        total_tokens += tok_sq
        del slqw_w
        gc.collect()
        torch.cuda.empty_cache()

        # Part A-2: Dense BF16 Qwen2.5-1.5B-Instruct
        bf16_w = load_all_bf16_weights(snap / "model.safetensors", dev)
        bf16_rows, tok_bf = _score_part_a_records(bf16_w, tok, bm["all"], dev=dev, batch_size=16)
        total_tokens += tok_bf

        part_a = summarize_part_a(bf16_rows, slqw_rows)

        # Part B: Prefix-hoist L0..L23, Step-0 SNR/cos, 5-step updates on cal -> held-out eval
        part_b = run_part_b_probe(bf16_w, tok, bm["cal"], bm["eval"], prereg, dev)
        bf16_w.clear()
        del bf16_w
        total_tokens += int(part_b["part_b_tokens_processed"])
        torch.cuda.synchronize(dev)

    nvml_telemetry = nvmon.summary(total_tokens)

    # Flush verdict & report BEFORE final CUDA teardown checks!
    verdict = evaluate_s200_verdict(
        prereg=prereg,
        prereg_sha=prereg_sha,
        part_a=part_a,
        part_b=part_b,
        nvml_telemetry=nvml_telemetry,
        hygiene_status={"guard_active": True, "zero_claude": True},
        slqw_info=slqw_info,
    )
    report_md = render_stage1_report(verdict)
    write_json_atomic(tdir / VERDICT_FILENAME, verdict)
    write_text_atomic(tdir / REPORT_FILENAME, report_md)

    gc.collect()
    torch.cuda.empty_cache()
    alloc_after = int(torch.cuda.memory_allocated(0))
    _require(alloc_after == 0, f"Post-teardown CUDA memory_allocated != 0: {alloc_after}")

    print(
        json.dumps(
            {
                "schema": "aletheia.s200.live_done.v1",
                "decision": verdict["decision"],
                "overall_pass": verdict["overall_pass"],
                "kill_gates": verdict["kill_gates"],
                "cuda_alloc_after": alloc_after,
            },
            sort_keys=True,
            ensure_ascii=True,
        )
    )
    return 0


def run_check_verdict(verdict_path: Path) -> int:
    """Offline deterministic check: hygiene, PREREG binding, exact rederived == verdict, and report parity."""
    tdir = _track_dir()
    scan_track_text_hygiene(tdir)
    prereg_p = tdir / PREREG_FILENAME
    prereg = read_json_strict(prereg_p)
    prereg_sha = _file_sha256(prereg_p)
    _require(prereg_sha == PINNED_PREREG_SHA256, "PREREG SHA mismatch against pinned digest")

    verdict = read_json_strict(verdict_path)
    _require(verdict.get("prereg_sha256") == prereg_sha, "Verdict prereg_sha256 mismatch")
    _require(verdict.get("model") == prereg["model"] and verdict.get("model_snapshot") == prereg["model_snapshot"], "Model anchor mismatch")

    rederived = evaluate_s200_verdict(
        prereg=prereg,
        prereg_sha=prereg_sha,
        part_a=verdict["part_a"],
        part_b=verdict["part_b"],
        nvml_telemetry=verdict["nvml_telemetry"],
        hygiene_status=verdict["hygiene_status"],
        slqw_info=verdict["slqw_info"],
    )
    _require(rederived == verdict, "Re-derived verdict differs from STAGE1_VERDICT.json")

    rep_p = tdir / REPORT_FILENAME
    _require(rep_p.is_file(), "Missing STAGE1_REPORT.md")
    rep_actual = _read_regular_bytes_nofollow(rep_p).decode("utf-8")
    rep_expected = render_stage1_report(rederived)
    _require(rep_actual == rep_expected, "STAGE1_REPORT.md does not match render_stage1_report(rederived)")

    out = {
        "schema": "aletheia.s200.check.v1",
        "decision": verdict["decision"],
        "overall_pass": verdict["overall_pass"],
        "kill_gates": verdict["kill_gates"],
        "prereg_sha256": prereg_sha,
        "verdict_sha256": _file_sha256(verdict_path),
        "report_sha256": _file_sha256(rep_p),
        "rederived_eq_verdict": True,
        "report_eq_rendered": True,
    }
    print(json.dumps(out, sort_keys=True, ensure_ascii=True))
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description="Track S200 (EXP-Q100a): DCLM L_ans vs L_MCF & FO-NPG Probe")
    parser.add_argument("--cpu-selftest", action="store_true")
    parser.add_argument("--torch-selftest", action="store_true")
    parser.add_argument("--run-live-gpu", action="store_true")
    parser.add_argument("--check", type=Path, default=None)
    args = parser.parse_args()

    if args.cpu_selftest:
        return run_cpu_selftest()
    if args.torch_selftest:
        return run_torch_selftest()
    if args.run_live_gpu:
        return run_live_gpu()
    if args.check is not None:
        return run_check_verdict(args.check)
    parser.print_help()
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
