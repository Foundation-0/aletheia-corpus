#!/usr/bin/env python3
"""Track S182b4 (EXP-Q76d-FormA-R1): Calibrated valve_sigma=0.0005 Gemma-4-E2B-it Form A Final.

MANDATORY GPU / HEAVY MODEL EXECUTION WRAPPER (host_resource_guard.py):
  Never run --torch-selftest, --micro-budget-check, or --run-live-gpu bare when
  another expedition worker may hold the single-loader lock or GPU! Always wrap via:

    PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True python3 -I -B \
      $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py \
      --min-mem-gib 12 --require-gpu-idle --exec -- \
      $HOME/.venvs/aletheia-gpu/bin/python -I -B \
      $HOME/Projects/expedition/track-s182b4-gemma4-forma-final/s182b4_gemma4_forma_final.py --run-live-gpu

  Safe zero-weight CPU self-test (no PyTorch/HF weights, < 400 MiB RAM):
    CUDA_VISIBLE_DEVICES="" python3 -I -B \
      $HOME/Projects/expedition/track-s182b4-gemma4-forma-final/s182b4_gemma4_forma_final.py --cpu-selftest

Single-Intervention Advance over Track S182b3 (EXP-Q76d-FormA):
  1. Inherits S182b3's verified bos=2 fix, L0..L9 exact 1x hoist (0.0 err, 1.266x),
     smooth KL hinge, incremental partial_metrics.json, and pre-teardown atomic
     STAGE1_VERDICT.json.
  2. Changes ONLY H2's FP32 valve perturbation scale sigma_valve (valve_sigma):
     0.003 -> 0.0005 (6x calmer perturbation for multiplicative layer_scalar and
     sandwich RMSNorms, eliminating the 0.99..3.08 probe KL spikes on seeds 1751/1753).
  3. Compares live H0_Base_A16 (parity-checked <= 1e-4 vs pinned S182b3 H0) vs
     pinned S182b3 H1_L10_27_Anchor vs live 3-seed H2_KVHub_Sanctuary_CalmValves
     within <= 600s GPU wall-clock and < 6.0 GiB VRAM, staging the best +0 B model at
     $HOME/hf-releases/staging-gemma4-e2b-forma-final/.
"""

from __future__ import annotations

import argparse
import ast
import collections
import fcntl
import gc
import hashlib
import json
import math
import os
import random
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from fractions import Fraction
from pathlib import Path
from typing import Any

TRACK_DIR = Path(__file__).resolve().parent
PREREG_PATH = TRACK_DIR / "PREREG_W22_GEMMA4_FORMA_FINAL.json"
PARTIAL_METRICS_PATH = TRACK_DIR / "partial_metrics.json"
DEFAULT_VERDICT_PATH = TRACK_DIR / "STAGE1_VERDICT.json"
DEFAULT_REPORT_PATH = TRACK_DIR / "STAGE1_REPORT.md"

HEAVY_LOADER_LOCK = (
    Path(os.environ.get("XDG_CACHE_HOME", str(Path.home() / ".cache")))
    / "aletheia-locks"
    / "heavy_model_loader.lock"
)

CLI_EPILOG = (
    "MANDATORY GPU / HEAVY-WEIGHT GUARD (REQUIRED for --torch-selftest, --micro-budget-check, --run-live-gpu):\n"
    "  PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True python3 -I -B \\\n"
    "    $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py \\\n"
    "    --min-mem-gib 12 --require-gpu-idle --exec -- \\\n"
    "    $HOME/.venvs/aletheia-gpu/bin/python -I -B \\\n"
    "    $HOME/Projects/expedition/track-s182b4-gemma4-forma-final/s182b4_gemma4_forma_final.py --run-live-gpu\n"
    "Pure-CPU synthetic self-test (no weights, no GPU, < 400 MiB RAM):\n"
    "  CUDA_VISIBLE_DEVICES=\"\" python3 -I -B "
    "$HOME/Projects/expedition/track-s182b4-gemma4-forma-final/s182b4_gemma4_forma_final.py --cpu-selftest"
)

PREREG_ID = "PREREG-W22-GEMMA4-FORMA-FINAL"
TRACK_ID = "TRACK-S182B4"
QUEUE_ID = "EXP-Q76d-FormA-R1"

GEMMA4_BOS_TOKEN_ID = 2
GEMMA4_EOS_TOKEN_ID = 1
GEMMA4_PAD_TOKEN_ID = 0

A16_INFO_POSITIONS: tuple[int, ...] = (3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15)
R2_A16_BALL = 5213
GROUP_SIZE = 128
K_BITS_A16 = 4
LORA_RANK = 4
LORA_SCALE = 1.0 / math.sqrt(8.0)
LOGIT_SOFTCAP = 30.0

SEEDS: tuple[int, ...] = (1751, 1752, 1753)
N_UPDATES = 4
N_PAIRS_P = 3
HOIST_PREFIX_LAYERS = 10
ES_CD_TRAIN_SLICE = 12
ES_CD_ROLL_SLICE = 4
ES_GSM_TRAIN_SLICE = 8
ES_GSM_ROLL_SLICE = 3

SIGMA_EVAL = 0.003
ETA_MAX = 0.0025
ETA_MIN = 0.0008
SIGMA_VALVE = 0.0005  # Single calibrated change vs S182b3 (0.003 -> 0.0005)
ETA_VALVE_MAX = 0.0025
ETA_VALVE_MIN = 0.0008
VALVE_RMS_FLOOR = 0.05

PROMPT_KL_TRUST_CAP = 0.55
PROMPT_KL_HINGE_START = 0.20
PROMPT_KL_HINGE_LAMBDA = 2.0
PROMPT_KL_TOKENS = 48
PROMPT_KL_TOPK = 16
MAXRL_BETA_VER = 0.25
MAXRL_BETA_KL = 0.35
GSM_HINGE_LAMBDA = 1.5
GSM_STEP_TR_GUARD = 0.015
MAXRL_N_GROUP = 2
MAXRL_TEMP = 0.7
MAXRL_TOP_P = 0.95
MAXRL_MAX_NEW_CD = 12
MAXRL_MAX_NEW_GSM = 10
MAXRL_RATIO_LO = 0.5
MAXRL_RATIO_HI = 2.0
W_CD = 0.55
W_GSM = 0.45
QMC_BLOCK_DIM = 64

STEP_COMMIT_CHUNK_ROWS = 512
ML_SNAP_CHUNK = 65536
LM_HEAD_ROW_CHUNK = 256

CLAMP_RECORD_ONLY_STEPS: tuple[int, ...] = (0, 2)
CLAMP_ACTION_STEPS: tuple[int, ...] = (4,)
CD_CAL_TOL = 0.005
GSM_CAL_TOL = 0.003
WT2VAL_DRIFT_CAP = 0.10
WT2TEST_SEED_DRIFT_CAP = 0.15
H0_S182B3_PARITY_TOL = 1e-4

EVAL_BATCH_WT2 = 8
EVAL_BATCH_QA_NLL = 16
EVAL_BATCH_PASS1_CD = 16
EVAL_BATCH_PASS1_GSM = 16
PASS1_MAX_NEW_CD = 24
PASS1_MAX_NEW_GSM = 64

MAX_ALLOC_VRAM_MIB = 5939.2     # 5.8 GiB allocated cap (< 6.0 GiB)
MAX_RESERVED_VRAM_MIB = 6144.0  # 6.0 GiB hard reserved cap
MAX_WALL_S = 600.0              # Tightened <= 600s GPU wall-clock budget
MIN_HOST_MEM_GIB = 12.0
GPU_START_MAX_USED_MIB = 300.0

VALVE_ATTRS: tuple[str, ...] = (
    "layer_scalar",
    "input_layernorm.weight",
    "post_attention_layernorm.weight",
    "pre_feedforward_layernorm.weight",
    "post_feedforward_layernorm.weight",
    "post_per_layer_input_norm.weight",
)


def _validated_countdown_demos() -> tuple[dict[str, Any], ...]:
    clean_demos = (
        {"nums": (2, 3, 5, 7), "target": 29, "expr": "(5 * 7) - (2 * 3)"},
        {"nums": (4, 6, 8, 9), "target": 33, "expr": "(8 - 4) * 6 + 9"},
        {"nums": (3, 5, 8, 12), "target": 41, "expr": "12 * 3 + 5"},
    )
    for d in clean_demos:
        ok, rew = verify_countdown_completion(f"{d['expr']} = {d['target']}", d["nums"], d["target"])
        if not ok or rew != 1.0:
            raise RuntimeError(f"Internal countdown demo failed validation: {d}")
    return clean_demos


# ---------------------------------------------------------------------------
# Strict R1-R5 No-Follow I/O, JSON Validation, & Host Guard Preflight
# ---------------------------------------------------------------------------

def _assert_not_symlink(path: Path) -> None:
    if path.is_symlink():
        raise RuntimeError(f"Refusing symlink path: {path}")
    for parent in path.parents:
        if parent.is_symlink():
            raise RuntimeError(f"Refusing symlink ancestor {parent} for {path}")


def _resolve_hf_cache_file(path: Path) -> Path:
    hf_root = (Path.home() / ".cache" / "huggingface" / "hub").resolve(strict=True)
    resolved = path.resolve(strict=True)
    if not resolved.is_relative_to(hf_root):
        raise RuntimeError(f"Refusing non-HF-cache symlink {path} -> {resolved}")
    return resolved


def read_bytes_nofollow(path: Path, *, allow_hf_cache: bool = False) -> bytes:
    target = _resolve_hf_cache_file(path) if allow_hf_cache else path
    if not allow_hf_cache:
        _assert_not_symlink(target)
    fd = os.open(str(target), os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0))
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


def read_text_nofollow(path: Path, *, allow_hf_cache: bool = False) -> str:
    return read_bytes_nofollow(path, allow_hf_cache=allow_hf_cache).decode("utf-8")


def _reject_nonfinite_constant(val: str) -> Any:
    raise ValueError(f"Strict JSON forbids non-finite constant: {val!r}")


def _reject_duplicate_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise ValueError(f"Strict JSON forbids duplicate key: {k!r}")
        out[k] = v
    return out


def read_json_nofollow(path: Path, *, allow_hf_cache: bool = False) -> Any:
    raw = read_text_nofollow(path, allow_hf_cache=allow_hf_cache)
    return json.loads(
        raw,
        parse_constant=_reject_nonfinite_constant,
        object_pairs_hook=_reject_duplicate_keys,
    )


def sha256_file(path: Path, *, allow_hf_cache: bool = False) -> str:
    target = _resolve_hf_cache_file(path) if allow_hf_cache else path
    if not allow_hf_cache:
        _assert_not_symlink(target)
    h = hashlib.sha256()
    fd = os.open(str(target), os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0))
    try:
        while True:
            b = os.read(fd, 1 << 20)
            if not b:
                break
            h.update(b)
    finally:
        os.close(fd)
    return h.hexdigest()


def sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def canonical_json_bytes(obj: Any) -> bytes:
    txt = json.dumps(obj, indent=2, sort_keys=True, allow_nan=False) + "\n"
    return txt.encode("utf-8")


def _check_no_personal_path_leak(text: str, label: str) -> None:
    slash = chr(47)
    rx_u = re.compile(slash + "ho" + "me" + slash + r"[A-Za-z0-9._-]+")
    rx_m = re.compile(slash + "Us" + "ers" + slash + r"[A-Za-z0-9._-]+")
    if rx_u.search(text) is not None or rx_m.search(text) is not None:
        raise ValueError(f"Personal host path leak refused in {label}")


def write_bytes_nofollow(path: Path, data: bytes) -> None:
    _assert_not_symlink(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp_path = path.with_name(f".{path.name}.tmp.{os.getpid()}")
    _assert_not_symlink(tmp_path)
    flags = os.O_WRONLY | os.O_CREAT | os.O_TRUNC | getattr(os, "O_NOFOLLOW", 0)
    fd = os.open(str(tmp_path), flags, 0o644)
    try:
        view = memoryview(data)
        written = 0
        while written < len(view):
            written += os.write(fd, view[written:])
        os.fsync(fd)
    finally:
        os.close(fd)
    os.replace(tmp_path, path)


def write_text_nofollow(path: Path, text: str) -> None:
    _check_no_personal_path_leak(text, path.name)
    write_bytes_nofollow(path, text.encode("utf-8"))


def write_json_nofollow(path: Path, obj: Any) -> None:
    _ensure_no_nan_recursive(obj, path.name)
    raw = canonical_json_bytes(obj)
    _check_no_personal_path_leak(raw.decode("utf-8"), path.name)
    write_bytes_nofollow(path, raw)


def _ensure_no_nan_recursive(obj: Any, loc: str = "root") -> None:
    if isinstance(obj, float):
        if not math.isfinite(obj):
            raise ValueError(f"Non-finite float at {loc}: {obj}")
    elif isinstance(obj, dict):
        for k, v in obj.items():
            _ensure_no_nan_recursive(v, f"{loc}.{k}")
    elif isinstance(obj, (list, tuple)):
        for i, v in enumerate(obj):
            _ensure_no_nan_recursive(v, f"{loc}[{i}]")


def _read_ancestor_pids() -> set[int]:
    ancestors: set[int] = set()
    cur = os.getpid()
    for _ in range(32):
        if cur <= 1 or cur in ancestors:
            break
        ancestors.add(cur)
        stat_path = Path(f"/proc/{cur}/stat")
        try:
            raw = stat_path.read_text(encoding="utf-8", errors="replace")
        except OSError:
            break
        rparen = raw.rfind(")")
        if rparen < 0:
            break
        rest = raw[rparen + 2 :].split()
        if len(rest) < 2:
            break
        try:
            cur = int(rest[1])
        except ValueError:
            break
    return ancestors


def enforce_heavy_resource_preflight(
    *,
    require_gpu_idle: bool,
    min_mem_gib: float = MIN_HOST_MEM_GIB,
    meminfo_path: Path | None = None,
    lock_path: Path | None = None,
    ancestor_pids_override: set[int] | None = None,
    cmdline_reader: Any = None,
    gpu_probe: Any = None,
) -> int | None:
    """Enforce K-06 host RAM + heavy_model_loader.lock + optional GPU idle preflight."""
    mi_path = Path("/proc/meminfo") if meminfo_path is None else meminfo_path
    meminfo_text = read_text_nofollow(mi_path)
    mem_avail_kib = -1
    for line in meminfo_text.splitlines():
        if line.startswith("MemAvailable:"):
            parts = line.split()
            if len(parts) >= 2:
                mem_avail_kib = int(parts[1])
            break
    if mem_avail_kib < 0:
        raise RuntimeError(f"Missing MemAvailable in {mi_path}")
    mem_avail_gib = float(mem_avail_kib) / float(1024 * 1024)
    if mem_avail_gib < float(min_mem_gib):
        raise RuntimeError(
            f"LOW_HOST_MEM: MemAvailable={mem_avail_gib:.2f} GiB < {min_mem_gib:.1f} GiB"
        )

    eff_lock = HEAVY_LOADER_LOCK if lock_path is None else lock_path
    _assert_not_symlink(eff_lock)
    eff_lock.parent.mkdir(parents=True, exist_ok=True)
    _assert_not_symlink(eff_lock.parent)
    lock_fd = os.open(str(eff_lock), os.O_CREAT | os.O_RDWR | getattr(os, "O_NOFOLLOW", 0), 0o600)
    held_by_self = False
    try:
        try:
            fcntl.flock(lock_fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
            meta = json.dumps({"pid": os.getpid(), "lock_path": str(eff_lock)}, sort_keys=True) + "\n"
            os.lseek(lock_fd, 0, os.SEEK_SET)
            os.ftruncate(lock_fd, 0)
            os.write(lock_fd, meta.encode("utf-8"))
            os.fsync(lock_fd)
            held_by_self = True
        except BlockingIOError:
            os.lseek(lock_fd, 0, os.SEEK_SET)
            holder_raw = os.read(lock_fd, 512).decode("utf-8", errors="replace").strip()
            holder_pid = -1
            if holder_raw:
                try:
                    holder_pid = int(json.loads(holder_raw).get("pid", -1))
                except (ValueError, TypeError, json.JSONDecodeError):
                    holder_pid = -1
            ancestors = _read_ancestor_pids() if ancestor_pids_override is None else set(ancestor_pids_override)
            is_guard_parent = False
            if holder_pid > 1 and holder_pid in ancestors:
                if cmdline_reader is not None:
                    cmd_str = str(cmdline_reader(holder_pid))
                else:
                    try:
                        cmd_bytes = Path(f"/proc/{holder_pid}/cmdline").read_bytes()
                        cmd_str = " ".join(p.decode("utf-8", errors="replace") for p in cmd_bytes.split(b"\x00") if p)
                    except OSError:
                        cmd_str = ""
                if "host_resource_guard.py" in cmd_str:
                    is_guard_parent = True
            if not is_guard_parent:
                raise RuntimeError(
                    f"HEAVY_LOCK_BUSY: {eff_lock} held by another process ({holder_raw or 'unknown'}). "
                    "Wrap execution with host_resource_guard.py --min-mem-gib 12 [--require-gpu-idle] --exec"
                ) from None
    finally:
        if not held_by_self:
            os.close(lock_fd)

    if require_gpu_idle:
        try:
            if gpu_probe is not None:
                used_mib, apps_list = gpu_probe()
            else:
                used_mib = check_gpu_idle_and_other_pids(GPU_START_MAX_USED_MIB)
                apps_list = []
            if float(used_mib) >= GPU_START_MAX_USED_MIB or apps_list:
                raise RuntimeError(f"GPU_BUSY: used_mib={used_mib}, apps={apps_list}")
        except Exception:
            if held_by_self:
                release_heavy_loader_lock(lock_fd)
            raise

    return lock_fd if held_by_self else None


def release_heavy_loader_lock(lock_fd: int | None) -> None:
    if lock_fd is None:
        return
    try:
        try:
            os.lseek(lock_fd, 0, os.SEEK_SET)
            os.ftruncate(lock_fd, 0)
        except OSError:
            pass
        try:
            fcntl.flock(lock_fd, fcntl.LOCK_UN)
        except OSError:
            pass
    finally:
        try:
            os.close(lock_fd)
        except OSError:
            pass


# ---------------------------------------------------------------------------
# Explicit Gemma-4 BOS (bos_token_id = 2) Wrapper & Preflight Guards
# ---------------------------------------------------------------------------

def assert_sequence_has_bos(
    ids: list[int] | tuple[int, ...], *, bos_id: int = GEMMA4_BOS_TOKEN_ID, label: str = "input"
) -> None:
    """Validate via ValueError (never bare assert) that token sequence begins with bos_token_id=2."""
    if not ids:
        raise ValueError(f"Empty token sequence for {label}; expected ids[0] == {bos_id}")
    if int(ids[0]) != int(bos_id):
        raise ValueError(f"Missing Gemma-4 BOS token for {label}: expected ids[0] == {bos_id}, got {ids[0]}")


def encode_gemma4_with_bos(
    tok: Any,
    text: str,
    *,
    bos_id: int = GEMMA4_BOS_TOKEN_ID,
    label: str = "gemma4_input",
) -> list[int]:
    """Encode text for Gemma-4 and explicitly prepend bos_token_id=2 if tokenizer omits it."""
    tok_bos = getattr(tok, "bos_token_id", None)
    if tok_bos is not None and int(tok_bos) != int(bos_id):
        raise ValueError(f"Unexpected tokenizer bos_token_id={tok_bos} != {bos_id}")
    raw_ids = [int(t) for t in tok.encode(text, add_special_tokens=False)]
    ids = raw_ids if (raw_ids and raw_ids[0] == int(bos_id)) else [int(bos_id), *raw_ids]
    assert_sequence_has_bos(ids, bos_id=bos_id, label=label)
    return ids


def tokenize_wt2_windows_with_bos(
    raw_ids: list[int],
    *,
    n_chunks: int,
    seq_len: int,
    seed: int,
    bos_id: int = GEMMA4_BOS_TOKEN_ID,
) -> tuple[list[list[int]], list[int]]:
    """Slice disjoint seq_len WT2 windows, prepend bos=2 to every chunk, and return raw chunk0."""
    if seq_len < 2:
        raise ValueError(f"seq_len must be >= 2, got {seq_len}")
    windows = [raw_ids[s : s + seq_len] for s in range(0, len(raw_ids) - seq_len, seq_len)]
    if len(windows) < n_chunks:
        raise ValueError(f"Insufficient WT2 windows ({len(windows)} < {n_chunks})")
    idxs = list(range(len(windows)))
    random.Random(int(seed)).shuffle(idxs)
    picked = [windows[i] for i in idxs[:n_chunks]]
    bos_chunks: list[list[int]] = []
    for c_i, win in enumerate(picked):
        chunk = [int(bos_id), *[int(t) for t in win[: seq_len - 1]]]
        assert_sequence_has_bos(chunk, bos_id=bos_id, label=f"wt2_chunk_{c_i}")
        if len(chunk) != seq_len:
            raise ValueError(f"WT2 chunk length {len(chunk)} != {seq_len}")
        bos_chunks.append(chunk)
    return bos_chunks, [int(t) for t in picked[0]]


def assert_batch_has_bos_torch(
    input_ids: Any,
    attention_mask: Any,
    *,
    bos_id: int = GEMMA4_BOS_TOKEN_ID,
    label: str = "batch",
) -> None:
    """Verify every non-empty row in a tensor batch starts its active tokens with bos=2."""
    b = int(input_ids.shape[0])
    if b == 0:
        raise ValueError(f"Empty batch for {label}")
    for i in range(b):
        m_row = attention_mask[i]
        nz = (m_row != 0).nonzero(as_tuple=False)
        if int(nz.numel()) == 0:
            raise ValueError(f"All-masked row {i} in {label}")
        first_idx = int(nz[0, 0].item())
        first_tok = int(input_ids[i, first_idx].item())
        if first_tok != int(bos_id):
            raise ValueError(
                f"Batch BOS invariant violated at {label}[{i}, {first_idx}]: expected {bos_id}, got {first_tok}"
            )


# ---------------------------------------------------------------------------
# Pure-Python A_16 Lattice, Sanctuary Selector, QMC, Schedule, Verifiers & Gates
# ---------------------------------------------------------------------------

def select_laminar_sanctuary_layers(
    step_norm_rel: list[float],
    first_shared: int = 15,
    tau: float = 0.55,
) -> list[int]:
    """Select parameter-free laminar sanctuary layers: {l > first_shared : snr[l] <= tau}."""
    if not step_norm_rel:
        raise ValueError("step_norm_rel must be non-empty")
    return [
        idx
        for idx, val in enumerate(step_norm_rel)
        if idx > first_shared and float(val) <= float(tau)
    ]


def eta_schedule(step_idx: int, n_updates: int = N_UPDATES, eta_max: float = ETA_MAX, eta_min: float = ETA_MIN) -> float:
    """Cosine learning-rate schedule across step_idx in [0, n_updates - 1]."""
    if n_updates <= 1:
        return float(eta_max)
    t = max(0, min(int(step_idx), int(n_updates) - 1))
    frac = float(t) / float(n_updates - 1)
    return float(eta_min) + 0.5 * float(eta_max - eta_min) * (1.0 + math.cos(math.pi * frac))


def encode_hamming16_from_info11(u11: int) -> tuple[int, ...]:
    """Return exact 16-bit Extended Hamming [16, 11, 4] codeword from 11 info bits [0..2047]."""
    if u11 < 0 or u11 >= 2048:
        raise ValueError(f"u11 out of [0, 2047]: {u11}")
    b3 = (u11 >> 0) & 1
    b5 = (u11 >> 1) & 1
    b6 = (u11 >> 2) & 1
    b7 = (u11 >> 3) & 1
    b9 = (u11 >> 4) & 1
    b10 = (u11 >> 5) & 1
    b11 = (u11 >> 6) & 1
    b12 = (u11 >> 7) & 1
    b13 = (u11 >> 8) & 1
    b14 = (u11 >> 9) & 1
    b15 = (u11 >> 10) & 1
    b1 = b3 ^ b5 ^ b7 ^ b9 ^ b11 ^ b13 ^ b15
    b2 = b3 ^ b6 ^ b7 ^ b10 ^ b11 ^ b14 ^ b15
    b4 = b5 ^ b6 ^ b7 ^ b12 ^ b13 ^ b14 ^ b15
    b8 = b9 ^ b10 ^ b11 ^ b12 ^ b13 ^ b14 ^ b15
    b0 = b1 ^ b2 ^ b3 ^ b4 ^ b5 ^ b6 ^ b7 ^ b8 ^ b9 ^ b10 ^ b11 ^ b12 ^ b13 ^ b14 ^ b15
    return (b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15)


def check_a16_syndrome_bits_py(bits16: tuple[int, ...] | list[int]) -> int:
    """Return 0 iff 16-element integer vector has valid Extended Hamming [16, 11, 4] parity."""
    if len(bits16) != 16:
        raise ValueError(f"Expected length 16, got {len(bits16)}")
    b = [int(x) & 1 for x in bits16]
    p0 = sum(b) & 1
    s0 = sum(b[i] for i in range(1, 16, 2)) & 1
    s1 = (sum(b[2:16:4]) + sum(b[3:16:4])) & 1
    s2 = (sum(b[4:8]) + sum(b[12:16])) & 1
    s3 = sum(b[8:16]) & 1
    return 0 if (p0 | s0 | s1 | s2 | s3) == 0 else 1


def build_a16_codebook_list() -> list[tuple[int, ...]]:
    """Build all 2048 Extended Hamming [16, 11, 4] binary codewords in index order."""
    return [encode_hamming16_from_info11(u) for u in range(2048)]


def solve_plastic_phi_d(d: int = QMC_BLOCK_DIM) -> float:
    """Solve x^(d+1) - x - 1 = 0 by safeguarded Newton iterations (x > 1)."""
    if d <= 0:
        raise ValueError(f"d must be positive, got {d}")
    x = 1.0 + 1.0 / float(d)
    for _ in range(80):
        xp = x ** d
        f = xp * x - x - 1.0
        df = float(d + 1) * xp - 1.0
        step = f / df
        x_next = x - step
        if x_next <= 1.0:
            x_next = 0.5 * (1.0 + x)
        x = x_next
        if abs(step) < 1e-15:
            break
    return x


def plastic_phid_alphas(d: int = QMC_BLOCK_DIM) -> list[float]:
    """Low-discrepancy Kronecker multipliers alpha_j = frac(phi_d^(-(j+1))) for j in 0..d-1."""
    phi = solve_plastic_phi_d(d)
    alphas: list[float] = []
    cur = 1.0 / phi
    for _ in range(d):
        alphas.append(cur - math.floor(cur))
        cur /= phi
    return alphas


def _ndtri_py(p: float) -> float:
    """Peter John Acklam rational inverse standard normal CDF (max |err| < 1.15e-9)."""
    if p <= 0.0:
        return -6.0
    if p >= 1.0:
        return 6.0
    a = (
        -3.969683028665376e01,
        2.209460984245205e02,
        -2.759285104469687e02,
        1.383577518672690e02,
        -3.066479806614716e01,
        2.506628277459239e00,
    )
    b = (
        -5.447609879822406e01,
        1.615858368580409e02,
        -1.556989798598866e02,
        6.680131188771972e01,
        -1.328068155288572e01,
    )
    c = (
        -7.784894002430293e-03,
        -3.223964580411365e-01,
        -2.400758277161838e00,
        -2.549732539343734e00,
        4.374664141464968e00,
        2.938163982698783e00,
    )
    d = (
        7.784695709041462e-03,
        3.224671290700398e-01,
        2.445134137142996e00,
        3.754408661907416e00,
    )
    plow = 0.02425
    phigh = 1.0 - plow
    if p < plow:
        q = math.sqrt(-2.0 * math.log(p))
        return (((((c[0] * q + c[1]) * q + c[2]) * q + c[3]) * q + c[4]) * q + c[5]) / (
            (((d[0] * q + d[1]) * q + d[2]) * q + d[3]) * q + 1.0
        )
    if p > phigh:
        q = math.sqrt(-2.0 * math.log(1.0 - p))
        return -(((((c[0] * q + c[1]) * q + c[2]) * q + c[3]) * q + c[4]) * q + c[5]) / (
            (((d[0] * q + d[1]) * q + d[2]) * q + d[3]) * q + 1.0
        )
    q = p - 0.5
    r = q * q
    return (
        (((((a[0] * r + a[1]) * r + a[2]) * r + a[3]) * r + a[4]) * r + a[5]) * q
    ) / (((((b[0] * r + b[1]) * r + b[2]) * r + b[3]) * r + b[4]) * r + 1.0)


def plastic_phid_qmc_block_py(
    seed: int,
    step_idx: int,
    n_pairs: int = N_PAIRS_P,
    block_dim: int = QMC_BLOCK_DIM,
) -> list[list[float]]:
    """Generate 2*P antithetic Block-64 Plastic_PhiD_QMC perturbations of dimension block_dim."""
    alphas = plastic_phid_alphas(block_dim)
    rng = random.Random(int(seed) * 1000003 + int(step_idx) * 9176 + 17)
    shift = [rng.random() for _ in range(block_dim)]
    rows: list[list[float]] = []
    for p in range(n_pairs):
        z_pos = []
        for j in range(block_dim):
            u = (shift[j] + float(p + 1) * alphas[j]) % 1.0
            u = min(1.0 - 1e-6, max(1e-6, u))
            z_pos.append(_ndtri_py(u))
        rows.append(z_pos)
        rows.append([-v for v in z_pos])
    return rows


def mixed_maxrl_fitness_py(
    *,
    delta_nll_cd: float,
    delta_nll_gsm: float,
    maxrl_surrogate_cd: float,
    maxrl_surrogate_gsm: float,
    kl_cd: float,
    kl_gsm: float,
    w_cd: float = W_CD,
    w_gsm: float = W_GSM,
    beta_ver: float = MAXRL_BETA_VER,
    beta_kl: float = MAXRL_BETA_KL,
    kl_cap: float = PROMPT_KL_TRUST_CAP,
    kl_hinge_start: float = PROMPT_KL_HINGE_START,
    kl_hinge_lambda: float = PROMPT_KL_HINGE_LAMBDA,
    gsm_hinge_lambda: float = GSM_HINGE_LAMBDA,
) -> float:
    """Compute smooth OOD-safe multi-task ES perturbation fitness (higher = better)."""
    kl_mean = 0.5 * (float(kl_cd) + float(kl_gsm))
    if not math.isfinite(kl_mean) or kl_mean > float(kl_cap):
        return -1e6 - max(0.0, float(kl_mean) - float(kl_cap)) * 100.0
    nll_gain = float(w_cd) * (-float(delta_nll_cd)) + float(w_gsm) * (-float(delta_nll_gsm))
    ver_gain = float(w_cd) * float(maxrl_surrogate_cd) + float(w_gsm) * float(maxrl_surrogate_gsm)
    gsm_excess = max(0.0, float(delta_nll_gsm))
    kl_excess = max(0.0, kl_mean - float(kl_hinge_start))
    return (
        nll_gain
        + float(beta_ver) * ver_gain
        - float(beta_kl) * kl_mean
        - float(kl_hinge_lambda) * (kl_excess * kl_excess)
        - float(gsm_hinge_lambda) * gsm_excess
    )


def ood_clamp_decision(
    *,
    step_idx: int,
    base_wt2_val: float,
    cur_wt2_val: float,
    best_cd_cal: float,
    cur_cd_cal: float,
    base_gsm_cal: float,
    cur_gsm_cal: float,
    record_steps: tuple[int, ...] = CLAMP_RECORD_ONLY_STEPS,
    action_steps: tuple[int, ...] = CLAMP_ACTION_STEPS,
    cd_tol: float = CD_CAL_TOL,
    gsm_tol: float = GSM_CAL_TOL,
    wt2_cap: float = WT2VAL_DRIFT_CAP,
) -> tuple[str, str]:
    """Return (decision, reason): KEEP_UNCLAMPED vs ROLLBACK_OOD_CLAMP."""
    wt2_drift = float(cur_wt2_val) - float(base_wt2_val)
    cd_regress = float(cur_cd_cal) - float(best_cd_cal)
    gsm_regress = float(cur_gsm_cal) - float(base_gsm_cal)
    violated = (
        (wt2_drift > float(wt2_cap))
        or (cd_regress > float(cd_tol))
        or (gsm_regress > float(gsm_tol))
    )
    if step_idx in record_steps:
        if violated:
            return "KEEP_UNCLAMPED", f"record_only_violation(wt2={wt2_drift:.4f},cd={cd_regress:.4f},gsm={gsm_regress:.4f})"
        return "KEEP_UNCLAMPED", "record_only_ok"
    if step_idx in action_steps:
        if violated:
            return "ROLLBACK_OOD_CLAMP", f"action_rollback(wt2={wt2_drift:.4f},cd={cd_regress:.4f},gsm={gsm_regress:.4f})"
        return "KEEP_UNCLAMPED", "action_step_safe"
    return "KEEP_UNCLAMPED", "non_clamp_step"


def _eval_ast_fraction(node: ast.AST, leaves: list[int]) -> Fraction:
    if isinstance(node, ast.Expression):
        return _eval_ast_fraction(node.body, leaves)
    if isinstance(node, ast.Constant) and isinstance(node.value, int) and not isinstance(node.value, bool):
        leaves.append(int(node.value))
        return Fraction(int(node.value), 1)
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.UAdd, ast.USub)):
        val = _eval_ast_fraction(node.operand, leaves)
        return val if isinstance(node.op, ast.UAdd) else -val
    if isinstance(node, ast.BinOp) and isinstance(node.op, (ast.Add, ast.Sub, ast.Mult, ast.Div)):
        left = _eval_ast_fraction(node.left, leaves)
        right = _eval_ast_fraction(node.right, leaves)
        if isinstance(node.op, ast.Add):
            return left + right
        if isinstance(node.op, ast.Sub):
            return left - right
        if isinstance(node.op, ast.Mult):
            return left * right
        if right == 0:
            raise ZeroDivisionError("Division by zero in AST")
        return left / right
    raise ValueError(f"Disallowed AST node: {type(node).__name__}")


def verify_countdown_completion(text: str, nums: tuple[int, ...] | list[int], target: int) -> tuple[bool, float]:
    """Verify Countdown arithmetic completion safely via AST Fraction + multiset subset."""
    line = text.strip().splitlines()[0] if text.strip() else ""
    if not line:
        return False, 0.0
    if "=" in line:
        lhs = line.split("=", 1)[0].strip()
    else:
        lhs = line.strip()
    lhs = re.sub(r"[^0-9+\-*/()\s]", "", lhs).strip()
    if not lhs:
        return False, 0.0
    try:
        tree = ast.parse(lhs, mode="eval")
        leaves: list[int] = []
        val = _eval_ast_fraction(tree, leaves)
    except (SyntaxError, ValueError, ZeroDivisionError, RecursionError):
        return False, 0.0
    avail = collections.Counter(int(x) for x in nums)
    used = collections.Counter(leaves)
    if len(leaves) < 2:
        return False, 0.0
    for k, cnt in used.items():
        if avail.get(k, 0) < cnt:
            return False, 0.0
    if val == Fraction(int(target), 1):
        return True, 1.0
    dist = abs(float(val) - float(target))
    dense = max(0.0, 1.0 - dist / max(1.0, float(abs(target))))
    return False, round(0.5 * dense, 6)


def _solve_countdown_four(nums: tuple[int, int, int, int], rng: random.Random) -> tuple[int, str] | None:
    """Find a clean integer target in [11, 99] reachable using all 4 numbers."""
    items = [(Fraction(n, 1), str(n)) for n in nums]
    best_hits: list[tuple[int, str]] = []

    def rec(cur: list[tuple[Fraction, str]]) -> None:
        if len(cur) == 1:
            val, expr = cur[0]
            if val.denominator == 1 and 11 <= val.numerator <= 99:
                best_hits.append((int(val.numerator), expr))
            return
        n = len(cur)
        for i in range(n):
            for j in range(i + 1, n):
                a_v, a_e = cur[i]
                b_v, b_e = cur[j]
                rest = [cur[k] for k in range(n) if k != i and k != j]
                cands: list[tuple[Fraction, str]] = [
                    (a_v + b_v, f"({a_e} + {b_e})"),
                    (a_v * b_v, f"({a_e} * {b_e})"),
                    (a_v - b_v, f"({a_e} - {b_e})"),
                    (b_v - a_v, f"({b_e} - {a_e})"),
                ]
                if b_v != 0:
                    cands.append((a_v / b_v, f"({a_e} / {b_e})"))
                if a_v != 0:
                    cands.append((b_v / a_v, f"({b_e} / {a_e})"))
                for nv, ne in cands:
                    if abs(nv.numerator) > 5000 or nv.denominator > 64:
                        continue
                    rec(rest + [(nv, ne)])
                    if len(best_hits) >= 24:
                        return

    rec(items)
    if not best_hits:
        return None
    target_val, expr = best_hits[rng.randrange(len(best_hits))]
    if expr.startswith("(") and expr.endswith(")"):
        expr = expr[1:-1]
    return target_val, expr


def format_countdown_prompt(nums: tuple[int, ...] | list[int], target: int, demos: tuple[dict[str, Any], ...]) -> str:
    lines = [
        "Solve Countdown using +, -, *, / and each number at most once.",
    ]
    for d in demos:
        lines.append(f"Numbers: {list(d['nums'])} Target: {d['target']}")
        lines.append(f"Answer: {d['expr']} = {d['target']}")
    lines.append(f"Numbers: {[int(x) for x in nums]} Target: {int(target)}")
    lines.append("Answer:")
    return "\n".join(lines)


def generate_countdown_splits(
    *,
    n_train: int = 16,
    train_seed: int = 175001,
    n_test: int = 128,
    test_seed: int = 175002,
    n_cal: int = 32,
    cal_seed: int = 175004,
) -> dict[str, list[dict[str, Any]]]:
    """Generate strictly disjoint Countdown train/cal/test splits excluding few-shot demos."""
    demos = _validated_countdown_demos()
    seen: set[tuple[tuple[int, ...], int]] = {
        (tuple(sorted(int(x) for x in d["nums"])), int(d["target"])) for d in demos
    }

    def sample_split(count: int, seed: int, split_name: str) -> list[dict[str, Any]]:
        rng = random.Random(int(seed))
        out: list[dict[str, Any]] = []
        tries = 0
        while len(out) < count:
            tries += 1
            if tries > count * 400:
                raise RuntimeError(f"Failed to sample {count} unique Countdown items for {split_name}")
            nums = tuple(sorted(rng.randint(2, 24) for _ in range(4)))
            solved = _solve_countdown_four(nums, rng)
            if solved is None:
                continue
            target, expr = solved
            sig = (nums, target)
            if sig in seen:
                continue
            ok, rew = verify_countdown_completion(f"{expr} = {target}", nums, target)
            if not ok or rew != 1.0:
                continue
            seen.add(sig)
            shuffled_nums = list(nums)
            rng.shuffle(shuffled_nums)
            prompt = format_countdown_prompt(shuffled_nums, target, demos)
            gold = f" {expr} = {target}"
            out.append(
                {
                    "split": split_name,
                    "idx": len(out),
                    "nums": shuffled_nums,
                    "target": int(target),
                    "expr": expr,
                    "prompt": prompt,
                    "gold": gold,
                    "sig": f"{nums}:{target}",
                }
            )
        return out

    train_items = sample_split(n_train, train_seed, "train")
    cal_items = sample_split(n_cal, cal_seed, "cal")
    test_items = sample_split(n_test, test_seed, "test")
    return {"train": train_items, "cal": cal_items, "test": test_items}


def gsm8k_extract_gold_fraction(answer_text: str) -> Fraction | None:
    m = re.search(r"####\s*([-+]?[0-9][0-9,]*(?:\.[0-9]+)?)", answer_text)
    if not m:
        return None
    s = m.group(1).replace(",", "")
    try:
        return Fraction(s)
    except ValueError:
        return None


def gsm8k_extract_pred_fraction(text: str) -> Fraction | None:
    m = re.search(r"####\s*([-+]?[0-9][0-9,]*(?:\.[0-9]+)?)", text)
    if m:
        try:
            return Fraction(m.group(1).replace(",", ""))
        except ValueError:
            return None
    nums = re.findall(r"[-+]?[0-9][0-9,]*(?:\.[0-9]+)?", text)
    if not nums:
        return None
    try:
        return Fraction(nums[-1].replace(",", ""))
    except ValueError:
        return None


def gsm8k_verify_annotations(answer_text: str) -> tuple[int, int]:
    """Verify <<expr=val>> GSM8K calculator annotations; return (n_total, n_verified)."""
    matches = re.findall(r"<<([^<>]+?)>>", answer_text)
    ok_cnt = 0
    for expr_eq in matches:
        if "=" not in expr_eq:
            continue
        lhs, rhs = expr_eq.split("=", 1)
        lhs_clean = re.sub(r"[^0-9+\-*/().\s]", "", lhs).strip()
        rhs_clean = rhs.replace(",", "").strip()
        if not lhs_clean or not rhs_clean:
            continue
        try:
            expected = Fraction(rhs_clean)
            tree = ast.parse(lhs_clean, mode="eval")
            val = _eval_ast_frac_decimal_safe(tree)
            if abs(val - expected) <= Fraction(1, 1000):
                ok_cnt += 1
        except (SyntaxError, ValueError, ZeroDivisionError):
            continue
    return len(matches), ok_cnt


def _eval_ast_frac_decimal_safe(node: ast.AST) -> Fraction:
    if isinstance(node, ast.Expression):
        return _eval_ast_frac_decimal_safe(node.body)
    if isinstance(node, ast.Constant) and isinstance(node.value, (int, float)) and not isinstance(node.value, bool):
        return Fraction(str(node.value))
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.UAdd, ast.USub)):
        v = _eval_ast_frac_decimal_safe(node.operand)
        return v if isinstance(node.op, ast.UAdd) else -v
    if isinstance(node, ast.BinOp) and isinstance(node.op, (ast.Add, ast.Sub, ast.Mult, ast.Div)):
        l = _eval_ast_frac_decimal_safe(node.left)
        r = _eval_ast_frac_decimal_safe(node.right)
        if isinstance(node.op, ast.Add):
            return l + r
        if isinstance(node.op, ast.Sub):
            return l - r
        if isinstance(node.op, ast.Mult):
            return l * r
        if r == 0:
            raise ZeroDivisionError("Division by zero")
        return l / r
    raise ValueError("Unsupported AST node in GSM8K annotation")


def verify_gsm8k_completion(pred_text: str, gold_frac: Fraction) -> tuple[bool, float]:
    pred = gsm8k_extract_pred_fraction(pred_text)
    if pred is None:
        return False, 0.0
    if pred == gold_frac:
        return True, 1.0
    return False, 0.0


def format_gsm8k_prompt(question: str) -> str:
    return (
        "Solve the grade-school math problem concisely and end with #### <answer>.\n"
        "Question: Natalia sold clips to 48 of her friends in April, and then she sold half as many clips in May. How many clips did Natalia sell altogether in April and May?\n"
        "Answer: Natalia sold 48/2 = 24 clips in May, so 48 + 24 = 72 altogether. #### 72\n"
        f"Question: {question.strip()}\n"
        "Answer:"
    )


def paired_bootstrap_and_perm_items(
    baseline_vals: list[float],
    candidate_vals: list[float],
    *,
    seed: int,
    n_boot: int = 10000,
    higher_is_better_diff: bool = True,
) -> dict[str, Any]:
    """Compute paired mean difference (baseline - candidate if NLL else candidate - baseline) + 95% CI + perm p."""
    n = len(baseline_vals)
    if n == 0 or n != len(candidate_vals):
        raise ValueError(f"Mismatched/empty lengths: {len(baseline_vals)} vs {len(candidate_vals)}")
    if higher_is_better_diff:
        diffs = [float(b) - float(c) for b, c in zip(baseline_vals, candidate_vals)]
    else:
        diffs = [float(c) - float(b) for b, c in zip(baseline_vals, candidate_vals)]
    obs_mean = sum(diffs) / float(n)
    rng = random.Random(int(seed))
    boot_means: list[float] = []
    for _ in range(int(n_boot)):
        s = 0.0
        for _ in range(n):
            s += diffs[rng.randrange(n)]
        boot_means.append(s / float(n))
    boot_means.sort()
    lo_idx = max(0, int(0.025 * len(boot_means)))
    hi_idx = min(len(boot_means) - 1, int(0.975 * len(boot_means)))
    ci_lo = boot_means[lo_idx]
    ci_hi = boot_means[hi_idx]

    abs_obs = abs(obs_mean)
    ge_cnt = 0
    for _ in range(int(n_boot)):
        s_perm = 0.0
        for d in diffs:
            s_perm += d if rng.getrandbits(1) else -d
        if abs(s_perm / float(n)) >= abs_obs:
            ge_cnt += 1
    p_val = float(ge_cnt + 1) / float(n_boot + 1)
    return {
        "n_items": n,
        "seed": int(seed),
        "n_boot": int(n_boot),
        "mean_diff": obs_mean,
        "ci95_lo": ci_lo,
        "ci95_hi": ci_hi,
        "two_sided_perm_p": p_val,
    }


def _arm_spec(arm_name: str) -> dict[str, Any]:
    if arm_name == "H1_L10_27_Anchor":
        return {
            "name": arm_name,
            "layers": list(range(10, 28)),
            "kv_hub_layers": list(range(10, 15)),
            "sanctuary_layers": [],
            "target_projs_by_layer": {
                li: (("q_proj", "k_proj", "v_proj", "o_proj") if li < 15 else ("q_proj", "o_proj"))
                for li in range(10, 28)
            },
            "hoist_prefix_layers": HOIST_PREFIX_LAYERS,
            "expected_n_linears": 46,
            "expected_subspace_d": 638976,
            "use_valves": False,
            "valve_layers": [],
            "expected_valve_tensors": 0,
            "expected_valve_params": 0,
        }
    if arm_name == "H2_KVHub_Sanctuary_CalmValves":
        kv_hub = list(range(10, 15))
        sanc = list(range(25, 34))
        active = kv_hub + sanc
        by_layer = {li: ("q_proj", "k_proj", "v_proj", "o_proj") for li in kv_hub}
        for li in sanc:
            by_layer[li] = ("q_proj", "o_proj", "per_layer_projection")
        return {
            "name": arm_name,
            "layers": active,
            "kv_hub_layers": kv_hub,
            "sanctuary_layers": sanc,
            "target_projs_by_layer": by_layer,
            "hoist_prefix_layers": HOIST_PREFIX_LAYERS,
            "expected_n_linears": 47,
            "expected_subspace_d": 572416,
            "use_valves": True,
            "valve_sigma": SIGMA_VALVE,
            "valve_layers": active,
            "expected_valve_tensors": len(active) * len(VALVE_ATTRS),
            "expected_valve_params": len(active) * (1 + 5 * 1536),
        }
    raise ValueError(f"Unknown ES arm: {arm_name}")


def arm_expected_linear_paths(arm_name: str) -> list[str]:
    """Deterministically enumerate expected module paths for an arm without PyTorch."""
    spec = _arm_spec(arm_name)
    out: list[str] = []
    for li in spec["layers"]:
        for pr in spec["target_projs_by_layer"][li]:
            if pr in ("q_proj", "k_proj", "v_proj", "o_proj"):
                out.append(f"layers.{li}.self_attn.{pr}")
            elif pr == "per_layer_projection":
                out.append(f"layers.{li}.per_layer_projection")
            else:
                raise ValueError(f"Unsupported proj: {pr}")
    if len(out) != int(spec["expected_n_linears"]):
        raise RuntimeError(f"Arm {arm_name} linear count {len(out)} != {spec['expected_n_linears']}")
    return out


def compute_arm_subspace_dim_py(arm_name: str, lora_rank: int = LORA_RANK) -> tuple[int, int]:
    """Compute exact (lora_subspace_d, valve_params) from Gemma-4-E2B-it layer dimensions."""
    spec = _arm_spec(arm_name)
    full_attn_layers = {4, 9, 14, 19, 24, 29, 34}
    d_model = 1536
    ple_dim = 256
    lora_d = 0
    for li in spec["layers"]:
        q_dim = 4096 if li in full_attn_layers else 2048
        kv_dim = 512 if li in full_attn_layers else 256
        for pr in spec["target_projs_by_layer"][li]:
            if pr == "q_proj":
                m, k = q_dim, d_model
            elif pr in ("k_proj", "v_proj"):
                m, k = kv_dim, d_model
            elif pr == "o_proj":
                m, k = d_model, q_dim
            elif pr == "per_layer_projection":
                m, k = d_model, ple_dim
            else:
                raise ValueError(f"Unsupported proj: {pr}")
            lora_d += int(lora_rank) * (m + k)
    valve_d = len(spec["valve_layers"]) * (1 + 5 * d_model) if spec["use_valves"] else 0
    return lora_d, valve_d


def evaluate_stage1_kill_gates(
    *,
    prereg: dict[str, Any],
    h0_metrics: dict[str, Any],
    bos_sanity: dict[str, Any],
    hoist_bench: dict[str, Any],
    arm_seed_metrics: dict[str, list[dict[str, Any]]],
    arm_bootstrap: dict[str, Any],
    governance: dict[str, Any],
) -> dict[str, Any]:
    """Deterministic Stage-1 Kill-Gate evaluator for KG-KS1, KG-KS2, KG-KS3."""
    kg1_cfg = prereg["kill_gates"]["KG-KS1"]
    wt2_cap = float(kg1_cfg["wt2_restored_nll_cap"])
    min_bos_gain = float(kg1_cfg["min_bos_chunk0_improvement_nats"])
    h0_parity_tol = float(kg1_cfg["h0_s182b3_parity_tol"])

    bos_no = float(bos_sanity["wt2_test_chunk0_no_bos_nll"])
    bos_yes = float(bos_sanity["wt2_test_chunk0_with_bos_nll"])
    kg1_checks = {
        "zero_secded": int(h0_metrics["secded_errors"]) == 0,
        "zero_oob": int(h0_metrics["oob_groups"]) == 0,
        "packed_vram_under_5p8gib": float(h0_metrics["peak_vram_mib"]) < MAX_ALLOC_VRAM_MIB,
        "bos_enforced_all_inputs": (
            bool(bos_sanity.get("bos_enforced_all_inputs"))
            and int(bos_sanity.get("bos_token_id", -1)) == GEMMA4_BOS_TOKEN_ID
        ),
        "bos_restores_wt2_chunk0": (bos_no - bos_yes) >= min_bos_gain,
        "h0_wt2_restored_under_cap": float(h0_metrics["wt2_test_nll"]) < wt2_cap,
        "h0_matches_s182b3_anchor": float(governance.get("h0_s182b3_max_diff", 999.0)) <= h0_parity_tol,
    }
    kg1_pass = all(kg1_checks.values())

    kg2_cfg = prereg["kill_gates"]["KG-KS2"]
    max_err_allowed = float(kg2_cfg["max_parity_abs_err"])
    min_speedup = float(kg2_cfg["min_speedup_x"])
    expected_prefix = int(kg2_cfg["expected_prefix_layers"])
    kg2_checks = {
        "prefix_layers_is_10": int(hoist_bench["prefix_layers"]) == expected_prefix,
        "parity_1x_ok": float(hoist_bench["max_abs_err_1x"]) <= max_err_allowed,
        "parity_1x_perturbed_ok": float(hoist_bench["max_abs_err_1x_perturbed"]) <= max_err_allowed,
        "mode3_2x_dropped": bool(hoist_bench.get("mode3_2x_dropped")) is True,
        "speedup_ok": float(hoist_bench["ab_ba_median_speedup_x"]) >= min_speedup,
    }
    kg2_pass = all(kg2_checks.values())

    h0_cd_nll = float(h0_metrics["cd_test_gt_nll"])
    h0_wt2_nll = float(h0_metrics["wt2_test_nll"])
    h0_gsm_nll = float(h0_metrics["gsm8k_ood_gold_nll"])
    h1_runs = arm_seed_metrics["H1_L10_27_Anchor"]
    h2_runs = arm_seed_metrics["H2_KVHub_Sanctuary_CalmValves"]
    if len(h1_runs) != len(SEEDS) or len(h2_runs) != len(SEEDS):
        raise ValueError("Expected 3 seed runs for both H1_L10_27_Anchor and H2_KVHub_Sanctuary_CalmValves")

    kg3_cfg = prereg["kill_gates"]["KG-KS3"]
    cd_nll_max = float(kg3_cfg["cd_nll_max"])
    cd_pass1_min = float(kg3_cfg["cd_pass1_min"])
    gsm_drift_max = float(kg3_cfg["gsm_nll_drift_max"])
    wt2_mean_drift_max = float(kg3_cfg["wt2_nll_drift_max"])
    wt2_seed_drift_max = float(kg3_cfg["wt2_seed_drift_max"])

    h1_summary = {
        "mean_cd_test_gt_nll": statistics.mean(float(r["cd_test_gt_nll"]) for r in h1_runs),
        "mean_cd_test_pass_rate": statistics.mean(float(r["cd_test_pass_rate"]) for r in h1_runs),
        "mean_wt2_test_drift": statistics.mean(float(r["wt2_test_nll"]) - h0_wt2_nll for r in h1_runs),
        "mean_gsm8k_ood_nll_drift": statistics.mean(float(r["gsm8k_ood_gold_nll"]) - h0_gsm_nll for r in h1_runs),
        "cal_selected_gsm8k_ood_nll_drift": statistics.mean(
            float(r["cal_selected_gsm8k_ood_gold_nll"]) - h0_gsm_nll for r in h1_runs
        ),
    }

    h2_mean_cd = statistics.mean(float(r["cd_test_gt_nll"]) for r in h2_runs)
    h2_mean_pass = statistics.mean(float(r["cd_test_pass_rate"]) for r in h2_runs)
    h2_mean_wt2_drift = statistics.mean(float(r["wt2_test_nll"]) - h0_wt2_nll for r in h2_runs)
    h2_mean_gsm_drift = statistics.mean(float(r["gsm8k_ood_gold_nll"]) - h0_gsm_nll for r in h2_runs)
    h2_cal_gsm_drift = statistics.mean(
        float(r["cal_selected_gsm8k_ood_gold_nll"]) - h0_gsm_nll for r in h2_runs
    )

    h2_checks = {
        "beats_h0_all_3_seeds": all(float(r["cd_test_gt_nll"]) < h0_cd_nll for r in h2_runs),
        "beats_h1_all_3_seeds": all(
            float(r2["cd_test_gt_nll"]) < float(r1["cd_test_gt_nll"])
            for r2, r1 in zip(h2_runs, h1_runs)
        ),
        "item_ci95_pos_vs_h0": float(arm_bootstrap["h2_vs_h0_cd_nll"]["ci95_lo"]) > 0.0,
        "mean_cd_gt_nll_lt_1p28": h2_mean_cd < cd_nll_max,
        "mean_cd_pass1_ge_0p15": h2_mean_pass >= cd_pass1_min,
        "mean_gsm_drift_le_neg0p06": (h2_mean_gsm_drift <= gsm_drift_max) and (h2_cal_gsm_drift <= gsm_drift_max),
        "mean_wt2_drift_le_0p00": h2_mean_wt2_drift <= wt2_mean_drift_max,
        "wt2_drift_all_seeds_le_0p15": all(
            (float(r["wt2_test_nll"]) - h0_wt2_nll) <= wt2_seed_drift_max for r in h2_runs
        ),
        "zero_sidecar_bytes": all(int(r["sidecar_bytes"]) == 0 for r in h2_runs),
    }
    h2_pass = all(h2_checks.values())
    h2_summary = {
        "pass": h2_pass,
        "checks": h2_checks,
        "mean_cd_test_gt_nll": h2_mean_cd,
        "mean_cd_test_pass_rate": h2_mean_pass,
        "mean_wt2_test_drift": h2_mean_wt2_drift,
        "mean_gsm8k_ood_nll_drift": h2_mean_gsm_drift,
        "cal_selected_gsm8k_ood_nll_drift": h2_cal_gsm_drift,
    }

    gov_checks = {
        "zero_backprop_bytes": int(governance["backprop_bytes"]) == 0,
        "zero_sidecar_bytes": int(governance["sidecar_bytes"]) == 0,
        "zero_secded": int(governance["total_secded_errors"]) == 0,
        "zero_oob": int(governance["total_oob_groups"]) == 0,
        "alloc_vram_le_5p8gib": float(governance["overall_peak_allocated_mib"]) <= MAX_ALLOC_VRAM_MIB,
        "reserved_vram_lt_6p0gib": float(governance["overall_peak_reserved_mib"]) < MAX_RESERVED_VRAM_MIB,
        "wall_le_600s": float(governance["gpu_wall_clock_s"]) <= MAX_WALL_S,
        "weights_in_expedition_zero": int(governance["weights_stored_in_expedition"]) == 0,
        "no_claude": bool(governance["no_claude_on_rl_or_inference"]) is True,
        "staging_reload_parity_ok": float(governance["staging_reload_max_diff"]) <= max_err_allowed,
        "staging_zero_secded": int(governance["staging_secded_errors"]) == 0,
        "upload_authorized_false": governance.get("upload_authorized") is False,
        "teardown_allocated_zero": int(governance["teardown_allocated_bytes"]) == 0,
    }
    kg3_pass = h2_pass and all(gov_checks.values())

    n_pass = int(kg1_pass) + int(kg2_pass) + int(kg3_pass)
    if n_pass == 3:
        overall = "PROMOTE_TO_STAGE2"
    elif n_pass >= 1:
        overall = "PARTIAL_PROMOTE_SELECTIVE"
    else:
        overall = "KILL_FALSIFIED"

    winner_arm = (
        "H2_KVHub_Sanctuary_CalmValves"
        if h2_mean_cd <= h1_summary["mean_cd_test_gt_nll"]
        else "H1_L10_27_Anchor"
    )

    return {
        "KG-KS1": {"verdict": "PASS" if kg1_pass else "KILL_FALSIFIED", "checks": kg1_checks},
        "KG-KS2": {"verdict": "PASS" if kg2_pass else "KILL_FALSIFIED", "checks": kg2_checks},
        "KG-KS3": {
            "verdict": "PASS" if kg3_pass else "KILL_FALSIFIED",
            "h1_anchor": h1_summary,
            "h2_kv_sanctuary_calm_valves": h2_summary,
            "governance_checks": gov_checks,
        },
        "winning_arm": winner_arm,
        "passed_gates_count": n_pass,
        "overall_stage1_verdict": overall,
    }


def _resolve_pinned_path(entry: dict[str, Any]) -> Path:
    if "path_rel_home" in entry:
        return Path.home() / str(entry["path_rel_home"])
    if "path" in entry:
        return TRACK_DIR.parent / str(entry["path"])
    raise ValueError(f"Invalid pinned anchor entry: {entry}")


def _find_cached_dataset_parquets() -> dict[str, Path]:
    hf_hub = Path.home() / ".cache" / "huggingface" / "hub"
    gsm_snap = hf_hub / "datasets--openai--gsm8k" / "snapshots"
    wt_snap = hf_hub / "datasets--Salesforce--wikitext" / "snapshots"
    gsm_trains = sorted(gsm_snap.glob("*/main/train-00000-of-00001.parquet"))
    gsm_tests = sorted(gsm_snap.glob("*/main/test-00000-of-00001.parquet"))
    wt_tests = sorted(wt_snap.glob("*/wikitext-2-raw-v1/test-00000-of-00001.parquet"))
    wt_vals = sorted(wt_snap.glob("*/wikitext-2-raw-v1/validation-00000-of-00001.parquet"))
    if not (gsm_trains and gsm_tests and wt_tests and wt_vals):
        raise FileNotFoundError("Missing cached GSM8K or WikiText-2 parquet files in HF hub cache")
    return {
        "gsm8k_main_train_parquet": gsm_trains[-1],
        "gsm8k_main_test_parquet": gsm_tests[-1],
        "wikitext2_raw_test_parquet": wt_tests[-1],
        "wikitext2_raw_validation_parquet": wt_vals[-1],
    }


def verify_prereg_and_anchors(
    prereg_path: Path = PREREG_PATH,
    *,
    verify_large_safetensors: bool = True,
) -> dict[str, Any]:
    """Verify preregistration invariants, pinned file SHA-256s, S182b3 anchor, and sanctuary law."""
    prereg = read_json_nofollow(prereg_path)
    if prereg.get("prereg_id") != PREREG_ID or prereg.get("track_id") != TRACK_ID:
        raise ValueError("Preregistration header mismatch")
    gov = prereg["hardware_and_governance_invariants"]
    if (
        gov.get("energy_power_status") != "UNCONTROLLED_LAPTOP_NOT_CLAIMED"
        or gov.get("upload_authorized") is not False
        or int(gov.get("weights_stored_in_expedition", -1)) != 0
        or gov.get("no_claude_on_rl_or_inference") is not True
        or int(gov.get("backprop_bytes", -1)) != 0
        or int(gov.get("sidecar_bytes", -1)) != 0
        or float(gov.get("max_peak_vram_mib", 0.0)) > MAX_ALLOC_VRAM_MIB
        or float(gov.get("max_peak_reserved_vram_mib", 0.0)) > MAX_RESERVED_VRAM_MIB
        or float(gov.get("max_wall_clock_s", 0.0)) > MAX_WALL_S
    ):
        raise ValueError("Preregistration governance invariants violated")

    model_pin = prereg["target_model_pin"]
    if int(model_pin.get("bos_token_id", -1)) != GEMMA4_BOS_TOKEN_ID:
        raise ValueError(f"Preregistration bos_token_id != {GEMMA4_BOS_TOKEN_ID}")
    es_cfg = prereg["es_protocol"]
    if es_cfg.get("hoist_mode") != "1x_exact_only":
        raise ValueError("Preregistration hoist_mode must be 1x_exact_only")
    if int(es_cfg.get("hoist_prefix_layers", -1)) != HOIST_PREFIX_LAYERS:
        raise ValueError(f"Preregistration hoist_prefix_layers != {HOIST_PREFIX_LAYERS}")
    if (
        abs(float(es_cfg.get("sigma_valve", -1.0)) - SIGMA_VALVE) > 1e-12
        or abs(float(es_cfg.get("valve_sigma", -1.0)) - SIGMA_VALVE) > 1e-12
    ):
        raise ValueError(f"Preregistration valve_sigma/sigma_valve must equal {SIGMA_VALVE}")

    for arm_name in ("H1_L10_27_Anchor", "H2_KVHub_Sanctuary_CalmValves"):
        spec = _arm_spec(arm_name)
        arm_cfg = es_cfg["arms"][arm_name]
        lora_d, valve_d = compute_arm_subspace_dim_py(arm_name)
        if (
            int(arm_cfg["n_linears"]) != int(spec["expected_n_linears"])
            or int(arm_cfg["subspace_d"]) != lora_d
            or int(arm_cfg["valve_n_params"]) != valve_d
            or int(arm_cfg["hoist_prefix_layers"]) != HOIST_PREFIX_LAYERS
        ):
            raise ValueError(f"Arm {arm_name} preregistration geometry mismatch: lora={lora_d}, valve={valve_d}")
        if arm_name == "H2_KVHub_Sanctuary_CalmValves":
            if abs(float(arm_cfg.get("valve_sigma", -1.0)) - SIGMA_VALVE) > 1e-12:
                raise ValueError(f"H2 arm valve_sigma != {SIGMA_VALVE}")

    anchor_hashes: dict[str, str] = {}
    for name, meta in prereg["pinned_anchors_sha256"].items():
        p = _resolve_pinned_path(meta)
        actual = sha256_file(p, allow_hf_cache=("path_rel_home" in meta))
        expected = str(meta["sha256"])
        if actual != expected:
            raise ValueError(f"Pinned anchor SHA-256 mismatch for {name} ({p}): {actual} != {expected}")
        anchor_hashes[name] = actual

    model_dir = Path.home() / str(model_pin["cache_rel_home"])
    st_path = model_dir / "model.safetensors"
    st_resolved = _resolve_hf_cache_file(st_path)
    if int(st_resolved.stat().st_size) != 10246621918:
        raise ValueError(f"model.safetensors size mismatch: {st_resolved.stat().st_size}")
    if verify_large_safetensors:
        st_actual = sha256_file(st_path, allow_hf_cache=True)
        if st_actual != str(model_pin["model_safetensors_sha256"]):
            raise ValueError(f"model.safetensors SHA-256 mismatch: {st_actual}")

    ds_paths = _find_cached_dataset_parquets()
    for ds_key, expected_sha in prereg["external_data_sha256"].items():
        actual_sha = sha256_file(ds_paths[ds_key], allow_hf_cache=True)
        if actual_sha != str(expected_sha):
            raise ValueError(f"Dataset SHA-256 mismatch for {ds_key}: {actual_sha} != {expected_sha}")

    prep_path = _resolve_pinned_path(prereg["pinned_anchors_sha256"]["s182_cpu_prep_measurements"])
    prep_json = read_json_nofollow(prep_path)
    snr_gen = list(prep_json["laminar_trajectory_35L"]["general_8x256"]["trajectory"]["per_layer"]["step_norm_rel"])
    snr_cd = list(prep_json["laminar_trajectory_35L"]["countdown_16"]["trajectory"]["per_layer"]["step_norm_rel"])
    tau = float(es_cfg["sanctuary_step_norm_rel_tau"])
    first_shared = int(model_pin["first_kv_shared_layer_idx"])
    sel_gen = select_laminar_sanctuary_layers(snr_gen, first_shared=first_shared, tau=tau)
    sel_cd = select_laminar_sanctuary_layers(snr_cd, first_shared=first_shared, tau=tau)
    expected_sanc = list(es_cfg["sanctuary_layers"])
    if sel_gen != expected_sanc or sel_cd != expected_sanc:
        raise ValueError(f"Sanctuary selector mismatch: gen={sel_gen}, cd={sel_cd}, expected={expected_sanc}")
    ultra_layers = list(es_cfg["ultra_laminar_sanctuary_layers"])
    ultra_cap = float(es_cfg["ultra_laminar_max_snr"])
    max_ultra_gen = max(float(snr_gen[i]) for i in ultra_layers)
    max_ultra_cd = max(float(snr_cd[i]) for i in ultra_layers)
    if max_ultra_gen > ultra_cap or max_ultra_cd > ultra_cap:
        raise ValueError(f"Ultra-laminar L25..33 SNR cap violated: gen={max_ultra_gen}, cd={max_ultra_cd}")

    return {
        "prereg": prereg,
        "prereg_sha256": sha256_file(prereg_path),
        "model_dir": str(model_dir),
        "anchor_hashes": anchor_hashes,
        "sanctuary_layers_verified": sel_gen,
        "ultra_laminar_layers_verified": ultra_layers,
        "ultra_laminar_max_snr": {"gen": round(max_ultra_gen, 6), "cd": round(max_ultra_cd, 6)},
        "dataset_paths": {k: str(v) for k, v in ds_paths.items()},
    }


def load_pinned_s182b3_h1_reference(verified: dict[str, Any]) -> dict[str, Any]:
    """Load and verify S182b3 pinned H0_Base_A16 + 3-seed H1_L10_27_G1_Anchor reference."""
    prereg = verified["prereg"]
    anchors = prereg["pinned_anchors_sha256"]
    v3_path = _resolve_pinned_path(anchors["s182b3_stage1_verdict"])
    v3 = read_json_nofollow(v3_path)
    if v3.get("track_id") != "TRACK-S182B3":
        raise ValueError(f"Unexpected S182b3 verdict track_id: {v3.get('track_id')}")
    if v3.get("prereg_sha256") != verified["anchor_hashes"]["s182b3_prereg"]:
        raise ValueError("S182b3 verdict prereg_sha256 mismatch against pinned s182b3_prereg")
    if (
        v3["dataset_provenance"]["gsm8k_ood_selection_sha256"]
        != prereg["datasets_disjoint"]["ood_gsm8k_heldout"]["expected_selection_sha256"]
    ):
        raise ValueError("S182b3 verdict gsm8k_ood_selection_sha256 mismatch")
    if (
        v3["kill_gates"]["KG-KS1"]["verdict"] != "PASS"
        or v3["kill_gates"]["KG-KS2"]["verdict"] != "PASS"
    ):
        raise ValueError("S182b3 reference did not pass KG-KS1 and KG-KS2")

    raw_h1 = v3["arm_seed_metrics"]["H1_L10_27_G1_Anchor"]
    if len(raw_h1) != len(SEEDS):
        raise ValueError(f"Expected {len(SEEDS)} H1 runs in S182b3 reference, got {len(raw_h1)}")
    h1_runs: list[dict[str, Any]] = []
    for expected_seed, row in zip(SEEDS, raw_h1):
        if int(row.get("seed", -1)) != int(expected_seed):
            raise ValueError(f"S182b3 H1 seed order mismatch: {row.get('seed')} != {expected_seed}")
        if (
            len(row.get("cd_test_item_nlls", [])) != 128
            or len(row.get("cd_test_item_passes", [])) != 128
            or len(row.get("gsm8k_ood_item_nlls", [])) != 64
            or len(row.get("gsm8k_ood_item_passes", [])) != 64
        ):
            raise ValueError(f"S182b3 H1 seed {expected_seed} missing full per-item arrays")
        norm_row = dict(row)
        norm_row["arm"] = "H1_L10_27_Anchor"
        norm_row["reference_source"] = "TRACK-S182B3:H1_L10_27_G1_Anchor"
        h1_runs.append(norm_row)

    return {
        "h0_baseline": dict(v3["h0_baseline"]),
        "h1_runs": h1_runs,
        "s182b3_verdict_sha256": verified["anchor_hashes"]["s182b3_stage1_verdict"],
        "s182b3_prereg_sha256": verified["anchor_hashes"]["s182b3_prereg"],
    }


def verify_live_h0_matches_s182b3(
    h0_live: dict[str, Any],
    h0_ref: dict[str, Any],
    *,
    tol: float = H0_S182B3_PARITY_TOL,
) -> dict[str, float]:
    """Verify live H0_Base_A16 matches pinned S182b3 H0_Base_A16 before comparing against S182b3 H1."""
    diffs: dict[str, float] = {}
    for key in (
        "wt2_test_nll",
        "cd_test_gt_nll",
        "cd_test_pass_rate",
        "gsm8k_ood_gold_nll",
        "gsm8k_ood_pass_rate",
        "global_fro_mse",
    ):
        d = abs(float(h0_live[key]) - float(h0_ref[key]))
        diffs[key] = d
        if d > float(tol):
            raise ValueError(
                f"Live H0_Base_A16 diverged from pinned S182b3 H0 on {key}: "
                f"{h0_live[key]} vs {h0_ref[key]} (diff={d} > tol={tol})"
            )
    if int(h0_live["secded_errors"]) != 0 or int(h0_live["oob_groups"]) != 0:
        raise ValueError("Live H0_Base_A16 has nonzero SECDED or OOB errors")
    return diffs


def run_cpu_selftest() -> dict[str, Any]:
    """Deterministic zero-torch Stage-1 CPU selftest (bit-identical across 3x -I, < 400 MiB RAM)."""
    verified = verify_prereg_and_anchors(PREREG_PATH, verify_large_safetensors=False)
    h1_ref = load_pinned_s182b3_h1_reference(verified)
    cb = build_a16_codebook_list()
    if len(cb) != 2048:
        raise RuntimeError(f"Expected 2048 A_16 codewords, got {len(cb)}")
    syn_sum = sum(check_a16_syndrome_bits_py(c) for c in cb)
    if syn_sum != 0 or len(set(cb)) != 2048:
        raise RuntimeError(f"Invalid A_16 codebook: syn_sum={syn_sum}")

    phi64 = solve_plastic_phi_d(64)
    resid_phi = abs(phi64 ** 65 - phi64 - 1.0)
    if resid_phi > 1e-11:
        raise RuntimeError(f"Plastic phi_64 root inaccurate: {resid_phi}")
    qmc = plastic_phid_qmc_block_py(seed=1751, step_idx=0, n_pairs=N_PAIRS_P, block_dim=64)
    antithetic_max = max(abs(a + b) for p in range(N_PAIRS_P) for a, b in zip(qmc[2 * p], qmc[2 * p + 1]))
    if len(qmc) != 2 * N_PAIRS_P or antithetic_max > 1e-15:
        raise RuntimeError(f"Antithetic QMC symmetry failed: {antithetic_max}")

    etas = [round(eta_schedule(s), 10) for s in range(N_UPDATES)]
    if abs(etas[0] - ETA_MAX) > 1e-12 or abs(etas[-1] - ETA_MIN) > 1e-12:
        raise RuntimeError(f"Unexpected cosine eta endpoints: {etas}")

    h1_paths = arm_expected_linear_paths("H1_L10_27_Anchor")
    h2_paths = arm_expected_linear_paths("H2_KVHub_Sanctuary_CalmValves")
    h1_lora, h1_valve = compute_arm_subspace_dim_py("H1_L10_27_Anchor")
    h2_lora, h2_valve = compute_arm_subspace_dim_py("H2_KVHub_Sanctuary_CalmValves")
    if len(h1_paths) != 46 or h1_lora != 638976 or h1_valve != 0:
        raise RuntimeError(f"H1 geometry mismatch: {len(h1_paths)}, {h1_lora}, {h1_valve}")
    if len(h2_paths) != 47 or h2_lora != 572416 or h2_valve != 107534:
        raise RuntimeError(f"H2 geometry mismatch: {len(h2_paths)}, {h2_lora}, {h2_valve}")
    if any("down_proj" in p for p in h2_paths) or any(
        any(f"layers.{li}." in p for li in range(15, 25)) for p in h2_paths
    ):
        raise RuntimeError("H2 must exclude 12288-wide down_proj and L15..24 mid-cliffs")

    class _MockOmitBosTok:
        bos_token_id = 2

        def encode(self, text: str, add_special_tokens: bool = True) -> list[int]:
            return [101 + (ord(ch) % 50) for ch in text[:6]]

    ids_fixed = encode_gemma4_with_bos(_MockOmitBosTok(), "Hello Gemma4")
    assert_sequence_has_bos(ids_fixed, bos_id=GEMMA4_BOS_TOKEN_ID, label="cpu_selftest")
    wt2_wins, wt2_raw0 = tokenize_wt2_windows_with_bos(
        list(range(100, 900)), n_chunks=4, seq_len=16, seed=175003
    )
    if len(wt2_wins) != 4 or any(w[0] != 2 or len(w) != 16 for w in wt2_wins) or wt2_raw0[0] == 2:
        raise RuntimeError("WT2 BOS chunking invariant failed")

    cd = generate_countdown_splits()
    sets = {k: {item["sig"] for item in v} for k, v in cd.items()}
    if sets["train"] & sets["cal"] or sets["train"] & sets["test"] or sets["cal"] & sets["test"]:
        raise RuntimeError("Countdown split overlap detected")
    ok_cd, rew_cd = verify_countdown_completion("(10 + 5) * 2 = 30", [10, 5, 2, 7], 30)
    bad_dup, _ = verify_countdown_completion("10 + 10 + 10 = 30", [10, 5, 2, 7], 30)
    if not ok_cd or rew_cd != 1.0 or bad_dup:
        raise RuntimeError("Countdown AST verifier edge check failed")

    n_ann, n_ann_ok = gsm8k_verify_annotations("A has <<12+8=20>>20 and <<20*2=40>>40.\n#### 40")
    ok_gsm, _ = verify_gsm8k_completion("Answer is #### 40", Fraction(40, 1))
    if n_ann != 2 or n_ann_ok != 2 or not ok_gsm:
        raise RuntimeError("GSM8K verifier check failed")

    fit_ok = mixed_maxrl_fitness_py(
        delta_nll_cd=-0.05,
        delta_nll_gsm=-0.01,
        maxrl_surrogate_cd=0.20,
        maxrl_surrogate_gsm=0.05,
        kl_cd=0.28,
        kl_gsm=0.28,
    )
    fit_kl_over = mixed_maxrl_fitness_py(
        delta_nll_cd=-0.20,
        delta_nll_gsm=-0.20,
        maxrl_surrogate_cd=1.0,
        maxrl_surrogate_gsm=1.0,
        kl_cd=0.70,
        kl_gsm=0.70,
    )
    if fit_ok <= -10.0 or fit_kl_over > -1e5:
        raise RuntimeError(f"Fitness smooth trust check failed: fit_ok={fit_ok}, fit_kl_over={fit_kl_over}")

    dec_rec, _ = ood_clamp_decision(
        step_idx=2, base_wt2_val=2.5, cur_wt2_val=2.7, best_cd_cal=0.5, cur_cd_cal=0.6, base_gsm_cal=0.6, cur_gsm_cal=0.7
    )
    dec_act, _ = ood_clamp_decision(
        step_idx=4, base_wt2_val=2.5, cur_wt2_val=2.65, best_cd_cal=0.5, cur_cd_cal=0.5, base_gsm_cal=0.6, cur_gsm_cal=0.6
    )
    if dec_rec != "KEEP_UNCLAMPED" or dec_act != "ROLLBACK_OOD_CLAMP":
        raise RuntimeError(f"Clamp decision check failed: {dec_rec}, {dec_act}")

    boot = paired_bootstrap_and_perm_items([1.0] * 32, [0.9] * 32, seed=183702, n_boot=500)
    if abs(boot["mean_diff"] - 0.1) > 1e-12 or boot["ci95_lo"] <= 0.0:
        raise RuntimeError(f"Bootstrap check failed: {boot}")

    summary = {
        "schema": "aletheia.s182b4.cpu_selftest.v1",
        "track_id": TRACK_ID,
        "queue_id": QUEUE_ID,
        "prereg_sha256": verified["prereg_sha256"],
        "s182b3_verdict_sha256": h1_ref["s182b3_verdict_sha256"],
        "h1_ref_mean_cd_nll": round(statistics.mean(float(r["cd_test_gt_nll"]) for r in h1_ref["h1_runs"]), 6),
        "ultra_laminar_layers": verified["ultra_laminar_layers_verified"],
        "ultra_laminar_max_snr": verified["ultra_laminar_max_snr"],
        "h1_dims": {"linears": len(h1_paths), "lora_d": h1_lora, "valve_d": h1_valve},
        "h2_dims": {"linears": len(h2_paths), "lora_d": h2_lora, "valve_d": h2_valve, "sigma_valve": SIGMA_VALVE},
        "a16_codebook_size": len(cb),
        "phi_64": round(phi64, 12),
        "eta_schedule": etas,
        "n_updates": N_UPDATES,
        "n_pairs_p": N_PAIRS_P,
        "bos_token_id_enforced": GEMMA4_BOS_TOKEN_ID,
        "hoist_mode": "1x_exact_only",
        "hoist_prefix_layers": HOIST_PREFIX_LAYERS,
        "hoist_skip_fraction": round(float(HOIST_PREFIX_LAYERS) / 35.0, 4),
        "max_alloc_vram_mib": MAX_ALLOC_VRAM_MIB,
        "max_reserved_vram_mib": MAX_RESERVED_VRAM_MIB,
        "max_wall_s": MAX_WALL_S,
        "countdown_counts": {k: len(v) for k, v in cd.items()},
        "fit_smooth_kl28": round(fit_ok, 8),
        "status": "PASS",
    }
    _ensure_no_nan_recursive(summary)
    return summary


# ---------------------------------------------------------------------------
# PyTorch + Gemma-4 + SiliQuant A_16-BlockH4 + T_mem + L0..L9 1x Hoist + FT_PIWL + FP32 Valves
# ---------------------------------------------------------------------------

def _import_torch_stack() -> dict[str, Any]:
    os.environ.setdefault("PYTORCH_CUDA_ALLOC_CONF", "expandable_segments:True")
    import torch
    import torch.nn as nn
    import torch.nn.functional as F
    from safetensors import safe_open
    from safetensors.torch import load_file, save_file
    from transformers import AutoTokenizer, Gemma4TextConfig, Gemma4TextModel
    from transformers.models.gemma4.modeling_gemma4 import (
        Gemma4TextRotaryEmbedding,
        KVSharingDict,
        create_causal_mask,
        create_sliding_window_causal_mask,
    )
    import pyarrow.parquet as pq

    return {
        "torch": torch,
        "nn": nn,
        "F": F,
        "safe_open": safe_open,
        "load_file": load_file,
        "save_file": save_file,
        "AutoTokenizer": AutoTokenizer,
        "Gemma4TextConfig": Gemma4TextConfig,
        "Gemma4TextModel": Gemma4TextModel,
        "Gemma4TextRotaryEmbedding": Gemma4TextRotaryEmbedding,
        "KVSharingDict": KVSharingDict,
        "create_causal_mask": create_causal_mask,
        "create_sliding_window_causal_mask": create_sliding_window_causal_mask,
        "pq": pq,
    }


def _sylvester_hadamard_torch(d: int, device: Any, torch: Any) -> Any:
    h = torch.tensor([[1.0]], device=device, dtype=torch.float32)
    while int(h.shape[0]) < d:
        h = torch.cat([torch.cat([h, h], dim=1), torch.cat([h, -h], dim=1)], dim=0)
    return h / math.sqrt(float(d))


def _a16_codebook_tensors(device: Any, torch: Any) -> tuple[Any, Any, Any]:
    cb_list = build_a16_codebook_list()
    cw_i8 = torch.tensor(cb_list, dtype=torch.int8, device=device)
    cw_f32 = cw_i8.to(torch.float32)
    cw_f16 = cw_f32.to(torch.float16) if str(device).startswith("cuda") else cw_f32
    return cw_i8, cw_f16, cw_f32


def check_a16_syndrome_errors_torch(y_int: Any, torch: Any) -> int:
    if int(y_int.numel()) == 0:
        return 0
    bits = (y_int.reshape(-1, 16) & 1).to(torch.int32)
    p0 = bits.sum(dim=1) & 1
    s0 = bits[:, 1::2].sum(dim=1) & 1
    s1 = (bits[:, 2::4].sum(dim=1) + bits[:, 3::4].sum(dim=1)) & 1
    s2 = (bits[:, 4:8].sum(dim=1) + bits[:, 12:16].sum(dim=1)) & 1
    s3 = bits[:, 8:16].sum(dim=1) & 1
    return int(((p0 | s0 | s1 | s2 | s3) != 0).sum().item())


def _pack_hamming11_torch(bits16: Any, torch: Any) -> Any:
    n_blk = int(bits16.shape[0])
    dev = bits16.device
    info_idx = torch.tensor(A16_INFO_POSITIONS, device=dev, dtype=torch.long)
    info = bits16.index_select(1, info_idx).to(torch.int64)
    shifts = torch.arange(11, device=dev, dtype=torch.int64)
    u11 = (info << shifts.unsqueeze(0)).sum(dim=1)
    rem = n_blk % 8
    if rem != 0:
        u11 = torch.cat([u11, torch.zeros(8 - rem, device=dev, dtype=torch.int64)], dim=0)
    grp = u11.reshape(-1, 8)
    lo44 = grp[:, 0] | (grp[:, 1] << 11) | (grp[:, 2] << 22) | (grp[:, 3] << 33)
    hi44 = grp[:, 4] | (grp[:, 5] << 11) | (grp[:, 6] << 22) | (grp[:, 7] << 33)
    out = torch.empty((grp.shape[0], 11), device=dev, dtype=torch.uint8)
    out[:, 0] = (lo44 & 0xFF).to(torch.uint8)
    out[:, 1] = ((lo44 >> 8) & 0xFF).to(torch.uint8)
    out[:, 2] = ((lo44 >> 16) & 0xFF).to(torch.uint8)
    out[:, 3] = ((lo44 >> 24) & 0xFF).to(torch.uint8)
    out[:, 4] = ((lo44 >> 32) & 0xFF).to(torch.uint8)
    out[:, 5] = (((lo44 >> 40) & 0x0F) | ((hi44 & 0x0F) << 4)).to(torch.uint8)
    out[:, 6] = ((hi44 >> 4) & 0xFF).to(torch.uint8)
    out[:, 7] = ((hi44 >> 12) & 0xFF).to(torch.uint8)
    out[:, 8] = ((hi44 >> 20) & 0xFF).to(torch.uint8)
    out[:, 9] = ((hi44 >> 28) & 0xFF).to(torch.uint8)
    out[:, 10] = ((hi44 >> 36) & 0xFF).to(torch.uint8)
    return out.reshape(-1)


def _unpack_hamming11_torch(qham11: Any, n_blk: int, cw_i8: Any | None, torch: Any) -> Any:
    n_groups = (n_blk + 7) // 8
    raw = qham11.reshape(n_groups, 11).to(torch.int64)
    lo44 = (
        raw[:, 0]
        | (raw[:, 1] << 8)
        | (raw[:, 2] << 16)
        | (raw[:, 3] << 24)
        | (raw[:, 4] << 32)
        | ((raw[:, 5] & 0x0F) << 40)
    )
    hi44 = (
        ((raw[:, 5] >> 4) & 0x0F)
        | (raw[:, 6] << 4)
        | (raw[:, 7] << 12)
        | (raw[:, 8] << 20)
        | (raw[:, 9] << 28)
        | (raw[:, 10] << 36)
    )
    u11 = torch.stack(
        [
            lo44 & 0x7FF,
            (lo44 >> 11) & 0x7FF,
            (lo44 >> 22) & 0x7FF,
            (lo44 >> 33) & 0x7FF,
            hi44 & 0x7FF,
            (hi44 >> 11) & 0x7FF,
            (hi44 >> 22) & 0x7FF,
            (hi44 >> 33) & 0x7FF,
        ],
        dim=1,
    ).reshape(-1)
    if u11.shape[0] > n_blk:
        if bool((u11[n_blk:] != 0).any().item()):
            raise ValueError("Non-zero padding bits in qham11")
        u11 = u11[:n_blk]
    if cw_i8 is not None:
        return cw_i8.index_select(0, u11).to(torch.int16)
    b3 = (u11 >> 0) & 1
    b5 = (u11 >> 1) & 1
    b6 = (u11 >> 2) & 1
    b7 = (u11 >> 3) & 1
    b9 = (u11 >> 4) & 1
    b10 = (u11 >> 5) & 1
    b11 = (u11 >> 6) & 1
    b12 = (u11 >> 7) & 1
    b13 = (u11 >> 8) & 1
    b14 = (u11 >> 9) & 1
    b15 = (u11 >> 10) & 1
    b1 = b3 ^ b5 ^ b7 ^ b9 ^ b11 ^ b13 ^ b15
    b2 = b3 ^ b6 ^ b7 ^ b10 ^ b11 ^ b14 ^ b15
    b4 = b5 ^ b6 ^ b7 ^ b12 ^ b13 ^ b14 ^ b15
    b8 = b9 ^ b10 ^ b11 ^ b12 ^ b13 ^ b14 ^ b15
    b0 = b1 ^ b2 ^ b3 ^ b4 ^ b5 ^ b6 ^ b7 ^ b8 ^ b9 ^ b10 ^ b11 ^ b12 ^ b13 ^ b14 ^ b15
    return torch.stack([b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15], dim=1).to(torch.int16)


def _pack_signed_quotient_torch(k_int: Any, k_bits: int, torch: Any) -> tuple[Any, Any | None, Any | None, Any | None]:
    m, k_dim = int(k_int.shape[0]), int(k_int.shape[1])
    lo_val = -(1 << (k_bits - 1))
    hi_val = (1 << (k_bits - 1)) - 1
    ov_mask = (k_int < lo_val) | (k_int > hi_val)
    k_base = torch.where(ov_mask, torch.zeros_like(k_int), k_int)
    u = (k_base - lo_val).to(torch.int32)
    if k_bits == 4:
        qquot = (u[:, 0::2] | (u[:, 1::2] << 4)).to(torch.uint8)
    else:
        raise ValueError(f"This pipeline uses k_bits=4, got {k_bits}")
    n_ov = int(ov_mask.sum().item())
    if n_ov == 0:
        return qquot, None, None, None
    row_counts = ov_mask.sum(dim=1, dtype=torch.int32)
    rowptr = torch.zeros(m + 1, device=k_int.device, dtype=torch.int32)
    rowptr[1:] = torch.cumsum(row_counts, dim=0, dtype=torch.int32)
    nz = torch.nonzero(ov_mask, as_tuple=False)
    ov_cols = nz[:, 1]
    ov_vals = k_int[nz[:, 0], nz[:, 1]].to(torch.int32)
    qov_col = ov_cols.to(torch.int16 if k_dim <= 32767 else torch.int32)
    max_abs = int(ov_vals.abs().max().item())
    qov_val = ov_vals.to(torch.int8 if max_abs <= 127 else torch.int16)
    return qquot, rowptr, qov_col, qov_val


def _unpack_signed_quotient_torch(
    qquot: Any,
    m: int,
    k_dim: int,
    k_bits: int,
    qov_rowptr: Any | None,
    qov_col: Any | None,
    qov_val: Any | None,
    torch: Any,
) -> Any:
    if k_bits != 4:
        raise ValueError(f"Unsupported k_bits={k_bits}")
    lo_val = -(1 << (k_bits - 1))
    raw = qquot.to(torch.int16)
    u = torch.empty((m, k_dim), device=qquot.device, dtype=torch.int16)
    u[:, 0::2] = raw & 0x0F
    u[:, 1::2] = (raw >> 4) & 0x0F
    k_int = u + lo_val
    if qov_rowptr is not None and qov_col is not None and qov_val is not None and int(qov_col.numel()) > 0:
        counts = (qov_rowptr[1:] - qov_rowptr[:-1]).to(torch.long)
        rows = torch.repeat_interleave(torch.arange(m, device=qquot.device, dtype=torch.long), counts)
        k_int[rows, qov_col.to(torch.long)] = qov_val.to(torch.int16)
    return k_int


def pack_a16_tensor_torch(
    y_int: Any,
    scales_fp16: Any,
    *,
    group_size: int = GROUP_SIZE,
    rotation: str = "block_h4",
    k_bits: int = K_BITS_A16,
    torch: Any,
) -> tuple[dict[str, Any], dict[str, Any]]:
    m, k_dim = int(y_int.shape[0]), int(y_int.shape[1])
    y_i32 = y_int.to(torch.int32)
    syn_errs = check_a16_syndrome_errors_torch(y_i32, torch)
    if syn_errs != 0:
        raise ValueError(f"Refusing invalid A_16 tensor with {syn_errs} syndrome errors")
    c_bits = (y_i32 & 1).reshape(-1, 16)
    k_int = (y_i32 - (y_i32 & 1)) >> 1
    qham11 = _pack_hamming11_torch(c_bits, torch)
    qquot, qov_rowptr, qov_col, qov_val = _pack_signed_quotient_torch(k_int, k_bits, torch)
    sc_f16 = scales_fp16.reshape(m, k_dim // group_size).to(torch.float16).contiguous()
    if not bool(torch.isfinite(sc_f16).all().item()):
        raise ValueError("Non-finite scales_fp16")
    buffers: dict[str, Any] = {
        "qquot": qquot.contiguous(),
        "qham11": qham11.contiguous(),
        "scales_fp16_bits": sc_f16.view(torch.int16).clone().contiguous(),
    }
    n_ov = 0
    if qov_rowptr is not None and qov_col is not None and qov_val is not None:
        n_ov = int(qov_col.numel())
        buffers["qov_rowptr"] = qov_rowptr.contiguous()
        buffers["qov_col"] = qov_col.contiguous()
        buffers["qov_val"] = qov_val.contiguous()
    meta = {
        "in_features": k_dim,
        "out_features": m,
        "group_size": int(group_size),
        "lattice": "A16",
        "rotation": str(rotation),
        "k_bits": int(k_bits),
        "n_overflow": int(n_ov),
        "has_colscale": False,
        "has_perm_in": False,
    }
    return buffers, meta


def dequantize_a16_weight_torch(
    buffers: dict[str, Any],
    meta: dict[str, Any],
    *,
    h4_mat: Any,
    cw_i8: Any | None,
    verify_syndrome: bool = True,
    target_dtype: Any | None = None,
    torch: Any,
) -> tuple[Any, int]:
    m = int(meta["out_features"])
    k_dim = int(meta["in_features"])
    g = int(meta["group_size"])
    kb = int(meta["k_bits"])
    n_blk = m * (k_dim // 16)
    c_bits = _unpack_hamming11_torch(buffers["qham11"], n_blk, cw_i8, torch).reshape(m, k_dim)
    k_int = _unpack_signed_quotient_torch(
        buffers["qquot"],
        m,
        k_dim,
        kb,
        buffers.get("qov_rowptr"),
        buffers.get("qov_col"),
        buffers.get("qov_val"),
        torch,
    )
    y_int = (k_int.to(torch.int32) << 1) + c_bits.to(torch.int32)
    del c_bits, k_int
    syn = check_a16_syndrome_errors_torch(y_int, torch) if verify_syndrome else 0
    if verify_syndrome and syn != 0:
        raise ValueError(f"Decoded A_16 syndrome failure: {syn}")
    sc_f32 = buffers["scales_fp16_bits"].view(torch.float16).to(torch.float32)
    wq = (y_int.to(torch.float32).reshape(-1, g) * sc_f32.reshape(-1, 1)).reshape(m, k_dim)
    del y_int, sc_f32
    if meta.get("rotation") == "block_h4":
        wq = (wq.reshape(m, k_dim // 4, 4) @ h4_mat.T).reshape(m, k_dim)
    if target_dtype is not None and wq.dtype != target_dtype:
        wq = wq.to(target_dtype)
    return wq, syn


_COSET_TABLE_CACHE: dict[str, tuple[Any, ...]] = {}


def _get_a16_coset_tables(device: Any, torch: Any) -> tuple[Any, Any, Any, Any, Any, Any]:
    """Build/cache exact 8x16x16=2048 Extended Hamming [16,11,4] coset decomposition tables."""
    dev_key = str(device)
    cached = _COSET_TABLE_CACHE.get(dev_key)
    if cached is not None:
        return cached
    cosets: list[list[list[int]]] = [[] for _ in range(8)]
    for x in range(256):
        bits = [(x >> i) & 1 for i in range(8)]
        if (sum(bits) & 1) == 0:
            k = (
                (bits[1] ^ bits[3] ^ bits[5] ^ bits[7])
                | ((bits[2] ^ bits[3] ^ bits[6] ^ bits[7]) << 1)
                | ((bits[4] ^ bits[5] ^ bits[6] ^ bits[7]) << 2)
            )
            cosets[k].append(bits)
    flat_f32 = torch.tensor(cosets, device=device, dtype=torch.float32).reshape(128, 8)
    flat_f16 = flat_f32.to(torch.float16) if dev_key.startswith("cuda") else flat_f32
    bool_tab = flat_f32 > 0.5
    res = (flat_f16, flat_f16, flat_f32, flat_f32, bool_tab, bool_tab)
    _COSET_TABLE_CACHE[dev_key] = res
    return res


def _ml_snap_a16_chunked(
    z_blocks: Any,
    *,
    cw_search: Any,
    cw_f32: Any,
    chunk: int = ML_SNAP_CHUNK,
    torch: Any,
) -> Any:
    """Exact 2048-codeword A_16 closest-point snap via 8x16 coset decomposition; returns y_int32 [N, 16]."""
    del cw_f32
    n_blk = int(z_blocks.shape[0])
    y_out = torch.empty((n_blk, 16), device=z_blocks.device, dtype=torch.int32)
    l_f16, r_f16, l_f32, r_f32, l_bool, r_bool = _get_a16_coset_tables(z_blocks.device, torch)
    use_f16 = cw_search.dtype == torch.float16 and l_f16.dtype == torch.float16
    lt = l_f16 if use_f16 else l_f32
    rt = r_f16 if use_f16 else r_f32
    for s0 in range(0, n_blk, int(chunk)):
        z = z_blocks[s0 : s0 + int(chunk)]
        y_even = 2.0 * torch.round(z * 0.5)
        y_odd = 2.0 * torch.round((z - 1.0) * 0.5) + 1.0
        d0 = (z - y_even).square()
        d1 = (z - y_odd).square()
        diff = (d1 - d0).to(lt.dtype)
        m = int(z.shape[0])
        sl = torch.matmul(diff[:, :8], lt.T).reshape(m, 8, 16)
        sr = torch.matmul(diff[:, 8:], rt.T).reshape(m, 8, 16)
        vl, il = sl.min(dim=2)
        vr, ir = sr.min(dim=2)
        k_best = (vl.float() + vr.float()).argmin(dim=1)
        ku = k_best.unsqueeze(1)
        idx_l = (k_best << 4) | il.gather(1, ku).squeeze(1)
        idx_r = (k_best << 4) | ir.gather(1, ku).squeeze(1)
        cl = l_bool.index_select(0, idx_l)
        cr = r_bool.index_select(0, idx_r)
        y_out[s0 : s0 + int(chunk), :8] = torch.where(cl, y_odd[:, :8], y_even[:, :8]).round().to(torch.int32)
        y_out[s0 : s0 + int(chunk), 8:] = torch.where(cr, y_odd[:, 8:], y_even[:, 8:]).round().to(torch.int32)
    return y_out


def _enforce_group_r2_ball_ml(
    x_scaled_groups: Any,
    y_groups_i32: Any,
    *,
    r2_ball: float,
    cw_f32: Any,
    chunk: int = ML_SNAP_CHUNK,
    torch: Any,
) -> Any:
    """For any g-element group exceeding L2 ball r2_ball, shrink inward with exact ML decode."""
    group_size = int(x_scaled_groups.shape[1])
    out_m = (y_groups_i32.to(torch.float32).square().sum(dim=1)) > float(r2_ball)
    if not bool(out_m.any().item()):
        return y_groups_i32
    xo = x_scaled_groups[out_m]
    s_lo = torch.zeros(int(xo.shape[0]), device=xo.device, dtype=torch.float32)
    s_hi = torch.ones(int(xo.shape[0]), device=xo.device, dtype=torch.float32)
    for _ in range(12):
        sm = 0.5 * (s_lo + s_hi)
        yt = _ml_snap_a16_chunked(
            (xo * sm.unsqueeze(1)).reshape(-1, 16), cw_search=cw_f32, cw_f32=cw_f32, chunk=chunk, torch=torch
        )
        good = yt.reshape(-1, group_size).to(torch.float32).square().sum(dim=1) <= float(r2_ball)
        s_lo = torch.where(good, sm, s_lo)
        s_hi = torch.where(good, s_hi, sm)
    y_fixed = _ml_snap_a16_chunked(
        (xo * s_lo.unsqueeze(1)).reshape(-1, 16), cw_search=cw_f32, cw_f32=cw_f32, chunk=chunk, torch=torch
    ).reshape(-1, group_size)
    y_out = y_groups_i32.clone()
    y_out[out_m] = y_fixed
    return y_out


def quantize_a16_block_h4_torch(
    w_orig: Any,
    *,
    h4_mat: Any,
    cw_search: Any,
    cw_f32: Any,
    group_size: int = GROUP_SIZE,
    r2_ball: float | None = None,
    torch: Any,
) -> tuple[Any, Any, Any, float]:
    """Quantize [M, K] weight via exact 4.5bpw SiliQuant A_16-BlockH4 L2-ball bisection (R^2=5213 for g=128)."""
    m, k_dim = int(w_orig.shape[0]), int(w_orig.shape[1])
    w_f32 = w_orig.to(torch.float32)
    w_rot = (w_f32.reshape(m, k_dim // 4, 4) @ h4_mat.T).reshape(m, k_dim)
    n_groups = m * (k_dim // group_size)
    xg = w_rot.reshape(n_groups, group_size)
    bound = float(R2_A16_BALL) * float(group_size) / float(GROUP_SIZE) if r2_ball is None else float(r2_ball)
    r_ball = math.sqrt(bound)
    margin = math.sqrt(float(group_size) / 4.0 + 1.5 * (float(group_size) / 16.0))

    g_norm = xg.square().sum(dim=1).sqrt().clamp_min(1e-30)
    lo = g_norm / (r_ball + margin) * 0.99
    hi = g_norm / max(r_ball - margin, 0.05 * r_ball) * 1.01

    for _ in range(14):
        mid = torch.sqrt(lo * hi)
        scaled = (xg / mid.unsqueeze(1)).reshape(-1, 16)
        y_try = _ml_snap_a16_chunked(
            scaled, cw_search=cw_search, cw_f32=cw_f32, chunk=ML_SNAP_CHUNK, torch=torch
        ).reshape(n_groups, group_size)
        inside = y_try.to(torch.float32).square().sum(dim=1) <= bound
        hi = torch.where(inside, mid, hi)
        lo = torch.where(inside, lo, mid)

    scales_f16 = hi.reshape(m, k_dim // group_size).to(torch.float16)
    s_f32_flat = scales_f16.to(torch.float32).reshape(n_groups, 1).clamp_min(1e-30)
    scaled_fin = xg / s_f32_flat
    y_fin = _ml_snap_a16_chunked(
        scaled_fin.reshape(-1, 16), cw_search=cw_f32, cw_f32=cw_f32, chunk=ML_SNAP_CHUNK, torch=torch
    ).reshape(n_groups, group_size)
    y_fin = _enforce_group_r2_ball_ml(
        scaled_fin, y_fin, r2_ball=bound, cw_f32=cw_f32, chunk=ML_SNAP_CHUNK, torch=torch
    )
    oob = int((y_fin.to(torch.float32).square().sum(dim=1) > bound).sum().item())
    if oob != 0:
        raise RuntimeError(f"SiliQuant L2-ball quantizer left {oob} OOB groups")

    y_int = y_fin.reshape(m, k_dim)
    wq_rot = (y_int.to(torch.float32).reshape(n_groups, group_size) * s_f32_flat).reshape(m, k_dim)
    wq_orig = (wq_rot.reshape(m, k_dim // 4, 4) @ h4_mat.T).reshape(m, k_dim)
    mse = float((wq_orig - w_f32).square().mean().item())
    return y_int, scales_f16, wq_orig.to(torch.bfloat16), mse


def make_cpu_pinned_ple_module(
    weight_cpu_bf16: Any,
    padding_idx: int,
    embed_scale: float,
    torch: Any,
    nn: Any,
) -> Any:
    """T_mem: Exact 0 B VRAM CPU-RAM pinned lookup module replacing embed_tokens_per_layer."""
    class CpuPinnedPleEmbedding(nn.Module):
        def __init__(self, w_cpu: Any, pad_idx: int, scale: float) -> None:
            super().__init__()
            self.padding_idx = int(pad_idx)
            self.embed_scale_val = float(scale)
            self.num_embeddings = int(w_cpu.shape[0])
            self.embedding_dim = int(w_cpu.shape[1])
            w = w_cpu.detach().to(device="cpu", dtype=torch.bfloat16).contiguous()
            if torch.cuda.is_available():
                try:
                    w = w.pin_memory()
                except RuntimeError:
                    pass
            self.__dict__["_cpu_weight"] = w

        def get_cpu_weight(self) -> Any:
            return self.__dict__["_cpu_weight"]

        def forward(self, input_ids: Any) -> Any:
            cpu_w = self.__dict__["_cpu_weight"]
            ids_cpu = input_ids.detach().to("cpu", non_blocking=False)
            out_cpu = cpu_w[ids_cpu]
            out_dev = out_cpu.to(device=input_ids.device, non_blocking=True)
            return out_dev * self.embed_scale_val

    return CpuPinnedPleEmbedding(weight_cpu_bf16, padding_idx, embed_scale)


def make_siliquant_linear_class(torch: Any, nn: Any, F: Any) -> Any:
    """Drop-in SiliquantGemmaLinear supporting packed + cached BF16 modes and exact 1x LoRA modes {0, 1, -1}."""
    class SiliquantGemmaLinear(nn.Module):
        def __init__(
            self,
            *,
            in_features: int,
            out_features: int,
            buffers: dict[str, Any],
            meta: dict[str, Any],
            h4_mat: Any,
            cw_i8: Any,
            cache_dequantized: bool = False,
            compute_dtype: Any = torch.bfloat16,
        ) -> None:
            super().__init__()
            self.in_features = int(in_features)
            self.out_features = int(out_features)
            self.meta = dict(meta)
            self.cache_dequantized = bool(cache_dequantized)
            self.compute_dtype = compute_dtype
            self.__dict__["_h4_mat"] = h4_mat
            self.__dict__["_cw_i8"] = cw_i8
            self.__dict__["_lora_ab"] = None
            self.__dict__["_lora_mode"] = 0
            for bname, bt in buffers.items():
                self.register_buffer(bname, bt)
            self._cached_weight: Any = None
            if self.cache_dequantized:
                self.materialize_cached_weight(verify_syndrome=False)

        def _collect_buffers(self) -> dict[str, Any]:
            out: dict[str, Any] = {}
            for bname in ("qquot", "qham11", "scales_fp16_bits", "qov_rowptr", "qov_col", "qov_val"):
                t = getattr(self, bname, None)
                if t is not None:
                    out[bname] = t
            return out

        def materialize_cached_weight(self, verify_syndrome: bool = True) -> None:
            dev = self.scales_fp16_bits.device
            h4 = self.__dict__["_h4_mat"].to(dev)
            cw = self.__dict__["_cw_i8"].to(dev)
            w, _ = dequantize_a16_weight_torch(
                self._collect_buffers(),
                self.meta,
                h4_mat=h4,
                cw_i8=cw,
                verify_syndrome=verify_syndrome,
                target_dtype=self.compute_dtype,
                torch=torch,
            )
            self._cached_weight = w
            self.cache_dequantized = True

        def set_cached_weight_direct(self, w_bf16: Any) -> None:
            new_w = w_bf16.to(dtype=self.compute_dtype)
            if (
                self._cached_weight is not None
                and self._cached_weight.shape == new_w.shape
                and self._cached_weight.device == new_w.device
            ):
                self._cached_weight.copy_(new_w)
            else:
                self._cached_weight = None
                self._cached_weight = new_w
            self.cache_dequantized = True

        def clear_cached_weight(self) -> None:
            self._cached_weight = None
            self.cache_dequantized = False

        def offload_packed_to_cpu(self) -> None:
            for bname in ("qquot", "qham11", "scales_fp16_bits", "qov_rowptr", "qov_col", "qov_val"):
                t = getattr(self, bname, None)
                if t is not None and t.device.type != "cpu":
                    setattr(self, bname, t.to("cpu"))

        def set_perturbation(self, a_mat: Any | None, b_mat: Any | None, mode: int = 0) -> None:
            if int(mode) not in (0, 1, -1):
                raise ValueError(
                    f"Unsupported LoRA perturbation mode={mode}; 2x mode=3 is dropped (1x only: 0, 1, -1)"
                )
            if a_mat is None or b_mat is None or int(mode) == 0:
                self.__dict__["_lora_ab"] = None
                self.__dict__["_lora_mode"] = 0
            else:
                self.__dict__["_lora_ab"] = (a_mat, b_mat)
                self.__dict__["_lora_mode"] = int(mode)

        def packed_bytes(self) -> int:
            tot = 0
            for t in self._collect_buffers().values():
                tot += int(t.numel()) * int(t.element_size())
            return tot

        def forward(self, x: Any) -> Any:
            if self._cached_weight is not None:
                w = self._cached_weight
            else:
                dev = x.device
                bufs = {k: v.to(dev) if v.device != dev else v for k, v in self._collect_buffers().items()}
                w, _ = dequantize_a16_weight_torch(
                    bufs,
                    self.meta,
                    h4_mat=self.__dict__["_h4_mat"].to(dev),
                    cw_i8=self.__dict__["_cw_i8"].to(dev),
                    verify_syndrome=False,
                    target_dtype=x.dtype,
                    torch=torch,
                )
            y = F.linear(x, w.to(x.dtype) if w.dtype != x.dtype else w)
            mode = int(self.__dict__["_lora_mode"])
            if mode != 0:
                a_mat, b_mat = self.__dict__["_lora_ab"]
                delta = ((x @ a_mat.T) @ b_mat.T) * LORA_SCALE
                if mode == 1:
                    y = y + delta.to(y.dtype)
                elif mode == -1:
                    y = y - delta.to(y.dtype)
                else:
                    raise ValueError(f"Invalid runtime LoRA mode={mode}")
            return y

    return SiliquantGemmaLinear


def _set_submodule_by_path(root: Any, path_str: str, mod: Any) -> None:
    parts = path_str.split(".")
    cur = root
    for p in parts[:-1]:
        cur = cur[int(p)] if p.isdigit() else getattr(cur, p)
    setattr(cur, parts[-1], mod)


def _get_submodule_by_path(root: Any, path_str: str) -> Any:
    cur = root
    for p in path_str.split("."):
        cur = cur[int(p)] if p.isdigit() else getattr(cur, p)
    return cur


class HoistedGemma4Forward:
    """Exact 1x-only prefix hoist (h_prefix, suffix_ple, shared_kv) runner for Gemma4TextModel."""

    def __init__(self, text_model: Any, st: dict[str, Any]) -> None:
        self.text_model = text_model
        self.st = st
        self.KVSharingDict = st["KVSharingDict"]
        self.create_causal_mask = st["create_causal_mask"]
        self.create_sliding_window_causal_mask = st["create_sliding_window_causal_mask"]

    def _build_masks_and_rope(
        self, inputs_embeds: Any, attention_mask: Any, position_ids: Any
    ) -> tuple[dict[str, Any], dict[str, Any]]:
        mask_kwargs = {
            "config": self.text_model.config,
            "inputs_embeds": inputs_embeds,
            "attention_mask": attention_mask,
            "cache": None,
            "position_ids": position_ids,
        }
        causal_mask_mapping = {
            "full_attention": self.create_causal_mask(**mask_kwargs),
            "sliding_attention": self.create_sliding_window_causal_mask(**mask_kwargs),
        }
        position_embeddings = {
            lt: self.text_model.rotary_emb(inputs_embeds, position_ids, lt)
            for lt in self.text_model.unique_layer_types
        }
        return causal_mask_mapping, position_embeddings

    def run_prefix(
        self,
        input_ids: Any,
        attention_mask: Any,
        prefix_layers: int,
        *,
        allow_no_bos_diagnostic: bool = False,
    ) -> dict[str, Any]:
        if not allow_no_bos_diagnostic:
            assert_batch_has_bos_torch(input_ids, attention_mask, bos_id=GEMMA4_BOS_TOKEN_ID, label="run_prefix")
        position_ids = (attention_mask.long().cumsum(-1) - 1).clamp_min(0)
        inputs_embeds = self.text_model.embed_tokens(input_ids)
        per_layer_inputs = None
        if self.text_model.hidden_size_per_layer_input:
            raw_ple = self.text_model.get_per_layer_inputs(input_ids, inputs_embeds)
            per_layer_inputs = self.text_model.project_per_layer_inputs(inputs_embeds, raw_ple)
        causal_mask_mapping, position_embeddings = self._build_masks_and_rope(
            inputs_embeds, attention_mask, position_ids
        )
        shared_kv_states = self.KVSharingDict()
        hidden_states = inputs_embeds
        pref_k = int(prefix_layers)
        for i in range(pref_k):
            pli = per_layer_inputs[:, :, i, :] if per_layer_inputs is not None else None
            lt = self.text_model.config.layer_types[i]
            hidden_states = self.text_model.layers[i](
                hidden_states,
                pli,
                shared_kv_states=shared_kv_states,
                position_embeddings=position_embeddings[lt],
                attention_mask=causal_mask_mapping[lt],
                position_ids=position_ids,
                cache=None,
            )
        suffix_ple = (
            per_layer_inputs[:, :, pref_k:, :].contiguous()
            if per_layer_inputs is not None
            else None
        )
        return {
            "prefix_layers": pref_k,
            "hidden_states": hidden_states,
            "per_layer_inputs": suffix_ple,
            "shared_kv_states": shared_kv_states,
            "position_embeddings": position_embeddings,
            "causal_mask_mapping": causal_mask_mapping,
            "position_ids": position_ids,
        }

    def run_suffix_1x(self, hoist: dict[str, Any], logits_start: int = 0) -> Any:
        h = run_suffix_hidden_state_1x(self, hoist, logits_start=logits_start)
        return self.chunked_softcap_logits_cpu(h)

    def run_full_unhoisted(
        self,
        input_ids: Any,
        attention_mask: Any,
        logits_start: int = 0,
        *,
        allow_no_bos_diagnostic: bool = False,
    ) -> Any:
        if not allow_no_bos_diagnostic:
            assert_batch_has_bos_torch(input_ids, attention_mask, bos_id=GEMMA4_BOS_TOKEN_ID, label="run_full")
        position_ids = (attention_mask.long().cumsum(-1) - 1).clamp_min(0)
        out = self.text_model(
            input_ids=input_ids,
            attention_mask=attention_mask,
            position_ids=position_ids,
            cache=None,
            use_cache=False,
            logits_to_keep=0,
        )
        h = out.last_hidden_state
        if logits_start > 0:
            h = h[:, logits_start:, :]
        return self.chunked_softcap_logits_cpu(h)

    def chunked_softcap_logits_cpu(self, h: Any, row_chunk: int = 32) -> Any:
        """Compute exact softcapped FP32 logits and stream chunks directly to CPU (<34 MiB GPU spike)."""
        torch = self.st["torch"]
        F = self.st["F"]
        w_lm = self.text_model.embed_tokens.weight
        b, t, d = h.shape
        flat = h.reshape(b * t, d)
        out_chunks: list[Any] = []
        for s0 in range(0, b * t, row_chunk):
            sub = flat[s0 : s0 + row_chunk]
            lg = F.linear(sub, w_lm.to(sub.dtype) if w_lm.dtype != sub.dtype else w_lm).to(torch.float32)
            lg.div_(LOGIT_SOFTCAP).tanh_().mul_(LOGIT_SOFTCAP)
            out_chunks.append(lg.cpu())
            del lg
        return torch.cat(out_chunks, dim=0).reshape(b, t, -1)


def compute_nll_from_hidden_chunked(
    text_model: Any,
    h_slice: Any,
    target_ids: Any,
    target_mask: Any,
    st: dict[str, Any],
    row_chunk: int = LM_HEAD_ROW_CHUNK,
) -> tuple[Any, Any]:
    """Compute exact FP32 per-row mean NLL and overall token NLL without storing full [B,T,262144]."""
    torch = st["torch"]
    F = st["F"]
    w_lm = text_model.embed_tokens.weight
    b, t, d = h_slice.shape
    flat_h = h_slice.reshape(b * t, d)
    flat_tgt = target_ids.reshape(b * t)
    flat_msk = target_mask.reshape(b * t).to(torch.float32)
    flat_nll = torch.empty((b * t,), device=h_slice.device, dtype=torch.float32)
    for s0 in range(0, b * t, row_chunk):
        sub_h = flat_h[s0 : s0 + row_chunk]
        lg = F.linear(sub_h, w_lm.to(sub_h.dtype) if w_lm.dtype != sub_h.dtype else w_lm).to(torch.float32)
        lg.div_(LOGIT_SOFTCAP).tanh_().mul_(LOGIT_SOFTCAP)
        flat_nll[s0 : s0 + row_chunk] = F.cross_entropy(lg, flat_tgt[s0 : s0 + row_chunk], reduction="none")
        del lg, sub_h
    per_row_sum = (flat_nll * flat_msk).reshape(b, t).sum(dim=1)
    per_row_cnt = flat_msk.reshape(b, t).sum(dim=1).clamp_min(1.0)
    per_row_nll = per_row_sum / per_row_cnt
    overall_nll = per_row_sum.sum() / flat_msk.sum().clamp_min(1.0)
    return overall_nll, per_row_nll


def run_suffix_hidden_state_1x(
    hoister: HoistedGemma4Forward,
    hoist: dict[str, Any],
    *,
    logits_start: int = 0,
) -> Any:
    """Return exact 1x post-norm final hidden states [B, T_slice, D] for memory-lean NLL/KL."""
    text_model = hoister.text_model
    n_layers = int(text_model.config.num_hidden_layers)
    pref_k = int(hoist["prefix_layers"])
    h = hoist["hidden_states"]
    ple = hoist["per_layer_inputs"]
    pos = hoist["position_ids"]
    pe = hoist["position_embeddings"]
    cm = hoist["causal_mask_mapping"]
    skv = hoister.KVSharingDict(dict(hoist["shared_kv_states"]))
    for i in range(pref_k, n_layers):
        pli = ple[:, :, i - pref_k, :] if ple is not None else None
        lt = text_model.config.layer_types[i]
        h = text_model.layers[i](
            h,
            pli,
            shared_kv_states=skv,
            position_embeddings=pe[lt],
            attention_mask=cm[lt],
            position_ids=pos,
            cache=None,
        )
    h = text_model.norm(h)
    return h[:, logits_start:, :] if logits_start > 0 else h


class PiwlState:
    """Streamed +0 B in-loop FT_PIWL quantized A_16 lattice state with tangential R^2<=5213 guard."""

    def __init__(
        self,
        *,
        text_model: Any,
        target_names: list[str],
        y_init_cpu: dict[str, Any],
        scales_f16_cpu: dict[str, Any],
        h4_mat_gpu: Any,
        cw_f32_gpu: Any,
        st: dict[str, Any],
        chunk_rows: int = STEP_COMMIT_CHUNK_ROWS,
    ) -> None:
        torch = st["torch"]
        self.torch = torch
        self.text_model = text_model
        self.target_names = list(target_names)
        self.h4_gpu = h4_mat_gpu
        self.cw_f32_gpu = cw_f32_gpu
        self.chunk_rows = int(chunk_rows)
        self.y_cur_i8: dict[str, Any] = {}
        self.ef_f32: dict[str, Any] = {}
        self.scales_f16: dict[str, Any] = {}
        for name in self.target_names:
            self.y_cur_i8[name] = y_init_cpu[name].to(torch.int8).cpu().clone()
            self.ef_f32[name] = torch.zeros_like(self.y_cur_i8[name], dtype=torch.float32, device="cpu")
            self.scales_f16[name] = scales_f16_cpu[name].to(torch.float16).cpu().clone()

    def snapshot_y_i8(self) -> dict[str, Any]:
        return {k: v.clone() for k, v in self.y_cur_i8.items()}

    def restore_from_snapshot(self, y_snap_i8: dict[str, Any], device: Any) -> None:
        torch = self.torch
        for name in self.target_names:
            self.y_cur_i8[name] = y_snap_i8[name].clone()
            self.ef_f32[name].zero_()
            mod = _get_submodule_by_path(self.text_model, name)
            m, k_dim = mod.out_features, mod.in_features
            n_g = k_dim // GROUP_SIZE
            for r0 in range(0, m, self.chunk_rows):
                r1 = min(m, r0 + self.chunk_rows)
                cm = r1 - r0
                sc_f32 = self.scales_f16[name][r0:r1].to(device=device, dtype=torch.float32)
                y_f32 = self.y_cur_i8[name][r0:r1].to(device=device, dtype=torch.float32)
                wq_rot = (y_f32.reshape(cm, n_g, GROUP_SIZE) * sc_f32.unsqueeze(2)).reshape(cm, k_dim)
                wq_orig = (wq_rot.reshape(cm, k_dim // 4, 4) @ self.h4_gpu.T).reshape(cm, k_dim)
                mod._cached_weight[r0:r1].copy_(wq_orig.to(mod.compute_dtype))
                del sc_f32, y_f32, wq_rot, wq_orig
        torch.cuda.empty_cache()

    def step_commit(
        self,
        grad_lora_dict: dict[str, tuple[Any, Any]],
        eta: float,
        device: Any,
    ) -> dict[str, Any]:
        """Streamed row-chunked tangential FT_PIWL A_16 commitment updating BF16 cached weights in-place (+0 B)."""
        torch = self.torch
        sum_dw_sq = 0.0
        sum_n = 0
        total_syn_err = 0
        max_blk_r2 = 0
        for name in self.target_names:
            a_step, b_step = grad_lora_dict[name]
            a_f32 = a_step.to(device=device, dtype=torch.float32)
            b_f32 = b_step.to(device=device, dtype=torch.float32)
            mod = _get_submodule_by_path(self.text_model, name)
            m, k_dim = mod.out_features, mod.in_features
            n_g = k_dim // GROUP_SIZE
            sum_n += m * k_dim

            for r0 in range(0, m, self.chunk_rows):
                r1 = min(m, r0 + self.chunk_rows)
                cm = r1 - r0
                dw_orig_c = (float(eta) * LORA_SCALE) * (b_f32[r0:r1] @ a_f32)
                sum_dw_sq += float(dw_orig_c.square().sum().item())
                dw_rot_c = (dw_orig_c.reshape(cm, k_dim // 4, 4) @ self.h4_gpu.T).reshape(cm, k_dim)
                del dw_orig_c

                y_cur_c = self.y_cur_i8[name][r0:r1].to(device=device, dtype=torch.float32)
                ef_cur_c = self.ef_f32[name][r0:r1].to(device=device, dtype=torch.float32)
                sc_c = self.scales_f16[name][r0:r1].to(device=device, dtype=torch.float32).clamp_min(1e-8)

                delta_rot_c = dw_rot_c + ef_cur_c
                del dw_rot_c, ef_cur_c

                z_cur_g = y_cur_c.reshape(-1, GROUP_SIZE)
                dz_g = (delta_rot_c.reshape(cm, n_g, GROUP_SIZE) / sc_c.unsqueeze(2)).reshape(-1, GROUP_SIZE)
                del y_cur_c, delta_rot_c

                z_cand_g = z_cur_g + dz_g
                r2_cand = z_cand_g.square().sum(dim=1)
                hot = (r2_cand > float(R2_A16_BALL) * 0.94) & (z_cur_g.square().sum(dim=1) > 1e-6)
                if bool(hot.any().item()):
                    zc_h = z_cur_g[hot]
                    u_h = zc_h / zc_h.norm(dim=1, keepdim=True).clamp_min(1e-6)
                    dz_h = dz_g[hot]
                    rad_h = (dz_h * u_h).sum(dim=1, keepdim=True).clamp_min(0.0)
                    dz_g[hot] = dz_h - rad_h * u_h
                    z_cand_g = z_cur_g + dz_g
                    del zc_h, u_h, dz_h, rad_h
                del z_cur_g, dz_g, r2_cand, hot

                y_new_i32 = _ml_snap_a16_chunked(
                    z_cand_g.reshape(-1, 16),
                    cw_search=self.cw_f32_gpu,
                    cw_f32=self.cw_f32_gpu,
                    chunk=ML_SNAP_CHUNK,
                    torch=torch,
                ).reshape(-1, GROUP_SIZE)
                y_new_i32 = _enforce_group_r2_ball_ml(
                    z_cand_g,
                    y_new_i32,
                    r2_ball=float(R2_A16_BALL),
                    cw_f32=self.cw_f32_gpu,
                    chunk=ML_SNAP_CHUNK,
                    torch=torch,
                )
                syn = check_a16_syndrome_errors_torch(y_new_i32, torch)
                total_syn_err += syn
                if syn != 0:
                    raise RuntimeError(f"FT_PIWL produced {syn} syndrome errors on {name}")

                blk_r2 = int((y_new_i32.to(torch.int32) ** 2).sum(dim=1).max().item())
                if blk_r2 > R2_A16_BALL:
                    raise RuntimeError(f"FT_PIWL violated 128-group A_16 ball R^2={blk_r2} > {R2_A16_BALL} on {name}")
                if blk_r2 > max_blk_r2:
                    max_blk_r2 = blk_r2

                y_new_f32 = y_new_i32.reshape(cm, n_g, GROUP_SIZE).to(torch.float32)
                w_cand_rot_g = z_cand_g.reshape(cm, n_g, GROUP_SIZE) * sc_c.unsqueeze(2)
                w_new_rot_g = y_new_f32 * sc_c.unsqueeze(2)
                half_sc = 0.5 * sc_c.unsqueeze(2)
                ef_next_c = (w_cand_rot_g - w_new_rot_g).clamp(-half_sc, half_sc).reshape(cm, k_dim)
                del z_cand_g, y_new_f32, w_cand_rot_g, half_sc, sc_c

                w_new_orig_c = (w_new_rot_g.reshape(cm, k_dim // 4, 4) @ self.h4_gpu.T).reshape(cm, k_dim)
                del w_new_rot_g
                mod._cached_weight[r0:r1].copy_(w_new_orig_c.to(mod.compute_dtype))
                del w_new_orig_c

                self.y_cur_i8[name][r0:r1].copy_(y_new_i32.reshape(cm, k_dim).to(torch.int8).cpu())
                self.ef_f32[name][r0:r1].copy_(ef_next_c.cpu())
                del y_new_i32, ef_next_c

            del a_f32, b_f32
            if m * k_dim >= 4_000_000 and str(device).startswith("cuda"):
                torch.cuda.empty_cache()

        return {
            "delta_w_rms": math.sqrt(sum_dw_sq / float(max(1, sum_n))),
            "syndrome_errors": total_syn_err,
            "max_block_r2": max_blk_r2,
        }


class Gemma4ValveState:
    """Native FP32 layer_scalar + 5 sandwich-norm valves (+0 B sidecar, 0 drift perturbation)."""

    def __init__(
        self,
        *,
        text_model: Any,
        valve_layers: list[int],
        device: Any,
        st: dict[str, Any],
    ) -> None:
        torch = st["torch"]
        self.torch = torch
        self.text_model = text_model
        self.device = device
        self.param_refs: dict[str, Any] = {}
        self.v_cur_f32: dict[str, Any] = {}
        self.rms_scales: dict[str, float] = {}
        self.is_scalar: dict[str, bool] = {}

        for li in valve_layers:
            for attr_sub in VALVE_ATTRS:
                vpath = f"layers.{li}.{attr_sub}"
                t_ref = _get_submodule_by_path(text_model, vpath)
                if t_ref is None:
                    raise RuntimeError(f"Missing FP32 valve tensor: {vpath}")
                v_f32 = t_ref.detach().to(device=device, dtype=torch.float32).clone()
                self.param_refs[vpath] = t_ref
                self.v_cur_f32[vpath] = v_f32
                rms = float(v_f32.square().mean().sqrt().item())
                self.rms_scales[vpath] = max(rms, VALVE_RMS_FLOOR)
                self.is_scalar[vpath] = attr_sub == "layer_scalar"
        self.names = list(self.param_refs.keys())

    def set_perturbation(self, dv_scaled: dict[str, Any] | None, mode: int = 0) -> None:
        if int(mode) not in (0, 1, -1):
            raise ValueError(f"Unsupported valve perturbation mode={mode}; expected 0, 1, -1")
        with self.torch.no_grad():
            if int(mode) == 0 or dv_scaled is None:
                for vn in self.names:
                    self.param_refs[vn].data.copy_(self.v_cur_f32[vn])
            elif int(mode) == 1:
                for vn in self.names:
                    cand = self.v_cur_f32[vn] + dv_scaled[vn]
                    if self.is_scalar[vn]:
                        cand = cand.clamp_min(VALVE_RMS_FLOOR)
                    self.param_refs[vn].data.copy_(cand)
            else:
                for vn in self.names:
                    cand = self.v_cur_f32[vn] - dv_scaled[vn]
                    if self.is_scalar[vn]:
                        cand = cand.clamp_min(VALVE_RMS_FLOOR)
                    self.param_refs[vn].data.copy_(cand)

    def snapshot_f32(self) -> dict[str, Any]:
        return {vn: v.detach().cpu().clone() for vn, v in self.v_cur_f32.items()}

    def restore_from_snapshot(self, snap_f32: dict[str, Any]) -> None:
        with self.torch.no_grad():
            for vn in self.names:
                t = snap_f32[vn].to(device=self.device, dtype=self.torch.float32)
                self.v_cur_f32[vn].copy_(t)
                self.param_refs[vn].data.copy_(t)

    def step_commit(self, grad_valve: dict[str, Any], eta_valve: float) -> dict[str, float]:
        sum_dv_sq = 0.0
        sum_n = 0
        with self.torch.no_grad():
            for vn in self.names:
                dv = float(eta_valve) * grad_valve[vn].to(device=self.device, dtype=self.torch.float32)
                v_next = self.v_cur_f32[vn] + dv
                if self.is_scalar[vn]:
                    v_next = v_next.clamp_min(VALVE_RMS_FLOOR)
                diff = v_next - self.v_cur_f32[vn]
                sum_dv_sq += float(diff.square().sum().item())
                sum_n += int(diff.numel())
                self.v_cur_f32[vn].copy_(v_next)
                self.param_refs[vn].data.copy_(v_next)
        return {"valve_delta_rms": math.sqrt(sum_dv_sq / float(max(1, sum_n)))}


def _generate_qmc_lora_draws(
    *,
    arm_linears: list[tuple[str, int, int]],
    seed: int,
    step_idx: int,
    n_pairs: int,
    device: Any,
    torch: Any,
) -> list[dict[str, tuple[Any, Any]]]:
    """Generate P Block-64 Plastic_PhiD_QMC rank-4 LoRA perturbation dicts on GPU."""
    alphas = torch.tensor(plastic_phid_alphas(QMC_BLOCK_DIM), device=device, dtype=torch.float32)
    gen = torch.Generator(device="cpu")
    gen.manual_seed(int(seed) * 1000003 + int(step_idx) * 9176 + 53)

    draws: list[dict[str, tuple[Any, Any]]] = [{} for _ in range(n_pairs)]
    for name, out_f, in_f in arm_linears:
        for label, rows, cols in (("A", LORA_RANK, in_f), ("B", out_f, LORA_RANK)):
            tot = rows * cols
            n_b = (tot + QMC_BLOCK_DIM - 1) // QMC_BLOCK_DIM
            shift = torch.rand((n_b, QMC_BLOCK_DIM), generator=gen, dtype=torch.float32).to(device)
            p_idx = torch.arange(1, n_pairs + 1, device=device, dtype=torch.float32).reshape(n_pairs, 1, 1)
            u = torch.remainder(shift.unsqueeze(0) + p_idx * alphas.reshape(1, 1, QMC_BLOCK_DIM), 1.0)
            u = u.clamp(1e-6, 1.0 - 1e-6)
            z = math.sqrt(2.0) * torch.erfinv(2.0 * u - 1.0)
            z_flat = z.reshape(n_pairs, n_b * QMC_BLOCK_DIM)[:, :tot].reshape(n_pairs, rows, cols).to(torch.bfloat16)
            if label == "A":
                a_all = z_flat
            else:
                b_all = z_flat
        for p in range(n_pairs):
            draws[p][name] = (a_all[p], b_all[p])
    return draws


def _generate_qmc_valve_draws(
    *,
    valve_state: Gemma4ValveState,
    seed: int,
    step_idx: int,
    n_pairs: int,
    device: Any,
    torch: Any,
) -> list[dict[str, Any]]:
    """Generate P Block-64 Plastic_PhiD_QMC FP32 valve perturbation dicts scaled by rms_scales."""
    alphas = torch.tensor(plastic_phid_alphas(QMC_BLOCK_DIM), device=device, dtype=torch.float32)
    gen = torch.Generator(device="cpu")
    gen.manual_seed(int(seed) * 1000003 + int(step_idx) * 9176 + 97)

    draws: list[dict[str, Any]] = [{} for _ in range(n_pairs)]
    for vn in valve_state.names:
        shape = tuple(int(d) for d in valve_state.v_cur_f32[vn].shape)
        tot = int(valve_state.v_cur_f32[vn].numel())
        n_b = (tot + QMC_BLOCK_DIM - 1) // QMC_BLOCK_DIM
        shift = torch.rand((n_b, QMC_BLOCK_DIM), generator=gen, dtype=torch.float32).to(device)
        p_idx = torch.arange(1, n_pairs + 1, device=device, dtype=torch.float32).reshape(n_pairs, 1, 1)
        u = torch.remainder(shift.unsqueeze(0) + p_idx * alphas.reshape(1, 1, QMC_BLOCK_DIM), 1.0)
        u = u.clamp(1e-6, 1.0 - 1e-6)
        z = math.sqrt(2.0) * torch.erfinv(2.0 * u - 1.0)
        z_flat = z.reshape(n_pairs, n_b * QMC_BLOCK_DIM)[:, :tot].reshape(n_pairs, *shape)
        z_scaled = z_flat * float(valve_state.rms_scales[vn])
        for p in range(n_pairs):
            draws[p][vn] = z_scaled[p]
    return draws


# ---------------------------------------------------------------------------
# PyTorch + Gemma-4 Self-Test (--torch-selftest)
# ---------------------------------------------------------------------------

def run_torch_selftest(prereg_path: Path = PREREG_PATH) -> dict[str, Any]:
    """Verify PyTorch A_16 pack/reload shard parity, FP32 norm invariance, BOS, ValveState, and L0..L9-style 1x hoist."""
    lock_fd = enforce_heavy_resource_preflight(require_gpu_idle=False)
    try:
        verified = verify_prereg_and_anchors(prereg_path)
        st = _import_torch_stack()
        torch = st["torch"]
        F = st["F"]
        safe_open = st["safe_open"]
        save_file = st["save_file"]
        Gemma4TextConfig = st["Gemma4TextConfig"]
        Gemma4TextModel = st["Gemma4TextModel"]

        device = torch.device("cuda" if torch.cuda.is_available() else "cpu")
        cw_i8, cw_f16, cw_f32 = _a16_codebook_tensors(device, torch)
        h4 = _sylvester_hadamard_torch(4, device, torch)

        qham_all = _pack_hamming11_torch(cw_i8.to(torch.int32), torch)
        xor_unpack = _unpack_hamming11_torch(qham_all, 2048, None, torch)
        lut_unpack = _unpack_hamming11_torch(qham_all, 2048, cw_i8, torch)
        if not torch.equal(xor_unpack, lut_unpack) or not torch.equal(lut_unpack.to(torch.int8), cw_i8):
            raise RuntimeError("cw_lut unpack mismatch against XOR hamming11")

        gen = torch.Generator(device="cpu").manual_seed(182001)
        w_test = (torch.randn((64, 256), generator=gen, dtype=torch.float32) * 0.04).to(device)
        y_int, sc_f16, wq_bf16, mse_a16 = quantize_a16_block_h4_torch(
            w_test, h4_mat=h4, cw_search=cw_f16, cw_f32=cw_f32, torch=torch
        )
        bufs, meta = pack_a16_tensor_torch(y_int, sc_f16, torch=torch)
        wq_dq, syn = dequantize_a16_weight_torch(
            bufs, meta, h4_mat=h4, cw_i8=cw_i8, target_dtype=torch.bfloat16, torch=torch
        )
        if syn != 0 or not torch.equal(wq_bf16, wq_dq):
            raise RuntimeError(f"A16 roundtrip parity failed: syn={syn}")

        with tempfile.TemporaryDirectory() as td:
            shard_p = Path(td) / "shard0.safetensors"
            save_file({f"w.{k}": v.cpu().contiguous() for k, v in bufs.items()}, str(shard_p))
            with safe_open(str(shard_p), framework="pt", device="cpu") as sf:
                reloaded_bufs = {k: sf.get_tensor(f"w.{k}").to(device) for k in bufs.keys()}
            wq_shard, syn_shard = dequantize_a16_weight_torch(
                reloaded_bufs, meta, h4_mat=h4, cw_i8=cw_i8, verify_syndrome=True, target_dtype=torch.bfloat16, torch=torch
            )
            if syn_shard != 0 or not torch.equal(wq_bf16, wq_shard):
                raise RuntimeError(f"1-shard save/reload parity failed: syn={syn_shard}")

        z_chk = (torch.randn((256, 16), generator=gen, dtype=torch.float32) * 1.7).to(device)
        y_coset_f32 = _ml_snap_a16_chunked(z_chk, cw_search=cw_f32, cw_f32=cw_f32, chunk=128, torch=torch)
        ye = 2.0 * torch.round(z_chk * 0.5)
        yo = 2.0 * torch.round((z_chk - 1.0) * 0.5) + 1.0
        df = (z_chk - yo).square() - (z_chk - ye).square()
        bi = torch.matmul(df, cw_f32.T).argmin(dim=1)
        cb = cw_f32.index_select(0, bi)
        y_brute_f32 = torch.where(cb > 0.5, yo, ye).round().to(torch.int32)
        if not torch.equal(y_coset_f32, y_brute_f32) or check_a16_syndrome_errors_torch(y_coset_f32, torch) != 0:
            raise RuntimeError("Coset 8x16 ML snap diverged from exact 2048-codeword brute-force snap")

        raw_cfg = read_json_nofollow(Path(verified["model_dir"]) / "config.json", allow_hf_cache=True)["text_config"]
        tiny_cfg_dict = dict(raw_cfg)
        tiny_cfg_dict.update(
            {
                "vocab_size": 128,
                "vocab_size_per_layer_input": 128,
                "hidden_size": 64,
                "intermediate_size": 128,
                "num_hidden_layers": 4,
                "num_kv_shared_layers": 2,
                "layer_types": ["sliding_attention", "full_attention", "sliding_attention", "full_attention"],
                "num_attention_heads": 2,
                "num_key_value_heads": 1,
                "head_dim": 16,
                "global_head_dim": 16,
                "num_global_key_value_heads": 1,
                "hidden_size_per_layer_input": 16,
                "sliding_window": 8,
                "pad_token_id": 0,
                "eos_token_id": 1,
                "bos_token_id": 2,
            }
        )
        torch.manual_seed(183002)
        tiny_cfg = Gemma4TextConfig(**tiny_cfg_dict)
        tiny_model = Gemma4TextModel(tiny_cfg).to(device=device, dtype=torch.bfloat16)
        tiny_model.eval()
        for li in range(4):
            tiny_model.layers[li].layer_scalar = st["nn"].Buffer(torch.ones(1, device=device, dtype=torch.float32))
            for attr_s in VALVE_ATTRS[1:]:
                p = _get_submodule_by_path(tiny_model, f"layers.{li}.{attr_s}")
                p.data = p.data.to(torch.float32)

        for li in range(4):
            for attr_s in VALVE_ATTRS:
                t_chk = _get_submodule_by_path(tiny_model, f"layers.{li}.{attr_s}")
                if t_chk.dtype != torch.float32:
                    raise RuntimeError(f"Expected float32 valve dtype on layers.{li}.{attr_s}, got {t_chk.dtype}")

        ref_ple_w = tiny_model.embed_tokens_per_layer.weight.detach().clone()
        tiny_model.embed_tokens_per_layer = make_cpu_pinned_ple_module(
            ref_ple_w, tiny_cfg.pad_token_id, float(tiny_cfg.hidden_size_per_layer_input) ** 0.5, torch, st["nn"]
        )
        if "embed_tokens_per_layer.weight" in tiny_model.state_dict():
            raise RuntimeError("CpuPinnedPleEmbedding leaked weight into state_dict")

        SiliLin = make_siliquant_linear_class(torch, st["nn"], F)
        tiny_targets: list[str] = []
        for pname in (
            "layers.1.self_attn.q_proj",
            "layers.1.self_attn.k_proj",
            "layers.1.self_attn.v_proj",
            "layers.1.self_attn.o_proj",
            "layers.2.self_attn.q_proj",
            "layers.2.self_attn.o_proj",
            "layers.2.per_layer_projection",
            "layers.3.self_attn.q_proj",
            "layers.3.self_attn.o_proj",
            "layers.3.per_layer_projection",
        ):
            orig = _get_submodule_by_path(tiny_model, pname)
            w_p = orig.weight.detach().clone()
            yi, sci, _, _ = quantize_a16_block_h4_torch(
                w_p, h4_mat=h4, cw_search=cw_f16, cw_f32=cw_f32, group_size=16, torch=torch
            )
            b_p, m_p = pack_a16_tensor_torch(yi, sci, group_size=16, torch=torch)
            sl = SiliLin(
                in_features=orig.in_features,
                out_features=orig.out_features,
                buffers=b_p,
                meta=m_p,
                h4_mat=h4,
                cw_i8=cw_i8,
                cache_dequantized=True,
                compute_dtype=torch.bfloat16,
            ).to(device)
            _set_submodule_by_path(tiny_model, pname, sl)
            tiny_targets.append(pname)

        mode3_refused = False
        try:
            _get_submodule_by_path(tiny_model, tiny_targets[0]).set_perturbation(None, None, mode=3)
        except ValueError:
            mode3_refused = True
        if not mode3_refused:
            raise RuntimeError("Negative control failed: mode=3 perturbation was not rejected")

        ids = torch.tensor([[0, 0, 2, 11, 27, 45, 7], [0, 2, 15, 22, 33, 44, 55]], device=device, dtype=torch.long)
        mask = (ids != 0).long()
        bad_ids = torch.tensor([[0, 0, 19, 11, 27, 45, 7], [0, 2, 15, 22, 33, 44, 55]], device=device, dtype=torch.long)
        bad_bos_refused = False
        try:
            assert_batch_has_bos_torch(bad_ids, mask)
        except ValueError:
            bad_bos_refused = True
        if not bad_bos_refused:
            raise RuntimeError("Negative control failed: batch without BOS=2 was accepted")

        tiny_valves = Gemma4ValveState(text_model=tiny_model, valve_layers=[1, 2, 3], device=device, st=st)
        hoister = HoistedGemma4Forward(tiny_model, st)
        with torch.inference_mode():
            lg_full = hoister.run_full_unhoisted(ids, mask)
            h_pref = hoister.run_prefix(ids, mask, prefix_layers=1)
            lg_hoist = hoister.run_suffix_1x(h_pref)
            err_1x = float((lg_full - lg_hoist).abs().max().item())

            pert = {
                n: (
                    torch.randn((LORA_RANK, _get_submodule_by_path(tiny_model, n).in_features), device=device, dtype=torch.bfloat16) * 0.1,
                    torch.randn((_get_submodule_by_path(tiny_model, n).out_features, LORA_RANK), device=device, dtype=torch.bfloat16) * 0.1,
                )
                for n in tiny_targets
            }
            v_pert = {
                vn: torch.randn_like(tiny_valves.v_cur_f32[vn]) * 0.05
                for vn in tiny_valves.names
            }
            for n in tiny_targets:
                _get_submodule_by_path(tiny_model, n).set_perturbation(*pert[n], mode=1)
            tiny_valves.set_perturbation(v_pert, mode=1)
            lg_p_h = hoister.run_suffix_1x(h_pref)
            lg_p_f = hoister.run_full_unhoisted(ids, mask)
            err_1x_p = float((lg_p_h - lg_p_f).abs().max().item())

            for n in tiny_targets:
                _get_submodule_by_path(tiny_model, n).set_perturbation(*pert[n], mode=-1)
            tiny_valves.set_perturbation(v_pert, mode=-1)
            lg_m_h = hoister.run_suffix_1x(h_pref)
            lg_m_f = hoister.run_full_unhoisted(ids, mask)
            err_1x_m = float((lg_m_h - lg_m_f).abs().max().item())

            for n in tiny_targets:
                _get_submodule_by_path(tiny_model, n).set_perturbation(None, None, mode=0)
            tiny_valves.set_perturbation(None, mode=0)

        err_1x_pert = max(err_1x_p, err_1x_m)
        if err_1x > 1e-5 or err_1x_pert > 1e-5:
            raise RuntimeError(f"Tiny Gemma4 prefix hoist parity exceeded 1e-5: unpert={err_1x}, pert={err_1x_pert}")

        v_snap = tiny_valves.snapshot_f32()
        tiny_valves.step_commit({vn: torch.ones_like(tiny_valves.v_cur_f32[vn]) * 0.5 for vn in tiny_valves.names}, eta_valve=0.01)
        tiny_valves.restore_from_snapshot(v_snap)
        for vn in tiny_valves.names:
            if not torch.equal(tiny_valves.param_refs[vn].data.cpu(), v_snap[vn]):
                raise RuntimeError(f"Valve snapshot/restore mismatch on {vn}")

        w_piwl = (torch.randn((64, 128), generator=gen, dtype=torch.float32) * 0.04).to(device)
        y_pi, sc_pi, _, _ = quantize_a16_block_h4_torch(
            w_piwl, h4_mat=h4, cw_search=cw_f16, cw_f32=cw_f32, group_size=128, torch=torch
        )
        b_pi, m_pi = pack_a16_tensor_torch(y_pi, sc_pi, group_size=128, torch=torch)
        lin_full = SiliLin(in_features=128, out_features=64, buffers=b_pi, meta=m_pi, h4_mat=h4, cw_i8=cw_i8, cache_dequantized=True, compute_dtype=torch.bfloat16).to(device)
        lin_strm = SiliLin(in_features=128, out_features=64, buffers={k: v.clone() for k, v in b_pi.items()}, meta=m_pi, h4_mat=h4, cw_i8=cw_i8, cache_dequantized=True, compute_dtype=torch.bfloat16).to(device)
        tiny_model.test_piwl_full = lin_full
        tiny_model.test_piwl_strm = lin_strm
        piwl_full = PiwlState(text_model=tiny_model, target_names=["test_piwl_full"], y_init_cpu={"test_piwl_full": y_pi.to(torch.int8).cpu()}, scales_f16_cpu={"test_piwl_full": sc_pi.cpu()}, h4_mat_gpu=h4, cw_f32_gpu=cw_f32, st=st, chunk_rows=64)
        piwl_strm = PiwlState(text_model=tiny_model, target_names=["test_piwl_strm"], y_init_cpu={"test_piwl_strm": y_pi.to(torch.int8).cpu()}, scales_f16_cpu={"test_piwl_strm": sc_pi.cpu()}, h4_mat_gpu=h4, cw_f32_gpu=cw_f32, st=st, chunk_rows=16)
        g_a = torch.ones((4, 128), device=device) * 0.2
        g_b = torch.ones((64, 4), device=device) * 0.2
        st_f = piwl_full.step_commit({"test_piwl_full": (g_a, g_b)}, eta=0.002, device=device)
        st_s = piwl_strm.step_commit({"test_piwl_strm": (g_a, g_b)}, eta=0.002, device=device)
        if not torch.equal(lin_full._cached_weight, lin_strm._cached_weight) or st_f["syndrome_errors"] != 0 or st_s["syndrome_errors"] != 0:
            raise RuntimeError(f"Streamed step_commit mismatch vs unstreamed: {st_f} vs {st_s}")

        tok = st["AutoTokenizer"].from_pretrained(verified["model_dir"], local_files_only=True)
        cd = generate_countdown_splits()
        upstream_omitted_bos = False
        for item in cd["train"][:2]:
            raw_no_bos = tok.encode(item["prompt"], add_special_tokens=True)
            pids = encode_gemma4_with_bos(tok, item["prompt"], label="selftest_prompt")
            fids = encode_gemma4_with_bos(tok, item["prompt"] + item["gold"], label="selftest_full")
            if pids[0] != GEMMA4_BOS_TOKEN_ID or fids[0] != GEMMA4_BOS_TOKEN_ID:
                raise RuntimeError("BOS=2 missing in selftest tokenizer output")
            if fids[: len(pids)] != pids:
                raise RuntimeError("Countdown prompt/gold BPE prefix mismatch with BOS=2")
            upstream_omitted_bos = (not raw_no_bos) or (raw_no_bos[0] != GEMMA4_BOS_TOKEN_ID)

        _, gen_cached, _ = _decode_batch_with_cache(
            tiny_model, ids, mask, max_new_tokens=4, tok=tok, st=st, temperature=0.0
        )
        cur_i, cur_m = ids.clone(), mask.clone()
        uncached_cols: list[Any] = []
        with torch.inference_mode():
            for _ in range(4):
                lg_step = hoister.run_full_unhoisted(cur_i, cur_m)[:, -1, :]
                nxt_u = lg_step.argmax(dim=-1).to(device)
                uncached_cols.append(nxt_u)
                cur_i = torch.cat([cur_i, nxt_u.unsqueeze(1)], dim=1)
                cur_m = torch.cat([cur_m, torch.ones((cur_m.shape[0], 1), device=device, dtype=cur_m.dtype)], dim=1)
        if not torch.equal(gen_cached, torch.stack(uncached_cols, dim=1)):
            raise RuntimeError("Cached Gemma4 greedy decode diverged from uncached full forward")

        return {
            "schema": "aletheia.s182b4.torch_selftest.v1",
            "device": str(device),
            "mse_a16": mse_a16,
            "shard_reload_parity_exact": True,
            "fp32_valve_dtype_invariant": True,
            "tiny_hoist_err_1x": err_1x,
            "tiny_hoist_err_1x_perturbed": err_1x_pert,
            "mode3_2x_dropped": mode3_refused,
            "valve_snapshot_restore_exact": True,
            "streamed_step_commit_exact": True,
            "upstream_tokenizer_omits_bos": bool(upstream_omitted_bos),
            "bos_token_id_enforced": GEMMA4_BOS_TOKEN_ID,
            "sigma_valve": SIGMA_VALVE,
            "status": "PASS",
        }
    finally:
        release_heavy_loader_lock(lock_fd)


# ---------------------------------------------------------------------------
# Live GPU Pipeline Components (Disjoint Data, Quantization, ES, Eval, Staging)
# ---------------------------------------------------------------------------

def load_all_disjoint_datasets(verified: dict[str, Any], tok: Any, st: dict[str, Any]) -> dict[str, Any]:
    """Load Countdown, GSM8K (zero test overlap + pinned sha256), and WikiText-2 splits with explicit bos=2."""
    pq = st["pq"]
    prereg = verified["prereg"]
    ds_paths = verified["dataset_paths"]

    cd_cfg = prereg["datasets_disjoint"]["countdown_verifiable"]
    cd_splits = generate_countdown_splits(
        n_train=int(cd_cfg["n_train"]),
        train_seed=int(cd_cfg["train_seed"]),
        n_test=int(cd_cfg["n_test_heldout"]),
        test_seed=int(cd_cfg["test_seed"]),
        n_cal=int(cd_cfg["n_cal_disjoint"]),
        cal_seed=int(cd_cfg["cal_seed"]),
    )

    gsm_test_tbl = pq.read_table(ds_paths["gsm8k_main_test_parquet"])
    gsm_train_tbl = pq.read_table(ds_paths["gsm8k_main_train_parquet"])
    test_qs = gsm_test_tbl["question"].to_pylist()
    test_as = gsm_test_tbl["answer"].to_pylist()
    train_qs = gsm_train_tbl["question"].to_pylist()
    train_as = gsm_train_tbl["answer"].to_pylist()

    test_q_norm = {re.sub(r"\s+", " ", q.strip().lower()) for q in test_qs}
    gsm_ood_cfg = prereg["datasets_disjoint"]["ood_gsm8k_heldout"]
    elig_ood = [
        i
        for i, (q, a) in enumerate(zip(test_qs, test_as))
        if (len(q) + len(a) <= int(gsm_ood_cfg["max_chars"])) and (gsm8k_extract_gold_fraction(a) is not None)
    ]
    picked_ood = sorted(random.Random(int(gsm_ood_cfg["selection_seed"])).sample(elig_ood, int(gsm_ood_cfg["n_items"])))
    ood_payload = json.dumps(
        [{"idx": i, "q": test_qs[i], "gold": str(gsm8k_extract_gold_fraction(test_as[i]))} for i in picked_ood],
        separators=(",", ":"),
        sort_keys=True,
    )
    ood_sha = sha256_text(ood_payload)
    if ood_sha != str(gsm_ood_cfg["expected_selection_sha256"]):
        raise ValueError(f"GSM8K OOD selection sha256 mismatch: {ood_sha} != {gsm_ood_cfg['expected_selection_sha256']}")

    gsm_ood_items = []
    for i in picked_ood:
        gold_f = gsm8k_extract_gold_fraction(test_as[i])
        n_ann, n_ok = gsm8k_verify_annotations(test_as[i])
        clean_ans = " " + re.sub(r"<<[^<>]*>>", "", test_as[i]).strip()
        gsm_ood_items.append(
            {
                "row_idx": i,
                "question": test_qs[i],
                "gold_frac": str(gold_f),
                "prompt": format_gsm8k_prompt(test_qs[i]),
                "gold": clean_ans,
                "n_ann": n_ann,
                "n_ann_ok": n_ok,
            }
        )

    gsm_tr_cfg = prereg["datasets_disjoint"]["gsm8k_train_and_cal"]
    elig_train_idx = [
        i
        for i, (q, a) in enumerate(zip(train_qs, train_as))
        if (len(q) <= int(gsm_tr_cfg["train_max_chars"]))
        and (re.sub(r"\s+", " ", q.strip().lower()) not in test_q_norm)
        and (gsm8k_extract_gold_fraction(a) is not None)
    ]
    picked_tr = sorted(random.Random(int(gsm_tr_cfg["train_seed"])).sample(elig_train_idx, int(gsm_tr_cfg["n_train_es"])))
    picked_tr_set = set(picked_tr)
    elig_cal_idx = [
        i
        for i, (q, a) in enumerate(zip(train_qs, train_as))
        if (i not in picked_tr_set)
        and (len(q) <= int(gsm_tr_cfg["cal_max_chars"]))
        and (re.sub(r"\s+", " ", q.strip().lower()) not in test_q_norm)
        and (gsm8k_extract_gold_fraction(a) is not None)
    ]
    picked_cal = sorted(random.Random(int(gsm_tr_cfg["cal_seed"])).sample(elig_cal_idx, int(gsm_tr_cfg["n_cal_ood"])))

    def _build_gsm_rows(idxs: list[int]) -> list[dict[str, Any]]:
        rows = []
        for i in idxs:
            gf = gsm8k_extract_gold_fraction(train_as[i])
            clean_ans = " " + re.sub(r"<<[^<>]*>>", "", train_as[i]).strip()
            rows.append(
                {
                    "row_idx": i,
                    "question": train_qs[i],
                    "gold_frac": str(gf),
                    "prompt": format_gsm8k_prompt(train_qs[i]),
                    "gold": clean_ans,
                }
            )
        return rows

    gsm_train_items = _build_gsm_rows(picked_tr)
    gsm_cal_items = _build_gsm_rows(picked_cal)

    def _load_wt2_bos(pq_path: str, n_chunks: int, seq_len: int, seed: int) -> tuple[list[list[int]], list[int]]:
        tbl = pq.read_table(pq_path)
        texts = [t for t in tbl["text"].to_pylist() if isinstance(t, str) and t.strip()]
        raw_ids = [int(t) for t in tok.encode("\n\n".join(texts), add_special_tokens=False)]
        return tokenize_wt2_windows_with_bos(
            raw_ids, n_chunks=n_chunks, seq_len=seq_len, seed=seed, bos_id=GEMMA4_BOS_TOKEN_ID
        )

    wt_t_cfg = prereg["datasets_disjoint"]["wikitext2_test_guard"]
    wt_v_cfg = prereg["datasets_disjoint"]["wikitext2_validation_drift_clamp"]
    wt2_test, wt2_test_chunk0_no_bos = _load_wt2_bos(
        ds_paths["wikitext2_raw_test_parquet"],
        int(wt_t_cfg["n_chunks"]),
        int(wt_t_cfg["seq_len_tokens"]),
        int(wt_t_cfg["chunk_seed"]),
    )
    wt2_val, _ = _load_wt2_bos(
        ds_paths["wikitext2_raw_validation_parquet"],
        int(wt_v_cfg["n_chunks"]),
        int(wt_v_cfg["seq_len_tokens"]),
        int(wt_v_cfg["chunk_seed"]),
    )

    return {
        "cd": cd_splits,
        "gsm_train": gsm_train_items,
        "gsm_cal": gsm_cal_items,
        "gsm_ood": gsm_ood_items,
        "gsm_ood_sha256": ood_sha,
        "gsm_ood_indices": picked_ood,
        "wt2_test": wt2_test,
        "wt2_test_chunk0_no_bos": wt2_test_chunk0_no_bos,
        "wt2_val": wt2_val,
    }


def _pack_qa_batch(
    items: list[dict[str, Any]],
    tok: Any,
    device: Any,
    torch: Any,
    *,
    allow_no_bos_diagnostic: bool = False,
) -> dict[str, Any]:
    """Tokenize left-padded prompt+gold batch with explicit bos=2 + causal prompt-tail indices."""
    pad_id = int(tok.pad_token_id)
    seqs: list[list[int]] = []
    ans_starts: list[int] = []
    prompt_seqs: list[list[int]] = []
    for item in items:
        if allow_no_bos_diagnostic:
            pids = [int(t) for t in tok.encode(item["prompt"], add_special_tokens=True)]
            fids = [int(t) for t in tok.encode(item["prompt"] + item["gold"], add_special_tokens=True)]
        else:
            pids = encode_gemma4_with_bos(tok, item["prompt"], label="qa_prompt")
            fids = encode_gemma4_with_bos(tok, item["prompt"] + item["gold"], label="qa_full")
        pref = 0
        while pref < len(pids) and pref < len(fids) and pids[pref] == fids[pref]:
            pref += 1
        prompt_seqs.append(pids)
        seqs.append(fids)
        ans_starts.append(pref)

    max_len = max(len(s) for s in seqs)
    b = len(seqs)
    input_ids = torch.full((b, max_len), pad_id, device=device, dtype=torch.long)
    attn_mask = torch.zeros((b, max_len), device=device, dtype=torch.long)
    target_mask = torch.zeros((b, max_len - 1), device=device, dtype=torch.float32)
    kl_pos_idx = torch.zeros((b, PROMPT_KL_TOKENS), device=device, dtype=torch.long)
    kl_valid_mask = torch.zeros((b, PROMPT_KL_TOKENS), device=device, dtype=torch.float32)
    min_tgt_pos = max_len - 1
    for i, (s, a_start) in enumerate(zip(seqs, ans_starts)):
        pad_n = max_len - len(s)
        input_ids[i, pad_n:] = torch.tensor(s, device=device, dtype=torch.long)
        attn_mask[i, pad_n:] = 1
        start_pred = max(0, pad_n + a_start - 1)
        target_mask[i, start_pred:] = 1.0
        if start_pred < min_tgt_pos:
            min_tgt_pos = start_pred

        p_end = pad_n + a_start
        p_begin = max(pad_n, p_end - PROMPT_KL_TOKENS)
        n_valid = max(0, p_end - p_begin)
        if n_valid > 0:
            off = PROMPT_KL_TOKENS - n_valid
            kl_pos_idx[i, off:] = torch.arange(p_begin, p_end, device=device, dtype=torch.long)
            kl_valid_mask[i, off:] = 1.0

    max_p = max(len(p) for p in prompt_seqs)
    p_ids = torch.full((b, max_p), pad_id, device=device, dtype=torch.long)
    p_mask = torch.zeros((b, max_p), device=device, dtype=torch.long)
    for i, p in enumerate(prompt_seqs):
        pad_n = max_p - len(p)
        p_ids[i, pad_n:] = torch.tensor(p, device=device, dtype=torch.long)
        p_mask[i, pad_n:] = 1

    if not allow_no_bos_diagnostic:
        assert_batch_has_bos_torch(input_ids, attn_mask, bos_id=GEMMA4_BOS_TOKEN_ID, label="pack_qa_full")
        assert_batch_has_bos_torch(p_ids, p_mask, bos_id=GEMMA4_BOS_TOKEN_ID, label="pack_qa_prompt")

    return {
        "input_ids": input_ids,
        "attention_mask": attn_mask,
        "target_ids": input_ids[:, 1:].contiguous(),
        "target_mask": target_mask[:, min_tgt_pos:].contiguous(),
        "logits_start": int(min_tgt_pos),
        "n_keep": int((max_len - 1) - min_tgt_pos),
        "kl_pos_idx": kl_pos_idx,
        "kl_valid_mask": kl_valid_mask,
        "prompt_ids": p_ids,
        "prompt_mask": p_mask,
    }


def eval_wt2_nll(
    text_model: Any,
    chunks: list[list[int]],
    device: Any,
    st: dict[str, Any],
    batch_size: int = EVAL_BATCH_WT2,
    *,
    allow_no_bos_diagnostic: bool = False,
) -> float:
    torch = st["torch"]
    hoister = HoistedGemma4Forward(text_model, st)
    tot_loss = 0.0
    tot_tok = 0
    with torch.inference_mode():
        for s0 in range(0, len(chunks), batch_size):
            batch = chunks[s0 : s0 + batch_size]
            if not allow_no_bos_diagnostic:
                for idx, row in enumerate(batch):
                    assert_sequence_has_bos(row, bos_id=GEMMA4_BOS_TOKEN_ID, label=f"wt2_eval[{s0 + idx}]")
            ids = torch.tensor(batch, device=device, dtype=torch.long)
            mask = torch.ones_like(ids)
            h_pref = hoister.run_prefix(ids, mask, prefix_layers=0, allow_no_bos_diagnostic=allow_no_bos_diagnostic)
            h_full = run_suffix_hidden_state_1x(hoister, h_pref, logits_start=0)[:, :-1, :]
            tgt = ids[:, 1:].contiguous()
            tmask = torch.ones_like(tgt, dtype=torch.float32)
            mean_nll, _ = compute_nll_from_hidden_chunked(text_model, h_full, tgt, tmask, st)
            nt = int(tgt.numel())
            tot_loss += float(mean_nll.item()) * float(nt)
            tot_tok += nt
            del ids, mask, h_pref, h_full, tgt, tmask
    return tot_loss / float(max(1, tot_tok))


def eval_qa_gt_nll(
    text_model: Any,
    items: list[dict[str, Any]],
    tok: Any,
    device: Any,
    st: dict[str, Any],
    batch_size: int = EVAL_BATCH_QA_NLL,
    *,
    allow_no_bos_diagnostic: bool = False,
) -> tuple[float, list[float]]:
    torch = st["torch"]
    hoister = HoistedGemma4Forward(text_model, st)
    per_item: list[float] = []
    with torch.inference_mode():
        for s0 in range(0, len(items), batch_size):
            sub = items[s0 : s0 + batch_size]
            pk = _pack_qa_batch(sub, tok, device, torch, allow_no_bos_diagnostic=allow_no_bos_diagnostic)
            ls = int(pk["logits_start"])
            nk = int(pk["n_keep"])
            h_pref = hoister.run_prefix(
                pk["input_ids"], pk["attention_mask"], prefix_layers=0, allow_no_bos_diagnostic=allow_no_bos_diagnostic
            )
            h_slice = run_suffix_hidden_state_1x(hoister, h_pref, logits_start=ls)[:, :nk, :]
            _, row_nll = compute_nll_from_hidden_chunked(
                text_model, h_slice, pk["target_ids"][:, ls : ls + nk], pk["target_mask"][:, :nk], st
            )
            per_item.extend(float(v) for v in row_nll.tolist())
            del pk, h_pref, h_slice, row_nll
    return float(sum(per_item) / float(len(per_item))), per_item


def _decode_batch_with_cache(
    text_model: Any,
    prompt_ids: Any,
    prompt_mask: Any,
    *,
    max_new_tokens: int,
    tok: Any,
    st: dict[str, Any],
    temperature: float = 0.0,
    top_p: float = 0.95,
    rng_gen: Any | None = None,
    stop_tokens: tuple[int, ...] = (),
) -> tuple[list[str], Any, Any]:
    """Fast manual KV-cached autoregressive decode respecting Gemma4 shared_kv_states & bos=2."""
    torch = st["torch"]
    F = st["F"]
    from transformers import DynamicCache

    assert_batch_has_bos_torch(prompt_ids, prompt_mask, bos_id=GEMMA4_BOS_TOKEN_ID, label="decode_prompt")
    b, _ = prompt_ids.shape
    cache = DynamicCache(config=text_model.config)
    pos_ids = (prompt_mask.long().cumsum(-1) - 1).clamp_min(0)
    cur_ids = prompt_ids
    cur_mask = prompt_mask
    generated: list[Any] = []
    logprobs: list[Any] = []
    finished = torch.zeros((b,), device=prompt_ids.device, dtype=torch.bool)
    eos_id = int(tok.eos_token_id)
    w_lm = text_model.embed_tokens.weight

    with torch.inference_mode():
        for step in range(max_new_tokens):
            step_pos = pos_ids if step == 0 else (cur_mask.long().sum(dim=-1, keepdim=True) - 1).clamp_min(0)
            out = text_model(
                input_ids=cur_ids,
                attention_mask=cur_mask,
                position_ids=step_pos,
                cache=cache,
                use_cache=True,
                logits_to_keep=1,
            )
            h_last = out.last_hidden_state[:, -1, :]
            lg = F.linear(h_last, w_lm.to(h_last.dtype) if w_lm.dtype != h_last.dtype else w_lm).to(torch.float32)
            lg.div_(LOGIT_SOFTCAP).tanh_().mul_(LOGIT_SOFTCAP)
            lp = F.log_softmax(lg, dim=-1)
            if temperature <= 0.0:
                nxt = lg.argmax(dim=-1)
            else:
                scaled = lg / float(temperature)
                probs = F.softmax(scaled, dim=-1)
                if top_p < 1.0:
                    sp, si = torch.sort(probs, descending=True, dim=-1)
                    cs = torch.cumsum(sp, dim=-1)
                    keep = (cs - sp) < float(top_p)
                    keep[:, 0] = True
                    sp = sp * keep.to(sp.dtype)
                    sp = sp / sp.sum(dim=-1, keepdim=True).clamp_min(1e-8)
                    pick = torch.multinomial(sp, num_samples=1, generator=rng_gen)
                    nxt = si.gather(1, pick).squeeze(1)
                else:
                    nxt = torch.multinomial(probs, num_samples=1, generator=rng_gen).squeeze(1)
            tok_lp = lp.gather(1, nxt.unsqueeze(1)).squeeze(1)
            nxt = torch.where(finished, torch.full_like(nxt, eos_id), nxt)
            generated.append(nxt)
            logprobs.append(tok_lp)
            is_stop = (nxt == eos_id) | (nxt == 106)
            for st_tok in stop_tokens:
                is_stop = is_stop | (nxt == int(st_tok))
            finished = finished | is_stop
            if bool(finished.all().item()):
                break
            cur_ids = nxt.unsqueeze(1)
            cur_mask = torch.cat([cur_mask, torch.ones((b, 1), device=cur_mask.device, dtype=cur_mask.dtype)], dim=1)

    gen_t = torch.stack(generated, dim=1)
    lp_t = torch.stack(logprobs, dim=1)
    texts = [tok.decode(row.tolist(), skip_special_tokens=True) for row in gen_t]
    return texts, gen_t, lp_t


def eval_qa_pass1(
    text_model: Any,
    items: list[dict[str, Any]],
    *,
    task: str,
    tok: Any,
    device: Any,
    st: dict[str, Any],
    batch_size: int | None = None,
) -> tuple[float, float, list[int]]:
    torch = st["torch"]
    newline_ids = [int(t) for t in tok.encode("\n", add_special_tokens=False)]
    stop_toks = tuple(newline_ids[:1]) if task == "countdown" and newline_ids else ()
    max_new = PASS1_MAX_NEW_CD if task == "countdown" else PASS1_MAX_NEW_GSM
    eff_bs = batch_size if batch_size is not None else (EVAL_BATCH_PASS1_CD if task == "countdown" else EVAL_BATCH_PASS1_GSM)
    passes: list[int] = []
    rewards: list[float] = []
    for s0 in range(0, len(items), eff_bs):
        sub = items[s0 : s0 + eff_bs]
        pk = _pack_qa_batch(sub, tok, device, torch)
        texts, _, _ = _decode_batch_with_cache(
            text_model,
            pk["prompt_ids"],
            pk["prompt_mask"],
            max_new_tokens=max_new,
            tok=tok,
            st=st,
            temperature=0.0,
            stop_tokens=stop_toks,
        )
        for item, txt in zip(sub, texts):
            if task == "countdown":
                ok, rew = verify_countdown_completion(txt, item["nums"], item["target"])
            else:
                ok, rew = verify_gsm8k_completion(txt, Fraction(item["gold_frac"]))
            passes.append(1 if ok else 0)
            rewards.append(float(rew))
        del pk
    return float(sum(passes) / float(len(passes))), float(sum(rewards) / float(len(rewards))), passes


def check_gpu_idle_and_other_pids(max_used_mib: float = GPU_START_MAX_USED_MIB) -> float:
    out = subprocess.check_output(
        ["nvidia-smi", "--query-gpu=memory.used", "--format=csv,noheader,nounits"],
        text=True,
        timeout=10,
    ).strip()
    used_mib = float(out.splitlines()[0].strip())
    if used_mib >= float(max_used_mib):
        raise RuntimeError(f"GPU busy: nvidia-smi memory.used={used_mib} MiB >= {max_used_mib} MiB")
    apps_out = subprocess.check_output(
        ["nvidia-smi", "--query-compute-apps=pid", "--format=csv,noheader"],
        text=True,
        timeout=10,
    ).strip()
    if apps_out:
        raise RuntimeError(f"GPU busy with active compute apps: {apps_out}")
    ps_out = subprocess.check_output(["ps", "-eo", "pid,args"], text=True, timeout=10)
    ignore_pids = {str(os.getpid()), str(os.getppid())}
    for line in ps_out.splitlines()[1:]:
        parts = line.strip().split(None, 1)
        if len(parts) < 2 or parts[0] in ignore_pids:
            continue
        cmd = parts[1]
        if (
            "python" in cmd
            and "CUDA_VISIBLE_DEVICES=" not in cmd
            and not any(s in cmd for s in ("--cpu-selftest", "--torch-selftest", "--check", "audit-check", "test_s1"))
            and any(k in cmd for k in ("s175f_", "s180c_", "s182b", "s182c_", "s182d_", "s182e_", "s182f_", "s182g_"))
        ):
            raise RuntimeError(f"Active competing GPU track process detected: {line.strip()}")
    return used_mib


def build_base_gemma4_and_quantize(verified: dict[str, Any], device: Any, st: dict[str, Any]) -> dict[str, Any]:
    """Load Gemma4TextModel with T_prune + T_mem + FP32 norms/layer_scalar + T_Q (276/276 A_16-BlockH4)."""
    torch = st["torch"]
    nn = st["nn"]
    F = st["F"]
    safe_open = st["safe_open"]
    Gemma4TextConfig = st["Gemma4TextConfig"]
    Gemma4TextModel = st["Gemma4TextModel"]
    Gemma4TextRotaryEmbedding = st["Gemma4TextRotaryEmbedding"]
    SiliLin = make_siliquant_linear_class(torch, nn, F)

    model_dir = Path(verified["model_dir"])
    cfg_raw = read_json_nofollow(model_dir / "config.json", allow_hf_cache=True)
    text_cfg = Gemma4TextConfig(**cfg_raw["text_config"])

    with torch.device("meta"):
        text_model = Gemma4TextModel(text_cfg)

    text_model.rotary_emb = Gemma4TextRotaryEmbedding(text_cfg, device=device)
    text_model.embed_tokens.embed_scale = torch.tensor(float(text_cfg.hidden_size) ** 0.5, device=device, dtype=torch.float32)

    cw_i8, cw_f16, cw_f32 = _a16_codebook_tensors(device, torch)
    h4_gpu = _sylvester_hadamard_torch(4, device, torch)

    sf_path = model_dir / "model.safetensors"
    dead_pruned_tensors = 0
    dead_pruned_params = 0
    live_2d_names: list[str] = []
    cpu_packed_a16: dict[str, dict[str, Any]] = {}
    y_init_cpu: dict[str, Any] = {}
    scales_f16_cpu: dict[str, Any] = {}
    valves_init_cpu: dict[str, Any] = {}
    mse_a16_sum = 0.0
    total_2d_params = 0
    total_secded = 0
    total_oob = 0
    packed_bytes_total = 0

    with safe_open(str(sf_path), framework="pt", device="cpu") as f:
        for k in sorted(f.keys()):
            if k.startswith("model.vision_tower.") or k.startswith("model.audio_tower."):
                continue
            if not k.startswith("model.language_model."):
                continue
            sub_k = k[len("model.language_model.") :]
            if sub_k.startswith("layers."):
                li = int(sub_k.split("layers.")[1].split(".")[0])
                if li >= 15 and (".self_attn.k_proj." in sub_k or ".self_attn.v_proj." in sub_k or ".self_attn.k_norm." in sub_k):
                    t_dead = f.get_tensor(k)
                    dead_pruned_tensors += 1
                    dead_pruned_params += int(t_dead.numel())
                    continue

            t_cpu = f.get_tensor(k)
            if sub_k == "embed_tokens_per_layer.weight":
                text_model.embed_tokens_per_layer = make_cpu_pinned_ple_module(
                    t_cpu, text_cfg.pad_token_id, float(text_cfg.hidden_size_per_layer_input) ** 0.5, torch, nn
                )
                continue

            if sub_k == "embed_tokens.weight":
                text_model.embed_tokens.weight = nn.Parameter(t_cpu.to(device=device, dtype=torch.bfloat16), requires_grad=False)
                continue

            if t_cpu.ndim == 2 and sub_k.endswith(".weight"):
                mod_path = sub_k[: -len(".weight")]
                orig_lin = _get_submodule_by_path(text_model, mod_path)
                m, k_dim = int(t_cpu.shape[0]), int(t_cpu.shape[1])
                if (k_dim % GROUP_SIZE) != 0:
                    raise RuntimeError(f"Incompatible K={k_dim} for g={GROUP_SIZE} at {mod_path}")
                w_gpu = t_cpu.to(device=device, dtype=torch.float32)
                y_i32, sc_f16, _, mse = quantize_a16_block_h4_torch(
                    w_gpu, h4_mat=h4_gpu, cw_search=cw_f16, cw_f32=cw_f32, torch=torch
                )
                bufs_gpu, meta = pack_a16_tensor_torch(y_i32, sc_f16, torch=torch)
                _, syn_chk = dequantize_a16_weight_torch(
                    bufs_gpu, meta, h4_mat=h4_gpu, cw_i8=cw_i8, verify_syndrome=True, target_dtype=torch.bfloat16, torch=torch
                )
                total_secded += int(syn_chk)
                mse_a16_sum += mse * float(m * k_dim)
                total_2d_params += m * k_dim
                live_2d_names.append(mod_path)

                y_init_cpu[mod_path] = y_i32.to(torch.int8).cpu()
                scales_f16_cpu[mod_path] = sc_f16.cpu()
                bufs_cpu = {bn: bt.cpu() for bn, bt in bufs_gpu.items()}
                cpu_packed_a16[mod_path] = {"buffers": bufs_cpu, "meta": meta}

                s_mod = SiliLin(
                    in_features=orig_lin.in_features,
                    out_features=orig_lin.out_features,
                    buffers=bufs_gpu,
                    meta=meta,
                    h4_mat=h4_gpu,
                    cw_i8=cw_i8,
                    cache_dequantized=False,
                    compute_dtype=torch.bfloat16,
                ).to(device)
                packed_bytes_total += s_mod.packed_bytes()
                _set_submodule_by_path(text_model, mod_path, s_mod)
                del w_gpu, y_i32, bufs_gpu
            else:
                parent_path, attr = sub_k.rsplit(".", 1)
                parent = _get_submodule_by_path(text_model, parent_path) if parent_path else text_model
                val_fp32 = t_cpu.to(device=device, dtype=torch.float32)
                if attr == "layer_scalar":
                    parent.layer_scalar = nn.Buffer(val_fp32)
                    valves_init_cpu[sub_k] = val_fp32.cpu().clone()
                else:
                    setattr(parent, attr, nn.Parameter(val_fp32, requires_grad=False))
                    if sub_k.startswith("layers.") and any(sub_k.endswith(va) for va in VALVE_ATTRS[1:]):
                        valves_init_cpu[sub_k] = val_fp32.cpu().clone()

    for n, p in list(text_model.named_parameters()) + list(text_model.named_buffers()):
        if p.device.type == "meta":
            raise RuntimeError(f"Unmaterialized meta tensor remained: {n}")

    text_model.eval()
    return {
        "text_model": text_model,
        "text_cfg": text_cfg,
        "h4_gpu": h4_gpu,
        "cw_i8": cw_i8,
        "cw_f16": cw_f16,
        "cw_f32": cw_f32,
        "live_2d_names": live_2d_names,
        "cpu_packed_a16": cpu_packed_a16,
        "y_init_cpu": y_init_cpu,
        "scales_f16_cpu": scales_f16_cpu,
        "valves_init_cpu": valves_init_cpu,
        "dead_pruned_tensors": dead_pruned_tensors,
        "dead_pruned_params": dead_pruned_params,
        "a16_global_fro_mse": mse_a16_sum / float(max(1, total_2d_params)),
        "total_2d_params": total_2d_params,
        "secded_errors": total_secded,
        "oob_groups": total_oob,
        "packed_bytes_total": packed_bytes_total,
    }


def switch_model_to_cached_a16(base_bundle: dict[str, Any], device: Any, st: dict[str, Any]) -> None:
    """Populate all 276 linears from CPU packed A_16 into GPU BF16 cache cleanly."""
    torch = st["torch"]
    text_model = base_bundle["text_model"]
    h4 = base_bundle["h4_gpu"]
    cw_i8 = base_bundle["cw_i8"]
    for name in base_bundle["live_2d_names"]:
        mod = _get_submodule_by_path(text_model, name)
        mod.offload_packed_to_cpu()
        packed = base_bundle["cpu_packed_a16"][name]
        bufs_gpu = {k: v.to(device) for k, v in packed["buffers"].items()}
        wq, syn = dequantize_a16_weight_torch(
            bufs_gpu,
            packed["meta"],
            h4_mat=h4,
            cw_i8=cw_i8,
            verify_syndrome=False,
            target_dtype=torch.bfloat16,
            torch=torch,
        )
        if syn != 0:
            raise RuntimeError(f"Syndrome check failed restoring {name}")
        mod.set_cached_weight_direct(wq)
        del bufs_gpu, wq
    gc.collect()
    torch.cuda.empty_cache()


def restore_arm_linears_from_a16(
    arm_names: list[str],
    base_bundle: dict[str, Any],
    device: Any,
    st: dict[str, Any],
) -> None:
    """Restore perturbed matrices in-place back to frozen H0_Base_A16 before next seed/arm."""
    torch = st["torch"]
    text_model = base_bundle["text_model"]
    h4 = base_bundle["h4_gpu"]
    cw_i8 = base_bundle["cw_i8"]
    for name in arm_names:
        packed = base_bundle["cpu_packed_a16"][name]
        bufs_gpu = {k: v.to(device) for k, v in packed["buffers"].items()}
        wq, _ = dequantize_a16_weight_torch(
            bufs_gpu, packed["meta"], h4_mat=h4, cw_i8=cw_i8, verify_syndrome=False, target_dtype=torch.bfloat16, torch=torch
        )
        _get_submodule_by_path(text_model, name).set_cached_weight_direct(wq)
        del bufs_gpu, wq
    gc.collect()
    torch.cuda.empty_cache()


def restore_valves_from_base(
    valve_names: list[str],
    base_bundle: dict[str, Any],
    device: Any,
    st: dict[str, Any],
) -> None:
    """Restore FP32 layer_scalar and sandwich-norm weights back to frozen H0 values."""
    torch = st["torch"]
    text_model = base_bundle["text_model"]
    with torch.no_grad():
        for vn in valve_names:
            t_ref = _get_submodule_by_path(text_model, vn)
            t_ref.data.copy_(base_bundle["valves_init_cpu"][vn].to(device=device, dtype=torch.float32))


def benchmark_kg_ks2_hoist(
    *,
    base_bundle: dict[str, Any],
    datasets: dict[str, Any],
    tok: Any,
    device: Any,
    st: dict[str, Any],
) -> dict[str, Any]:
    """Verify KG-KS2: exact 1x-only L0..L9 prefix hoist parity <= 1e-5 (with H2 LoRA + calm valves) & >= 1.15x speedup."""
    torch = st["torch"]
    text_model = base_bundle["text_model"]
    hoister = HoistedGemma4Forward(text_model, st)
    h2_spec = _arm_spec("H2_KVHub_Sanctuary_CalmValves")
    h2_names = arm_expected_linear_paths("H2_KVHub_Sanctuary_CalmValves")
    h2_meta = [
        (n, _get_submodule_by_path(text_model, n).out_features, _get_submodule_by_path(text_model, n).in_features)
        for n in h2_names
    ]
    v_state = Gemma4ValveState(
        text_model=text_model, valve_layers=h2_spec["valve_layers"], device=device, st=st
    )

    pk = _pack_qa_batch(datasets["cd"]["train"][:ES_CD_TRAIN_SLICE], tok, device, torch)
    ls = int(pk["logits_start"])
    nk = int(pk["n_keep"])
    with torch.inference_mode():
        lg_full_1x_cpu = hoister.run_full_unhoisted(pk["input_ids"], pk["attention_mask"], logits_start=ls)[:, :nk, :]
        h_pref = hoister.run_prefix(pk["input_ids"], pk["attention_mask"], prefix_layers=HOIST_PREFIX_LAYERS)
        lg_hoist_1x_cpu = hoister.run_suffix_1x(h_pref, logits_start=ls)[:, :nk, :]
        max_err_1x = float((lg_full_1x_cpu - lg_hoist_1x_cpu).abs().max().item())
        del lg_full_1x_cpu, lg_hoist_1x_cpu

        draws = _generate_qmc_lora_draws(
            arm_linears=h2_meta, seed=183901, step_idx=0, n_pairs=N_PAIRS_P, device=device, torch=torch
        )
        v_draws = _generate_qmc_valve_draws(
            valve_state=v_state, seed=183901, step_idx=0, n_pairs=N_PAIRS_P, device=device, torch=torch
        )
        p0 = {n: (a * SIGMA_EVAL, b) for n, (a, b) in draws[0].items()}
        v0 = {vn: v_draws[0][vn] * SIGMA_VALVE for vn in v_state.names}
        for n in h2_names:
            _get_submodule_by_path(text_model, n).set_perturbation(*p0[n], mode=1)
        v_state.set_perturbation(v0, mode=1)
        lg_p_hoist = hoister.run_suffix_1x(h_pref, logits_start=ls)[:, :nk, :]
        lg_p_full = hoister.run_full_unhoisted(pk["input_ids"], pk["attention_mask"], logits_start=ls)[:, :nk, :]
        err_p = float((lg_p_hoist - lg_p_full).abs().max().item())
        del lg_p_hoist, lg_p_full

        for n in h2_names:
            _get_submodule_by_path(text_model, n).set_perturbation(*p0[n], mode=-1)
        v_state.set_perturbation(v0, mode=-1)
        lg_m_hoist = hoister.run_suffix_1x(h_pref, logits_start=ls)[:, :nk, :]
        lg_m_full = hoister.run_full_unhoisted(pk["input_ids"], pk["attention_mask"], logits_start=ls)[:, :nk, :]
        err_m = float((lg_m_hoist - lg_m_full).abs().max().item())
        del lg_m_hoist, lg_m_full, h_pref, p0, v0

        for n in h2_names:
            _get_submodule_by_path(text_model, n).set_perturbation(None, None, mode=0)
        v_state.set_perturbation(None, mode=0)
        max_err_1x_pert = max(err_p, err_m)
        gc.collect()
        torch.cuda.empty_cache()

    def run_unhoisted_perts() -> float:
        torch.cuda.synchronize()
        t0 = time.perf_counter()
        with torch.inference_mode():
            for p_idx in range(N_PAIRS_P):
                p_cur = {n: (a * SIGMA_EVAL, b) for n, (a, b) in draws[p_idx].items()}
                v_cur = {vn: v_draws[p_idx][vn] * SIGMA_VALVE for vn in v_state.names}
                for sign in (1, -1):
                    for n in h2_names:
                        _get_submodule_by_path(text_model, n).set_perturbation(*p_cur[n], mode=sign)
                    v_state.set_perturbation(v_cur, mode=sign)
                    h_p0 = hoister.run_prefix(pk["input_ids"], pk["attention_mask"], prefix_layers=0)
                    _ = run_suffix_hidden_state_1x(hoister, h_p0, logits_start=ls)
        for n in h2_names:
            _get_submodule_by_path(text_model, n).set_perturbation(None, None, mode=0)
        v_state.set_perturbation(None, mode=0)
        torch.cuda.synchronize()
        return time.perf_counter() - t0

    def run_hoisted_perts() -> float:
        torch.cuda.synchronize()
        t0 = time.perf_counter()
        with torch.inference_mode():
            hp = hoister.run_prefix(pk["input_ids"], pk["attention_mask"], prefix_layers=HOIST_PREFIX_LAYERS)
            for p_idx in range(N_PAIRS_P):
                p_cur = {n: (a * SIGMA_EVAL, b) for n, (a, b) in draws[p_idx].items()}
                v_cur = {vn: v_draws[p_idx][vn] * SIGMA_VALVE for vn in v_state.names}
                for sign in (1, -1):
                    for n in h2_names:
                        _get_submodule_by_path(text_model, n).set_perturbation(*p_cur[n], mode=sign)
                    v_state.set_perturbation(v_cur, mode=sign)
                    _ = run_suffix_hidden_state_1x(hoister, hp, logits_start=ls)
        for n in h2_names:
            _get_submodule_by_path(text_model, n).set_perturbation(None, None, mode=0)
        v_state.set_perturbation(None, mode=0)
        torch.cuda.synchronize()
        return time.perf_counter() - t0

    with torch.inference_mode():
        hp_w = hoister.run_prefix(pk["input_ids"], pk["attention_mask"], prefix_layers=HOIST_PREFIX_LAYERS)
        _ = run_suffix_hidden_state_1x(hoister, hp_w, logits_start=ls)
        del hp_w
    ratios: list[float] = []
    un_s_list: list[float] = []
    ho_s_list: list[float] = []
    for order in ("AB", "BA", "AB"):
        if order == "AB":
            t_u = run_unhoisted_perts()
            t_h = run_hoisted_perts()
        else:
            t_h = run_hoisted_perts()
            t_u = run_unhoisted_perts()
        un_s_list.append(t_u)
        ho_s_list.append(t_h)
        ratios.append(t_u / max(1e-6, t_h))

    del draws, v_draws, v_state, pk, hoister
    gc.collect()
    torch.cuda.empty_cache()
    return {
        "n_perts_per_trial": 2 * N_PAIRS_P,
        "prefix_layers": HOIST_PREFIX_LAYERS,
        "skip_fraction": round(float(HOIST_PREFIX_LAYERS) / 35.0, 4),
        "hoist_mode": "1x_exact_only",
        "mode3_2x_dropped": True,
        "max_abs_err_1x": max_err_1x,
        "max_abs_err_1x_perturbed": max_err_1x_pert,
        "unhoisted_perts_s": un_s_list,
        "hoisted_perts_s": ho_s_list,
        "ab_ba_speedups_x": ratios,
        "ab_ba_median_speedup_x": float(statistics.median(ratios)),
    }


def _arm_linear_names(arm_spec: dict[str, Any], live_set: set[str]) -> list[str]:
    out = arm_expected_linear_paths(arm_spec["name"])
    missing = [p for p in out if p not in live_set]
    if missing:
        raise RuntimeError(f"Arm {arm_spec['name']} missing live linears: {missing}")
    return out


def _build_rollout_batch_and_refs(
    *,
    text_model: Any,
    items: list[dict[str, Any]],
    task: str,
    max_new: int,
    tok: Any,
    device: Any,
    st: dict[str, Any],
    seed_step: int,
) -> dict[str, Any]:
    """Sample N_GROUP=2 rollouts per training item from current policy and compute group advantages."""
    torch = st["torch"]
    pk = _pack_qa_batch(items, tok, device, torch)
    p_ids = pk["prompt_ids"].repeat(MAXRL_N_GROUP, 1)
    p_mask = pk["prompt_mask"].repeat(MAXRL_N_GROUP, 1)
    rng_gen = torch.Generator(device=device).manual_seed(int(seed_step))
    newline_ids = [int(t) for t in tok.encode("\n", add_special_tokens=False)]
    stop_toks = tuple(newline_ids[:1]) if task == "countdown" and newline_ids else ()

    texts, gen_t, beh_lp = _decode_batch_with_cache(
        text_model,
        p_ids,
        p_mask,
        max_new_tokens=max_new,
        tok=tok,
        st=st,
        temperature=MAXRL_TEMP,
        top_p=MAXRL_TOP_P,
        rng_gen=rng_gen,
        stop_tokens=stop_toks,
    )
    n_items = len(items)
    eos_id = int(tok.eos_token_id)
    rewards = torch.zeros((MAXRL_N_GROUP, n_items), device=device, dtype=torch.float32)
    for g_idx in range(MAXRL_N_GROUP):
        for i, item in enumerate(items):
            txt = texts[g_idx * n_items + i]
            if task == "countdown":
                _, r = verify_countdown_completion(txt, item["nums"], item["target"])
            else:
                _, r = verify_gsm8k_completion(txt, Fraction(item["gold_frac"]))
            rewards[g_idx, i] = float(r)
    adv = (rewards - rewards.mean(dim=0, keepdim=True)) / rewards.std(dim=0, keepdim=True, unbiased=False).clamp_min(1e-3)
    adv_flat = adv.reshape(MAXRL_N_GROUP * n_items)

    seq_len_gen = int(gen_t.shape[1])
    gen_mask = torch.zeros((MAXRL_N_GROUP * n_items, seq_len_gen), device=device, dtype=torch.float32)
    for r_i in range(MAXRL_N_GROUP * n_items):
        for c_j in range(seq_len_gen):
            gen_mask[r_i, c_j] = 1.0
            if int(gen_t[r_i, c_j].item()) == eos_id:
                break

    full_ids = torch.cat([p_ids, gen_t], dim=1)
    full_mask = torch.cat([p_mask, torch.ones_like(gen_t)], dim=1)
    p_len = int(p_ids.shape[1])
    beh_sum_lp = (beh_lp * gen_mask).sum(dim=1)
    del pk
    return {
        "full_ids": full_ids,
        "full_mask": full_mask,
        "gen_target_ids": gen_t,
        "gen_mask": gen_mask,
        "logits_start": p_len - 1,
        "n_keep": seq_len_gen,
        "beh_sum_lp": beh_sum_lp,
        "adv": adv_flat,
    }


def _compute_base_topk_kl_refs_from_packed(
    text_model: Any,
    pk_tr: dict[str, Any],
    device: Any,
    st: dict[str, Any],
) -> dict[str, Any]:
    """Capture frozen H0_Base_A16 top-K logits on prompt-tail indices directly from packed train batch."""
    torch = st["torch"]
    F = st["F"]
    hoister = HoistedGemma4Forward(text_model, st)
    w_lm = text_model.embed_tokens.weight
    kl_idx = pk_tr["kl_pos_idx"]
    valid_mask = pk_tr["kl_valid_mask"]
    b, nk = int(kl_idx.shape[0]), int(kl_idx.shape[1])
    with torch.inference_mode():
        hp = hoister.run_prefix(pk_tr["input_ids"], pk_tr["attention_mask"], prefix_layers=0)
        h_full = run_suffix_hidden_state_1x(hoister, hp, logits_start=0)
        d = int(h_full.shape[2])
        h_tail = torch.gather(h_full, 1, kl_idx.unsqueeze(-1).expand(-1, -1, d))
        flat_h = h_tail.reshape(b * nk, d)
        topk_idx_list: list[Any] = []
        topk_lp_list: list[Any] = []
        for s0 in range(0, b * nk, LM_HEAD_ROW_CHUNK):
            sub_h = flat_h[s0 : s0 + LM_HEAD_ROW_CHUNK]
            lg = F.linear(sub_h, w_lm.to(sub_h.dtype) if w_lm.dtype != sub_h.dtype else w_lm).to(torch.float32)
            lg.div_(LOGIT_SOFTCAP).tanh_().mul_(LOGIT_SOFTCAP)
            lp = F.log_softmax(lg, dim=-1)
            tv, ti = lp.topk(PROMPT_KL_TOPK, dim=-1)
            topk_idx_list.append(ti)
            topk_lp_list.append(tv)
            del lg, lp, sub_h
        del hp, h_full, h_tail
    return {
        "kl_pos_idx": kl_idx,
        "valid_mask": valid_mask,
        "topk_idx": torch.cat(topk_idx_list, dim=0).reshape(b, nk, PROMPT_KL_TOPK),
        "topk_logp": torch.cat(topk_lp_list, dim=0).reshape(b, nk, PROMPT_KL_TOPK),
    }


def _eval_kl_from_hidden_1x(
    text_model: Any,
    h_full: Any,
    kl_ref: dict[str, Any],
    st: dict[str, Any],
) -> float:
    """Compute exact 1x prompt-tail top-K KL reusing hidden states from the teacher-forced forward."""
    torch = st["torch"]
    F = st["F"]
    kl_idx = kl_ref["kl_pos_idx"]
    b, nk = int(kl_idx.shape[0]), int(kl_idx.shape[1])
    d = int(h_full.shape[2])
    h_tail = torch.gather(h_full, 1, kl_idx.unsqueeze(-1).expand(-1, -1, d))
    w_lm = text_model.embed_tokens.weight
    flat_h = h_tail.reshape(b * nk, d)
    ti_flat = kl_ref["topk_idx"].reshape(b * nk, PROMPT_KL_TOPK)
    ref_lp_flat = kl_ref["topk_logp"].reshape(b * nk, PROMPT_KL_TOPK)
    kl_tok = torch.empty((b * nk,), device=h_full.device, dtype=torch.float32)
    for s0 in range(0, b * nk, LM_HEAD_ROW_CHUNK):
        sub_h = flat_h[s0 : s0 + LM_HEAD_ROW_CHUNK]
        lg = F.linear(sub_h, w_lm.to(sub_h.dtype) if w_lm.dtype != sub_h.dtype else w_lm).to(torch.float32)
        lg.div_(LOGIT_SOFTCAP).tanh_().mul_(LOGIT_SOFTCAP)
        lp_all = F.log_softmax(lg, dim=-1)
        cur_lp = lp_all.gather(1, ti_flat[s0 : s0 + LM_HEAD_ROW_CHUNK])
        ref_s = ref_lp_flat[s0 : s0 + LM_HEAD_ROW_CHUNK]
        ref_p = ref_s.exp()
        ref_p = ref_p / ref_p.sum(dim=-1, keepdim=True).clamp_min(1e-8)
        kl_tok[s0 : s0 + LM_HEAD_ROW_CHUNK] = (ref_p * (ref_s - cur_lp)).sum(dim=-1).clamp_min(0.0)
        del lg, lp_all, sub_h
    kl_2d = kl_tok.reshape(b, nk)
    vm = kl_ref["valid_mask"]
    denom = vm.sum().clamp_min(1.0)
    return float((kl_2d * vm).sum().item() / float(denom.item()))


def _eval_hoisted_maxrl_surrogate_1x(
    hoister: HoistedGemma4Forward,
    hoist_roll: dict[str, Any],
    roll_ref: dict[str, Any],
) -> float:
    """Compute exact 1x PPO-clipped IS MaxRL surrogate reward."""
    torch = hoister.st["torch"]
    F = hoister.st["F"]
    ls = int(roll_ref["logits_start"])
    nk = int(roll_ref["n_keep"])
    h_1x = run_suffix_hidden_state_1x(hoister, hoist_roll, logits_start=ls)[:, :nk, :]
    b, _, d = h_1x.shape
    w_lm = hoister.text_model.embed_tokens.weight
    tgt_flat = roll_ref["gen_target_ids"].reshape(b * nk)
    flat_h = h_1x.reshape(b * nk, d)
    tok_lp = torch.empty((b * nk,), device=h_1x.device, dtype=torch.float32)
    for s0 in range(0, b * nk, LM_HEAD_ROW_CHUNK):
        sub_h = flat_h[s0 : s0 + LM_HEAD_ROW_CHUNK]
        lg = F.linear(sub_h, w_lm.to(sub_h.dtype) if w_lm.dtype != sub_h.dtype else w_lm).to(torch.float32)
        lg.div_(LOGIT_SOFTCAP).tanh_().mul_(LOGIT_SOFTCAP)
        lp_all = F.log_softmax(lg, dim=-1)
        tok_lp[s0 : s0 + LM_HEAD_ROW_CHUNK] = lp_all.gather(1, tgt_flat[s0 : s0 + LM_HEAD_ROW_CHUNK].unsqueeze(1)).squeeze(1)
        del lg, lp_all, sub_h
    sum_lp = (tok_lp.reshape(b, nk) * roll_ref["gen_mask"]).sum(dim=1)
    beh = roll_ref["beh_sum_lp"]
    adv = roll_ref["adv"]
    ratio = torch.exp((sum_lp - beh).clamp(-5.0, 5.0)).clamp(MAXRL_RATIO_LO, MAXRL_RATIO_HI)
    return float((ratio * adv).mean().item())


def run_es_arm_seed(
    *,
    arm_name: str,
    seed: int,
    base_bundle: dict[str, Any],
    datasets: dict[str, Any],
    kl_refs: dict[str, Any],
    b0_refs: dict[str, Any],
    tok: Any,
    device: Any,
    st: dict[str, Any],
    n_updates_override: int | None = None,
    skip_final_eval: bool = False,
) -> tuple[dict[str, Any], dict[str, Any]]:
    """Run one (arm, seed) with L0..L9 1x hoist, Plastic_PhiD_QMC, candidate line search, and FT_PIWL (+ calm valves)."""
    torch = st["torch"]
    text_model = base_bundle["text_model"]
    spec = _arm_spec(arm_name)
    live_set = set(base_bundle["live_2d_names"])
    arm_names = _arm_linear_names(spec, live_set)
    arm_meta = [
        (n, _get_submodule_by_path(text_model, n).out_features, _get_submodule_by_path(text_model, n).in_features)
        for n in arm_names
    ]
    subspace_d = sum(LORA_RANK * (m + k) for _, m, k in arm_meta)
    if subspace_d != int(spec["expected_subspace_d"]):
        raise RuntimeError(f"Arm {arm_name} subspace_d={subspace_d} != {spec['expected_subspace_d']}")

    restore_arm_linears_from_a16(arm_names, base_bundle, device, st)
    piwl = PiwlState(
        text_model=text_model,
        target_names=arm_names,
        y_init_cpu=base_bundle["y_init_cpu"],
        scales_f16_cpu=base_bundle["scales_f16_cpu"],
        h4_mat_gpu=base_bundle["h4_gpu"],
        cw_f32_gpu=base_bundle["cw_f32"],
        st=st,
        chunk_rows=STEP_COMMIT_CHUNK_ROWS,
    )
    valve_state: Gemma4ValveState | None = None
    valve_params_d = 0
    if spec["use_valves"]:
        v_paths_all = [f"layers.{li}.{va}" for li in spec["valve_layers"] for va in VALVE_ATTRS]
        restore_valves_from_base(v_paths_all, base_bundle, device, st)
        valve_state = Gemma4ValveState(
            text_model=text_model, valve_layers=spec["valve_layers"], device=device, st=st
        )
        valve_params_d = sum(int(t.numel()) for t in valve_state.v_cur_f32.values())
        if valve_params_d != int(spec["expected_valve_params"]):
            raise RuntimeError(f"Arm {arm_name} valve_params={valve_params_d} != {spec['expected_valve_params']}")

    hoister = HoistedGemma4Forward(text_model, st)
    prefix_k = int(spec["hoist_prefix_layers"])

    cd_tr_items = datasets["cd"]["train"][:ES_CD_TRAIN_SLICE]
    gsm_tr_items = datasets["gsm_train"][:ES_GSM_TRAIN_SLICE]
    cd_roll_items = datasets["cd"]["train"][:ES_CD_ROLL_SLICE]
    gsm_roll_items = datasets["gsm_train"][:ES_GSM_ROLL_SLICE]

    pk_cd_tr = _pack_qa_batch(cd_tr_items, tok, device, torch)
    pk_gsm_tr = _pack_qa_batch(gsm_tr_items, tok, device, torch)

    best_cd_cal = float(b0_refs["cd_cal_nll"])
    base_gsm_cal = float(b0_refs["gsm_cal_nll"])
    base_wt2_val = float(b0_refs["wt2_val_nll"])
    base_gsm_tr = float(b0_refs["gsm_train_nll"])

    best_safe_score = 0.0
    best_safe_snap = {
        "y_i8": piwl.snapshot_y_i8(),
        "valves_f32": valve_state.snapshot_f32() if valve_state is not None else {},
    }
    best_safe_cal = {"cd_cal": best_cd_cal, "gsm_cal": base_gsm_cal, "wt2_val": base_wt2_val, "step": 0}
    clamp_trace: list[dict[str, Any]] = []
    update_trace: list[dict[str, Any]] = []
    max_syndrome_errs = 0
    accepted_steps = 0
    n_upd = N_UPDATES if n_updates_override is None else int(n_updates_override)

    for u in range(n_upd):
        step_num = u + 1
        eta_t = eta_schedule(u, n_updates=N_UPDATES, eta_max=ETA_MAX, eta_min=ETA_MIN)
        eta_v_t = eta_schedule(u, n_updates=N_UPDATES, eta_max=ETA_VALVE_MAX, eta_min=ETA_VALVE_MIN)
        draws = _generate_qmc_lora_draws(
            arm_linears=arm_meta, seed=seed, step_idx=u, n_pairs=N_PAIRS_P, device=device, torch=torch
        )
        v_draws = (
            _generate_qmc_valve_draws(
                valve_state=valve_state, seed=seed, step_idx=u, n_pairs=N_PAIRS_P, device=device, torch=torch
            )
            if valve_state is not None
            else None
        )

        with torch.inference_mode():
            h_cd_p = hoister.run_prefix(pk_cd_tr["input_ids"], pk_cd_tr["attention_mask"], prefix_layers=prefix_k)
            h_gsm_p = hoister.run_prefix(pk_gsm_tr["input_ids"], pk_gsm_tr["attention_mask"], prefix_layers=prefix_k)

            cd_ls, cd_nk = int(pk_cd_tr["logits_start"]), int(pk_cd_tr["n_keep"])
            gsm_ls, gsm_nk = int(pk_gsm_tr["logits_start"]), int(pk_gsm_tr["n_keep"])

            h_cd_cur_full = run_suffix_hidden_state_1x(hoister, h_cd_p, logits_start=0)
            cur_cd_nll, _ = compute_nll_from_hidden_chunked(
                text_model,
                h_cd_cur_full[:, cd_ls : cd_ls + cd_nk, :],
                pk_cd_tr["target_ids"][:, cd_ls : cd_ls + cd_nk],
                pk_cd_tr["target_mask"][:, :cd_nk],
                st,
            )
            cur_kl_cd = _eval_kl_from_hidden_1x(text_model, h_cd_cur_full, kl_refs["cd"], st)
            del h_cd_cur_full

            h_gsm_cur_full = run_suffix_hidden_state_1x(hoister, h_gsm_p, logits_start=0)
            cur_gsm_nll, _ = compute_nll_from_hidden_chunked(
                text_model,
                h_gsm_cur_full[:, gsm_ls : gsm_ls + gsm_nk, :],
                pk_gsm_tr["target_ids"][:, gsm_ls : gsm_ls + gsm_nk],
                pk_gsm_tr["target_mask"][:, :gsm_nk],
                st,
            )
            cur_kl_gsm = _eval_kl_from_hidden_1x(text_model, h_gsm_cur_full, kl_refs["gsm"], st)
            del h_gsm_cur_full

            cur_cd_f = float(cur_cd_nll.item())
            cur_gsm_f = float(cur_gsm_nll.item())
            del cur_cd_nll, cur_gsm_nll

            cur_fit = mixed_maxrl_fitness_py(
                delta_nll_cd=0.0,
                delta_nll_gsm=0.0,
                maxrl_surrogate_cd=0.0,
                maxrl_surrogate_gsm=0.0,
                kl_cd=cur_kl_cd,
                kl_gsm=cur_kl_gsm,
            )

            roll_cd = _build_rollout_batch_and_refs(
                text_model=text_model,
                items=cd_roll_items,
                task="countdown",
                max_new=MAXRL_MAX_NEW_CD,
                tok=tok,
                device=device,
                st=st,
                seed_step=seed * 1000 + step_num * 11,
            )
            roll_gsm = _build_rollout_batch_and_refs(
                text_model=text_model,
                items=gsm_roll_items,
                task="gsm8k",
                max_new=MAXRL_MAX_NEW_GSM,
                tok=tok,
                device=device,
                st=st,
                seed_step=seed * 1000 + step_num * 29,
            )
            h_cd_roll = hoister.run_prefix(roll_cd["full_ids"], roll_cd["full_mask"], prefix_layers=prefix_k)
            h_gsm_roll = hoister.run_prefix(roll_gsm["full_ids"], roll_gsm["full_mask"], prefix_layers=prefix_k)

            pair_diffs: list[float] = []
            pair_kl_max = max(cur_kl_cd, cur_kl_gsm)
            for p_idx in range(N_PAIRS_P):
                p_cur = {n: (a * SIGMA_EVAL, b) for n, (a, b) in draws[p_idx].items()}
                v_cur = (
                    {vn: v_draws[p_idx][vn] * SIGMA_VALVE for vn in valve_state.names}
                    if (valve_state is not None and v_draws is not None)
                    else None
                )
                sign_fitness: list[float] = []
                for sign in (1, -1):
                    for n in arm_names:
                        _get_submodule_by_path(text_model, n).set_perturbation(*p_cur[n], mode=sign)
                    if valve_state is not None:
                        valve_state.set_perturbation(v_cur, mode=sign)

                    h_cd_full = run_suffix_hidden_state_1x(hoister, h_cd_p, logits_start=0)
                    cd_nll_t, _ = compute_nll_from_hidden_chunked(
                        text_model,
                        h_cd_full[:, cd_ls : cd_ls + cd_nk, :],
                        pk_cd_tr["target_ids"][:, cd_ls : cd_ls + cd_nk],
                        pk_cd_tr["target_mask"][:, :cd_nk],
                        st,
                    )
                    kl_cd = _eval_kl_from_hidden_1x(text_model, h_cd_full, kl_refs["cd"], st)
                    del h_cd_full

                    h_gsm_full = run_suffix_hidden_state_1x(hoister, h_gsm_p, logits_start=0)
                    gsm_nll_t, _ = compute_nll_from_hidden_chunked(
                        text_model,
                        h_gsm_full[:, gsm_ls : gsm_ls + gsm_nk, :],
                        pk_gsm_tr["target_ids"][:, gsm_ls : gsm_ls + gsm_nk],
                        pk_gsm_tr["target_mask"][:, :gsm_nk],
                        st,
                    )
                    kl_gsm = _eval_kl_from_hidden_1x(text_model, h_gsm_full, kl_refs["gsm"], st)
                    del h_gsm_full

                    sur_cd = _eval_hoisted_maxrl_surrogate_1x(hoister, h_cd_roll, roll_cd)
                    sur_gsm = _eval_hoisted_maxrl_surrogate_1x(hoister, h_gsm_roll, roll_gsm)
                    pair_kl_max = max(pair_kl_max, kl_cd, kl_gsm)

                    fit_val = mixed_maxrl_fitness_py(
                        delta_nll_cd=float(cd_nll_t.item()) - cur_cd_f,
                        delta_nll_gsm=float(gsm_nll_t.item()) - cur_gsm_f,
                        maxrl_surrogate_cd=sur_cd,
                        maxrl_surrogate_gsm=sur_gsm,
                        kl_cd=kl_cd,
                        kl_gsm=kl_gsm,
                    )
                    sign_fitness.append(fit_val)
                    del cd_nll_t, gsm_nll_t

                pair_diffs.append(0.5 * (sign_fitness[0] - sign_fitness[1]))
                del p_cur, v_cur

            for n in arm_names:
                _get_submodule_by_path(text_model, n).set_perturbation(None, None, mode=0)
            if valve_state is not None:
                valve_state.set_perturbation(None, mode=0)

            order = sorted(range(N_PAIRS_P), key=lambda idx: abs(pair_diffs[idx]))
            weights_p = [0.0] * N_PAIRS_P
            for rank_i, p_idx in enumerate(order):
                scale_r = 0.5 + float(rank_i) / float(max(1, N_PAIRS_P - 1))
                weights_p[p_idx] = math.copysign(scale_r, pair_diffs[p_idx]) if abs(pair_diffs[p_idx]) > 1e-9 else 0.0
            w_norm = math.sqrt(sum(w * w for w in weights_p))
            if w_norm > 1e-8:
                weights_p = [w / w_norm for w in weights_p]

            grad_lora: dict[str, tuple[Any, Any]] = {}
            for n in arm_names:
                a_cat = torch.cat([draws[p][n][0] * float(weights_p[p]) for p in range(N_PAIRS_P)], dim=0)
                b_cat = torch.cat([draws[p][n][1] for p in range(N_PAIRS_P)], dim=1)
                grad_lora[n] = (a_cat, b_cat)

            grad_valve: dict[str, Any] | None = None
            if valve_state is not None and v_draws is not None:
                grad_valve = {}
                for vn in valve_state.names:
                    g_v = torch.zeros_like(valve_state.v_cur_f32[vn])
                    for p in range(N_PAIRS_P):
                        g_v = g_v + v_draws[p][vn] * float(weights_p[p])
                    grad_valve[vn] = g_v

            chosen_mult = 0.0
            if w_norm > 1e-8:
                for mult_try in (1.0, 0.5):
                    eff_eta = eta_t * float(mult_try)
                    for n in arm_names:
                        a_cat, b_cat = grad_lora[n]
                        _get_submodule_by_path(text_model, n).set_perturbation(a_cat * eff_eta, b_cat, mode=1)
                    if valve_state is not None and grad_valve is not None:
                        cand_dv = {vn: grad_valve[vn] * (eta_v_t * float(mult_try)) for vn in valve_state.names}
                        valve_state.set_perturbation(cand_dv, mode=1)
                        del cand_dv

                    h_cd_c = run_suffix_hidden_state_1x(hoister, h_cd_p, logits_start=0)
                    c_cd_nll_t, _ = compute_nll_from_hidden_chunked(
                        text_model,
                        h_cd_c[:, cd_ls : cd_ls + cd_nk, :],
                        pk_cd_tr["target_ids"][:, cd_ls : cd_ls + cd_nk],
                        pk_cd_tr["target_mask"][:, :cd_nk],
                        st,
                    )
                    c_kl_cd = _eval_kl_from_hidden_1x(text_model, h_cd_c, kl_refs["cd"], st)
                    del h_cd_c

                    h_gsm_c = run_suffix_hidden_state_1x(hoister, h_gsm_p, logits_start=0)
                    c_gsm_nll_t, _ = compute_nll_from_hidden_chunked(
                        text_model,
                        h_gsm_c[:, gsm_ls : gsm_ls + gsm_nk, :],
                        pk_gsm_tr["target_ids"][:, gsm_ls : gsm_ls + gsm_nk],
                        pk_gsm_tr["target_mask"][:, :gsm_nk],
                        st,
                    )
                    c_kl_gsm = _eval_kl_from_hidden_1x(text_model, h_gsm_c, kl_refs["gsm"], st)
                    del h_gsm_c

                    c_sur_cd = _eval_hoisted_maxrl_surrogate_1x(hoister, h_cd_roll, roll_cd)
                    c_sur_gsm = _eval_hoisted_maxrl_surrogate_1x(hoister, h_gsm_roll, roll_gsm)
                    c_cd_f = float(c_cd_nll_t.item())
                    c_gsm_f = float(c_gsm_nll_t.item())
                    del c_cd_nll_t, c_gsm_nll_t

                    cand_fit = mixed_maxrl_fitness_py(
                        delta_nll_cd=c_cd_f - cur_cd_f,
                        delta_nll_gsm=c_gsm_f - cur_gsm_f,
                        maxrl_surrogate_cd=c_sur_cd,
                        maxrl_surrogate_gsm=c_sur_gsm,
                        kl_cd=c_kl_cd,
                        kl_gsm=c_kl_gsm,
                    )
                    kl_mean_c = 0.5 * (c_kl_cd + c_kl_gsm)
                    if (
                        cand_fit > cur_fit
                        and kl_mean_c <= PROMPT_KL_TRUST_CAP
                        and c_gsm_f <= (base_gsm_tr + GSM_STEP_TR_GUARD)
                    ):
                        chosen_mult = float(mult_try)
                        break

                for n in arm_names:
                    _get_submodule_by_path(text_model, n).set_perturbation(None, None, mode=0)
                if valve_state is not None:
                    valve_state.set_perturbation(None, mode=0)

            del draws, v_draws, h_cd_p, h_gsm_p, h_cd_roll, h_gsm_roll, roll_cd, roll_gsm
        torch.cuda.empty_cache()

        if chosen_mult > 0.0:
            commit_stat = piwl.step_commit(grad_lora, eta=eta_t * chosen_mult, device=device)
            if valve_state is not None and grad_valve is not None:
                v_stat = valve_state.step_commit(grad_valve, eta_valve=eta_v_t * chosen_mult)
                commit_stat.update(v_stat)
            max_syndrome_errs = max(max_syndrome_errs, int(commit_stat["syndrome_errors"]))
            accepted_steps += 1
        else:
            commit_stat = {"delta_w_rms": 0.0, "syndrome_errors": 0, "max_block_r2": 0, "valve_delta_rms": 0.0}
        del grad_lora, grad_valve

        update_trace.append(
            {
                "step": step_num,
                "eta": eta_t * chosen_mult,
                "step_mult": chosen_mult,
                "cur_cd_train_nll": cur_cd_f,
                "cur_gsm_train_nll": cur_gsm_f,
                "cur_kl_cd": cur_kl_cd,
                "cur_kl_gsm": cur_kl_gsm,
                "max_kl_observed": pair_kl_max,
                **commit_stat,
            }
        )

        if step_num in (2, n_upd):
            cd_cal_nll, _ = eval_qa_gt_nll(text_model, datasets["cd"]["cal"], tok, device, st, batch_size=EVAL_BATCH_QA_NLL)
            gsm_cal_nll, _ = eval_qa_gt_nll(text_model, datasets["gsm_cal"], tok, device, st, batch_size=EVAL_BATCH_QA_NLL)
            wt2_val_nll = eval_wt2_nll(text_model, datasets["wt2_val"], device, st, batch_size=EVAL_BATCH_WT2)
            dec, reason = ood_clamp_decision(
                step_idx=step_num,
                base_wt2_val=base_wt2_val,
                cur_wt2_val=wt2_val_nll,
                best_cd_cal=best_cd_cal,
                cur_cd_cal=cd_cal_nll,
                base_gsm_cal=base_gsm_cal,
                cur_gsm_cal=gsm_cal_nll,
            )
            clamp_trace.append(
                {
                    "step": step_num,
                    "cd_cal_nll": cd_cal_nll,
                    "gsm_cal_nll": gsm_cal_nll,
                    "wt2_val_nll": wt2_val_nll,
                    "decision": dec,
                    "reason": reason,
                }
            )
            if dec == "ROLLBACK_OOD_CLAMP":
                piwl.restore_from_snapshot(best_safe_snap["y_i8"], device=device)
                if valve_state is not None and best_safe_snap["valves_f32"]:
                    valve_state.restore_from_snapshot(best_safe_snap["valves_f32"])
            else:
                best_cd_cal = min(best_cd_cal, cd_cal_nll)
                safe_score = (b0_refs["cd_cal_nll"] - cd_cal_nll) + (b0_refs["gsm_cal_nll"] - gsm_cal_nll)
                if safe_score >= best_safe_score:
                    best_safe_score = safe_score
                    best_safe_snap = {
                        "y_i8": piwl.snapshot_y_i8(),
                        "valves_f32": valve_state.snapshot_f32() if valve_state is not None else {},
                    }
                    best_safe_cal = {
                        "cd_cal": cd_cal_nll,
                        "gsm_cal": gsm_cal_nll,
                        "wt2_val": wt2_val_nll,
                        "step": step_num,
                    }

    if skip_final_eval:
        del piwl, valve_state, hoister, pk_cd_tr, pk_gsm_tr
        gc.collect()
        torch.cuda.empty_cache()
        return {
            "arm": arm_name,
            "seed": int(seed),
            "n_linears": len(arm_names),
            "subspace_d": subspace_d,
            "valve_params_d": valve_params_d,
            "hoist_prefix_layers": prefix_k,
            "accepted_steps": accepted_steps,
            "update_trace": update_trace,
        }, best_safe_snap

    wt2_test_nll = eval_wt2_nll(text_model, datasets["wt2_test"], device, st, batch_size=EVAL_BATCH_WT2)
    cd_test_nll, cd_test_items = eval_qa_gt_nll(text_model, datasets["cd"]["test"], tok, device, st, batch_size=EVAL_BATCH_QA_NLL)
    cd_pass_rate, cd_ver_rew, cd_passes = eval_qa_pass1(
        text_model, datasets["cd"]["test"], task="countdown", tok=tok, device=device, st=st, batch_size=EVAL_BATCH_PASS1_CD
    )
    gsm_ood_nll, gsm_ood_items = eval_qa_gt_nll(text_model, datasets["gsm_ood"], tok, device, st, batch_size=EVAL_BATCH_QA_NLL)

    final_snap = {
        "y_i8": piwl.snapshot_y_i8(),
        "valves_f32": valve_state.snapshot_f32() if valve_state is not None else {},
    }
    if int(best_safe_cal["step"]) != n_upd and best_safe_cal["step"] > 0:
        piwl.restore_from_snapshot(best_safe_snap["y_i8"], device=device)
        if valve_state is not None and best_safe_snap["valves_f32"]:
            valve_state.restore_from_snapshot(best_safe_snap["valves_f32"])
        cal_sel_gsm_nll, _ = eval_qa_gt_nll(text_model, datasets["gsm_ood"], tok, device, st, batch_size=EVAL_BATCH_QA_NLL)
        piwl.restore_from_snapshot(final_snap["y_i8"], device=device)
        if valve_state is not None and final_snap["valves_f32"]:
            valve_state.restore_from_snapshot(final_snap["valves_f32"])
    else:
        cal_sel_gsm_nll = gsm_ood_nll

    summary = {
        "arm": arm_name,
        "seed": int(seed),
        "n_linears": len(arm_names),
        "subspace_d": subspace_d,
        "valve_params_d": valve_params_d,
        "hoist_prefix_layers": prefix_k,
        "accepted_steps": accepted_steps,
        "sidecar_bytes": 0,
        "secded_errors": max_syndrome_errs,
        "wt2_test_nll": wt2_test_nll,
        "cd_test_gt_nll": cd_test_nll,
        "cd_test_pass_rate": cd_pass_rate,
        "cd_test_verifier_reward": cd_ver_rew,
        "gsm8k_ood_gold_nll": gsm_ood_nll,
        "gsm8k_ood_pass_rate": None,
        "cal_selected_step": int(best_safe_cal["step"]),
        "cal_selected_gsm8k_ood_gold_nll": cal_sel_gsm_nll,
        "cd_test_item_nlls": cd_test_items,
        "cd_test_item_passes": cd_passes,
        "gsm8k_ood_item_nlls": gsm_ood_items,
        "gsm8k_ood_item_passes": None,
        "clamp_trace": clamp_trace,
        "update_trace": update_trace,
    }
    del piwl, valve_state, hoister, pk_cd_tr, pk_gsm_tr, best_safe_snap
    gc.collect()
    torch.cuda.empty_cache()
    return summary, final_snap


def stage_winning_checkpoint(
    *,
    winner_arm: str,
    winner_seed: int,
    winner_snap: dict[str, Any],
    base_bundle: dict[str, Any],
    datasets: dict[str, Any],
    bos_sanity: dict[str, Any],
    tok: Any,
    verified: dict[str, Any],
    device: Any,
    st: dict[str, Any],
) -> dict[str, Any]:
    """Pack +0 B SiliQuant Gemma-4-E2B-it Form A checkpoint outside expedition/ & verify full linear+valve reload."""
    torch = st["torch"]
    save_file = st["save_file"]
    safe_open = st["safe_open"]
    staging_dir = Path.home() / str(verified["prereg"]["hardware_and_governance_invariants"]["staging_dir_rel_home"])
    _assert_not_symlink(staging_dir)
    staging_dir.mkdir(parents=True, exist_ok=True)

    text_model = base_bundle["text_model"]
    h4 = base_bundle["h4_gpu"]
    cw_i8 = base_bundle["cw_i8"]
    y_snap = winner_snap["y_i8"]
    v_snap = winner_snap["valves_f32"]

    restore_arm_linears_from_a16(base_bundle["live_2d_names"], base_bundle, device, st)
    restore_valves_from_base(list(base_bundle["valves_init_cpu"].keys()), base_bundle, device, st)

    for mod_path, y_i8 in y_snap.items():
        mod = _get_submodule_by_path(text_model, mod_path)
        sc = base_bundle["scales_f16_cpu"][mod_path].to(device=device, dtype=torch.float32)
        y_f32 = y_i8.to(device=device, dtype=torch.float32)
        wq_rot = (y_f32.reshape(mod.out_features, mod.in_features // GROUP_SIZE, GROUP_SIZE) * sc.unsqueeze(2)).reshape(
            mod.out_features, mod.in_features
        )
        wq_orig = (wq_rot.reshape(mod.out_features, mod.in_features // 4, 4) @ h4.T).reshape(mod.out_features, mod.in_features)
        mod.set_cached_weight_direct(wq_orig.to(torch.bfloat16))
        del sc, y_f32, wq_rot, wq_orig, mod
    with torch.no_grad():
        for vpath, v_f32 in v_snap.items():
            _get_submodule_by_path(text_model, vpath).data.copy_(v_f32.to(device=device, dtype=torch.float32))

    pre_stage_cd_nll, _ = eval_qa_gt_nll(
        text_model, datasets["cd"]["test"], tok, device, st, batch_size=EVAL_BATCH_QA_NLL
    )

    for mod_path in base_bundle["live_2d_names"]:
        _get_submodule_by_path(text_model, mod_path).clear_cached_weight()
    gc.collect()
    torch.cuda.empty_cache()

    tensors_to_save: dict[str, Any] = {}
    layer_map: dict[str, Any] = {}
    total_secded = 0
    for mod_path in base_bundle["live_2d_names"]:
        full_prefix = f"model.language_model.{mod_path}"
        if mod_path in y_snap:
            y_i32 = y_snap[mod_path].to(device=device, dtype=torch.int32)
            sc_f16 = base_bundle["scales_f16_cpu"][mod_path].to(device=device, dtype=torch.float16)
            bufs, meta = pack_a16_tensor_torch(y_i32, sc_f16, torch=torch)
            _, syn = dequantize_a16_weight_torch(
                bufs, meta, h4_mat=h4, cw_i8=cw_i8, verify_syndrome=True, torch=torch
            )
            total_secded += int(syn)
            bufs_cpu = {bn: bt.cpu().contiguous() for bn, bt in bufs.items()}
            del y_i32, sc_f16, bufs
        else:
            packed = base_bundle["cpu_packed_a16"][mod_path]
            bufs_cpu = {bn: bt.cpu().contiguous() for bn, bt in packed["buffers"].items()}
            meta = dict(packed["meta"])
        layer_map[full_prefix] = meta
        for bn, bt in bufs_cpu.items():
            tensors_to_save[f"{full_prefix}.{bn}"] = bt

    tensors_to_save["model.language_model.embed_tokens.weight"] = text_model.embed_tokens.weight.detach().cpu().contiguous()
    tensors_to_save["model.language_model.embed_tokens_per_layer.weight"] = (
        text_model.embed_tokens_per_layer.get_cpu_weight().cpu().contiguous()
    )
    tensors_to_save["model.language_model.norm.weight"] = text_model.norm.weight.detach().cpu().contiguous()
    tensors_to_save["model.language_model.per_layer_projection_norm.weight"] = (
        text_model.per_layer_projection_norm.weight.detach().cpu().contiguous()
    )
    for li, layer in enumerate(text_model.layers):
        lp = f"model.language_model.layers.{li}"
        tensors_to_save[f"{lp}.layer_scalar"] = layer.layer_scalar.detach().cpu().contiguous()
        for nm_attr in (
            "input_layernorm",
            "post_attention_layernorm",
            "pre_feedforward_layernorm",
            "post_feedforward_layernorm",
            "post_per_layer_input_norm",
        ):
            tensors_to_save[f"{lp}.{nm_attr}.weight"] = getattr(layer, nm_attr).weight.detach().cpu().contiguous()
        tensors_to_save[f"{lp}.self_attn.q_norm.weight"] = layer.self_attn.q_norm.weight.detach().cpu().contiguous()
        if hasattr(layer.self_attn, "k_norm") and layer.self_attn.k_norm is not None:
            tensors_to_save[f"{lp}.self_attn.k_norm.weight"] = layer.self_attn.k_norm.weight.detach().cpu().contiguous()

    st_out = staging_dir / "model.safetensors"
    save_file(tensors_to_save, str(st_out), metadata={"format": "pt", "siliquant_format_version": "siliquant-hf-v1"})
    del tensors_to_save
    gc.collect()
    torch.cuda.empty_cache()

    model_dir = Path(verified["model_dir"])
    cfg_src = read_json_nofollow(model_dir / "config.json", allow_hf_cache=True)
    cfg_src["siliquant_format_version"] = "siliquant-hf-v1"
    cfg_src["siliquant_recipe"] = f"S182B4-{winner_arm}-seed{winner_seed}-A16-BlockH4-FTPIWL-CalmValves-BOS2"
    cfg_src["siliquant_pruned_dead_kv_layers_15_to_34"] = True
    cfg_src["siliquant_cpu_pinned_ple"] = True
    cfg_src["siliquant_requires_explicit_bos_token_id"] = GEMMA4_BOS_TOKEN_ID
    cfg_src["siliquant_valve_sigma"] = SIGMA_VALVE
    cfg_src["siliquant_layer_map"] = layer_map
    write_json_nofollow(staging_dir / "config.json", cfg_src)

    for tok_fname in ("tokenizer.json", "tokenizer_config.json", "generation_config.json", "chat_template.jinja"):
        src_p = model_dir / tok_fname
        if src_p.exists():
            resolved_src = _resolve_hf_cache_file(src_p)
            shutil.copyfile(resolved_src, staging_dir / tok_fname)

    readme_txt = "\n".join(
        [
            "---",
            "license: apache-2.0",
            "library_name: transformers",
            "base_model: google/gemma-4-E2B-it",
            "pipeline_tag: text-generation",
            "tags:",
            "- siliquant",
            "- a16-lattice",
            "- gemma4",
            "- zero-backprop-es",
            "---",
            "",
            "# Gemma-4-E2B-it Form A Final (`SiliQuant A_16-BlockH4` + KV-Hub & Calm-Valve Laminar Sanctuary)",
            "",
            f"- **Recipe:** `{cfg_src['siliquant_recipe']}`",
            f"- **Calibrated Valve Perturbation Scale:** `valve_sigma = {SIGMA_VALVE}`",
            "- **Sidecar Overhead:** `+0 B` (`FT_PIWL` in-loop quantized lattice + native FP32 `layer_scalar`/sandwich-norm valves)",
            "- **Requires Explicit BOS:** `bos_token_id = 2` (`Gemma4Tokenizer` explicit prepend)",
            "- **Staging Status:** Local verification staging (`upload_authorized=false`, awaiting non-Claude external audit)",
            "",
        ]
    )
    write_text_nofollow(staging_dir / "README.md", readme_txt)

    # Cold-reset BOTH quantized linears AND FP32 valves before verifying full safetensors reload parity
    restore_valves_from_base(list(base_bundle["valves_init_cpu"].keys()), base_bundle, device, st)
    with safe_open(str(st_out), framework="pt", device="cpu") as f:
        for mod_path in base_bundle["live_2d_names"]:
            fp_pref = f"model.language_model.{mod_path}"
            meta = layer_map[fp_pref]
            bufs_r = {
                bn: f.get_tensor(f"{fp_pref}.{bn}").to(device)
                for bn in ("qquot", "qham11", "scales_fp16_bits", "qov_rowptr", "qov_col", "qov_val")
                if f"{fp_pref}.{bn}" in f.keys()
            }
            wq_r, syn_r = dequantize_a16_weight_torch(
                bufs_r, meta, h4_mat=h4, cw_i8=cw_i8, verify_syndrome=True, target_dtype=torch.bfloat16, torch=torch
            )
            total_secded += int(syn_r)
            _get_submodule_by_path(text_model, mod_path).set_cached_weight_direct(wq_r)
            del bufs_r, wq_r
        with torch.no_grad():
            for vpath in base_bundle["valves_init_cpu"].keys():
                fk = f"model.language_model.{vpath}"
                t_val = f.get_tensor(fk).to(device=device, dtype=torch.float32)
                _get_submodule_by_path(text_model, vpath).data.copy_(t_val)
    torch.cuda.empty_cache()

    post_stage_cd_nll, _ = eval_qa_gt_nll(
        text_model, datasets["cd"]["test"], tok, device, st, batch_size=EVAL_BATCH_QA_NLL
    )
    reload_diff = abs(post_stage_cd_nll - pre_stage_cd_nll)

    file_hashes: dict[str, str] = {}
    for fp in sorted(staging_dir.iterdir()):
        if fp.is_file() and not fp.is_symlink() and fp.name != "siliquant_verification_receipt.json":
            file_hashes[fp.name] = sha256_file(fp)
    receipt = {
        "schema": "siliquant.verification_receipt.v1",
        "format_version": "siliquant-hf-v1",
        "track_id": TRACK_ID,
        "queue_id": QUEUE_ID,
        "winner_arm": winner_arm,
        "winner_seed": int(winner_seed),
        "quantized_linears": len(base_bundle["live_2d_names"]),
        "total_syndrome_errors": total_secded,
        "reload_cd_test_nll_diff": reload_diff,
        "bos_sanity_check": bos_sanity,
        "upload_authorized": False,
        "file_sha256": file_hashes,
    }
    write_json_nofollow(staging_dir / "siliquant_verification_receipt.json", receipt)
    return {
        "staging_dir_rel_home": str(verified["prereg"]["hardware_and_governance_invariants"]["staging_dir_rel_home"]),
        "upload_authorized": False,
        "quantized_linears": len(base_bundle["live_2d_names"]),
        "model_safetensors_bytes": st_out.stat().st_size,
        "total_syndrome_errors": total_secded,
        "pre_stage_cd_test_nll": pre_stage_cd_nll,
        "post_stage_cd_test_nll": post_stage_cd_nll,
        "reload_max_diff": reload_diff,
        "bos_sanity_check": bos_sanity,
        "receipt_sha256": sha256_file(staging_dir / "siliquant_verification_receipt.json"),
    }


def _render_stage1_markdown(verdict: dict[str, Any]) -> str:
    kg = verdict["kill_gates"]
    h0 = verdict["h0_baseline"]
    bos = verdict["bos_sanity_check"]
    hb = verdict["hoist_benchmark"]
    lines = [
        f"# Track S182b4 (`{QUEUE_ID}`) Stage-1 Report: Gemma-4-E2B-it Form A Final (`valve_sigma={SIGMA_VALVE}`)",
        "",
        f"- **Overall Stage-1 Verdict**: `{verdict['overall_stage1_verdict']}` ({kg['passed_gates_count']}/3 Kill Gates PASS)",
        f"- **Winning Arm**: `{kg['winning_arm']}`",
        (
            f"- **Hardware / Governance**: `{verdict['governance']['energy_power_status']}`, `0 B` backprop, `+0 B` sidecar, "
            f"`0` SECDED, peak alloc `{verdict['governance']['overall_peak_allocated_mib']:.1f} MiB` (<= {MAX_ALLOC_VRAM_MIB:.1f}), "
            f"peak reserved `{verdict['governance']['overall_peak_reserved_mib']:.1f} MiB` (< {MAX_RESERVED_VRAM_MIB:.1f}), "
            f"GPU wall `{verdict['governance']['gpu_wall_clock_s']:.1f} s` (<= {MAX_WALL_S:.1f})"
        ),
        "",
        "## KG-KS1: `H0_Base_A16` Footprint, `bos=2` Grounding & `S182b3` Baseline Parity",
        "",
        f"- `wt2_test[0]` `no_bos`: `{bos['wt2_test_chunk0_no_bos_nll']:.6f}` -> `with_bos=2`: `{bos['wt2_test_chunk0_with_bos_nll']:.6f}` (`{bos['wt2_test_chunk0_bos_nll_delta']:+.6f}`)",
        f"- `H0_Base_A16`: packed `{h0['peak_vram_mib']:.1f} MiB`, `WT2={h0['wt2_test_nll']:.6f}`, `CD_NLL={h0['cd_test_gt_nll']:.6f}`, `CD_Pass@1={h0['cd_test_pass_rate']:.4f}`, `GSM_NLL={h0['gsm8k_ood_gold_nll']:.6f}`, `SECDED={h0['secded_errors']}`, `S182b3_H0_max_diff={verdict['governance']['h0_s182b3_max_diff']:.3e}`",
        f"- **KG-KS1 Verdict**: `{kg['KG-KS1']['verdict']}`",
        "",
        "## KG-KS2: Exact `L0..L9` Prefix Hoist (`28.6%` Skipped, `0.0` Drift)",
        "",
        f"- Max `1x` unperturbed logit abs error: `{hb['max_abs_err_1x']:.3e}` (cap `1e-5`)",
        f"- Max `1x` perturbed (LoRA + calm FP32 valves) logit abs error: `{hb['max_abs_err_1x_perturbed']:.3e}` (cap `1e-5`)",
        f"- AB/BA median `2P={hb['n_perts_per_trial']}` speedup: `{hb['ab_ba_median_speedup_x']:.3f}x` (floor `1.15x`)",
        f"- **KG-KS2 Verdict**: `{kg['KG-KS2']['verdict']}`",
        "",
        "## KG-KS3: 3-Seed Head-to-Head (`H1_L10_27_Anchor` [S182b3] vs `H2_KVHub_Sanctuary_CalmValves` [`valve_sigma=0.0005`])",
        "",
        "| Arm | Linears | LoRA d | Valves | Mean CD NLL | Mean CD Pass@1 | Mean WT2 Drift | Mean GSM8K Drift | Cal-Sel GSM Drift |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for arm_name in ("H1_L10_27_Anchor", "H2_KVHub_Sanctuary_CalmValves"):
        runs = verdict["arm_seed_metrics"][arm_name]
        cd_nll = statistics.mean(float(r["cd_test_gt_nll"]) for r in runs)
        cd_pass = statistics.mean(float(r["cd_test_pass_rate"]) for r in runs)
        wt2_d = statistics.mean(float(r["wt2_test_nll"]) - h0["wt2_test_nll"] for r in runs)
        gsm_d = statistics.mean(float(r["gsm8k_ood_gold_nll"]) - h0["gsm8k_ood_gold_nll"] for r in runs)
        cal_gsm_d = statistics.mean(float(r["cal_selected_gsm8k_ood_gold_nll"]) - h0["gsm8k_ood_gold_nll"] for r in runs)
        lines.append(
            f"| `{arm_name}` | {runs[0]['n_linears']} | {runs[0]['subspace_d']} | {runs[0]['valve_params_d']} | "
            f"{cd_nll:.6f} | {cd_pass:.4f} | {wt2_d:+.6f} | {gsm_d:+.6f} | {cal_gsm_d:+.6f} |"
        )
    lines.extend(
        [
            "",
            f"- **KG-KS3 Verdict**: `{kg['KG-KS3']['verdict']}`",
            f"- **Staging**: `$HOME/{verdict['staging_summary']['staging_dir_rel_home']}` (`upload_authorized={verdict['staging_summary']['upload_authorized']}`, `reload_diff={verdict['staging_summary']['reload_max_diff']:.3e}`, `SECDED={verdict['staging_summary']['total_syndrome_errors']}`)",
            "",
        ]
    )
    return "\n".join(lines)


def _flush_partial_metrics(stage: str, payload: dict[str, Any], t_start: float) -> None:
    snap = dict(payload)
    snap["stage"] = stage
    snap["elapsed_s"] = round(time.perf_counter() - t_start, 3)
    write_json_nofollow(PARTIAL_METRICS_PATH, snap)


def _release_cuda_bundle(base_bundle: dict[str, Any], kl_refs: dict[str, Any], snaps: list[Any], device: Any, torch: Any) -> int:
    _COSET_TABLE_CACHE.clear()
    base_bundle.clear()
    kl_refs.clear()
    snaps.clear()
    del base_bundle, kl_refs, snaps
    gc.collect()
    torch.cuda.empty_cache()
    torch.cuda.synchronize(device)
    return int(torch.cuda.memory_allocated(device))


def run_micro_budget_check(prereg_path: Path = PREREG_PATH) -> dict[str, Any]:
    """Invariant 9(d) 1-step real Gemma-4 micro-budget check verifying step time & < 6.0 GiB VRAM before full run."""
    lock_fd = enforce_heavy_resource_preflight(require_gpu_idle=True)
    try:
        verified = verify_prereg_and_anchors(prereg_path)
        st = _import_torch_stack()
        torch = st["torch"]
        if not torch.cuda.is_available():
            raise RuntimeError("CUDA GPU required for --micro-budget-check")
        device = torch.device("cuda:0")
        torch.cuda.set_device(device)
        torch.cuda.init()
        _ = torch.empty((1,), device=device)
        torch.cuda.reset_peak_memory_stats(device)

        t0 = time.perf_counter()
        tok = st["AutoTokenizer"].from_pretrained(verified["model_dir"], local_files_only=True)
        datasets = load_all_disjoint_datasets(verified, tok, st)
        t_data = time.perf_counter() - t0

        t1 = time.perf_counter()
        base_bundle = build_base_gemma4_and_quantize(verified, device, st)
        t_build = time.perf_counter() - t1
        switch_model_to_cached_a16(base_bundle, device, st)
        text_model = base_bundle["text_model"]

        b0_cd_cal, _ = eval_qa_gt_nll(text_model, datasets["cd"]["cal"], tok, device, st, batch_size=EVAL_BATCH_QA_NLL)
        b0_gsm_cal, _ = eval_qa_gt_nll(text_model, datasets["gsm_cal"], tok, device, st, batch_size=EVAL_BATCH_QA_NLL)
        b0_wt2_val = eval_wt2_nll(text_model, datasets["wt2_val"], device, st, batch_size=EVAL_BATCH_WT2)
        pk_cd = _pack_qa_batch(datasets["cd"]["train"][:ES_CD_TRAIN_SLICE], tok, device, torch)
        pk_gsm = _pack_qa_batch(datasets["gsm_train"][:ES_GSM_TRAIN_SLICE], tok, device, torch)
        b0_gsm_tr, _ = eval_qa_gt_nll(text_model, datasets["gsm_train"][:ES_GSM_TRAIN_SLICE], tok, device, st, batch_size=EVAL_BATCH_QA_NLL)
        b0_refs = {"cd_cal_nll": b0_cd_cal, "gsm_cal_nll": b0_gsm_cal, "wt2_val_nll": b0_wt2_val, "gsm_train_nll": b0_gsm_tr}
        kl_refs = {
            "cd": _compute_base_topk_kl_refs_from_packed(text_model, pk_cd, device, st),
            "gsm": _compute_base_topk_kl_refs_from_packed(text_model, pk_gsm, device, st),
        }
        del pk_cd, pk_gsm

        t_step0 = time.perf_counter()
        step_res, step_snap = run_es_arm_seed(
            arm_name="H2_KVHub_Sanctuary_CalmValves",
            seed=1751,
            base_bundle=base_bundle,
            datasets=datasets,
            kl_refs=kl_refs,
            b0_refs=b0_refs,
            tok=tok,
            device=device,
            st=st,
            n_updates_override=1,
            skip_final_eval=True,
        )
        t_step = time.perf_counter() - t_step0
        peak_alloc = float(torch.cuda.max_memory_allocated(device) / (1024.0 * 1024.0))
        peak_res = float(torch.cuda.max_memory_reserved(device) / (1024.0 * 1024.0))
        del text_model
        teardown_bytes = _release_cuda_bundle(base_bundle, kl_refs, [step_snap], device, torch)

        # 3 live seeds of H2 + H0/hoist + 3-seed GSM Pass@1 + staging (H1 pinned from S182b3)
        proj_total_s = t_data + t_build + 75.0 + 3.0 * (float(N_UPDATES) * t_step + 45.0) + 50.0
        return {
            "schema": "aletheia.s182b4.micro_budget_check.v1",
            "t_data_s": round(t_data, 2),
            "t_build_s": round(t_build, 2),
            "t_1step_h2_s": round(t_step, 2),
            "projected_full_gpu_s": round(proj_total_s, 1),
            "max_wall_s": MAX_WALL_S,
            "peak_allocated_mib": round(peak_alloc, 2),
            "peak_reserved_mib": round(peak_res, 2),
            "teardown_allocated_bytes": teardown_bytes,
            "step_accepted": step_res["accepted_steps"],
            "step1_max_kl_observed": round(float(step_res["update_trace"][0]["max_kl_observed"]), 4),
            "sigma_valve": SIGMA_VALVE,
            "budget_ok": (proj_total_s <= MAX_WALL_S) and (peak_alloc <= MAX_ALLOC_VRAM_MIB) and (peak_res < MAX_RESERVED_VRAM_MIB),
        }
    finally:
        release_heavy_loader_lock(lock_fd)


def run_live_gpu(prereg_path: Path = PREREG_PATH) -> dict[str, Any]:
    """Execute 1-pass serialized RTX 3080 Stage-1 benchmark (<=600s) and stage winning +0 B Form A checkpoint."""
    lock_fd = enforce_heavy_resource_preflight(require_gpu_idle=True)
    try:
        pre_used_mib = check_gpu_idle_and_other_pids(GPU_START_MAX_USED_MIB)
        verified = verify_prereg_and_anchors(prereg_path)
        s182b3_ref = load_pinned_s182b3_h1_reference(verified)
        st = _import_torch_stack()
        torch = st["torch"]
        if not torch.cuda.is_available():
            raise RuntimeError("CUDA GPU required for --run-live-gpu")

        device = torch.device("cuda:0")
        torch.cuda.set_device(device)
        torch.cuda.init()
        _ = torch.empty((1,), device=device)
        t_gpu_start = time.perf_counter()
        torch.cuda.reset_peak_memory_stats(device)

        partial: dict[str, Any] = {
            "schema": "aletheia.s182b4.partial_metrics.v1",
            "track_id": TRACK_ID,
            "queue_id": QUEUE_ID,
            "prereg_sha256": verified["prereg_sha256"],
            "sigma_valve": SIGMA_VALVE,
            "status": "RUNNING",
            "pre_used_mib": pre_used_mib,
            "arm_seed_metrics": {},
        }
        _flush_partial_metrics("init", partial, t_gpu_start)

        tok = st["AutoTokenizer"].from_pretrained(verified["model_dir"], local_files_only=True)
        datasets = load_all_disjoint_datasets(verified, tok, st)

        base_bundle = build_base_gemma4_and_quantize(verified, device, st)
        text_model = base_bundle["text_model"]

        torch.cuda.reset_peak_memory_stats(device)
        h0_wt2_nll = eval_wt2_nll(text_model, datasets["wt2_test"], device, st, batch_size=EVAL_BATCH_WT2)
        h0_cd_nll, h0_cd_items = eval_qa_gt_nll(
            text_model, datasets["cd"]["test"], tok, device, st, batch_size=EVAL_BATCH_QA_NLL
        )
        h0_packed_alloc_mib = float(torch.cuda.max_memory_allocated(device) / (1024.0 * 1024.0))
        h0_packed_peak_mib = float(torch.cuda.max_memory_reserved(device) / (1024.0 * 1024.0))

        switch_model_to_cached_a16(base_bundle, device, st)
        h0_cached_cd_check, _ = eval_qa_gt_nll(
            text_model, datasets["cd"]["test"], tok, device, st, batch_size=EVAL_BATCH_QA_NLL
        )
        if abs(h0_cached_cd_check - h0_cd_nll) > 1e-4:
            raise RuntimeError(f"H0 packed vs cached NLL mismatch: {h0_cached_cd_check} vs {h0_cd_nll}")

        wt2_c0_no_bos = eval_wt2_nll(
            text_model, [datasets["wt2_test_chunk0_no_bos"]], device, st, batch_size=1, allow_no_bos_diagnostic=True
        )
        wt2_c0_with_bos = eval_wt2_nll(text_model, [datasets["wt2_test"][0]], device, st, batch_size=1)
        cd_s_no_bos, _ = eval_qa_gt_nll(
            text_model, datasets["cd"]["test"][:16], tok, device, st, batch_size=16, allow_no_bos_diagnostic=True
        )
        cd_s_with_bos, _ = eval_qa_gt_nll(
            text_model, datasets["cd"]["test"][:16], tok, device, st, batch_size=16
        )
        bos_sanity = {
            "bos_token_id": GEMMA4_BOS_TOKEN_ID,
            "bos_enforced_all_inputs": True,
            "wt2_test_chunk0_no_bos_nll": wt2_c0_no_bos,
            "wt2_test_chunk0_with_bos_nll": wt2_c0_with_bos,
            "wt2_test_chunk0_bos_nll_delta": wt2_c0_with_bos - wt2_c0_no_bos,
            "cd_test_sample_no_bos_nll": cd_s_no_bos,
            "cd_test_sample_with_bos_nll": cd_s_with_bos,
            "cd_test_sample_bos_nll_delta": cd_s_with_bos - cd_s_no_bos,
        }

        h0_gsm_nll, h0_gsm_items = eval_qa_gt_nll(
            text_model, datasets["gsm_ood"], tok, device, st, batch_size=EVAL_BATCH_QA_NLL
        )
        b0_cd_cal_nll, _ = eval_qa_gt_nll(
            text_model, datasets["cd"]["cal"], tok, device, st, batch_size=EVAL_BATCH_QA_NLL
        )
        b0_gsm_cal_nll, _ = eval_qa_gt_nll(
            text_model, datasets["gsm_cal"], tok, device, st, batch_size=EVAL_BATCH_QA_NLL
        )
        b0_gsm_tr_nll, _ = eval_qa_gt_nll(
            text_model, datasets["gsm_train"][:ES_GSM_TRAIN_SLICE], tok, device, st, batch_size=EVAL_BATCH_QA_NLL
        )
        b0_wt2_val_nll = eval_wt2_nll(text_model, datasets["wt2_val"], device, st, batch_size=EVAL_BATCH_WT2)
        b0_refs = {
            "cd_cal_nll": b0_cd_cal_nll,
            "gsm_cal_nll": b0_gsm_cal_nll,
            "wt2_val_nll": b0_wt2_val_nll,
            "gsm_train_nll": b0_gsm_tr_nll,
        }

        pk_cd_kl = _pack_qa_batch(datasets["cd"]["train"][:ES_CD_TRAIN_SLICE], tok, device, torch)
        pk_gsm_kl = _pack_qa_batch(datasets["gsm_train"][:ES_GSM_TRAIN_SLICE], tok, device, torch)
        kl_refs = {
            "cd": _compute_base_topk_kl_refs_from_packed(text_model, pk_cd_kl, device, st),
            "gsm": _compute_base_topk_kl_refs_from_packed(text_model, pk_gsm_kl, device, st),
        }
        del pk_cd_kl, pk_gsm_kl

        h0_cd_pass, h0_cd_rew, h0_cd_passes = eval_qa_pass1(
            text_model, datasets["cd"]["test"], task="countdown", tok=tok, device=device, st=st, batch_size=EVAL_BATCH_PASS1_CD
        )
        h0_gsm_pass, _, h0_gsm_passes = eval_qa_pass1(
            text_model, datasets["gsm_ood"], task="gsm8k", tok=tok, device=device, st=st, batch_size=EVAL_BATCH_PASS1_GSM
        )

        h0_metrics = {
            "global_fro_mse": base_bundle["a16_global_fro_mse"],
            "wt2_test_nll": h0_wt2_nll,
            "cd_test_gt_nll": h0_cd_nll,
            "cd_test_pass_rate": h0_cd_pass,
            "cd_test_verifier_reward": h0_cd_rew,
            "gsm8k_ood_gold_nll": h0_gsm_nll,
            "gsm8k_ood_pass_rate": h0_gsm_pass,
            "peak_allocated_mib": h0_packed_alloc_mib,
            "peak_vram_mib": h0_packed_peak_mib,
            "packed_linear_bytes": base_bundle["packed_bytes_total"],
            "secded_errors": base_bundle["secded_errors"],
            "oob_groups": base_bundle["oob_groups"],
        }
        h0_s182b3_diffs = verify_live_h0_matches_s182b3(
            h0_metrics, s182b3_ref["h0_baseline"], tol=H0_S182B3_PARITY_TOL
        )
        h0_s182b3_max_diff = max(h0_s182b3_diffs.values())

        partial["h0_baseline"] = h0_metrics
        partial["h0_s182b3_diffs"] = h0_s182b3_diffs
        partial["bos_sanity_check"] = bos_sanity
        _flush_partial_metrics("h0_done", partial, t_gpu_start)

        pre_hoist_alloc_mib = float(torch.cuda.max_memory_allocated(device) / (1024.0 * 1024.0))
        pre_hoist_peak_mib = float(torch.cuda.max_memory_reserved(device) / (1024.0 * 1024.0))
        torch.cuda.reset_peak_memory_stats(device)
        hoist_bench = benchmark_kg_ks2_hoist(base_bundle=base_bundle, datasets=datasets, tok=tok, device=device, st=st)
        partial["hoist_benchmark"] = hoist_bench
        _flush_partial_metrics("hoist_done", partial, t_gpu_start)

        arm_seed_metrics: dict[str, list[dict[str, Any]]] = {
            "H1_L10_27_Anchor": s182b3_ref["h1_runs"],
        }
        partial["arm_seed_metrics"]["H1_L10_27_Anchor"] = [
            {k: v for k, v in rr.items() if not k.endswith("_item_nlls") and not k.endswith("_item_passes")}
            for rr in s182b3_ref["h1_runs"]
        ]

        h2_arm = "H2_KVHub_Sanctuary_CalmValves"
        h2_spec = _arm_spec(h2_arm)
        h2_runs: list[dict[str, Any]] = []
        best_snap_by_arm: dict[str, tuple[int, float, dict[str, Any]]] = {}
        snap_by_arm_seed: dict[tuple[str, int], dict[str, Any]] = {}
        for seed in SEEDS:
            run_res, snap = run_es_arm_seed(
                arm_name=h2_arm,
                seed=seed,
                base_bundle=base_bundle,
                datasets=datasets,
                kl_refs=kl_refs,
                b0_refs=b0_refs,
                tok=tok,
                device=device,
                st=st,
            )
            h2_runs.append(run_res)
            snap_by_arm_seed[(h2_arm, int(seed))] = snap
            cur_cd = float(run_res["cd_test_gt_nll"])
            if h2_arm not in best_snap_by_arm or cur_cd < best_snap_by_arm[h2_arm][1]:
                best_snap_by_arm[h2_arm] = (int(seed), cur_cd, snap)
            partial["arm_seed_metrics"][h2_arm] = [
                {k: v for k, v in rr.items() if not k.endswith("_item_nlls") and not k.endswith("_item_passes")}
                for rr in h2_runs
            ]
            _flush_partial_metrics(f"{h2_arm}_seed_{seed}_done", partial, t_gpu_start)
        arm_seed_metrics[h2_arm] = h2_runs
        restore_arm_linears_from_a16(
            _arm_linear_names(h2_spec, set(base_bundle["live_2d_names"])), base_bundle, device, st
        )
        restore_valves_from_base(
            [f"layers.{li}.{va}" for li in h2_spec["valve_layers"] for va in VALVE_ATTRS], base_bundle, device, st
        )

        # Evaluate GSM8K Pass@1 across all 3 live H2 seeds (H1 already carries verified GSM Pass@1 from S182b3)
        for r in arm_seed_metrics[h2_arm]:
            s_i = int(r["seed"])
            snap_s = snap_by_arm_seed[(h2_arm, s_i)]
            for mod_path, y_i8 in snap_s["y_i8"].items():
                mod = _get_submodule_by_path(text_model, mod_path)
                sc = base_bundle["scales_f16_cpu"][mod_path].to(device=device, dtype=torch.float32)
                y_f32 = y_i8.to(device=device, dtype=torch.float32)
                wq_rot = (y_f32.reshape(mod.out_features, mod.in_features // GROUP_SIZE, GROUP_SIZE) * sc.unsqueeze(2)).reshape(
                    mod.out_features, mod.in_features
                )
                wq_orig = (wq_rot.reshape(mod.out_features, mod.in_features // 4, 4) @ base_bundle["h4_gpu"].T).reshape(
                    mod.out_features, mod.in_features
                )
                mod.set_cached_weight_direct(wq_orig.to(torch.bfloat16))
                del sc, y_f32, wq_rot, wq_orig, mod
            with torch.no_grad():
                for vpath, v_f32 in snap_s["valves_f32"].items():
                    _get_submodule_by_path(text_model, vpath).data.copy_(v_f32.to(device=device, dtype=torch.float32))
            gp_rate, _, gp_passes = eval_qa_pass1(
                text_model, datasets["gsm_ood"], task="gsm8k", tok=tok, device=device, st=st, batch_size=EVAL_BATCH_PASS1_GSM
            )
            r["gsm8k_ood_pass_rate"] = gp_rate
            r["gsm8k_ood_item_passes"] = gp_passes
        restore_arm_linears_from_a16(
            _arm_linear_names(h2_spec, set(base_bundle["live_2d_names"])), base_bundle, device, st
        )
        restore_valves_from_base(
            [f"layers.{li}.{va}" for li in h2_spec["valve_layers"] for va in VALVE_ATTRS], base_bundle, device, st
        )
        partial["arm_seed_metrics"][h2_arm] = [
            {k: v for k, v in rr.items() if not k.endswith("_item_nlls") and not k.endswith("_item_passes")}
            for rr in h2_runs
        ]
        _flush_partial_metrics("h2_gsm_pass1_done", partial, t_gpu_start)

        h1_mean_nll = statistics.mean(float(r["cd_test_gt_nll"]) for r in arm_seed_metrics["H1_L10_27_Anchor"])
        h2_mean_nll = statistics.mean(float(r["cd_test_gt_nll"]) for r in arm_seed_metrics[h2_arm])
        prov_winner = h2_arm if h2_mean_nll <= h1_mean_nll else "H1_L10_27_Anchor"

        boot_seeds = verified["prereg"]["statistical_protocol"]["bootstrap_seeds"]
        n_boot = int(verified["prereg"]["statistical_protocol"]["n_boot"])

        def _mean_items(runs_list: list[dict[str, Any]], key: str) -> list[float]:
            n_it = len(runs_list[0][key])
            return [sum(float(r[key][i]) for r in runs_list) / float(len(runs_list)) for i in range(n_it)]

        h1_cd_m = _mean_items(arm_seed_metrics["H1_L10_27_Anchor"], "cd_test_item_nlls")
        h2_cd_m = _mean_items(arm_seed_metrics[h2_arm], "cd_test_item_nlls")

        arm_bootstrap: dict[str, Any] = {
            "h1_vs_h0_cd_nll": paired_bootstrap_and_perm_items(h0_cd_items, h1_cd_m, seed=int(boot_seeds["h1_vs_h0_cd_nll"]), n_boot=n_boot, higher_is_better_diff=True),
            "h2_vs_h0_cd_nll": paired_bootstrap_and_perm_items(h0_cd_items, h2_cd_m, seed=int(boot_seeds["h2_vs_h0_cd_nll"]), n_boot=n_boot, higher_is_better_diff=True),
            "h2_vs_h1_cd_nll": paired_bootstrap_and_perm_items(h1_cd_m, h2_cd_m, seed=int(boot_seeds["h2_vs_h1_cd_nll"]), n_boot=n_boot, higher_is_better_diff=True),
        }

        w_runs = arm_seed_metrics[prov_winner]
        w_cd_pass = _mean_items(w_runs, "cd_test_item_passes")
        w_gsm_nll = _mean_items(w_runs, "gsm8k_ood_item_nlls")
        w_gsm_pass = _mean_items(w_runs, "gsm8k_ood_item_passes")
        arm_bootstrap["win_vs_h0_cd_pass"] = paired_bootstrap_and_perm_items(
            [float(x) for x in h0_cd_passes], w_cd_pass, seed=int(boot_seeds["win_vs_h0_cd_pass"]), n_boot=n_boot, higher_is_better_diff=False
        )
        arm_bootstrap["win_vs_h0_gsm_nll"] = paired_bootstrap_and_perm_items(
            h0_gsm_items, w_gsm_nll, seed=int(boot_seeds["win_vs_h0_gsm_nll"]), n_boot=n_boot, higher_is_better_diff=True
        )
        arm_bootstrap["win_vs_h0_gsm_pass"] = paired_bootstrap_and_perm_items(
            [float(x) for x in h0_gsm_passes], w_gsm_pass, seed=int(boot_seeds["win_vs_h0_gsm_pass"]), n_boot=n_boot, higher_is_better_diff=False
        )

        if prov_winner == h2_arm:
            win_seed, _, win_snap = best_snap_by_arm[h2_arm]
        else:
            # Fallback in case pinned H1 outperformed H2: materialize winning H1 seed for clean staging
            best_h1_row = min(arm_seed_metrics["H1_L10_27_Anchor"], key=lambda rr: float(rr["cd_test_gt_nll"]))
            win_seed = int(best_h1_row["seed"])
            _, win_snap = run_es_arm_seed(
                arm_name="H1_L10_27_Anchor",
                seed=win_seed,
                base_bundle=base_bundle,
                datasets=datasets,
                kl_refs=kl_refs,
                b0_refs=b0_refs,
                tok=tok,
                device=device,
                st=st,
                skip_final_eval=True,
            )

        staging_summary = stage_winning_checkpoint(
            winner_arm=prov_winner,
            winner_seed=win_seed,
            winner_snap=win_snap,
            base_bundle=base_bundle,
            datasets=datasets,
            bos_sanity=bos_sanity,
            tok=tok,
            verified=verified,
            device=device,
            st=st,
        )

        overall_peak_allocated_mib = max(
            h0_packed_alloc_mib,
            pre_hoist_alloc_mib,
            float(torch.cuda.max_memory_allocated(device) / (1024.0 * 1024.0)),
        )
        overall_peak_reserved_mib = max(
            h0_packed_peak_mib,
            pre_hoist_peak_mib,
            float(torch.cuda.max_memory_reserved(device) / (1024.0 * 1024.0)),
        )
        base_secded = int(base_bundle["secded_errors"])
        base_oob = int(base_bundle["oob_groups"])
        live_2d_count = len(base_bundle["live_2d_names"])
        dead_pruned_tensors = base_bundle["dead_pruned_tensors"]
        dead_pruned_params = base_bundle["dead_pruned_params"]
        total_2d_params = base_bundle["total_2d_params"]

        del text_model
        teardown_allocated_bytes = _release_cuda_bundle(
            base_bundle, kl_refs, [snap_by_arm_seed, best_snap_by_arm, win_snap], device, torch
        )

        gpu_wall_s = time.perf_counter() - t_gpu_start
        tot_secded = base_secded + int(staging_summary["total_syndrome_errors"]) + sum(
            int(r["secded_errors"]) for runs_l in arm_seed_metrics.values() for r in runs_l
        )
        governance = {
            "energy_power_status": "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
            "pre_run_vram_used_mib": pre_used_mib,
            "overall_peak_allocated_mib": overall_peak_allocated_mib,
            "overall_peak_reserved_mib": overall_peak_reserved_mib,
            "overall_peak_vram_mib": overall_peak_reserved_mib,
            "teardown_allocated_bytes": teardown_allocated_bytes,
            "gpu_wall_clock_s": gpu_wall_s,
            "backprop_bytes": 0,
            "sidecar_bytes": 0,
            "total_secded_errors": tot_secded,
            "total_oob_groups": base_oob,
            "weights_stored_in_expedition": 0,
            "no_claude_on_rl_or_inference": True,
            "staging_reload_max_diff": float(staging_summary["reload_max_diff"]),
            "staging_secded_errors": int(staging_summary["total_syndrome_errors"]),
            "upload_authorized": bool(staging_summary["upload_authorized"]),
            "h0_s182b3_max_diff": h0_s182b3_max_diff,
        }

        kill_gates = evaluate_stage1_kill_gates(
            prereg=verified["prereg"],
            h0_metrics=h0_metrics,
            bos_sanity=bos_sanity,
            hoist_bench=hoist_bench,
            arm_seed_metrics=arm_seed_metrics,
            arm_bootstrap=arm_bootstrap,
            governance=governance,
        )

        verdict: dict[str, Any] = {
            "schema": "aletheia.s182b4.stage1_verdict.v1",
            "prereg_id": PREREG_ID,
            "prereg_sha256": verified["prereg_sha256"],
            "track_id": TRACK_ID,
            "queue_id": QUEUE_ID,
            "bench_script_sha256": sha256_file(Path(__file__).resolve()),
            "pinned_anchors_sha256": verified["anchor_hashes"],
            "h1_anchor_provenance": {
                "mode": "pinned_s182b3_reference",
                "s182b3_verdict_sha256": s182b3_ref["s182b3_verdict_sha256"],
                "s182b3_prereg_sha256": s182b3_ref["s182b3_prereg_sha256"],
                "h0_live_vs_s182b3_diffs": h0_s182b3_diffs,
                "h0_live_vs_s182b3_max_diff": h0_s182b3_max_diff,
            },
            "intervention": {
                "parameter": "sigma_valve",
                "s182b3_value": 0.003,
                "s182b4_value": SIGMA_VALVE,
                "ratio_calmer": 6.0,
            },
            "functor_verification": {
                "sanctuary_layers": verified["sanctuary_layers_verified"],
                "ultra_laminar_layers": verified["ultra_laminar_layers_verified"],
                "live_2d_linears": live_2d_count,
                "dead_pruned_tensors": dead_pruned_tensors,
                "dead_pruned_params": dead_pruned_params,
                "total_2d_params": total_2d_params,
                "cpu_ple_vram_bytes": 0,
            },
            "dataset_provenance": {
                "gsm8k_ood_selection_sha256": datasets["gsm_ood_sha256"],
                "gsm8k_ood_indices": datasets["gsm_ood_indices"],
                "cd_counts": {k: len(v) for k, v in datasets["cd"].items()},
                "wt2_test_chunks": len(datasets["wt2_test"]),
                "wt2_val_chunks": len(datasets["wt2_val"]),
            },
            "bos_sanity_check": bos_sanity,
            "h0_baseline": h0_metrics,
            "b0_guard_refs": b0_refs,
            "hoist_benchmark": hoist_bench,
            "arm_seed_metrics": arm_seed_metrics,
            "arm_bootstrap": arm_bootstrap,
            "staging_summary": staging_summary,
            "governance": governance,
            "kill_gates": kill_gates,
            "overall_stage1_verdict": kill_gates["overall_stage1_verdict"],
        }
        # Invariant 9: Atomic flush BEFORE teardown assertion so completed results are never lost
        write_json_nofollow(DEFAULT_VERDICT_PATH, verdict)
        write_text_nofollow(DEFAULT_REPORT_PATH, _render_stage1_markdown(verdict))
        partial["status"] = verdict["overall_stage1_verdict"]
        _flush_partial_metrics("complete", partial, t_gpu_start)
        if teardown_allocated_bytes != 0:
            raise RuntimeError(f"CUDA teardown leak detected: memory_allocated={teardown_allocated_bytes} != 0")
        return verdict
    finally:
        release_heavy_loader_lock(lock_fd)


# ---------------------------------------------------------------------------
# Pure-Python Verdict Integrity & Re-verification (--check)
# ---------------------------------------------------------------------------

def check_verdict_file(verdict_path: Path, prereg_path: Path = PREREG_PATH) -> dict[str, Any]:
    """Standalone zero-torch integrity check: pins, BOS receipt, H1 S182b3 parity, kill gates, staging SHA-256."""
    verified = verify_prereg_and_anchors(prereg_path, verify_large_safetensors=False)
    h1_ref = load_pinned_s182b3_h1_reference(verified)
    v = read_json_nofollow(verdict_path)
    _ensure_no_nan_recursive(v)
    if v.get("prereg_id") != PREREG_ID or v.get("prereg_sha256") != verified["prereg_sha256"]:
        raise ValueError("Verdict preregistration hash mismatch")
    bos = v.get("bos_sanity_check")
    if not isinstance(bos, dict) or int(bos.get("bos_token_id", -1)) != GEMMA4_BOS_TOKEN_ID:
        raise ValueError("Verdict missing valid bos_sanity_check")

    if v["arm_seed_metrics"].get("H1_L10_27_Anchor") != h1_ref["h1_runs"]:
        raise ValueError("Verdict H1_L10_27_Anchor diverges from pinned S182b3 reference")
    verify_live_h0_matches_s182b3(v["h0_baseline"], h1_ref["h0_baseline"], tol=H0_S182B3_PARITY_TOL)

    re_kg = evaluate_stage1_kill_gates(
        prereg=verified["prereg"],
        h0_metrics=v["h0_baseline"],
        bos_sanity=bos,
        hoist_bench=v["hoist_benchmark"],
        arm_seed_metrics=v["arm_seed_metrics"],
        arm_bootstrap=v["arm_bootstrap"],
        governance=v["governance"],
    )
    if re_kg != v["kill_gates"] or re_kg["overall_stage1_verdict"] != v["overall_stage1_verdict"]:
        raise ValueError("Verdict kill-gate recomputation mismatch (possible tampering)")

    st_sum = v["staging_summary"]
    staging_dir = Path.home() / str(st_sum["staging_dir_rel_home"])
    _assert_not_symlink(staging_dir)
    receipt = read_json_nofollow(staging_dir / "siliquant_verification_receipt.json")
    if int(receipt["total_syndrome_errors"]) != 0 or receipt.get("upload_authorized") is not False:
        raise ValueError("Invalid staging receipt syndrome or upload flag")
    r_bos = receipt.get("bos_sanity_check")
    if not isinstance(r_bos, dict) or r_bos != bos:
        raise ValueError("Staging receipt bos_sanity_check mismatch")
    for fname, expected_sha in receipt["file_sha256"].items():
        fp = staging_dir / fname
        actual_sha = sha256_file(fp)
        if actual_sha != str(expected_sha):
            raise ValueError(f"Staged file SHA-256 mismatch for {fname}: {actual_sha} != {expected_sha}")

    for fp in TRACK_DIR.rglob("*"):
        if fp.suffix.lower() in (".safetensors", ".pt", ".pth", ".bin", ".ckpt"):
            raise ValueError(f"Weight artifact forbidden inside expedition directory: {fp}")

    return {
        "schema": "aletheia.s182b4.check_verdict.v1",
        "overall_stage1_verdict": v["overall_stage1_verdict"],
        "passed_gates_count": re_kg["passed_gates_count"],
        "winning_arm": re_kg["winning_arm"],
        "staging_files_verified": len(receipt["file_sha256"]),
        "status": "PASS",
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Track S182b4 (EXP-Q76d-FormA-R1) Calibrated valve_sigma=0.0005 Gemma-4-E2B-it Form A Final",
        epilog=CLI_EPILOG,
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--cpu-selftest", action="store_true", help="Zero-torch deterministic Stage-1 self-test")
    group.add_argument("--torch-selftest", action="store_true", help="Host-guarded PyTorch/Gemma4 operator & hoist self-test")
    group.add_argument("--micro-budget-check", action="store_true", help="Host-guarded 1-step real-Gemma4 budget check")
    group.add_argument("--run-live-gpu", action="store_true", help="Host-guarded serialized GPU benchmark & staging (<=600s)")
    group.add_argument("--check", metavar="VERDICT_JSON", help="Audit Stage-1 verdict & staging SHA-256 receipt")
    args = parser.parse_args(argv)

    if args.cpu_selftest:
        res = run_cpu_selftest()
        sys.stdout.write(json.dumps(res, indent=2, sort_keys=True, allow_nan=False) + "\n")
        return 0
    if args.torch_selftest:
        res = run_torch_selftest()
        sys.stdout.write(json.dumps(res, indent=2, sort_keys=True, allow_nan=False) + "\n")
        return 0
    if args.micro_budget_check:
        res = run_micro_budget_check()
        sys.stdout.write(json.dumps(res, indent=2, sort_keys=True, allow_nan=False) + "\n")
        return 0
    if args.run_live_gpu:
        res = run_live_gpu()
        summary = {
            "overall_stage1_verdict": res["overall_stage1_verdict"],
            "passed_gates_count": res["kill_gates"]["passed_gates_count"],
            "winning_arm": res["kill_gates"]["winning_arm"],
            "peak_allocated_mib": res["governance"]["overall_peak_allocated_mib"],
            "peak_reserved_mib": res["governance"]["overall_peak_reserved_mib"],
            "teardown_allocated_bytes": res["governance"]["teardown_allocated_bytes"],
            "gpu_wall_clock_s": res["governance"]["gpu_wall_clock_s"],
        }
        sys.stdout.write(json.dumps(summary, indent=2, sort_keys=True, allow_nan=False) + "\n")
        return 0
    if args.check:
        res = check_verdict_file(Path(args.check).resolve())
        sys.stdout.write(json.dumps(res, indent=2, sort_keys=True, allow_nan=False) + "\n")
        return 0
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
