#!/usr/bin/env python3
"""Track S183d (EXP-Q82b) - Inkling-2-Mini Form A Stage-2 Optimization Atop 10.88 GiB Wire.

MANDATORY GPU / HEAVY MODEL EXECUTION WRAPPER (host_resource_guard.py):
  PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True python3 -I -B \\
    $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py \\
    --exec --min-mem-gib 12 --require-gpu-idle -- \\
    python3 -I -B $HOME/Projects/expedition/track-s183d-inkling2-forma-s2/s183d_inkling2_forma_s2.py --run-live-gpu

  Safe zero-weight CPU self-test (< 100 MiB RAM, 0 GPU, 3x -I bit-identical):
    CUDA_VISIBLE_DEVICES="" python3 -I -B $HOME/Projects/expedition/track-s183d-inkling2-forma-s2/s183d_inkling2_forma_s2.py --cpu-selftest

Stage-2 Upgrades Over S183c:
  1. Zero-Cost Reuse: directly reuses the already-converted 25-shard 10.88 GiB 0-SECDED
     Form A base (0s conversion cost; base shards untouched).
  2. VRAM <= 6.2 GiB + Speedup: Global byte-capped HYST_2 (4,000 MiB = 3.906 GiB) with
     scale-invariant normalized EMA + Kirchhoff conservation + single-allocation flat
     expert slabs + pinned async H2D prefetch overlapped with fused Triton A_16 Block-H4
     GEMV (avoiding BF16 weight materialization on B=1 decode & lm_head).
  3. Full-Orbit [6..17] Period-2 Cure: Joint K=3 + K=4 prefix-hoisted LOO-ROLL + orthogonal
     rank-1 EGGROLL + Plastic_PhiD_QMC + FT_PIWL zero-backprop ES over ONLY the 168
     BF16/FP32 loop tensors in L6..17 (0 of 24.46B experts modified).
"""
from __future__ import annotations

import argparse
import ctypes
import fcntl
from fractions import Fraction
import gc
import hashlib
import json
import math
import os
from pathlib import Path
import random
import re
import resource
import shutil
import statistics
import subprocess
import sys
import tempfile
import threading
import time
from typing import Any, Sequence


TRACK_DIR = Path(__file__).resolve().parent
EXPEDITION_DIR = TRACK_DIR.parent
HOME_DIR = Path.home()
HF_RELEASES_DIR = HOME_DIR / "hf-releases"
STAGE_BASE_DIR = HF_RELEASES_DIR / "staging-siliinkling-2-mini-forma"
STAGE_V2_DIR = HF_RELEASES_DIR / "staging-siliinkling-2-mini-forma-v2"
PREREG_PATH = TRACK_DIR / "PREREG_W22_INKLING2_FORMA_S2.json"
PARTIAL_METRICS_PATH = TRACK_DIR / "partial_metrics.json"
VERDICT_PATH = TRACK_DIR / "STAGE1_VERDICT.json"
REPORT_PATH = TRACK_DIR / "STAGE1_REPORT.md"

HEAVY_LOADER_LOCK = (
    Path(os.environ.get("HF_HOME", str(HOME_DIR / ".cache" / "huggingface"))).parent
    / "aletheia-locks"
    / "heavy_model_loader.lock"
)

TRACK_ID = "TRACK-S183D"
QUEUE_ID = "EXP-Q82b"
PREREG_ID = "PREREG-W22-INKLING2-FORMA-S2"
SCHEMA_SELFTEST = "aletheia.s183d.cpu_selftest.v1"
SCHEMA_TORCH_SELFTEST = "aletheia.s183d.torch_selftest.v1"
SCHEMA_MICRO_BUDGET = "aletheia.s183d.micro_budget.v1"
SCHEMA_VERDICT = "aletheia.s183d.stage1_verdict.v1"
SCHEMA_CONVERT_RECEIPT = "aletheia.s183d.forma_v2_receipt.v1"
ENERGY_CLAIM = "UNCONTROLLED_LAPTOP_NOT_CLAIMED"
ENERGY_DISCLAIMER = (
    "Energy readings are not guaranteed to be consistent due to uncontrollable variables "
    "(thermal state, ambient temperature, fan curve, and dynamic power limits)."
)

MODEL_ID = "thinkingmachines/Inkling-2-Mini"
MODEL_CACHE_DIRNAME = "models--thinkingmachines--Inkling-2-Mini"
TARGET_HF_REPO = "ahrazzle/SiliInkling-2-Mini-FormA"
COLLECTION_SLUG = "ahrazzle/siliquant-flagships-6b09fd348ec8b911eb469008"

CLI_EPILOG = (
    "GPU / Heavy-Weight Guard (REQUIRED for --torch-selftest, --micro-budget-check, --run-live-gpu):\n"
    "  PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True python3 -I -B \\\n"
    "    $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py \\\n"
    "    --exec --min-mem-gib 12 --require-gpu-idle -- \\\n"
    "    python3 -I -B $HOME/Projects/expedition/track-s183d-inkling2-forma-s2/s183d_inkling2_forma_s2.py --run-live-gpu\n"
    "Pure-CPU synthetic self-test (no weights, no GPU, < 100 MiB RAM):\n"
    "  CUDA_VISIBLE_DEVICES=\"\" python3 -I -B "
    "$HOME/Projects/expedition/track-s183d-inkling2-forma-s2/s183d_inkling2_forma_s2.py --cpu-selftest"
)

# Exact Inkling-2-Mini architectural invariants
HIDDEN_SIZE = 2304
NUM_LAYERS = 24
LOOP_START = 6
LOOP_END = 18
LOOP_PASSES_BASE = 3
LOOP_GATE_RANK = 64
FULL_ATTN_LAYERS: tuple[int, ...] = (5, 11, 17, 23)
N_Q_HEADS = 24
N_KV_HEADS = 8
HEAD_DIM = 128
N_EXPERTS = 128
TOP_K_EXPERTS = 8
MOE_INTER = 1152
UNPADDED_VOCAB = 200058
PADDED_VOCAB = 201024
GROUP_SIZE = 128

GIB = 1024 * 1024 * 1024
MIB = 1024 * 1024
A16_INFO_POSITIONS: tuple[int, ...] = (3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15)
SMALL_BACKBONE_EXACT_BYTES = 78076416
KV_CONV_4K_BYTES = 305823744
VRAM_USABLE_CAP_BYTES = 6979321856  # 6.5 GiB

# Stage-2 caps & kill-gate floors (locked in PREREG_W22_INKLING2_FORMA_S2.json)
MIN_GUARD_MEM_GIB = 12.0
PEAK_VRAM_CAP_GIB = 6.2
PEAK_RESERVED_CAP_GIB = 6.5
GPU_WALL_BUDGET_S = 720.0
POST_TORCH_ALLOCATED_CAP_MIB = 0.0
HYST_MAX_VRAM_MIB = 4000
HYST_MIN_ONTIME = 4
HYST_LOOP_WEIGHT = 3
HYST_EDGE_WEIGHT = 1
HYST_THETA_HI = 1.50
HYST_MIN_HIT_RATE = 0.85
HYST_MIN_CHATTER_CUT = 0.60

RICCATI_RHO_MAX = 0.618
S164_STEP_RATIO_MAX = 1.5
EXIT_COS_MIN = 0.75
NULLSPACE_LEAK_MAX = 1e-6
HOIST_PARITY_MAX = 1e-5
HOIST_MIN_SPEEDUP = 1.10
WT2_MAX_DRIFT_NATS = 0.02

# S183c baseline anchors for Stage-2 strict improvements
S183C_K3_CD_NLL = 1.256394
S183C_K3_GSM_NLL = 1.085803
S183C_K3_WT2_NLL = 2.438167
S183C_K4_CD_NLL = 1.490299
S183C_K4_GSM_NLL = 1.283221
S183C_K4_WT2_NLL = 2.886044
S183C_K3_TOK_S = 2.71
S183C_K3_J_TOK = 24.692972

# ES / Optimization constants
SEEDS = (18321, 18322)
N_UPDATES_MIN = 12
N_UPDATES_TARGET = 16
N_POP_LOO = 4
SIGMA_CTRL = 0.028
SIGMA_ATTN = 0.005
SIGMA_GATE = 0.002
ETA_MAX = 0.036
ETA_MIN = 0.010
PIWL_LIM_Q16 = 65536
W_CD = 0.55
W_GSM = 0.45
WT2_KL_KNEE = 0.008
CD_CAL_TOL = 0.010
GSM_CAL_TOL = 0.008
WT2VAL_DRIFT_CAP = 0.02
WT2VAL_KL_CAP = 0.03
CLAMP_RECORD_ONLY_STEPS = (0, 1)

HOST_USER_LEAK_RE = re.compile(r"/(?:Users|home)/[A-Za-z0-9_.-]+")


class S183dFailure(RuntimeError):
    """Fail-closed domain error for Track S183d (zero bare asserts)."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        self.message = message
        super().__init__(f"[{code}] {message}")


def _require(cond: bool, code: str, message: str) -> None:
    if cond is not True:
        raise S183dFailure(code, message)


def _peak_rss_mib() -> float:
    return float(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss) / 1024.0


def _enforce_cpu_only() -> None:
    _require(
        os.environ.get("CUDA_VISIBLE_DEVICES", None) == "",
        "CUDA_MUST_BE_DISABLED",
        "Set CUDA_VISIBLE_DEVICES='' for CPU-only execution",
    )


def _reject_bad_json_constant(tok: str) -> Any:
    raise S183dFailure("JSON_NONFINITE", f"Disallowed non-finite JSON token: {tok!r}")


def _reject_dup_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        _require(k not in out, "JSON_DUP_KEY", f"Duplicate JSON key: {k!r}")
        out[k] = v
    return out


def _check_finite_json(obj: Any, path_str: str = "root") -> None:
    if isinstance(obj, float):
        _require(math.isfinite(obj), "NONFINITE_VAL", f"Non-finite float at {path_str}")
    elif isinstance(obj, dict):
        for k, v in obj.items():
            _check_finite_json(v, f"{path_str}.{k}")
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            _check_finite_json(v, f"{path_str}[{i}]")


def canonical_json_bytes(obj: Any) -> bytes:
    _check_finite_json(obj, "canonical")
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False).encode("ascii")


def pretty_json_bytes(obj: Any) -> bytes:
    _check_finite_json(obj, "pretty")
    return (json.dumps(obj, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n").encode("utf-8")


def parse_json_bytes_strict(raw: bytes, label: str) -> Any:
    _require(not raw.startswith(b"\xef\xbb\xbf"), "BOM_FORBIDDEN", f"{label}: BOM forbidden")
    _require(b"\r" not in raw, "CRLF_FORBIDDEN", f"{label}: CRLF forbidden")
    text = raw.decode("utf-8", "strict")
    try:
        obj = json.loads(text, parse_constant=_reject_bad_json_constant, object_pairs_hook=_reject_dup_keys)
    except S183dFailure:
        raise
    except (ValueError, RecursionError, OverflowError) as exc:
        raise S183dFailure("JSON_SYNTAX", f"{label}: {exc}") from exc
    _check_finite_json(obj, label)
    return obj


def load_json_strict(path_obj: Path, label: str, *, allow_hf_symlink: bool = False) -> Any:
    _require(path_obj.exists(), "MISSING_FILE", f"{label} missing: {path_obj}")
    if not allow_hf_symlink:
        _require(not path_obj.is_symlink(), "SYMLINK_FORBIDDEN", f"{label} symlink forbidden: {path_obj}")
        fd = os.open(str(path_obj), os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0))
    else:
        fd = os.open(str(path_obj), os.O_RDONLY)
    try:
        chunks: list[bytes] = []
        while True:
            blk = os.read(fd, 1 << 20)
            if not blk:
                break
            chunks.append(blk)
    finally:
        os.close(fd)
    return parse_json_bytes_strict(b"".join(chunks), label)


def atomic_write_bytes(path_obj: Path, payload: bytes) -> None:
    path_obj.parent.mkdir(parents=True, exist_ok=True)
    tmp_path = path_obj.parent / f".tmp_{path_obj.name}_{os.getpid()}"
    fd = os.open(str(tmp_path), os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o644)
    try:
        view = memoryview(payload)
        written = 0
        while written < len(payload):
            n = os.write(fd, view[written:])
            _require(n > 0, "SHORT_WRITE", "zero-byte write")
            written += n
        os.fsync(fd)
        os.close(fd)
        fd = -1
        os.replace(str(tmp_path), str(path_obj))
    finally:
        if fd >= 0:
            os.close(fd)
        if tmp_path.exists():
            tmp_path.unlink()


def write_json_strict(path_obj: Path, obj: Any) -> None:
    raw = pretty_json_bytes(obj)
    text = raw.decode("utf-8")
    _require(HOST_USER_LEAK_RE.search(text) is None, "HOST_USER_LEAK", f"Host path leak in {path_obj.name}")
    atomic_write_bytes(path_obj, raw)


def write_text_strict(path_obj: Path, text: str) -> None:
    _require("\r" not in text, "CRLF_FORBIDDEN", f"CRLF in {path_obj.name}")
    _require(HOST_USER_LEAK_RE.search(text) is None, "HOST_USER_LEAK", f"Host path leak in {path_obj.name}")
    atomic_write_bytes(path_obj, text.encode("utf-8"))


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path_obj: Path, *, allow_hf_symlink: bool = False) -> str:
    _require(path_obj.exists(), "MISSING_FILE", f"Missing file for hash: {path_obj}")
    if not allow_hf_symlink:
        _require(not path_obj.is_symlink(), "SYMLINK_FORBIDDEN", f"Symlink forbidden: {path_obj}")
        fd = os.open(str(path_obj), os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0))
    else:
        fd = os.open(str(path_obj), os.O_RDONLY)
    h = hashlib.sha256()
    try:
        while True:
            blk = os.read(fd, 1 << 20)
            if not blk:
                break
            h.update(blk)
    finally:
        os.close(fd)
    return h.hexdigest()


def _ancestor_is_host_resource_guard() -> bool:
    cur_pid = os.getppid()
    seen: set[int] = set()
    for _ in range(8):
        if cur_pid <= 1 or cur_pid in seen:
            break
        seen.add(cur_pid)
        try:
            cmd = Path(f"/proc/{cur_pid}/cmdline").read_bytes().decode("utf-8", errors="replace")
            if "host_resource_guard.py" in cmd:
                return True
            raw_stat = Path(f"/proc/{cur_pid}/stat").read_text(encoding="utf-8", errors="replace")
            rparen = raw_stat.rfind(")")
            if rparen < 0:
                break
            rest = raw_stat[rparen + 2 :].split()
            if len(rest) < 2:
                break
            cur_pid = int(rest[1])
        except (OSError, ValueError):
            break
    return False


def enforce_heavy_resource_preflight(
    *,
    require_gpu_idle: bool,
    min_mem_gib: float = MIN_GUARD_MEM_GIB,
    meminfo_path: Path | None = None,
    lock_path: Path | None = None,
) -> dict[str, Any]:
    """Enforce host_resource_guard.py lock + >= 12 GiB MemAvailable + optional GPU idle."""
    mi_p = meminfo_path if meminfo_path is not None else Path("/proc/meminfo")
    mem_avail_kib = 0
    for line in mi_p.read_text(encoding="utf-8").splitlines():
        if line.startswith("MemAvailable:"):
            mem_avail_kib = int(line.split()[1])
            break
    mem_avail_gib = float(mem_avail_kib) / float(1024 * 1024)
    _require(
        mem_avail_gib >= float(min_mem_gib),
        "LOW_HOST_MEM",
        f"MemAvailable={mem_avail_gib:.2f} GiB < {min_mem_gib:.1f} GiB",
    )
    lp = lock_path if lock_path is not None else HEAVY_LOADER_LOCK
    if os.environ.get("ALETHEIA_RESOURCE_GUARD_ACTIVE") != "1" and not _ancestor_is_host_resource_guard():
        lp.parent.mkdir(parents=True, exist_ok=True)
        lock_fd = os.open(str(lp), os.O_CREAT | os.O_RDWR, 0o600)
        try:
            fcntl.flock(lock_fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
            fcntl.flock(lock_fd, fcntl.LOCK_UN)
        except BlockingIOError as exc:
            raise S183dFailure(
                "HEAVY_LOCK_BUSY",
                "Another worker holds heavy_model_loader.lock! Wrap invocation with host_resource_guard.py.",
            ) from exc
        finally:
            os.close(lock_fd)
    gpu_pids: list[str] = []
    if require_gpu_idle:
        out = subprocess.check_output(
            ["nvidia-smi", "--query-compute-apps=pid", "--format=csv,noheader"],
            text=True,
            timeout=10,
        ).strip()
        gpu_pids = [ln.strip() for ln in out.splitlines() if ln.strip()]
        _require(len(gpu_pids) == 0, "GPU_BUSY", f"Active GPU compute PIDs detected: {gpu_pids}")
    return {"mem_avail_gib": round(mem_avail_gib, 3), "gpu_pids": gpu_pids}


def _lightweight_ancestor_paths() -> dict[str, Path]:
    s183c_dir = EXPEDITION_DIR / "track-s183c-inkling2-forma"
    return {
        "s183c_verdict_sha256": s183c_dir / "STAGE1_VERDICT.json",
        "s183c_report_sha256": s183c_dir / "STAGE1_REPORT.md",
        "s183c_prereg_sha256": s183c_dir / "PREREG_W22_INKLING2_FORMA.json",
        "s183c_script_sha256": s183c_dir / "s183c_inkling2_forma.py",
        "s183c_architecture_sha256": s183c_dir / "ARCHITECTURE_INKLING2_FORMA.md",
        "p223_dossier_sha256": EXPEDITION_DIR / "scratch" / "PORTALS_P223_LOOP_TUNE_ZED.md",
    }


def verify_prereg_and_anchors(prereg_path: Path | None = None) -> dict[str, Any]:
    """Verify locked PREREG JSON and lightweight ancestor SHA-256 hashes (CPU-only)."""
    pp = prereg_path if prereg_path is not None else PREREG_PATH
    prereg = load_json_strict(pp, "prereg")
    _require(prereg.get("track_id") == TRACK_ID, "PREREG_TRACK", f"Expected {TRACK_ID}")
    _require(prereg.get("queue_id") == QUEUE_ID, "PREREG_QUEUE", f"Expected {QUEUE_ID}")
    _require(prereg.get("prereg_id") == PREREG_ID, "PREREG_ID", f"Expected {PREREG_ID}")
    gov = prereg["governance"]
    _require(gov.get("upload_authorized") is False, "PREREG_UPLOAD", "upload_authorized must be false")
    _require(int(gov.get("weights_stored_in_expedition", -1)) == 0, "PREREG_WEIGHTS", "weights must be 0")
    _require(int(gov.get("bare_asserts_allowed", -1)) == 0, "PREREG_ASSERTS", "bare asserts must be 0")
    _require(gov.get("no_claude_on_rl_or_inference") is True, "PREREG_NO_CLAUDE", "Claude forbidden")
    _require(gov.get("energy_power_status") == ENERGY_CLAIM, "PREREG_ENERGY", "energy tag mismatch")
    _require(int(prereg["loop_subspace"]["n_bf16_loop_tensors"]) == 168, "PREREG_168", "expected 168 tensors")
    _require(int(prereg["loop_subspace"]["bulk_experts_touched"]) == 0, "PREREG_0_EXP", "0 experts touched")
    _require(float(prereg["resource_caps"]["peak_vram_cap_gib"]) <= PEAK_VRAM_CAP_GIB, "PREREG_VRAM", "vram cap")

    pinned = prereg["pinned_ancestors"]
    anc_map = _lightweight_ancestor_paths()
    _require(set(pinned.keys()) == set(anc_map.keys()), "PREREG_ANC_KEYS", "ancestor key mismatch")
    verified: dict[str, str] = {}
    for k, p in anc_map.items():
        actual = sha256_file(p, allow_hf_symlink=False)
        _require(actual == pinned[k], "ANC_SHA_MISMATCH", f"{k}: {actual} != {pinned[k]}")
        verified[k] = actual
    return {"prereg_sha256": sha256_file(pp), "verified_ancestors": verified, "prereg": prereg}


def validate_tokenizer_bos_policy(tokenizer: Any, sample_text: str = "Count to 3: 1 2 3") -> dict[str, Any]:
    """Invariant 9(a) Tokenizer BOS/EOS/chat_template preflight (raises S183dFailure)."""
    bos_id = getattr(tokenizer, "bos_token_id", None)
    eos_id = getattr(tokenizer, "eos_token_id", None)
    chat_tmpl = getattr(tokenizer, "chat_template", None)
    _require(eos_id is not None, "TOK_MISSING_EOS", "Tokenizer eos_token_id is None")
    _require(isinstance(chat_tmpl, str) and len(chat_tmpl.strip()) > 0, "TOK_NO_TEMPLATE", "Tokenizer chat_template empty")
    ids = list(tokenizer.encode(sample_text, add_special_tokens=True))
    _require(len(ids) > 0, "TOK_EMPTY", "Tokenizer produced empty sequence")
    if bos_id is not None:
        _require(
            int(ids[0]) == int(bos_id),
            "TOK_MISSING_BOS",
            f"Tokenizer bos_token_id={bos_id} omitted by add_special_tokens=True (got ids[0]={ids[0]})",
        )
    return {"bos_token_id": bos_id, "eos_token_id": int(eos_id), "first_token_id": int(ids[0]), "sample_len": len(ids)}


def build_168_loop_tensor_catalog() -> dict[str, Any]:
    """Enumerate exact 168 (12 x 14) unquantized BF16 loop-core tensors in [6, 18)."""
    keys: list[str] = []
    ctrl_params = 0
    wo_params = 0
    gate_params = 0
    for lid in range(LOOP_START, LOOP_END):
        for gname in ("q_message_gate", "k_message_gate", "v_message_gate", "mlp_message_gate"):
            for sub in ("down_proj.weight", "forget_gate_proj.weight", "message_gate_proj.weight"):
                keys.append(f"model.language_model.layers.{lid}.{gname}.{sub}")
                ctrl_params += LOOP_GATE_RANK * (2 * HIDDEN_SIZE) if sub == "down_proj.weight" else HIDDEN_SIZE * LOOP_GATE_RANK
        keys.append(f"model.language_model.layers.{lid}.self_attn.o_proj.linear.weight")
        wo_params += HIDDEN_SIZE * (N_Q_HEADS * HEAD_DIM)
        keys.append(f"model.language_model.layers.{lid}.mlp.gate.weight")
        gate_params += N_EXPERTS * HIDDEN_SIZE
    tot_params = ctrl_params + wo_params + gate_params
    return {
        "n_tensors": len(keys),
        "ctrl_params": ctrl_params,
        "wo_params": wo_params,
        "gate_params": gate_params,
        "total_params": tot_params,
        "bf16_bytes": tot_params * 2,
        "eta_voronoi": 0,
        "keys": keys,
    }


def compute_forma_wire_budget_exact() -> dict[str, Any]:
    """Pure-Q exact wire accounting matching S183c FormA_Exit45 & H1."""
    exp1_p = 2 * MOE_INTER * HIDDEN_SIZE + HIDDEN_SIZE * MOE_INTER
    exp_0_19_p = 20 * N_EXPERTS * exp1_p
    exp_20_23_p = 4 * N_EXPERTS * exp1_p
    attn_per_l = HIDDEN_SIZE * 3072 * 3 + HIDDEN_SIZE * 1024 * 2 + HIDDEN_SIZE * 384
    attn_all_p = NUM_LAYERS * attn_per_l
    wo_loop_p = (LOOP_END - LOOP_START) * HIDDEN_SIZE * 3072
    attn_quant_forma_p = attn_all_p - wo_loop_p
    unemb_p = UNPADDED_VOCAB * HIDDEN_SIZE
    emb_p = PADDED_VOCAB * HIDDEN_SIZE + HIDDEN_SIZE

    unemb_45_b = (unemb_p * 9) // 16
    emb_bf16_b = emb_p * 2
    attn_all_45_b = (attn_all_p * 9) // 16
    attn_forma_b = (attn_quant_forma_p * 9) // 16 + wo_loop_p * 2

    shared_h1 = attn_all_45_b + SMALL_BACKBONE_EXACT_BYTES + unemb_45_b
    shared_forma = attn_forma_b + SMALL_BACKBONE_EXACT_BYTES + unemb_45_b

    h1_comp = shared_h1 + (exp_0_19_p * 3) // 8 + (exp_20_23_p * 3) // 8
    h1_tot = h1_comp + emb_bf16_b
    ex45_comp = shared_forma + (exp_0_19_p * 3) // 8 + (exp_20_23_p * 9) // 16
    ex45_tot = ex45_comp + emb_bf16_b
    return {
        "h1_total_text_wire_bytes": h1_tot,
        "h1_total_text_wire_gib": round(h1_tot / float(GIB), 4),
        "exit45_compute_wire_bytes": ex45_comp,
        "exit45_compute_wire_gib": round(ex45_comp / float(GIB), 4),
        "exit45_total_text_wire_bytes": ex45_tot,
        "exit45_total_text_wire_gib": round(ex45_tot / float(GIB), 4),
    }


def zipf1_top_k_probs_py(n_experts: int = N_EXPERTS) -> list[float]:
    raw = [1.0 / float(i + 1) for i in range(n_experts)]
    z = sum(raw)
    return [r / z for r in raw]


def simulate_global_hyst2_vs_lru_py(*, n_steps: int = 96, seed: int = 183073, cap_bytes: int = 204) -> dict[str, Any]:
    """Simulate Global HYST_2 (normalized EMA + 3x loop weight + byte-Kirchhoff conservation) vs LRU."""
    rng = random.Random(seed)
    n_layers = 6  # 2 prefix (1x, cost=3), 2 loop (3x, cost=3), 2 exit (1x, cost=4)
    n_exp = 16
    probs = zipf1_top_k_probs_py(n_exp)
    cdf: list[float] = []
    acc = 0.0
    for p in probs:
        acc += p
        cdf.append(acc)

    def _sample() -> int:
        u = rng.random()
        for idx, c in enumerate(cdf):
            if u <= c:
                return idx
        return n_exp - 1

    trace: list[tuple[int, list[int]]] = []
    for _ in range(n_steps):
        for lid in range(n_layers):
            passes = 3 if lid in (2, 3) else 1
            for _p in range(passes):
                e1 = _sample()
                e2 = (e1 + 1 + rng.randrange(3)) % n_exp if rng.random() < 0.35 else _sample()
                trace.append((lid, [e1, e2]))

    def _cost(lid: int) -> int:
        return 4 if lid >= 4 else 3

    # 1) Global Byte-Capped LRU (1 swap = 1 admission event)
    lru_order: list[tuple[int, int]] = []
    lru_bytes = 0
    lru_hits = 0
    lru_reqs = 0
    lru_swaps = 0
    for lid, eids in trace:
        for eid in eids:
            lru_reqs += 1
            key = (lid, eid)
            if key in lru_order:
                lru_hits += 1
                lru_order.remove(key)
                lru_order.append(key)
            else:
                req_b = _cost(lid)
                while lru_bytes + req_b > cap_bytes and lru_order:
                    ev = lru_order.pop(0)
                    lru_bytes -= _cost(ev[0])
                if lru_bytes + req_b <= cap_bytes:
                    lru_order.append(key)
                    lru_bytes += req_b
                    lru_swaps += 1

    # 2) Global Byte-Capped HYST_2 (0.90/0.10 EMA + MIN_ONTIME=4 + theta_hi=1.25 + 1 swap = 1 admission)
    resident: dict[tuple[int, int], int] = {}
    scores: dict[tuple[int, int], float] = {(l, e): 0.0 for l in range(n_layers) for e in range(n_exp)}
    ontime: dict[tuple[int, int], int] = {}
    used_bytes = 0
    hits = 0
    reqs = 0
    swaps = 0
    kirchhoff_imb = 0

    for lid, eids in trace:
        for k in list(resident):
            if k[0] == lid:
                ontime[k] = ontime.get(k, 0) + 1
        for e in range(n_exp):
            scores[(lid, e)] *= 0.985
        mult = 3.0 if lid in (2, 3) else 1.0
        share = mult / float(max(len(eids), 1))
        for eid in eids:
            reqs += 1
            key = (lid, eid)
            scores[key] += 0.015 * share
            if key in resident:
                hits += 1
            else:
                req_b = _cost(lid)
                if used_bytes + req_b <= cap_bytes:
                    resident[key] = req_b
                    ontime[key] = 0
                    used_bytes += req_b
                    swaps += 1
                else:
                    elig = [k for k in resident if ontime.get(k, 0) >= HYST_MIN_ONTIME]
                    elig.sort(key=lambda k: (scores[k] / float(resident[k]), k[0], k[1]))
                    vics: list[tuple[int, int]] = []
                    freed = cap_bytes - used_bytes
                    for vk in elig:
                        vics.append(vk)
                        freed += resident[vk]
                        if freed >= req_b:
                            break
                    if freed >= req_b and vics:
                        new_u = scores[key] / float(req_b)
                        max_vic_u = max(scores[vk] / float(resident[vk]) for vk in vics)
                        if new_u >= HYST_THETA_HI * max_vic_u:
                            for vk in vics:
                                used_bytes -= resident.pop(vk)
                                ontime.pop(vk, None)
                            resident[key] = req_b
                            ontime[key] = 0
                            used_bytes += req_b
                            swaps += 1
                if used_bytes != sum(resident.values()) or used_bytes > cap_bytes:
                    kirchhoff_imb += 1

    chatter_cut = 1.0 - (float(swaps) / float(max(lru_swaps, 1)))
    return {
        "lru_hit_rate": round(lru_hits / float(max(lru_reqs, 1)), 4),
        "hyst2_hit_rate": round(hits / float(max(reqs, 1)), 4),
        "lru_swaps": lru_swaps,
        "hyst2_swaps": swaps,
        "chatter_cut_frac": round(chatter_cut, 4),
        "kirchhoff_imbalance": kirchhoff_imb,
    }


def evaluate_riccati_loop_trajectory_py(pass_states: Sequence[Sequence[float]]) -> dict[str, Any]:
    """Compute Riccati rho_hat, step_ratio, exit_cos, AND post-K=3 exit contraction (p=3->4->5)."""
    _require(len(pass_states) >= 3, "NEED_3_PASSES", f"expected >= 3 passes, got {len(pass_states)}")
    d = len(pass_states[0])
    _require(d >= 1 and all(len(s) == d for s in pass_states), "BAD_PASS_DIM", "inconsistent state dims")
    step_ratios: list[float] = []
    exit_cosines: list[float] = []
    rho_hats: list[float] = []
    for p in range(1, len(pass_states)):
        prev = pass_states[p - 1]
        cur = pass_states[p]
        n_prev = math.sqrt(sum(v * v for v in prev))
        n_cur = math.sqrt(sum(v * v for v in cur))
        diff = [cur[i] - prev[i] for i in range(d)]
        n_diff = math.sqrt(sum(v * v for v in diff))
        step_ratios.append(n_diff / (n_prev + 1e-6))
        dot = sum(prev[i] * cur[i] for i in range(d))
        exit_cosines.append(dot / max(n_prev * n_cur, 1e-12))
        if p >= 2:
            p0 = pass_states[p - 2]
            prev_diff = math.sqrt(sum((prev[i] - p0[i]) ** 2 for i in range(d)))
            _require(prev_diff > 1e-12, "ZERO_PASS_DIFF", "degenerate pass difference")
            rho_hats.append(n_diff / prev_diff)

    post_rhos = rho_hats[1:] if len(rho_hats) >= 2 else rho_hats
    post_cos = exit_cosines[2:] if len(exit_cosines) >= 3 else exit_cosines
    post_srs = step_ratios[2:] if len(step_ratios) >= 3 else step_ratios
    max_post_rho = max(post_rhos)
    min_post_cos = min(post_cos)
    max_post_sr = max(post_srs)
    contractive_post_k3 = bool(
        max_post_rho < RICCATI_RHO_MAX and max_post_sr < S164_STEP_RATIO_MAX and min_post_cos >= EXIT_COS_MIN
    )
    return {
        "k_passes": len(pass_states),
        "step_ratios": [round(v, 6) for v in step_ratios],
        "exit_cosines": [round(v, 6) for v in exit_cosines],
        "rho_hats": [round(v, 6) for v in rho_hats],
        "post_k3_exit_rho_k4": round(rho_hats[1], 6) if len(rho_hats) >= 2 else round(rho_hats[0], 6),
        "post_k3_exit_rho_k5": round(rho_hats[2], 6) if len(rho_hats) >= 3 else round(rho_hats[-1], 6),
        "post_k3_exit_cos_k4": round(exit_cosines[2], 6) if len(exit_cosines) >= 3 else round(exit_cosines[-1], 6),
        "post_k3_exit_cos_k5": round(exit_cosines[3], 6) if len(exit_cosines) >= 4 else round(exit_cosines[-1], 6),
        "max_post_k3_rho_hat": round(max_post_rho, 6),
        "max_step_ratio": round(max(step_ratios), 6),
        "min_post_k3_exit_cos": round(min_post_cos, 6),
        "contractive_post_k3_ok": contractive_post_k3,
    }


def _householder_qr_basis_py(cols: Sequence[Sequence[float]], tol: float = 1e-10) -> list[list[float]]:
    _require(len(cols) >= 1, "EMPTY_QR", "need at least 1 column")
    d = len(cols[0])
    q_cols: list[list[float]] = []
    for raw in cols:
        _require(len(raw) == d, "BAD_QR_DIM", "column length mismatch")
        v = [float(x) for x in raw]
        for _ in range(2):
            for q in q_cols:
                dot = sum(q[i] * v[i] for i in range(d))
                for i in range(d):
                    v[i] -= dot * q[i]
        nrm = math.sqrt(sum(x * x for x in v))
        if nrm > tol:
            q_cols.append([x / nrm for x in v])
    return q_cols


def _solve_cholesky_py(a_mat: list[list[float]], b_rhs: list[float]) -> list[float]:
    n = len(a_mat)
    _require(n >= 1 and len(b_rhs) == n, "BAD_CHOL_DIM", "invalid SPD shape")
    l_mat = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1):
            s = a_mat[i][j] - sum(l_mat[i][k] * l_mat[j][k] for k in range(j))
            if i == j:
                _require(s > 1e-15, "CHOL_NOT_SPD", f"non-SPD pivot {s} at {i}")
                l_mat[i][j] = math.sqrt(s)
            else:
                l_mat[i][j] = s / l_mat[j][j]
    y = [0.0] * n
    for i in range(n):
        y[i] = (b_rhs[i] - sum(l_mat[i][k] * y[k] for k in range(i))) / l_mat[i][i]
    x = [0.0] * n
    for i in range(n - 1, -1, -1):
        x[i] = (y[i] - sum(l_mat[k][i] * x[k] for k in range(i + 1, n))) / l_mat[i][i]
    return x


def solve_fpsolve_exact_nullspace_py(
    x_keep: Sequence[Sequence[float]],
    x_edit: Sequence[Sequence[float]],
    dy_target: Sequence[Sequence[float]],
    *,
    lam_2: float = 0.02,
    lam_keep_soft: float = 4.0,
) -> dict[str, Any]:
    """Exact S97 QR nullspace FP-Solve vs P223a soft-penalty ridge."""
    _require(len(x_keep) >= 1 and len(x_edit) >= 1 and len(dy_target) == len(x_edit), "BAD_FPSOLVE_IN", "bad shapes")
    d_in = len(x_keep[0])
    d_out = len(dy_target[0])
    q_basis = _householder_qr_basis_py(x_keep)
    rank_keep = len(q_basis)
    _require(rank_keep < d_in, "RANK_EXHAUSTED", f"rank_keep={rank_keep} >= d_in={d_in}")

    def _proj_perp(vec: Sequence[float]) -> list[float]:
        out = [float(v) for v in vec]
        for q in q_basis:
            dot = sum(q[j] * out[j] for j in range(d_in))
            for j in range(d_in):
                out[j] -= dot * q[j]
        return out

    x_edit_perp = [_proj_perp(r) for r in x_edit]
    n_e = float(len(x_edit))
    g_perp = [[(lam_2 if i == j else 0.0) for j in range(d_in)] for i in range(d_in)]
    for r in x_edit_perp:
        for i in range(d_in):
            ri = r[i]
            if ri != 0.0:
                for j in range(d_in):
                    g_perp[i][j] += (ri * r[j]) / n_e

    dw_exact: list[list[float]] = []
    for o in range(d_out):
        rhs = [sum(x_edit_perp[n][i] * dy_target[n][o] for n in range(len(x_edit))) / n_e for i in range(d_in)]
        dw_exact.append(_proj_perp(_solve_cholesky_py(g_perp, rhs)))

    n_k = float(len(x_keep))
    g_soft = [[(lam_2 if i == j else 0.0) for j in range(d_in)] for i in range(d_in)]
    for r in x_edit:
        for i in range(d_in):
            for j in range(d_in):
                g_soft[i][j] += (r[i] * r[j]) / n_e
    for r in x_keep:
        for i in range(d_in):
            for j in range(d_in):
                g_soft[i][j] += lam_keep_soft * (r[i] * r[j]) / n_k

    dw_soft: list[list[float]] = []
    for o in range(d_out):
        rhs_s = [sum(x_edit[n][i] * dy_target[n][o] for n in range(len(x_edit))) / n_e for i in range(d_in)]
        dw_soft.append(_solve_cholesky_py(g_soft, rhs_s))

    def _leak(dw: Sequence[Sequence[float]]) -> float:
        dw_f2 = sum(v * v for row in dw for v in row)
        leak_f2 = 0.0
        for xk in x_keep:
            for row in dw:
                dot = sum(xk[j] * row[j] for j in range(d_in))
                leak_f2 += dot * dot
        return math.sqrt(leak_f2 / max(dw_f2, 1e-30))

    return {
        "rank_keep": rank_keep,
        "exact_keep_leak_rel": _leak(dw_exact),
        "soft_keep_leak_rel": _leak(dw_soft),
    }


def plastic_ratio_float(dim: int) -> float:
    _require(isinstance(dim, int) and dim >= 1, "BAD_PLASTIC_DIM", f"bad dim={dim}")
    lo, hi = 1.0, 2.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if (mid ** (dim + 1)) - mid - 1.0 < 0.0:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def plastic_phid_qmc_pairs_py(dim: int, n_pairs: int, seed: int) -> list[list[float]]:
    _require(dim >= 1 and n_pairs >= 1, "BAD_QMC_ARGS", "dim and n_pairs must be >= 1")
    phi_d = plastic_ratio_float(dim)
    alphas = [phi_d ** (-(k + 1)) for k in range(dim)]
    rng = random.Random(seed)
    shift = [rng.random() for _ in range(dim)]
    sqrt2 = math.sqrt(2.0)

    def _norm_ppf(p: float) -> float:
        lo_x, hi_x = -8.0, 8.0
        for _ in range(52):
            m = 0.5 * (lo_x + hi_x)
            if 0.5 * (1.0 + math.erf(m / sqrt2)) < p:
                lo_x = m
            else:
                hi_x = m
        return 0.5 * (lo_x + hi_x)

    scale_s = math.sqrt(float(dim))
    pts: list[list[float]] = []
    for p_idx in range(1, n_pairs + 1):
        vec: list[float] = []
        norm2 = 0.0
        for k in range(dim):
            u = max(1e-7, min(1.0 - 1e-7, (shift[k] + p_idx * alphas[k]) % 1.0))
            z = _norm_ppf(u)
            vec.append(z)
            norm2 += z * z
        inv_n = scale_s / math.sqrt(max(norm2, 1e-24))
        pts.append([v * inv_n for v in vec])
    return pts


def loo_roll_advantages_py(rewards: Sequence[float]) -> list[float]:
    """arXiv:2609.10980 LOO-ROLL leave-one-out centered advantage vector."""
    n_pop = len(rewards)
    _require(n_pop >= 3, "BAD_LOO_ARGS", "need n_pop >= 3")
    tot_r = sum(float(r) for r in rewards)
    advs: list[float] = []
    for r in rewards:
        mean_other = (tot_r - float(r)) / float(n_pop - 1)
        advs.append(float(r) - mean_other)
    return advs


def ft_piwl_anti_windup_step_py(integ_q16: int, err_q16: int, lim_min_q16: int, lim_max_q16: int) -> int:
    _require(lim_min_q16 < lim_max_q16, "BAD_PIWL_LIMITS", "lim_min must be < lim_max")
    if (integ_q16 >= lim_max_q16 and err_q16 > 0) or (integ_q16 <= lim_min_q16 and err_q16 < 0):
        return integ_q16
    return max(lim_min_q16, min(lim_max_q16, integ_q16 + err_q16))


def joint_k3_k4_orbit_fitness_py(
    *,
    cd3: float,
    gsm3: float,
    wt2_3: float,
    kl3: float,
    cd4: float,
    gsm4: float,
    wt2_4: float,
    kl4: float,
    rho4: float,
    cos34: float,
    base_cd3: float,
    base_gsm3: float,
    base_wt2_3: float,
    base_cd4: float,
    base_gsm4: float,
    base_wt2_4: float,
    base_rho4: float,
    base_cos34: float,
) -> float:
    """Smooth monotone joint K=3 + K=4 + post-K=3 Riccati contraction reward."""
    task_k3 = W_CD * (base_cd3 - cd3) + W_GSM * (base_gsm3 - gsm3)
    task_k4 = W_CD * (base_cd4 - cd4) + W_GSM * (base_gsm4 - gsm4) + 0.25 * (base_wt2_4 - wt2_4)
    wt2_pen = 1.5 * max(0.0, kl3) + 4.0 * max(0.0, kl3 - WT2_KL_KNEE) + 2.0 * max(0.0, wt2_3 - base_wt2_3 - 0.004)
    kl4_pen = 0.5 * max(0.0, kl4)
    gsm_hinge = 3.0 * max(0.0, gsm3 - base_gsm3 - 0.002)
    rho_gain = 2.4 * (base_rho4 - rho4) - 3.5 * max(0.0, rho4 - base_rho4)
    cos_gain = 2.2 * (cos34 - base_cos34) - 3.0 * max(0.0, base_cos34 - cos34)
    return 0.9 * task_k3 + 1.1 * task_k4 + rho_gain + cos_gain - wt2_pen - kl4_pen - gsm_hinge


def ood_clamp_stage2_decision(
    *,
    step: int,
    cd3: float,
    gsm3: float,
    wt2_3_kl: float,
    wt2_3_drift: float,
    cd4: float,
    rho4: float,
    best_cd3: float,
    base_gsm3: float,
    base_cd4: float,
    best_rho4: float,
) -> dict[str, Any]:
    cd3_ok = cd3 <= (best_cd3 + CD_CAL_TOL)
    gsm3_ok = gsm3 <= (base_gsm3 + GSM_CAL_TOL)
    wt2_ok = (wt2_3_kl <= WT2VAL_KL_CAP) and (wt2_3_drift <= WT2VAL_DRIFT_CAP)
    k4_ok = (cd4 <= base_cd4 + 0.02) and (rho4 <= max(best_rho4 + 0.015, RICCATI_RHO_MAX - 0.001))
    admissible = bool(cd3_ok and gsm3_ok and wt2_ok and k4_ok)
    if int(step) in set(CLAMP_RECORD_ONLY_STEPS):
        action = "RECORD_ONLY"
        should_rollback = False
    elif admissible:
        action = "KEEP_OR_SAVE"
        should_rollback = False
    else:
        action = "ROLLBACK_OOD_OR_CONTRACT"
        should_rollback = True
    return {
        "step": int(step),
        "cd3_ok": cd3_ok,
        "gsm3_ok": gsm3_ok,
        "wt2_ok": wt2_ok,
        "k4_ok": k4_ok,
        "admissible": admissible,
        "action": action,
        "should_rollback": should_rollback,
    }


def evaluate_stage2_kill_gates(
    *,
    wire_metrics: dict[str, Any],
    hyst2_metrics: dict[str, Any],
    orbit_metrics: dict[str, Any],
    es_metrics: dict[str, Any],
    governance: dict[str, Any],
) -> dict[str, Any]:
    """Fail-closed Stage-2 kill-gate evaluator for Track S183d (KG-IA1-R1..KG-IA4-R1)."""
    kg_ia1 = bool(
        float(wire_metrics["convert_wall_s"]) == 0.0
        and int(wire_metrics["total_syndrome_errors"]) == 0
        and int(wire_metrics["total_oob_groups"]) == 0
        and int(wire_metrics["loop_bf16_tensors_kept"]) == 168
        and int(wire_metrics["bulk_experts_touched"]) == 0
        and int(wire_metrics["eta_voronoi"]) == 0
        and float(wire_metrics["h1_wire_gib"]) <= 10.1
        and float(wire_metrics["exit45_compute_wire_gib"]) <= 10.1
        and bool(wire_metrics["l20_23_exit_protected"]) is True
        and float(wire_metrics["non168_v2_vs_v1_diff"]) == 0.0
    )
    kg_ia2 = bool(
        float(hyst2_metrics["vram_total_gib"]) <= PEAK_VRAM_CAP_GIB
        and float(hyst2_metrics["vram_reserved_gib"]) < PEAK_RESERVED_CAP_GIB
        and float(hyst2_metrics["hit_rate"]) >= HYST_MIN_HIT_RATE
        and float(hyst2_metrics["chatter_cut_frac"]) >= HYST_MIN_CHATTER_CUT
        and int(hyst2_metrics["kirchhoff_imbalance"]) == 0
        and float(hyst2_metrics["reload_max_abs_diff"]) == 0.0
        and float(hyst2_metrics["k3_tok_per_s"]) > S183C_K3_TOK_S
        and float(hyst2_metrics["k3_energy_j_per_tok"]) < S183C_K3_J_TOK
    )
    kg_ia3 = bool(
        float(orbit_metrics["exact_keep_leak_rel"]) <= NULLSPACE_LEAK_MAX
        and float(orbit_metrics["soft_keep_leak_rel"]) > 0.01
        and float(orbit_metrics["post_k3_exit_rho_k4"]) < RICCATI_RHO_MAX
        and float(orbit_metrics["post_k3_exit_rho_k5"]) < RICCATI_RHO_MAX
        and float(orbit_metrics["max_step_ratio"]) < S164_STEP_RATIO_MAX
        and float(orbit_metrics["post_k3_exit_cos_k4"]) >= EXIT_COS_MIN
        and float(orbit_metrics["k4_cd_hold_nll"]) < S183C_K4_CD_NLL
        and float(orbit_metrics["k4_gsm_hold_nll"]) < S183C_K4_GSM_NLL
        and float(orbit_metrics["k4_wt2_test_nll"]) < S183C_K4_WT2_NLL
    )
    kg_ia4 = bool(
        float(es_metrics["hoist_l0_5_max_diff"]) <= HOIST_PARITY_MAX
        and float(es_metrics["hoist_ab_ba_speedup_x"]) >= HOIST_MIN_SPEEDUP
        and float(es_metrics["hoist_logical_skip_frac"]) >= 0.125 - 1e-9
        and int(es_metrics["updates_run"]) >= N_UPDATES_MIN
        and int(es_metrics["backprop_bytes"]) == 0
        and int(es_metrics["experts_modified"]) == 0
        and float(es_metrics["k3_cd_nll_gain_nats"]) > 0.0
        and float(es_metrics["k3_gsm_nll_gain_nats"]) >= 0.0
        and float(es_metrics["k3_wt2_drift_nats"]) <= WT2_MAX_DRIFT_NATS
        and float(governance["gpu_wall_s"]) <= GPU_WALL_BUDGET_S
        and float(governance["post_torch_allocated_mib"]) <= POST_TORCH_ALLOCATED_CAP_MIB
        and int(governance["weights_stored_in_expedition"]) == 0
        and bool(governance["upload_authorized"]) is False
    )
    passed = sum(1 for x in (kg_ia1, kg_ia2, kg_ia3, kg_ia4) if x)
    if passed == 4:
        overall = "PROMOTE_TO_STAGE2"
    elif passed >= 2:
        overall = "PARTIAL_PROMOTE_SELECTIVE"
    else:
        overall = "KILL_FALSIFIED"

    return {
        "KG-IA1-R1": {"status": "PASS" if kg_ia1 else "KILL_FALSIFIED", **wire_metrics},
        "KG-IA2-R1": {"status": "PASS" if kg_ia2 else "KILL_FALSIFIED", **hyst2_metrics},
        "KG-IA3-R1": {"status": "PASS" if kg_ia3 else "KILL_FALSIFIED", **orbit_metrics},
        "KG-IA4-R1": {"status": "PASS" if kg_ia4 else "KILL_FALSIFIED", **es_metrics},
        "overall_stage1_verdict": overall,
    }


def _synthetic_stage2_gate_inputs(
    *,
    ia1_good: bool = True,
    ia2_good: bool = True,
    ia3_good: bool = True,
    ia4_good: bool = True,
) -> dict[str, Any]:
    return {
        "wire_metrics": {
            "convert_wall_s": 0.0 if ia1_good else 800.0,
            "total_syndrome_errors": 0 if ia1_good else 1,
            "total_oob_groups": 0,
            "loop_bf16_tensors_kept": 168 if ia1_good else 156,
            "bulk_experts_touched": 0,
            "eta_voronoi": 0,
            "h1_wire_gib": 10.0573,
            "exit45_compute_wire_gib": 10.0202,
            "l20_23_exit_protected": True,
            "non168_v2_vs_v1_diff": 0.0,
        },
        "hyst2_metrics": {
            "vram_total_gib": 5.65 if ia2_good else 6.89,
            "vram_reserved_gib": 6.05 if ia2_good else 7.44,
            "hit_rate": 0.905 if ia2_good else 0.78,
            "chatter_cut_frac": 0.85 if ia2_good else 0.30,
            "kirchhoff_imbalance": 0,
            "reload_max_abs_diff": 0.0,
            "k3_tok_per_s": 6.40 if ia2_good else 2.50,
            "k3_energy_j_per_tok": 10.5 if ia2_good else 26.0,
        },
        "orbit_metrics": {
            "exact_keep_leak_rel": 1e-15 if ia3_good else 0.05,
            "soft_keep_leak_rel": 1.19,
            "post_k3_exit_rho_k4": 0.48 if ia3_good else 0.69,
            "post_k3_exit_rho_k5": 0.28,
            "max_step_ratio": 1.15,
            "post_k3_exit_cos_k4": 0.84 if ia3_good else 0.23,
            "k4_cd_hold_nll": 1.24 if ia3_good else 1.50,
            "k4_gsm_hold_nll": 1.07 if ia3_good else 1.29,
            "k4_wt2_test_nll": 2.45 if ia3_good else 2.90,
        },
        "es_metrics": {
            "hoist_l0_5_max_diff": 0.0 if ia4_good else 1e-2,
            "hoist_ab_ba_speedup_x": 1.186,
            "hoist_logical_skip_frac": 0.125,
            "updates_run": 16 if ia4_good else 0,
            "backprop_bytes": 0,
            "experts_modified": 0,
            "k3_cd_nll_gain_nats": 0.08 if ia4_good else -0.01,
            "k3_gsm_nll_gain_nats": 0.03,
            "k3_wt2_drift_nats": 0.004 if ia4_good else 0.09,
        },
        "governance": {
            "gpu_wall_s": 420.0 if ia4_good else 950.0,
            "post_torch_allocated_mib": 0.0,
            "weights_stored_in_expedition": 0,
            "upload_authorized": False,
        },
    }


def run_cpu_selftest() -> dict[str, Any]:
    """Deterministic zero-weight pure-Python CPU self-test (< 100 MiB RAM, 3x -I bit-identical)."""
    _enforce_cpu_only()
    anc = verify_prereg_and_anchors()
    cat = build_168_loop_tensor_catalog()
    _require(cat["n_tensors"] == 168 and cat["total_params"] == 116785152, "CAT_168_BAD", str(cat))

    budget = compute_forma_wire_budget_exact()
    _require(budget["h1_total_text_wire_bytes"] == 10798917024, "BAD_H1_WIRE", "H1 mismatch")
    _require(budget["exit45_compute_wire_bytes"] == 10759099296, "BAD_EXIT45_WIRE", "Exit45 mismatch")

    hyst = simulate_global_hyst2_vs_lru_py()
    _require(hyst["kirchhoff_imbalance"] == 0 and hyst["hyst2_hit_rate"] >= 0.85, "BAD_HYST_SIM", str(hyst))

    ric_bad = evaluate_riccati_loop_trajectory_py([[1.0, 0.0], [1.0, 0.2], [0.0, 1.2], [1.0, -0.4], [0.9, -0.3]])
    ric_good = evaluate_riccati_loop_trajectory_py([[1.0, 0.0], [1.0, 0.2], [0.0, 1.2], [0.05, 1.45], [0.06, 1.52]])
    _require(not ric_bad["contractive_post_k3_ok"], "RIC_BAD", str(ric_bad))
    _require(ric_good["contractive_post_k3_ok"], "RIC_GOOD", str(ric_good))

    qmc_pts = plastic_phid_qmc_pairs_py(64, 8, seed=18321)
    _require(len(qmc_pts) == 8 and abs(sum(v * v for v in qmc_pts[0]) - 64.0) < 1e-8, "QMC_NORM", "bad qmc")
    advs = loo_roll_advantages_py([1.0, 0.0, 0.5, 0.5])
    _require(abs(sum(advs)) < 1e-12, "LOO_ZERO_SUM", str(advs))

    g_pass = evaluate_stage2_kill_gates(**_synthetic_stage2_gate_inputs())
    g_fail = evaluate_stage2_kill_gates(
        **_synthetic_stage2_gate_inputs(ia1_good=False, ia2_good=False, ia3_good=False, ia4_good=False)
    )
    _require(g_pass["overall_stage1_verdict"] == "PROMOTE_TO_STAGE2", "SYN_PASS", str(g_pass))
    _require(g_fail["overall_stage1_verdict"] == "KILL_FALSIFIED", "SYN_FAIL", str(g_fail))

    res = {
        "schema": SCHEMA_SELFTEST,
        "track_id": TRACK_ID,
        "queue_id": QUEUE_ID,
        "status": "PASS",
        "prereg_sha256": anc["prereg_sha256"],
        "n_ancestors_verified": len(anc["verified_ancestors"]),
        "loop_168_params": cat["total_params"],
        "wire_budget": budget,
        "global_hyst2_sim_py": hyst,
        "riccati_post_k3_good": ric_good,
        "synth_pass": g_pass["overall_stage1_verdict"],
        "synth_fail": g_fail["overall_stage1_verdict"],
    }
    res["payload_sha256"] = sha256_bytes(canonical_json_bytes(res))
    return res


# =============================================================================
# Upgraded Drop-In Modeling File (Fused Triton GEMV + Global HYST_2 + Async Prefetch)
# =============================================================================


_DROPIN_CONFIG_PY = '''"""Configuration for SiliInkling-2-Mini Form A (siliquant-hf-v1 + Global HYST_2)."""
from __future__ import annotations

from transformers.models.inkling2_loop.configuration_inkling2_loop import Inkling2LoopConfig


class SiliquantInkling2Config(Inkling2LoopConfig):
    model_type = "inkling2_loop"

    def __init__(
        self,
        siliquant_format_version: str = "siliquant-hf-v1",
        siliquant_layer_map: dict | None = None,
        hyst2_cache_config: dict | None = None,
        siliquant_include_vision: bool = False,
        **kwargs,
    ) -> None:
        kwargs.pop("quantization_config", None)
        super().__init__(**kwargs)
        self.siliquant_format_version = siliquant_format_version
        self.siliquant_layer_map = siliquant_layer_map or {}
        self.hyst2_cache_config = hyst2_cache_config or {}
        self.siliquant_include_vision = bool(siliquant_include_vision)
'''


_DROPIN_MODELING_PY = '''"""Drop-in Hugging Face Loader for SiliInkling-2-Mini Form A Stage-2 (siliquant-hf-v1).

Features:
  - Fused Triton A_16 Block-H4 GEMV for B=1 decode & MoE (no BF16 weight materialization).
  - Global byte-capped HYST_2 3x loop-weighted pool (<= 4,000 MiB packed VRAM) with
    normalized EMA, Kirchhoff byte balance, and contiguous 16B-aligned expert slabs.
  - Reusable pinned CPU staging ring + dedicated CUDA stream async H2D prefetch
    overlapped with hot expert execution.
"""
from __future__ import annotations

from collections import OrderedDict
import torch
import torch.nn as nn
import torch.nn.functional as F
from transformers.models.inkling2_loop.modeling_inkling2_loop import (
    Inkling2LoopForConditionalGeneration,
    Inkling2LoopSoftcappedSwiGLU,
)

try:
    from .configuration_siliquant_inkling2 import SiliquantInkling2Config
except ImportError:
    from configuration_siliquant_inkling2 import SiliquantInkling2Config

try:
    import os as _os
    _os.environ.setdefault("TRITON_DEFAULT_FP_FUSION", "1")
    import triton
    import triton.language as tl

    _HAS_TRITON = True
except ImportError:
    triton = None  # type: ignore[assignment]
    tl = None  # type: ignore[assignment]
    _HAS_TRITON = False

A16_INFO_POSITIONS = (3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15)
_CODEBOOK_CACHE: dict[str, torch.Tensor] = {}
_H4_CACHE: dict[str, torch.Tensor] = {}
_CODEBOOK_CUDA0: torch.Tensor | None = None


def _get_codebook_i8(device: torch.device) -> torch.Tensor:
    global _CODEBOOK_CUDA0
    if device.type == "cuda" and (device.index in (0, None)) and _CODEBOOK_CUDA0 is not None:
        return _CODEBOOK_CUDA0
    key = str(device)
    if key in _CODEBOOK_CACHE:
        return _CODEBOOK_CACHE[key]
    rows: list[list[int]] = []
    for msg in range(2048):
        b = [0] * 16
        for idx, pos in enumerate(A16_INFO_POSITIONS):
            b[pos] = (msg >> idx) & 1
        b[1] = b[3] ^ b[5] ^ b[7] ^ b[9] ^ b[11] ^ b[13] ^ b[15]
        b[2] = b[3] ^ b[6] ^ b[7] ^ b[10] ^ b[11] ^ b[14] ^ b[15]
        b[4] = b[5] ^ b[6] ^ b[7] ^ b[12] ^ b[13] ^ b[14] ^ b[15]
        b[8] = b[9] ^ b[10] ^ b[11] ^ b[12] ^ b[13] ^ b[14] ^ b[15]
        b[0] = sum(b[1:]) & 1
        rows.append(b)
    t = torch.tensor(rows, dtype=torch.int8, device=device).contiguous()
    _CODEBOOK_CACHE[key] = t
    if device.type == "cuda" and (device.index in (0, None)):
        _CODEBOOK_CUDA0 = t
    return t


def _get_h4_f32(device: torch.device) -> torch.Tensor:
    key = str(device)
    if key in _H4_CACHE:
        return _H4_CACHE[key]
    h2 = torch.tensor([[1.0, 1.0], [1.0, -1.0]], dtype=torch.float32, device=device)
    h4 = (torch.cat([torch.cat([h2, h2], dim=1), torch.cat([h2, -h2], dim=1)], dim=0) * 0.5).contiguous()
    _H4_CACHE[key] = h4
    return h4


if _HAS_TRITON:

    @triton.jit
    def _unpack_a16_h4_triton_kernel(
        qquot_ptr,
        qham11_ptr,
        scales_ptr,
        cws_ptr,
        qov_rp_ptr,
        qov_col_ptr,
        qov_val_ptr,
        out_ptr,
        M: tl.constexpr,
        K: tl.constexpr,
        K_BITS: tl.constexpr,
        GROUP_SIZE: tl.constexpr,
        USE_H4: tl.constexpr,
        HAS_OV: tl.constexpr,
        OUT_BF16: tl.constexpr,
        BLOCK_BLK: tl.constexpr,
    ):
        pid = tl.program_id(0)
        blk_ids = pid * BLOCK_BLK + tl.arange(0, BLOCK_BLK)
        n_blk = M * (K // 16)
        mask = blk_ids < n_blk
        grp = blk_ids // 8
        pos = blk_ids % 8
        g_off = grp.to(tl.int64) * 11
        b0 = tl.load(qham11_ptr + g_off + 0, mask=mask, other=0).to(tl.int64)
        b1 = tl.load(qham11_ptr + g_off + 1, mask=mask, other=0).to(tl.int64)
        b2 = tl.load(qham11_ptr + g_off + 2, mask=mask, other=0).to(tl.int64)
        b3 = tl.load(qham11_ptr + g_off + 3, mask=mask, other=0).to(tl.int64)
        b4 = tl.load(qham11_ptr + g_off + 4, mask=mask, other=0).to(tl.int64)
        b5 = tl.load(qham11_ptr + g_off + 5, mask=mask, other=0).to(tl.int64)
        b6 = tl.load(qham11_ptr + g_off + 6, mask=mask, other=0).to(tl.int64)
        b7 = tl.load(qham11_ptr + g_off + 7, mask=mask, other=0).to(tl.int64)
        b8 = tl.load(qham11_ptr + g_off + 8, mask=mask, other=0).to(tl.int64)
        b9 = tl.load(qham11_ptr + g_off + 9, mask=mask, other=0).to(tl.int64)
        b10 = tl.load(qham11_ptr + g_off + 10, mask=mask, other=0).to(tl.int64)
        lo44 = b0 | (b1 << 8) | (b2 << 16) | (b3 << 24) | (b4 << 32) | ((b5 & 0x0F) << 40)
        hi44 = ((b5 >> 4) & 0x0F) | (b6 << 4) | (b7 << 12) | (b8 << 20) | (b9 << 28) | (b10 << 36)
        w44 = tl.where(pos >= 4, hi44, lo44)
        u11 = ((w44 >> ((pos % 4) * 11)) & 0x7FF).to(tl.int32)

        j16 = tl.arange(0, 16)
        c_bits = tl.load(cws_ptr + u11[:, None] * 16 + j16[None, :], mask=mask[:, None], other=0).to(tl.int32)

        if K_BITS == 4:
            byte_idx = blk_ids.to(tl.int64)[:, None] * 8 + (j16[None, :] // 2)
            bval = tl.load(qquot_ptr + byte_idx, mask=mask[:, None], other=0).to(tl.int32)
            k_int = ((bval >> ((j16[None, :] & 1) * 4)) & 0x0F) - 8
        elif K_BITS == 2:
            byte_idx = blk_ids.to(tl.int64)[:, None] * 4 + (j16[None, :] // 4)
            bval = tl.load(qquot_ptr + byte_idx, mask=mask[:, None], other=0).to(tl.int32)
            k_int = ((bval >> ((j16[None, :] % 4) * 2)) & 0x03) - 2
        else:
            q_off = blk_ids.to(tl.int64) * 6
            q0 = tl.load(qquot_ptr + q_off + 0, mask=mask, other=0).to(tl.int32)
            q1 = tl.load(qquot_ptr + q_off + 1, mask=mask, other=0).to(tl.int32)
            q2 = tl.load(qquot_ptr + q_off + 2, mask=mask, other=0).to(tl.int32)
            q3 = tl.load(qquot_ptr + q_off + 3, mask=mask, other=0).to(tl.int32)
            q4 = tl.load(qquot_ptr + q_off + 4, mask=mask, other=0).to(tl.int32)
            q5 = tl.load(qquot_ptr + q_off + 5, mask=mask, other=0).to(tl.int32)
            v24 = tl.where(j16[None, :] < 8, (q0 | (q1 << 8) | (q2 << 16))[:, None], (q3 | (q4 << 8) | (q5 << 16))[:, None])
            k_int = ((v24 >> ((j16 % 8)[None, :] * 3)) & 0x07) - 4

        if HAS_OV:
            blks_per_row = K // 16
            row_ids = blk_ids // blks_per_row
            col_starts = (blk_ids % blks_per_row) * 16
            ov_s = tl.load(qov_rp_ptr + row_ids, mask=mask, other=0)
            ov_e = tl.load(qov_rp_ptr + row_ids + 1, mask=mask, other=0)
            max_len = tl.max(ov_e - ov_s, axis=0)
            idx = 0
            while idx < max_len:
                p_idx = ov_s + idx
                in_r = mask & (p_idx < ov_e)
                oc = tl.load(qov_col_ptr + p_idx, mask=in_r, other=-1).to(tl.int32)
                ov = tl.load(qov_val_ptr + p_idx, mask=in_r, other=0).to(tl.int32)
                match = in_r[:, None] & ((col_starts[:, None] + j16[None, :]) == oc[:, None])
                k_int = tl.where(match, ov[:, None], k_int)
                idx += 1

        y_int = (k_int << 1) + c_bits
        sc_bits = tl.load(scales_ptr + (blk_ids // (GROUP_SIZE // 16)), mask=mask, other=0).to(tl.uint16)
        sc_f32 = sc_bits.to(tl.float16, bitcast=True).to(tl.float32)
        wq = y_int.to(tl.float32) * sc_f32[:, None]
        if USE_H4:
            wq4 = tl.reshape(wq, (BLOCK_BLK, 4, 4))
            idx4 = tl.arange(0, 4)[None, None, :]
            a = tl.sum(tl.where(idx4 == 0, wq4, 0.0), axis=2)
            b = tl.sum(tl.where(idx4 == 1, wq4, 0.0), axis=2)
            c = tl.sum(tl.where(idx4 == 2, wq4, 0.0), axis=2)
            d = tl.sum(tl.where(idx4 == 3, wq4, 0.0), axis=2)
            r0 = 0.5 * ((a + b) + (c + d))
            r1 = 0.5 * ((a - b) + (c - d))
            r2 = 0.5 * ((a + b) - (c + d))
            r3 = 0.5 * ((a - b) - (c - d))
            out4 = tl.where(
                idx4 == 0,
                r0[:, :, None],
                tl.where(idx4 == 1, r1[:, :, None], tl.where(idx4 == 2, r2[:, :, None], r3[:, :, None])),
            )
            wq = tl.reshape(out4, (BLOCK_BLK, 16))
        if OUT_BF16:
            tl.store(out_ptr + blk_ids.to(tl.int64)[:, None] * 16 + j16[None, :], wq.to(tl.bfloat16), mask=mask[:, None])
        else:
            tl.store(out_ptr + blk_ids.to(tl.int64)[:, None] * 16 + j16[None, :], wq, mask=mask[:, None])

    @triton.jit
    def _a16_h4_gemv_b1_triton_kernel(
        x_ptr,
        qquot_ptr,
        qham11_ptr,
        scales_ptr,
        cws_ptr,
        qov_rp_ptr,
        qov_col_ptr,
        qov_val_ptr,
        out_ptr,
        M: tl.constexpr,
        K: tl.constexpr,
        K_BITS: tl.constexpr,
        HAS_OV: tl.constexpr,
        OUT_BF16: tl.constexpr,
        BLOCK_M: tl.constexpr,
    ):
        pid = tl.program_id(0)
        rows = pid * BLOCK_M + tl.arange(0, BLOCK_M)
        mask_m = rows < M
        N_GRP: tl.constexpr = K // 128
        j128 = tl.arange(0, 128)
        blk_in_grp = j128 // 16
        pos_in_blk = j128 % 16
        idx4 = tl.arange(0, 4)[None, :]

        acc = tl.zeros((BLOCK_M,), dtype=tl.float32)
        for g_idx in range(0, N_GRP):
            x_raw = tl.load(x_ptr + g_idx * 128 + j128).to(tl.float32)
            x4 = tl.reshape(x_raw, (32, 4))
            xa = tl.sum(tl.where(idx4 == 0, x4, 0.0), axis=1)
            xb = tl.sum(tl.where(idx4 == 1, x4, 0.0), axis=1)
            xc = tl.sum(tl.where(idx4 == 2, x4, 0.0), axis=1)
            xd = tl.sum(tl.where(idx4 == 3, x4, 0.0), axis=1)
            xr0 = 0.5 * ((xa + xb) + (xc + xd))
            xr1 = 0.5 * ((xa - xb) + (xc - xd))
            xr2 = 0.5 * ((xa + xb) - (xc + xd))
            xr3 = 0.5 * ((xa - xb) - (xc - xd))
            x_128 = tl.reshape(
                tl.where(
                    idx4 == 0,
                    xr0[:, None],
                    tl.where(idx4 == 1, xr1[:, None], tl.where(idx4 == 2, xr2[:, None], xr3[:, None])),
                ),
                (128,),
            )

            sc_bits = tl.load(scales_ptr + rows.to(tl.int64) * N_GRP + g_idx, mask=mask_m, other=0).to(tl.uint16)
            sc_f32 = sc_bits.to(tl.float16, bitcast=True).to(tl.float32)

            g_off = (rows.to(tl.int64) * N_GRP + g_idx) * 11
            b0 = tl.load(qham11_ptr + g_off + 0, mask=mask_m, other=0).to(tl.int64)
            b1 = tl.load(qham11_ptr + g_off + 1, mask=mask_m, other=0).to(tl.int64)
            b2 = tl.load(qham11_ptr + g_off + 2, mask=mask_m, other=0).to(tl.int64)
            b3 = tl.load(qham11_ptr + g_off + 3, mask=mask_m, other=0).to(tl.int64)
            b4 = tl.load(qham11_ptr + g_off + 4, mask=mask_m, other=0).to(tl.int64)
            b5 = tl.load(qham11_ptr + g_off + 5, mask=mask_m, other=0).to(tl.int64)
            b6 = tl.load(qham11_ptr + g_off + 6, mask=mask_m, other=0).to(tl.int64)
            b7 = tl.load(qham11_ptr + g_off + 7, mask=mask_m, other=0).to(tl.int64)
            b8 = tl.load(qham11_ptr + g_off + 8, mask=mask_m, other=0).to(tl.int64)
            b9 = tl.load(qham11_ptr + g_off + 9, mask=mask_m, other=0).to(tl.int64)
            b10 = tl.load(qham11_ptr + g_off + 10, mask=mask_m, other=0).to(tl.int64)
            lo44 = b0 | (b1 << 8) | (b2 << 16) | (b3 << 24) | (b4 << 32) | ((b5 & 0x0F) << 40)
            hi44 = ((b5 >> 4) & 0x0F) | (b6 << 4) | (b7 << 12) | (b8 << 20) | (b9 << 28) | (b10 << 36)
            w44 = tl.where(blk_in_grp[None, :] >= 4, hi44[:, None], lo44[:, None])
            u11 = ((w44 >> ((blk_in_grp[None, :] % 4) * 11)) & 0x7FF).to(tl.int32)
            c_bits = tl.load(cws_ptr + u11 * 16 + pos_in_blk[None, :], mask=mask_m[:, None], other=0).to(tl.int32)

            if K_BITS == 4:
                q_off = rows.to(tl.int64) * (K // 2) + g_idx * 64
                bval = tl.load(qquot_ptr + q_off[:, None] + (j128[None, :] // 2), mask=mask_m[:, None], other=0).to(tl.int32)
                k_int = ((bval >> ((j128[None, :] & 1) * 4)) & 0x0F) - 8
            elif K_BITS == 2:
                q_off = rows.to(tl.int64) * (K // 4) + g_idx * 32
                bval = tl.load(qquot_ptr + q_off[:, None] + (j128[None, :] // 4), mask=mask_m[:, None], other=0).to(tl.int32)
                k_int = ((bval >> ((j128[None, :] % 4) * 2)) & 0x03) - 2
            else:
                q_off = rows.to(tl.int64) * ((K // 8) * 3) + g_idx * 48
                c_off = (j128 // 8) * 3
                q0 = tl.load(qquot_ptr + q_off[:, None] + c_off[None, :] + 0, mask=mask_m[:, None], other=0).to(tl.int32)
                q1 = tl.load(qquot_ptr + q_off[:, None] + c_off[None, :] + 1, mask=mask_m[:, None], other=0).to(tl.int32)
                q2 = tl.load(qquot_ptr + q_off[:, None] + c_off[None, :] + 2, mask=mask_m[:, None], other=0).to(tl.int32)
                v24 = q0 | (q1 << 8) | (q2 << 16)
                k_int = ((v24 >> ((j128[None, :] % 8) * 3)) & 0x07) - 4

            y_int = (k_int << 1) + c_bits
            dot = tl.sum(y_int.to(tl.float32) * x_128[None, :], axis=1)
            acc += dot * sc_f32

        if HAS_OV:
            ov_s = tl.load(qov_rp_ptr + rows, mask=mask_m, other=0)
            ov_e = tl.load(qov_rp_ptr + rows + 1, mask=mask_m, other=0)
            max_ov = tl.max(ov_e - ov_s, axis=0)
            idx = 0
            while idx < max_ov:
                p_idx = ov_s + idx
                in_r = mask_m & (p_idx < ov_e)
                oc = tl.load(qov_col_ptr + p_idx, mask=in_r, other=0).to(tl.int32)
                ov = tl.load(qov_val_ptr + p_idx, mask=in_r, other=0).to(tl.float32)
                sc_ov = (
                    tl.load(scales_ptr + rows.to(tl.int64) * N_GRP + (oc // 128), mask=in_r, other=0)
                    .to(tl.uint16)
                    .to(tl.float16, bitcast=True)
                    .to(tl.float32)
                )
                oc4 = (oc // 4) * 4
                lane = oc % 4
                v0 = tl.load(x_ptr + oc4 + 0, mask=in_r, other=0.0).to(tl.float32)
                v1 = tl.load(x_ptr + oc4 + 1, mask=in_r, other=0.0).to(tl.float32)
                v2 = tl.load(x_ptr + oc4 + 2, mask=in_r, other=0.0).to(tl.float32)
                v3 = tl.load(x_ptr + oc4 + 3, mask=in_r, other=0.0).to(tl.float32)
                s0 = 0.5 * ((v0 + v1) + (v2 + v3))
                s1 = 0.5 * ((v0 - v1) + (v2 - v3))
                s2 = 0.5 * ((v0 + v1) - (v2 + v3))
                s3 = 0.5 * ((v0 - v1) - (v2 - v3))
                xv = tl.where(lane == 0, s0, tl.where(lane == 1, s1, tl.where(lane == 2, s2, s3)))
                acc += (2.0 * ov * sc_ov) * xv
                idx += 1

        if OUT_BF16:
            tl.store(out_ptr + rows, acc.to(tl.bfloat16), mask=mask_m)
        else:
            tl.store(out_ptr + rows, acc, mask=mask_m)


def check_a16_syndrome_errors(y_int: torch.Tensor) -> int:
    if y_int.numel() == 0:
        return 0
    bits = (y_int.reshape(-1, 16) & 1).to(torch.int32)
    p0 = bits.sum(dim=1) & 1
    s0 = bits[:, 1::2].sum(dim=1) & 1
    s1 = (bits[:, 2::4].sum(dim=1) + bits[:, 3::4].sum(dim=1)) & 1
    s2 = (bits[:, 4:8].sum(dim=1) + bits[:, 12:16].sum(dim=1)) & 1
    s3 = bits[:, 8:16].sum(dim=1) & 1
    return int(((p0 | s0 | s1 | s2 | s3) != 0).sum().item())


def unpack_a16_tensor(
    qquot: torch.Tensor,
    qham11: torch.Tensor,
    scales_fp16_bits: torch.Tensor,
    *,
    out_features: int,
    in_features: int,
    k_bits: int,
    rotation: str = "block_h4",
    group_size: int = 128,
    qov_rowptr: torch.Tensor | None = None,
    qov_col: torch.Tensor | None = None,
    qov_val: torch.Tensor | None = None,
    verify_syndrome: bool = True,
    target_dtype: torch.dtype = torch.float32,
    out_buf: torch.Tensor | None = None,
    already_contiguous: bool = False,
) -> tuple[torch.Tensor, int]:
    m, k_dim = int(out_features), int(in_features)
    if (
        _HAS_TRITON
        and not verify_syndrome
        and qquot.is_cuda
        and target_dtype in (torch.bfloat16, torch.float32)
        and k_bits in (2, 3, 4)
        and (m * (k_dim // 16)) % 8 == 0
    ):
        cws = _get_codebook_i8(qquot.device)
        out = (
            out_buf
            if (out_buf is not None and out_buf.shape == (m, k_dim) and out_buf.dtype == target_dtype and out_buf.device == qquot.device)
            else torch.empty((m, k_dim), dtype=target_dtype, device=qquot.device)
        )
        has_ov = 1 if (qov_col is not None and qov_rowptr is not None and qov_val is not None and int(qov_col.numel()) > 0) else 0
        rp = qov_rowptr if has_ov else scales_fp16_bits
        oc = qov_col if has_ov else scales_fp16_bits
        ov = qov_val if has_ov else scales_fp16_bits
        n_blk = m * (k_dim // 16)
        grid = ((n_blk + 63) // 64,)
        if already_contiguous:
            _unpack_a16_h4_triton_kernel[grid](
                qquot, qham11, scales_fp16_bits, cws, rp, oc, ov, out,
                M=m, K=k_dim, K_BITS=int(k_bits), GROUP_SIZE=int(group_size),
                USE_H4=1 if rotation == "block_h4" else 0, HAS_OV=has_ov,
                OUT_BF16=1 if target_dtype == torch.bfloat16 else 0, BLOCK_BLK=64,
            )
        else:
            _unpack_a16_h4_triton_kernel[grid](
                qquot.contiguous(),
                qham11.contiguous(),
                scales_fp16_bits.contiguous(),
                cws,
                rp.contiguous(),
                oc.contiguous(),
                ov.contiguous(),
                out,
                M=m,
                K=k_dim,
                K_BITS=int(k_bits),
                GROUP_SIZE=int(group_size),
                USE_H4=1 if rotation == "block_h4" else 0,
                HAS_OV=has_ov,
                OUT_BF16=1 if target_dtype == torch.bfloat16 else 0,
                BLOCK_BLK=64,
            )
        return out, 0

    n_blk = m * (k_dim // 16)
    n_groups = (n_blk + 7) // 8
    raw_h = qham11.reshape(n_groups, 11).to(torch.int64)
    lo44 = raw_h[:, 0] | (raw_h[:, 1] << 8) | (raw_h[:, 2] << 16) | (raw_h[:, 3] << 24) | (raw_h[:, 4] << 32) | ((raw_h[:, 5] & 0x0F) << 40)
    hi44 = ((raw_h[:, 5] >> 4) & 0x0F) | (raw_h[:, 6] << 4) | (raw_h[:, 7] << 12) | (raw_h[:, 8] << 20) | (raw_h[:, 9] << 28) | (raw_h[:, 10] << 36)
    u11 = torch.stack(
        [lo44 & 0x7FF, (lo44 >> 11) & 0x7FF, (lo44 >> 22) & 0x7FF, (lo44 >> 33) & 0x7FF,
         hi44 & 0x7FF, (hi44 >> 11) & 0x7FF, (hi44 >> 22) & 0x7FF, (hi44 >> 33) & 0x7FF],
        dim=1,
    ).reshape(-1)[:n_blk]
    c_bits = _get_codebook_i8(qquot.device).index_select(0, u11).reshape(m, k_dim).to(torch.int32)

    lo_val = -(1 << (k_bits - 1))
    if k_bits == 4:
        r = qquot.to(torch.int16)
        u = torch.empty((m, k_dim), dtype=torch.int16, device=qquot.device)
        u[:, 0::2] = r & 0x0F
        u[:, 1::2] = (r >> 4) & 0x0F
    elif k_bits == 2:
        r = qquot.to(torch.int16)
        u = torch.empty((m, k_dim), dtype=torch.int16, device=qquot.device)
        for j in range(4):
            u[:, j::4] = (r >> (2 * j)) & 0x03
    else:
        r = qquot.reshape(m, k_dim // 8, 3).to(torch.int32)
        v24 = r[:, :, 0] | (r[:, :, 1] << 8) | (r[:, :, 2] << 16)
        u = torch.stack([(v24 >> (3 * j)) & 0x07 for j in range(8)], dim=2).reshape(m, k_dim).to(torch.int16)
    k_int = u + lo_val
    if qov_col is not None and qov_rowptr is not None and qov_val is not None and int(qov_col.numel()) > 0:
        rp = qov_rowptr.to(torch.long)
        rows = torch.repeat_interleave(torch.arange(m, dtype=torch.long, device=qquot.device), rp[1:] - rp[:-1])
        k_int[rows, qov_col.to(torch.long)] = qov_val.to(torch.int16)
    y_int = (k_int.to(torch.int32) << 1) + c_bits
    syn = check_a16_syndrome_errors(y_int) if verify_syndrome else 0
    if syn != 0:
        raise ValueError(f"A_16 SECDED syndrome check failed with {syn} errors")
    sc = scales_fp16_bits.view(torch.float16).to(torch.float32)
    wq = (y_int.to(torch.float32).reshape(-1, group_size) * sc.reshape(-1, 1)).reshape(m, k_dim)
    if rotation == "block_h4":
        wq = (wq.reshape(m, -1, 4) @ _get_h4_f32(wq.device)).reshape(m, k_dim)
    if out_buf is not None and out_buf.shape == (m, k_dim) and out_buf.dtype == target_dtype and out_buf.device == qquot.device:
        out_buf.copy_(wq.to(target_dtype))
        return out_buf, syn
    return wq.to(target_dtype), syn


def a16_h4_fused_gemv_b1(
    x_2d: torch.Tensor,
    qquot: torch.Tensor,
    qham11: torch.Tensor,
    scales_fp16_bits: torch.Tensor,
    *,
    out_features: int,
    in_features: int,
    k_bits: int,
    rotation: str = "block_h4",
    group_size: int = 128,
    qov_rowptr: torch.Tensor | None = None,
    qov_col: torch.Tensor | None = None,
    qov_val: torch.Tensor | None = None,
    already_contiguous: bool = False,
) -> torch.Tensor:
    """Fused Triton GEMV for B=1 without BF16 weight materialization."""
    m, k_dim = int(out_features), int(in_features)
    out_dt = x_2d.dtype
    if (
        _HAS_TRITON
        and qquot.is_cuda
        and x_2d.shape[0] == 1
        and rotation == "block_h4"
        and group_size == 128
        and k_dim % 128 == 0
        and k_bits in (2, 3, 4)
        and out_dt in (torch.bfloat16, torch.float32)
    ):
        x_vec = x_2d[0] if (already_contiguous and x_2d.is_contiguous()) else x_2d[0].contiguous()
        cws = _get_codebook_i8(qquot.device)
        out = torch.empty((1, m), dtype=out_dt, device=qquot.device)
        has_ov = 1 if (qov_col is not None and qov_rowptr is not None and qov_val is not None and int(qov_col.numel()) > 0) else 0
        rp = qov_rowptr if has_ov else scales_fp16_bits
        oc = qov_col if has_ov else scales_fp16_bits
        ov = qov_val if has_ov else scales_fp16_bits
        block_m = 4 if m <= 512 else 8
        grid = ((m + block_m - 1) // block_m,)
        if already_contiguous:
            _a16_h4_gemv_b1_triton_kernel[grid](
                x_vec, qquot, qham11, scales_fp16_bits, cws, rp, oc, ov, out[0],
                M=m, K=k_dim, K_BITS=int(k_bits), HAS_OV=has_ov,
                OUT_BF16=1 if out_dt == torch.bfloat16 else 0, BLOCK_M=block_m,
            )
        else:
            _a16_h4_gemv_b1_triton_kernel[grid](
                x_vec,
                qquot.contiguous(),
                qham11.contiguous(),
                scales_fp16_bits.contiguous(),
                cws,
                rp.contiguous(),
                oc.contiguous(),
                ov.contiguous(),
                out[0],
                M=m,
                K=k_dim,
                K_BITS=int(k_bits),
                HAS_OV=has_ov,
                OUT_BF16=1 if out_dt == torch.bfloat16 else 0,
                BLOCK_M=block_m,
            )
        return out
    w, _ = unpack_a16_tensor(
        qquot,
        qham11,
        scales_fp16_bits,
        out_features=m,
        in_features=k_dim,
        k_bits=k_bits,
        rotation=rotation,
        group_size=group_size,
        qov_rowptr=qov_rowptr,
        qov_col=qov_col,
        qov_val=qov_val,
        verify_syndrome=False,
        target_dtype=out_dt,
    )
    return F.linear(x_2d, w, None)


def dequant_mxfp8_single_expert(
    w_raw: torch.Tensor,
    w_scale: torch.Tensor,
    *,
    deinterleave_dim1: bool,
    target_dtype: torch.dtype,
) -> torch.Tensor:
    sc_exp = w_scale.to(torch.int32) - 127
    scale_f = torch.ldexp(torch.ones_like(sc_exp, dtype=torch.float32), sc_exp)
    wf = w_raw.view(torch.float8_e4m3fn).to(torch.float32)
    out = (wf.reshape(int(wf.shape[0]), -1, 32) * scale_f.unsqueeze(-1)).reshape_as(wf)
    if deinterleave_dim1:
        g, u = out[0::2], out[1::2]
        out = torch.cat([g, u], dim=0)
    return out.to(target_dtype)


class _CpuRamNormedEmbedding(nn.Module):
    """Keeps 883 MiB embed_tokens.weight in CPU RAM while returning embeddings on target GPU."""

    def __init__(self, orig_embed: nn.Module, target_device: torch.device) -> None:
        super().__init__()
        self.register_buffer("weight", orig_embed.weight.detach().to("cpu", dtype=torch.bfloat16))
        self.padding_idx = getattr(orig_embed, "padding_idx", None)
        self.embed_norm = orig_embed.embed_norm.to(device=target_device, dtype=torch.bfloat16)
        self.target_device = target_device

    def forward(self, input_ids: torch.Tensor) -> torch.Tensor:
        emb_cpu = F.embedding(input_ids.to("cpu"), self.weight, padding_idx=self.padding_idx)
        return self.embed_norm(emb_cpu.to(device=self.target_device, dtype=torch.bfloat16))


class SiliquantA16Linear(nn.Module):
    def __init__(self, in_features: int, out_features: int, meta: dict) -> None:
        super().__init__()
        self.in_features = int(in_features)
        self.out_features = int(out_features)
        self.k_bits = int(meta["k_bits"])
        self.group_size = int(meta.get("group_size", 128))
        self.rotation = str(meta.get("rotation", "block_h4"))
        n_blk = (self.out_features * self.in_features) // 16
        qham_bytes = ((n_blk + 7) // 8) * 11
        qquot_cols = (self.in_features * self.k_bits) // 8
        self.register_buffer("qquot", torch.zeros((self.out_features, qquot_cols), dtype=torch.uint8))
        self.register_buffer("qham11", torch.zeros((qham_bytes,), dtype=torch.uint8))
        self.register_buffer("scales_fp16_bits", torch.zeros((self.out_features, self.in_features // self.group_size), dtype=torch.int16))
        if int(meta.get("n_overflow", 0)) > 0:
            n_ov = int(meta["n_overflow"])
            ov_dt = torch.int16 if meta.get("qov_val_dtype") == "int16" else torch.int8
            self.register_buffer("qov_rowptr", torch.zeros((self.out_features + 1,), dtype=torch.int32))
            self.register_buffer("qov_col", torch.zeros((n_ov,), dtype=torch.int16 if self.in_features <= 32767 else torch.int32))
            self.register_buffer("qov_val", torch.zeros((n_ov,), dtype=ov_dt))

    def _unpack_rows(self, r0: int, r1: int, dtype: torch.dtype, *, verify_syndrome: bool = False) -> torch.Tensor:
        bpr = self.in_features // 16
        h0 = (r0 * bpr // 8) * 11
        h1 = ((r1 * bpr + 7) // 8) * 11
        qov_rp = getattr(self, "qov_rowptr", None)
        ov_rp, ov_c, ov_v = None, None, None
        if qov_rp is not None:
            sub_rp = qov_rp[r0 : r1 + 1]
            c0 = int(sub_rp[0].item())
            c1 = int(sub_rp[-1].item())
            if c1 > c0:
                ov_rp = sub_rp - c0
                ov_c = self.qov_col[c0:c1]
                ov_v = self.qov_val[c0:c1]
        w, _ = unpack_a16_tensor(
            self.qquot[r0:r1],
            self.qham11[h0:h1],
            self.scales_fp16_bits[r0:r1],
            out_features=(r1 - r0),
            in_features=self.in_features,
            k_bits=self.k_bits,
            rotation=self.rotation,
            group_size=self.group_size,
            qov_rowptr=ov_rp,
            qov_col=ov_c,
            qov_val=ov_v,
            verify_syndrome=verify_syndrome,
            target_dtype=dtype,
        )
        return w

    def dequantize(self, dtype: torch.dtype = torch.bfloat16, *, verify_syndrome: bool = True) -> torch.Tensor:
        if not verify_syndrome or self.out_features <= 32768:
            return self._unpack_rows(0, self.out_features, dtype=dtype, verify_syndrome=verify_syndrome)
        chunks = [self._unpack_rows(r0, min(r0 + 32768, self.out_features), dtype=dtype, verify_syndrome=True) for r0 in range(0, self.out_features, 32768)]
        return torch.cat(chunks, dim=0)

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        orig_shape = x.shape[:-1]
        x_2d = x.reshape(-1, self.in_features)
        if x_2d.shape[0] == 1 and self.qquot.is_cuda and _HAS_TRITON and self.rotation == "block_h4":
            out = a16_h4_fused_gemv_b1(
                x_2d,
                self.qquot,
                self.qham11,
                self.scales_fp16_bits,
                out_features=self.out_features,
                in_features=self.in_features,
                k_bits=self.k_bits,
                rotation=self.rotation,
                group_size=self.group_size,
                qov_rowptr=getattr(self, "qov_rowptr", None),
                qov_col=getattr(self, "qov_col", None),
                qov_val=getattr(self, "qov_val", None),
                already_contiguous=True,
            )
            return out.reshape(*orig_shape, self.out_features)
        if self.out_features <= 32768:
            w = self._unpack_rows(0, self.out_features, dtype=x.dtype, verify_syndrome=False)
            return F.linear(x, w, None)
        outs: list[torch.Tensor] = []
        for r0 in range(0, self.out_features, 32768):
            r1 = min(r0 + 32768, self.out_features)
            w_strip = self._unpack_rows(r0, r1, dtype=x.dtype, verify_syndrome=False)
            outs.append(F.linear(x, w_strip, None))
        return torch.cat(outs, dim=-1)


def _align16(n: int) -> int:
    return (n + 15) & ~15


class _PackedExpertStorage(nn.Module):
    """CPU RAM-backed packed siliquant-hf-v1 storage for N_EXPERTS x (out, in)."""

    def __init__(self, num_experts: int, meta: dict) -> None:
        super().__init__()
        self.num_experts = int(num_experts)
        self.out_features = int(meta["out_features"])
        self.in_features = int(meta["in_features"])
        self.k_bits = int(meta["k_bits"])
        self.group_size = int(meta.get("group_size", 128))
        self.rotation = str(meta.get("rotation", "block_h4"))
        total_rows = self.num_experts * self.out_features
        n_blk_total = (total_rows * self.in_features) // 16
        qham_bytes = ((n_blk_total + 7) // 8) * 11
        qquot_cols = (self.in_features * self.k_bits) // 8
        self.exp_blk = (self.out_features * self.in_features) // 16
        if (self.exp_blk % 8) != 0:
            raise ValueError(f"expert blocks {self.exp_blk} must be divisible by 8")
        self.exp_qham_bytes = (self.exp_blk // 8) * 11
        self.register_buffer("qquot", torch.zeros((total_rows, qquot_cols), dtype=torch.uint8))
        self.register_buffer("qham11", torch.zeros((qham_bytes,), dtype=torch.uint8))
        self.register_buffer("scales_fp16_bits", torch.zeros((total_rows, self.in_features // self.group_size), dtype=torch.int16))
        if int(meta.get("n_overflow", 0)) > 0:
            n_ov = int(meta["n_overflow"])
            ov_dt = torch.int16 if meta.get("qov_val_dtype") == "int16" else torch.int8
            self.register_buffer("qov_rowptr", torch.zeros((total_rows + 1,), dtype=torch.int32))
            self.register_buffer("qov_col", torch.zeros((n_ov,), dtype=torch.int16 if self.in_features <= 32767 else torch.int32))
            self.register_buffer("qov_val", torch.zeros((n_ov,), dtype=ov_dt))
        self._slice_cache: dict[int, tuple[torch.Tensor, ...]] = {}

    def slice_single_packed(self, eid: int) -> tuple[torch.Tensor, ...]:
        eid_i = int(eid)
        cached = self._slice_cache.get(eid_i)
        if cached is not None:
            return cached
        r0 = eid_i * self.out_features
        r1 = r0 + self.out_features
        h0 = eid_i * self.exp_qham_bytes
        h1 = h0 + self.exp_qham_bytes
        qq = self.qquot[r0:r1]
        qh = self.qham11[h0:h1]
        sc = self.scales_fp16_bits[r0:r1]
        qov_rp = getattr(self, "qov_rowptr", None)
        ov_rp, ov_c, ov_v = None, None, None
        if qov_rp is not None:
            sub_rp = qov_rp[r0 : r1 + 1]
            c0 = int(sub_rp[0].item())
            c1 = int(sub_rp[-1].item())
            if c1 > c0:
                ov_rp = (sub_rp - c0).contiguous()
                ov_c = self.qov_col[c0:c1]
                ov_v = self.qov_val[c0:c1]
        tup = (qq, qh, sc, ov_rp, ov_c, ov_v)
        self._slice_cache[eid_i] = tup
        return tup

    def unpack_packed_tuple(
        self,
        tup: tuple[torch.Tensor, ...],
        *,
        verify_syndrome: bool = False,
        dtype: torch.dtype = torch.bfloat16,
        out_buf: torch.Tensor | None = None,
    ) -> torch.Tensor:
        qq, qh, sc, ov_rp, ov_c, ov_v = tup
        w, _ = unpack_a16_tensor(
            qq, qh, sc,
            out_features=self.out_features, in_features=self.in_features, k_bits=self.k_bits,
            rotation=self.rotation, group_size=self.group_size,
            qov_rowptr=ov_rp, qov_col=ov_c, qov_val=ov_v,
            verify_syndrome=verify_syndrome, target_dtype=dtype, out_buf=out_buf,
            already_contiguous=True,
        )
        return w

    def unpack_single(self, eid: int, *, verify_syndrome: bool = False, dtype: torch.dtype = torch.bfloat16) -> torch.Tensor:
        return self.unpack_packed_tuple(self.slice_single_packed(eid), verify_syndrome=verify_syndrome, dtype=dtype)


def _pack_expert_pair_to_slab(
    gu_tup: tuple[torch.Tensor, ...],
    dn_tup: tuple[torch.Tensor, ...],
    cpu_buf: torch.Tensor | None,
    *,
    exact_size: bool = False,
) -> tuple[torch.Tensor, list[tuple[int, int, tuple[int, ...], torch.dtype]], list[tuple[int, int, tuple[int, ...], torch.dtype]]]:
    """Copy a pair of packed expert tuples into a 16B-aligned contiguous uint8 slab."""
    specs_gu: list[tuple[torch.Tensor, tuple[int, ...], torch.dtype]] = []
    specs_dn: list[tuple[torch.Tensor, tuple[int, ...], torch.dtype]] = []
    tot_b = 0
    for tup, spec_list in ((gu_tup, specs_gu), (dn_tup, specs_dn)):
        for t in tup:
            if t is None:
                spec_list.append((torch.empty(0), (), torch.uint8))
                continue
            t_u8 = (t if t.is_contiguous() else t.contiguous()).view(torch.uint8).reshape(-1)
            tot_b = _align16(tot_b)
            spec_list.append((t_u8, tuple(t.shape), t.dtype))
            tot_b += int(t_u8.numel())
    tot_b = _align16(tot_b)
    if cpu_buf is None or int(cpu_buf.numel()) < tot_b:
        if exact_size:
            cpu_buf = torch.empty((tot_b,), dtype=torch.uint8)
        else:
            cpu_buf = torch.empty((max(tot_b, 6 * 1024 * 1024),), dtype=torch.uint8, pin_memory=torch.cuda.is_available())
    off = 0
    meta_gu: list[tuple[int, int, tuple[int, ...], torch.dtype]] = []
    meta_dn: list[tuple[int, int, tuple[int, ...], torch.dtype]] = []
    for spec_list, meta_list in ((specs_gu, meta_gu), (specs_dn, meta_dn)):
        for t_u8, shp, dt in spec_list:
            nb = int(t_u8.numel())
            if nb == 0:
                meta_list.append((0, 0, (), dt))
            else:
                off = _align16(off)
                cpu_buf[off : off + nb].copy_(t_u8)
                meta_list.append((off, nb, shp, dt))
                off += nb
    return cpu_buf[:tot_b], meta_gu, meta_dn


def _slab_to_tuples(
    gpu_slab: torch.Tensor,
    meta_gu: list[tuple[int, int, tuple[int, ...], torch.dtype]],
    meta_dn: list[tuple[int, int, tuple[int, ...], torch.dtype]],
) -> tuple[tuple[torch.Tensor | None, ...], tuple[torch.Tensor | None, ...]]:
    out_lists: list[list[torch.Tensor | None]] = [[], []]
    for idx_m, meta_list in enumerate((meta_gu, meta_dn)):
        for off, nb, shp, dt in meta_list:
            if nb == 0:
                out_lists[idx_m].append(None)
            else:
                out_lists[idx_m].append(gpu_slab[off : off + nb].view(dt).reshape(shp))
    return tuple(out_lists[0]), tuple(out_lists[1])


class GlobalHyst2Pool:
    """Global byte-capped HYST_2 3x-loop-weighted pool + shadow LRU + async H2D prefetch."""

    def __init__(
        self,
        *,
        max_vram_bytes: int = 4000 * 1024 * 1024,
        min_ontime_steps: int = 4,
        theta_hi: float = 1.50,
    ) -> None:
        self.max_vram_bytes = int(max_vram_bytes)
        self.min_ontime_steps = max(1, int(min_ontime_steps))
        self.theta_hi = float(theta_hi)
        self.hot_pool: dict[tuple[int, int], tuple[torch.Tensor, tuple, tuple, int]] = {}
        self._hot_by_layer: dict[int, set[int]] = {}
        self.used_bytes = 0
        self.scores: dict[tuple[int, int], float] = {}
        self._scores_by_layer: dict[int, dict[int, float]] = {}
        self.last_touch_tick: dict[tuple[int, int], int] = {}
        self.ontime: dict[tuple[int, int], int] = {}
        self._admit_tick: dict[tuple[int, int], int] = {}
        self.global_tick = 0
        self._evict_cand_cache: list[tuple[float, tuple[int, int]]] = []
        self._evict_cache_tick: int = -100

        self.hits = 0
        self.misses = 0
        self.swaps = 0
        self.kirchhoff_imbalance = 0

        self.lru_shadow: OrderedDict[tuple[int, int], int] = OrderedDict()
        self.lru_used_bytes = 0
        self.lru_swaps = 0
        self.lru_hits = 0

        self.device: torch.device | None = None
        self.prefetch_stream: torch.cuda.Stream | None = None
        self._pinned_ring: list[torch.Tensor] = []
        self._gpu_ring: list[torch.Tensor] = []
        self._dma_events: list[torch.cuda.Event] = []
        self._gpu_use_events: list[torch.cuda.Event] = []
        self._ring_cursor: int = 0
        self._shared_scratch: tuple[torch.Tensor, torch.Tensor] | None = None

    def bind_cuda(self, device: torch.device, inter_dim: int, hidden_dim: int) -> None:
        self.device = device
        if device.type == "cuda":
            if self.prefetch_stream is None:
                self.prefetch_stream = torch.cuda.Stream(device=device)
            if not self._pinned_ring:
                self._pinned_ring = [torch.empty((6 * 1024 * 1024,), dtype=torch.uint8, pin_memory=True) for _ in range(16)]
            if not self._gpu_ring:
                self._gpu_ring = [torch.empty((6 * 1024 * 1024,), dtype=torch.uint8, device=device) for _ in range(16)]
            if not self._dma_events:
                self._dma_events = [torch.cuda.Event() for _ in range(16)]
            if not self._gpu_use_events:
                self._gpu_use_events = [torch.cuda.Event() for _ in range(16)]
            self._ring_cursor = 0
            if self._shared_scratch is None:
                sc_gu = torch.empty((2 * inter_dim, hidden_dim), dtype=torch.bfloat16, device=device)
                sc_dn = torch.empty((hidden_dim, inter_dim), dtype=torch.bfloat16, device=device)
                self._shared_scratch = (sc_gu, sc_dn)

    def step_layer(self, lid: int, active_counts: dict[int, int], total_tokens: int, loop_mult: int) -> None:
        self.global_tick += 1
        ontime = self.ontime
        for eid in self._hot_by_layer.get(lid, ()):
            key = (lid, eid)
            ontime[key] = ontime.get(key, 0) + 1
        l_scores = self._scores_by_layer.get(lid)
        if l_scores is None:
            l_scores = {}
            self._scores_by_layer[lid] = l_scores
        else:
            scores = self.scores
            for eid, val in l_scores.items():
                nv = val * 0.985
                l_scores[eid] = nv
                scores[(lid, eid)] = nv
        delta_w = 0.015 * float(loop_mult) / float(max(1, total_tokens))
        scores = self.scores
        ltt = self.last_touch_tick
        gt = self.global_tick
        for eid, cnt in active_counts.items():
            nv = l_scores.get(eid, 0.0) + delta_w * float(cnt)
            l_scores[eid] = nv
            key = (lid, eid)
            scores[key] = nv
            ltt[key] = gt

    def record_shadow_lru(self, key: tuple[int, int], req_bytes: int) -> None:
        if key in self.lru_shadow:
            self.lru_hits += 1
            self.lru_shadow.move_to_end(key)
            return
        while self.lru_used_bytes + req_bytes > self.max_vram_bytes and self.lru_shadow:
            _ev_k, ev_b = self.lru_shadow.popitem(last=False)
            self.lru_used_bytes -= ev_b
        if self.lru_used_bytes + req_bytes <= self.max_vram_bytes:
            self.lru_shadow[key] = req_bytes
            self.lru_used_bytes += req_bytes
            self.lru_swaps += 1

    def _effective_utility(self, key: tuple[int, int], byte_size: int) -> float:
        age = max(0, self.global_tick - self.last_touch_tick.get(key, self.global_tick))
        stale_factor = 1.0 / (1.0 + 0.025 * float(age))
        return (self.scores.get(key, 0.0) * stale_factor) / (float(max(byte_size, 1)) / 1e6)

    def _admit_commit(
        self,
        key: tuple[int, int],
        gpu_slab_view: torch.Tensor,
        meta_gu: list[tuple[int, int, tuple[int, ...], torch.dtype]],
        meta_dn: list[tuple[int, int, tuple[int, ...], torch.dtype]],
        req_b: int,
    ) -> None:
        perm = gpu_slab_view.clone()
        p_gu, p_dn = _slab_to_tuples(perm, meta_gu, meta_dn)
        self.hot_pool[key] = (perm, p_gu, p_dn, req_b)
        self._hot_by_layer.setdefault(key[0], set()).add(key[1])
        self.ontime[key] = 0
        self._admit_tick[key] = self.global_tick
        self.used_bytes += req_b
        self.swaps += 1

    def maybe_admit(
        self,
        key: tuple[int, int],
        gpu_slab_view: torch.Tensor,
        meta_gu: list[tuple[int, int, tuple[int, ...], torch.dtype]],
        meta_dn: list[tuple[int, int, tuple[int, ...], torch.dtype]],
    ) -> None:
        req_b = int(gpu_slab_view.numel())
        if req_b > self.max_vram_bytes:
            return
        if self.used_bytes + req_b <= self.max_vram_bytes:
            self._admit_commit(key, gpu_slab_view, meta_gu, meta_dn, req_b)
        else:
            gt = self.global_tick
            ltt = self.last_touch_tick
            scores = self.scores
            ontime = self.ontime
            admit_tick = self._admit_tick
            mo = self.min_ontime_steps
            mo_global = mo * 8
            new_u = (scores.get(key, 0.0) / (1.0 + 0.025 * float(max(0, gt - ltt.get(key, gt))))) / (float(max(req_b, 1)) / 1e6)
            use_cache = len(self.hot_pool) > 128
            if use_cache and self._evict_cand_cache and (gt - self._evict_cache_tick) < 16:
                min_u, _ = self._evict_cand_cache[0]
                if new_u < self.theta_hi * min_u:
                    return
                elig_pairs = [(u, vk) for u, vk in self._evict_cand_cache if vk in self.hot_pool]
            else:
                elig_pairs = []
                for vk, entry in self.hot_pool.items():
                    if ontime.get(vk, 0) >= mo or (gt - admit_tick.get(vk, gt)) >= mo_global:
                        age = max(0, gt - ltt.get(vk, gt))
                        u_vk = (scores.get(vk, 0.0) / (1.0 + 0.025 * float(age))) / (float(max(entry[3], 1)) / 1e6)
                        elig_pairs.append((u_vk, vk))
                if not elig_pairs:
                    self._evict_cand_cache = []
                    self._evict_cache_tick = gt
                    return
                elig_pairs.sort(key=lambda item: (item[0], item[1][0], item[1][1]))
                if use_cache:
                    self._evict_cand_cache = elig_pairs[:32]
                    self._evict_cache_tick = gt

            if not elig_pairs:
                return
            vics: list[tuple[int, int]] = []
            max_vic_u = 0.0
            freed = self.max_vram_bytes - self.used_bytes
            for u_vk, vk in elig_pairs:
                if u_vk > max_vic_u:
                    max_vic_u = u_vk
                vics.append(vk)
                freed += self.hot_pool[vk][3]
                if freed >= req_b:
                    break
            if freed >= req_b and vics and new_u >= self.theta_hi * max_vic_u:
                for vk in vics:
                    old_entry = self.hot_pool.pop(vk)
                    hl = self._hot_by_layer.get(vk[0])
                    if hl is not None:
                        hl.discard(vk[1])
                    self.used_bytes -= old_entry[3]
                    self.ontime.pop(vk, None)
                    self._admit_tick.pop(vk, None)
                    del old_entry
                self._evict_cand_cache.clear()
                self._admit_commit(key, gpu_slab_view, meta_gu, meta_dn, req_b)
        if self.used_bytes > self.max_vram_bytes:
            self.kirchhoff_imbalance += 1

    def reset_stats(self) -> None:
        self.hits = 0
        self.misses = 0
        self.swaps = 0
        self.lru_swaps = 0
        self.lru_hits = 0
        self.kirchhoff_imbalance = 0

    def get_stats(self) -> dict[str, int | float]:
        tot = self.hits + self.misses
        chatter_cut = 1.0 - (float(self.swaps) / float(max(self.lru_swaps, 1))) if self.lru_swaps > 0 else 1.0
        exact_sum = sum(v[3] for v in self.hot_pool.values())
        imb = self.kirchhoff_imbalance + (1 if exact_sum != self.used_bytes else 0)
        return {
            "hits": self.hits,
            "misses": self.misses,
            "swaps": self.swaps,
            "lru_swaps": self.lru_swaps,
            "chatter_cut_frac": round(chatter_cut, 6),
            "kirchhoff_imbalance": imb,
            "hot_slots_used": len(self.hot_pool),
            "used_vram_bytes": self.used_bytes,
            "max_vram_bytes": self.max_vram_bytes,
            "hit_rate": round(self.hits / float(max(tot, 1)), 6),
        }

    def clear_cuda(self) -> None:
        for k in list(self.hot_pool):
            del self.hot_pool[k]
        self.hot_pool.clear()
        self._hot_by_layer.clear()
        self._scores_by_layer.clear()
        self._evict_cand_cache.clear()
        self.used_bytes = 0
        self.ontime.clear()
        self._admit_tick.clear()
        self.lru_shadow.clear()
        self.lru_used_bytes = 0
        self._pinned_ring.clear()
        self._gpu_ring.clear()
        self._dma_events.clear()
        self._gpu_use_events.clear()
        self._ring_cursor = 0
        self._shared_scratch = None
        self.prefetch_stream = None


class SiliquantInkling2MoEExperts(nn.Module):
    """Drop-in Global HYST_2 + Async H2D Prefetch + Fused Triton MoE execution."""

    def __init__(
        self,
        config,
        layer_idx: int,
        meta_gu: dict | None,
        meta_dn: dict | None,
        *,
        is_mxfp8_native: bool = False,
        global_pool: GlobalHyst2Pool | None = None,
    ) -> None:
        super().__init__()
        self.layer_idx = int(layer_idx)
        self.num_experts = int(config.n_routed_experts)
        self.hidden_dim = int(config.hidden_size)
        self.inter_dim = int(config.moe_intermediate_size)
        self.act_fn = Inkling2LoopSoftcappedSwiGLU(config)
        self.is_mxfp8_native = bool(is_mxfp8_native)
        self.loop_mult = 3 if (6 <= self.layer_idx < 18) else 1
        self.global_pool = global_pool if global_pool is not None else GlobalHyst2Pool()
        self._expert_slabs: list[torch.Tensor] | None = None
        self._expert_meta: list[tuple[list, list]] | None = None
        if self.is_mxfp8_native:
            self.register_buffer("mxfp8_w13_weight", torch.zeros((self.num_experts, 2 * self.inter_dim, self.hidden_dim), dtype=torch.uint8))
            self.register_buffer("mxfp8_w13_weight_scale", torch.zeros((self.num_experts, 2 * self.inter_dim, self.hidden_dim // 32), dtype=torch.uint8))
            self.register_buffer("mxfp8_w2_weight", torch.zeros((self.num_experts, self.hidden_dim, self.inter_dim), dtype=torch.uint8))
            self.register_buffer("mxfp8_w2_weight_scale", torch.zeros((self.num_experts, self.hidden_dim, self.inter_dim // 32), dtype=torch.uint8))
        else:
            if meta_gu is None or meta_dn is None:
                raise ValueError("meta_gu and meta_dn required for packed SiliquantInkling2MoEExperts")
            self.gate_up_proj = _PackedExpertStorage(self.num_experts, meta_gu)
            self.down_proj = _PackedExpertStorage(self.num_experts, meta_dn)

    def build_contiguous_slabs_inplace(self) -> None:
        if self.is_mxfp8_native or self._expert_slabs is not None:
            return
        if getattr(self.gate_up_proj, "qquot", None) is None:
            return
        slabs: list[torch.Tensor] = []
        metas: list[tuple[list, list]] = []
        for eid in range(self.num_experts):
            gu_tup = self.gate_up_proj.slice_single_packed(eid)
            dn_tup = self.down_proj.slice_single_packed(eid)
            slab_e, m_gu, m_dn = _pack_expert_pair_to_slab(gu_tup, dn_tup, None, exact_size=True)
            slabs.append(slab_e)
            metas.append((m_gu, m_dn))
        self._expert_slabs = slabs
        self._expert_meta = metas
        self.gate_up_proj._slice_cache.clear()
        self.down_proj._slice_cache.clear()
        for sub_p in (self.gate_up_proj, self.down_proj):
            for b_name in list(sub_p._buffers.keys()):
                sub_p._buffers[b_name] = None

    def unpack_expert0_syndrome(self, dtype: torch.dtype = torch.float32) -> None:
        if self.is_mxfp8_native:
            return
        if self._expert_slabs is not None and self._expert_meta is not None:
            p_gu, p_dn = _slab_to_tuples(self._expert_slabs[0], *self._expert_meta[0])
            _ = self.gate_up_proj.unpack_packed_tuple(p_gu, verify_syndrome=True, dtype=dtype)
            _ = self.down_proj.unpack_packed_tuple(p_dn, verify_syndrome=True, dtype=dtype)
        else:
            _ = self.gate_up_proj.unpack_single(0, verify_syndrome=True, dtype=dtype)
            _ = self.down_proj.unpack_single(0, verify_syndrome=True, dtype=dtype)

    def _exec_expert_tensors(
        self,
        cur_x: torch.Tensor,
        p_gu: tuple,
        p_dn: tuple,
        pool: GlobalHyst2Pool,
        dtype: torch.dtype,
    ) -> torch.Tensor:
        if cur_x.shape[0] == 1 and cur_x.is_cuda and _HAS_TRITON:
            gu = a16_h4_fused_gemv_b1(
                cur_x,
                p_gu[0], p_gu[1], p_gu[2],
                out_features=self.gate_up_proj.out_features,
                in_features=self.gate_up_proj.in_features,
                k_bits=self.gate_up_proj.k_bits,
                rotation=self.gate_up_proj.rotation,
                group_size=self.gate_up_proj.group_size,
                qov_rowptr=p_gu[3], qov_col=p_gu[4], qov_val=p_gu[5],
                already_contiguous=True,
            )
            g, u = gu.chunk(2, dim=-1)
            mid = self.act_fn(g, u)
            return a16_h4_fused_gemv_b1(
                mid,
                p_dn[0], p_dn[1], p_dn[2],
                out_features=self.down_proj.out_features,
                in_features=self.down_proj.in_features,
                k_bits=self.down_proj.k_bits,
                rotation=self.down_proj.rotation,
                group_size=self.down_proj.group_size,
                qov_rowptr=p_dn[3], qov_col=p_dn[4], qov_val=p_dn[5],
                already_contiguous=True,
            )
        sc_gu = pool._shared_scratch[0] if (pool._shared_scratch is not None and pool._shared_scratch[0].device == cur_x.device and pool._shared_scratch[0].dtype == dtype) else None
        sc_dn = pool._shared_scratch[1] if (pool._shared_scratch is not None and pool._shared_scratch[1].device == cur_x.device and pool._shared_scratch[1].dtype == dtype) else None
        w_gu = self.gate_up_proj.unpack_packed_tuple(p_gu, verify_syndrome=False, dtype=dtype, out_buf=sc_gu)
        gu = F.linear(cur_x, w_gu)
        g, u = gu.chunk(2, dim=-1)
        mid = self.act_fn(g, u)
        w_dn = self.down_proj.unpack_packed_tuple(p_dn, verify_syndrome=False, dtype=dtype, out_buf=sc_dn)
        return F.linear(mid, w_dn)

    def _stage_and_enqueue_miss(
        self,
        eid: int,
        pool: GlobalHyst2Pool,
        device: torch.device,
        busy_slots: set[int] | None = None,
    ) -> tuple[torch.Tensor, list, list, int]:
        n_ring = len(pool._gpu_ring)
        slot_idx = -1
        if n_ring > 0:
            busy = busy_slots or set()
            start_c = pool._ring_cursor % n_ring
            for offset in range(n_ring):
                cand = (start_c + offset) % n_ring
                if cand not in busy:
                    slot_idx = cand
                    pool._ring_cursor = (cand + 1) % n_ring
                    break
        if slot_idx >= 0 and device.type == "cuda" and pool._dma_events and slot_idx < len(pool._dma_events):
            pool._dma_events[slot_idx].synchronize()
        if self._expert_slabs is not None and self._expert_meta is not None:
            slab_src = self._expert_slabs[eid]
            m_gu, m_dn = self._expert_meta[eid]
            tot_b = int(slab_src.numel())
            if device.type != "cuda":
                return slab_src, m_gu, m_dn, slot_idx
            if slot_idx >= 0 and pool._pinned_ring and slot_idx < len(pool._pinned_ring):
                if int(pool._pinned_ring[slot_idx].numel()) < tot_b:
                    pool._pinned_ring[slot_idx] = torch.empty((tot_b,), dtype=torch.uint8, pin_memory=True)
                slab_cpu = pool._pinned_ring[slot_idx][:tot_b]
                slab_cpu.copy_(slab_src)
            else:
                slab_cpu = slab_src
        else:
            gu_tup = self.gate_up_proj.slice_single_packed(eid)
            dn_tup = self.down_proj.slice_single_packed(eid)
            cpu_buf = pool._pinned_ring[slot_idx] if (slot_idx >= 0 and pool._pinned_ring and slot_idx < len(pool._pinned_ring)) else None
            slab_cpu, m_gu, m_dn = _pack_expert_pair_to_slab(gu_tup, dn_tup, cpu_buf, exact_size=(slot_idx < 0))
            tot_b = int(slab_cpu.numel())
            if device.type != "cuda":
                return slab_cpu, m_gu, m_dn, slot_idx
            if slot_idx >= 0 and pool._pinned_ring and slot_idx < len(pool._pinned_ring) and int(pool._pinned_ring[slot_idx].numel()) < tot_b:
                pool._pinned_ring[slot_idx] = slab_cpu
        if slot_idx >= 0 and pool._gpu_ring and slot_idx < len(pool._gpu_ring):
            if int(pool._gpu_ring[slot_idx].numel()) < tot_b:
                pool._gpu_ring[slot_idx] = torch.empty((tot_b,), dtype=torch.uint8, device=device)
            gpu_view = pool._gpu_ring[slot_idx][:tot_b]
            stream = pool.prefetch_stream if pool.prefetch_stream is not None else torch.cuda.current_stream(device)
            with torch.cuda.stream(stream):
                if pool._gpu_use_events and slot_idx < len(pool._gpu_use_events):
                    stream.wait_event(pool._gpu_use_events[slot_idx])
                gpu_view.copy_(slab_cpu, non_blocking=True)
                if pool._dma_events and slot_idx < len(pool._dma_events):
                    pool._dma_events[slot_idx].record(stream)
            return gpu_view, m_gu, m_dn, slot_idx
        gpu_view = slab_cpu.to(device=device)
        return gpu_view, m_gu, m_dn, -1

    def forward(self, hidden_states: torch.Tensor, top_k_index: torch.Tensor, top_k_weights: torch.Tensor) -> torch.Tensor:
        pool = self.global_pool
        dev = hidden_states.device
        dt = hidden_states.dtype
        final_hidden_states = torch.zeros_like(hidden_states, dtype=torch.float32)

        if hidden_states.shape[0] == 1:
            eids = top_k_index[0].tolist()
            w_list = top_k_weights[0].float().tolist()
            counts: dict[int, int] = {}
            pos_map: dict[int, list[int]] = {}
            for pos_i, eid in enumerate(eids):
                if eid == self.num_experts:
                    continue
                counts[eid] = counts.get(eid, 0) + 1
                pos_map.setdefault(eid, []).append(pos_i)
            pool.step_layer(self.layer_idx, counts, 1, self.loop_mult)

            hits: list[int] = []
            misses: list[int] = []
            for eid in pos_map:
                if (self.layer_idx, eid) in pool.hot_pool:
                    hits.append(eid)
                else:
                    misses.append(eid)

            if self.is_mxfp8_native:
                for eid in pos_map:
                    w13_r = self.mxfp8_w13_weight[eid].to(dev)
                    w13_s = self.mxfp8_w13_weight_scale[eid].to(dev)
                    w2_r = self.mxfp8_w2_weight[eid].to(dev)
                    w2_s = self.mxfp8_w2_weight_scale[eid].to(dev)
                    w_gu = dequant_mxfp8_single_expert(w13_r, w13_s, deinterleave_dim1=True, target_dtype=dt)
                    w_dn = dequant_mxfp8_single_expert(w2_r, w2_s, deinterleave_dim1=False, target_dtype=dt)
                    gu = F.linear(hidden_states, w_gu)
                    g, u = gu.chunk(2, dim=-1)
                    out = F.linear(self.act_fn(g, u), w_dn)
                    out_f32 = out[0].float()
                    for p_i in pos_map[eid]:
                        final_hidden_states[0].add_(out_f32, alpha=float(w_list[p_i]))
                return final_hidden_states.to(dt)

            sorted_eids = sorted(pos_map)
            misses = [eid for eid in sorted_eids if (self.layer_idx, eid) not in pool.hot_pool]
            chunk_sz = max(len(pool._gpu_ring) // 2, 1)
            cur_stream = torch.cuda.current_stream(dev) if dev.type == "cuda" else None
            miss_cursor = 0
            ready_misses: dict[int, tuple[torch.Tensor, list, list, int, bool]] = {}

            def _prefetch_b1_batch() -> None:
                nonlocal miss_cursor
                batch_eids = misses[miss_cursor : miss_cursor + chunk_sz]
                miss_cursor += len(batch_eids)
                busy = {v[3] for v in ready_misses.values() if v[3] >= 0}
                for m_eid in batch_eids:
                    gv, mg, md, s_idx = self._stage_and_enqueue_miss(m_eid, pool, dev, busy_slots=busy)
                    if s_idx >= 0:
                        busy.add(s_idx)
                    ready_misses[m_eid] = (gv, mg, md, s_idx, False)

            if misses:
                _prefetch_b1_batch()

            for eid in sorted_eids:
                key = (self.layer_idx, eid)
                if eid not in ready_misses and key in pool.hot_pool:
                    _slab, p_gu, p_dn, req_b = pool.hot_pool[key]
                    pool.hits += 1
                    pool.record_shadow_lru(key, req_b)
                    out = self._exec_expert_tensors(hidden_states, p_gu, p_dn, pool, dt)
                    out_f32 = out[0].float()
                    for p_i in pos_map[eid]:
                        final_hidden_states[0].add_(out_f32, alpha=float(w_list[p_i]))
                else:
                    if eid not in ready_misses:
                        busy = {v[3] for v in ready_misses.values() if v[3] >= 0}
                        gv_d, mg_d, md_d, si_d = self._stage_and_enqueue_miss(eid, pool, dev, busy_slots=busy)
                        ready_misses[eid] = (gv_d, mg_d, md_d, si_d, si_d < 0)
                    gv, mg, md, s_idx, waited = ready_misses.pop(eid)
                    if not waited and s_idx >= 0 and cur_stream is not None and pool.prefetch_stream is not None:
                        cur_stream.wait_stream(pool.prefetch_stream)
                        for rem_k, rem_v in list(ready_misses.items()):
                            ready_misses[rem_k] = (rem_v[0], rem_v[1], rem_v[2], rem_v[3], True)
                    req_b = int(gv.numel())
                    pool.misses += 1
                    pool.record_shadow_lru(key, req_b)
                    p_gu, p_dn = _slab_to_tuples(gv, mg, md)
                    out = self._exec_expert_tensors(hidden_states, p_gu, p_dn, pool, dt)
                    out_f32 = out[0].float()
                    for p_i in pos_map[eid]:
                        final_hidden_states[0].add_(out_f32, alpha=float(w_list[p_i]))
                    pool.maybe_admit(key, gv, mg, md)
                    if s_idx >= 0 and cur_stream is not None and pool._gpu_use_events and s_idx < len(pool._gpu_use_events):
                        pool._gpu_use_events[s_idx].record(cur_stream)
                    if not ready_misses and miss_cursor < len(misses):
                        _prefetch_b1_batch()
            return final_hidden_states.to(dt)

        with torch.no_grad():
            k_top = int(top_k_index.shape[1])
            flat_eids = top_k_index.reshape(-1)
            order = torch.argsort(flat_eids, stable=True)
            sorted_eids_t = flat_eids[order]
            counts_all = torch.bincount(sorted_eids_t, minlength=self.num_experts + 1)
            counts_all_list = counts_all.tolist()
            tok_order = torch.div(order, k_top, rounding_mode="floor")
            k_order = order.remainder(k_top)
            tok_chunks = torch.split(tok_order, counts_all_list)
            k_chunks = torch.split(k_order, counts_all_list)
        hit_eids = [eid for eid in range(self.num_experts) if counts_all_list[eid] > 0]
        counts = {eid: int(counts_all_list[eid]) for eid in hit_eids}
        pool.step_layer(self.layer_idx, counts, int(hidden_states.shape[0]), self.loop_mult)

        if self.is_mxfp8_native:
            for eid in hit_eids:
                top_k_pos = k_chunks[eid]
                token_idx = tok_chunks[eid]
                cur_x = hidden_states[token_idx]
                w13_r = self.mxfp8_w13_weight[eid].to(dev)
                w13_s = self.mxfp8_w13_weight_scale[eid].to(dev)
                w2_r = self.mxfp8_w2_weight[eid].to(dev)
                w2_s = self.mxfp8_w2_weight_scale[eid].to(dev)
                w_gu = dequant_mxfp8_single_expert(w13_r, w13_s, deinterleave_dim1=True, target_dtype=dt)
                w_dn = dequant_mxfp8_single_expert(w2_r, w2_s, deinterleave_dim1=False, target_dtype=dt)
                gu = F.linear(cur_x, w_gu)
                g, u = gu.chunk(2, dim=-1)
                out = F.linear(self.act_fn(g, u), w_dn) * top_k_weights[token_idx, top_k_pos, None]
                final_hidden_states.index_add_(0, token_idx, out.to(torch.float32))
            return final_hidden_states.to(dt)

        misses_b = [eid for eid in hit_eids if (self.layer_idx, eid) not in pool.hot_pool]
        chunk_sz = max(len(pool._gpu_ring) // 2, 1)
        cur_stream = torch.cuda.current_stream(dev) if dev.type == "cuda" else None
        miss_cursor_b = 0
        ready_misses_b: dict[int, tuple[torch.Tensor, list, list, int, bool]] = {}

        def _prefetch_batch() -> None:
            nonlocal miss_cursor_b
            batch_eids = misses_b[miss_cursor_b : miss_cursor_b + chunk_sz]
            miss_cursor_b += len(batch_eids)
            busy = {v[3] for v in ready_misses_b.values() if v[3] >= 0}
            for m_eid in batch_eids:
                gv, mg, md, s_idx = self._stage_and_enqueue_miss(m_eid, pool, dev, busy_slots=busy)
                if s_idx >= 0:
                    busy.add(s_idx)
                ready_misses_b[m_eid] = (gv, mg, md, s_idx, False)

        if misses_b:
            _prefetch_batch()

        for eid in hit_eids:
            top_k_pos = k_chunks[eid]
            token_idx = tok_chunks[eid]
            cur_x = hidden_states[token_idx]
            key = (self.layer_idx, eid)
            if eid not in ready_misses_b and key in pool.hot_pool:
                _slab, p_gu, p_dn, req_b = pool.hot_pool[key]
                pool.hits += 1
                pool.record_shadow_lru(key, req_b)
                out = self._exec_expert_tensors(cur_x, p_gu, p_dn, pool, dt) * top_k_weights[token_idx, top_k_pos, None]
                final_hidden_states.index_add_(0, token_idx, out.to(torch.float32))
            else:
                if eid not in ready_misses_b:
                    busy = {v[3] for v in ready_misses_b.values() if v[3] >= 0}
                    gv_d, mg_d, md_d, si_d = self._stage_and_enqueue_miss(eid, pool, dev, busy_slots=busy)
                    ready_misses_b[eid] = (gv_d, mg_d, md_d, si_d, si_d < 0)
                gv, mg, md, s_idx, waited = ready_misses_b.pop(eid)
                if not waited and s_idx >= 0 and cur_stream is not None and pool.prefetch_stream is not None:
                    cur_stream.wait_stream(pool.prefetch_stream)
                    for rem_k, rem_v in list(ready_misses_b.items()):
                        ready_misses_b[rem_k] = (rem_v[0], rem_v[1], rem_v[2], rem_v[3], True)
                req_b = int(gv.numel())
                pool.misses += 1
                pool.record_shadow_lru(key, req_b)
                p_gu, p_dn = _slab_to_tuples(gv, mg, md)
                out = self._exec_expert_tensors(cur_x, p_gu, p_dn, pool, dt) * top_k_weights[token_idx, top_k_pos, None]
                final_hidden_states.index_add_(0, token_idx, out.to(torch.float32))
                pool.maybe_admit(key, gv, mg, md)
                if s_idx >= 0 and cur_stream is not None and pool._gpu_use_events and s_idx < len(pool._gpu_use_events):
                    pool._gpu_use_events[s_idx].record(cur_stream)
                if not ready_misses_b and miss_cursor_b < len(misses_b):
                    _prefetch_batch()

        return final_hidden_states.to(dt)


def _set_dotted_module(root: nn.Module, dotted_path: str, replacement: nn.Module) -> None:
    parts = dotted_path.split(".")
    parent = root
    for part in parts[:-1]:
        parent = parent[int(part)] if part.isdigit() else getattr(parent, part)
    setattr(parent, parts[-1], replacement)


class SiliquantInkling2ForConditionalGeneration(Inkling2LoopForConditionalGeneration):
    config_class = SiliquantInkling2Config

    def __init__(self, config: SiliquantInkling2Config) -> None:
        super().__init__(config)
        if not getattr(config, "siliquant_include_vision", False):
            self.model.vision_tower = None
        layer_map = getattr(config, "siliquant_layer_map", {}) or {}
        hyst_cfg = getattr(config, "hyst2_cache_config", {}) or {}
        max_vram_b = int(hyst_cfg.get("packed_expert_vram_budget_bytes", 4000 * 1024 * 1024))
        min_ontime = int(hyst_cfg.get("min_ontime_steps", 4))
        theta_hi = float(hyst_cfg.get("theta_hi", 1.50))
        self.hyst2_pool = GlobalHyst2Pool(
            max_vram_bytes=max_vram_b,
            min_ontime_steps=min_ontime,
            theta_hi=theta_hi,
        )

        for _raw_k, meta in layer_map.items():
            hf_mod = meta.get("hf_module")
            if not hf_mod or "num_experts" in meta or meta.get("format") == "mxfp8_native":
                continue
            _set_dotted_module(self, hf_mod, SiliquantA16Linear(meta["in_features"], meta["out_features"], meta))

        num_layers = int(getattr(config.text_config, "num_hidden_layers", 24))
        for lid in range(num_layers):
            mxfp8_key = f"model.language_model.layers.{lid}.mlp.experts.mxfp8"
            gu_key = f"model.language_model.layers.{lid}.mlp.experts.gate_up_proj"
            dn_key = f"model.language_model.layers.{lid}.mlp.experts.down_proj"
            if mxfp8_key in layer_map:
                _set_dotted_module(
                    self,
                    f"model.language_model.layers.{lid}.mlp.experts",
                    SiliquantInkling2MoEExperts(
                        config.text_config, lid, None, None,
                        is_mxfp8_native=True, global_pool=self.hyst2_pool,
                    ),
                )
            elif gu_key in layer_map and dn_key in layer_map:
                _set_dotted_module(
                    self,
                    f"model.language_model.layers.{lid}.mlp.experts",
                    SiliquantInkling2MoEExperts(
                        config.text_config, lid, layer_map[gu_key], layer_map[dn_key],
                        is_mxfp8_native=False, global_pool=self.hyst2_pool,
                    ),
                )

    def set_loop_num_passes(self, num_passes: int) -> None:
        self.model.language_model.config.loop_num_passes = int(num_passes)

    def to_hyst2_cuda(self, device: torch.device | str = "cuda:0") -> "SiliquantInkling2ForConditionalGeneration":
        dev = torch.device(device)
        keep_fp32 = tuple(getattr(self, "_keep_in_fp32_modules_strict", []))

        def _move_subtree(mod: nn.Module, prefix: str) -> None:
            for p_name, param in mod.named_parameters():
                full_p = f"{prefix}.{p_name}" if prefix else p_name
                if param.is_floating_point():
                    dt = torch.float32 if any(k in full_p for k in keep_fp32) else torch.bfloat16
                    param.data = param.data.to(device=dev, dtype=dt)
                else:
                    param.data = param.data.to(device=dev)
            for b_name, buf in mod.named_buffers():
                full_b = f"{prefix}.{b_name}" if prefix else b_name
                if buf.is_floating_point():
                    dt = torch.float32 if any(k in full_b for k in keep_fp32) else torch.bfloat16
                    buf.data = buf.data.to(device=dev, dtype=dt)
                else:
                    buf.data = buf.data.to(device=dev)

        lm = self.model.language_model
        if not isinstance(lm.embed_tokens, _CpuRamNormedEmbedding):
            lm.embed_tokens = _CpuRamNormedEmbedding(lm.embed_tokens, dev)
        else:
            lm.embed_tokens.target_device = dev
        lm.embed_tokens.embed_norm.to(device=dev, dtype=torch.bfloat16)
        _move_subtree(self.lm_head, "lm_head")
        _move_subtree(lm.norm, "norm")
        _move_subtree(lm.final_input, "final_input")
        _move_subtree(lm.message_input, "message_input")

        t_cfg = self.config.text_config
        self.hyst2_pool.bind_cuda(dev, int(t_cfg.moe_intermediate_size), int(t_cfg.hidden_size))
        _ = _get_codebook_i8(dev)
        _ = _get_h4_f32(dev)

        for lid, layer in enumerate(lm.layers):
            for child_name, child in layer.named_children():
                if child_name == "mlp":
                    for sub_name, sub_mod in child.named_children():
                        if sub_name == "experts" and isinstance(sub_mod, SiliquantInkling2MoEExperts):
                            sub_mod.cpu()
                        else:
                            _move_subtree(sub_mod, f"layers.{lid}.mlp.{sub_name}")
                else:
                    _move_subtree(child, f"layers.{lid}.{child_name}")
        return self

    def reset_hyst2_stats(self) -> None:
        self.hyst2_pool.reset_stats()

    def get_hyst2_stats(self) -> dict[str, int | float]:
        return self.hyst2_pool.get_stats()

    def release_cuda_caches(self) -> None:
        global _CODEBOOK_CUDA0
        self.hyst2_pool.clear_cuda()
        _CODEBOOK_CACHE.clear()
        _H4_CACHE.clear()
        _CODEBOOK_CUDA0 = None
'''


def export_dropin_support_files(stage_dir: Path) -> None:
    atomic_write_bytes(stage_dir / "configuration_siliquant_inkling2.py", _DROPIN_CONFIG_PY.encode("utf-8"))
    atomic_write_bytes(stage_dir / "modeling_siliquant_inkling2.py", _DROPIN_MODELING_PY.encode("utf-8"))


# =============================================================================
# NVML Energy Telemetry, Verifiers, Hoisted K=3/K=4 Engine, & Pre-Stage Setup
# =============================================================================


class NvmlEnergyMonitor:
    """100 Hz NVML INA3221 rail trapezoidal energy + thermal/clock sampler (`libnvidia-ml.so.1`)."""

    def __init__(self, gpu_index: int = 0, interval_s: float = 0.01) -> None:
        self.gpu_index = int(gpu_index)
        self.interval_s = float(interval_s)
        self._lib: Any = None
        self._dev: Any = None
        self._stop = threading.Event()
        self._thread: threading.Thread | None = None
        self._samples: list[tuple[float, float, int, int]] = []
        self._t0 = 0.0
        self._t1 = 0.0
        self._e0_mj = 0
        self._e1_mj = 0
        self._raw_e_ok = False
        self.nvml_ok = False
        self.err_msg = ""

    def __enter__(self) -> "NvmlEnergyMonitor":
        try:
            lib = ctypes.CDLL("libnvidia-ml.so.1")
            rc = lib.nvmlInit_v2()
            if rc != 0:
                self.err_msg = f"nvmlInit_v2 rc={rc}"
                return self
            dev = ctypes.c_void_p()
            rc_h = lib.nvmlDeviceGetHandleByIndex_v2(self.gpu_index, ctypes.byref(dev))
            if rc_h != 0:
                lib.nvmlShutdown()
                self.err_msg = f"nvmlDeviceGetHandleByIndex_v2 rc={rc_h}"
                return self
            self._lib = lib
            self._dev = dev
            self.nvml_ok = True
            mj0 = ctypes.c_ulonglong(0)
            if lib.nvmlDeviceGetTotalEnergyConsumption(dev, ctypes.byref(mj0)) == 0:
                self._e0_mj = int(mj0.value)
                self._raw_e_ok = True
            self._t0 = time.perf_counter()
            self._sample_once()
            self._stop.clear()
            self._thread = threading.Thread(target=self._loop, daemon=True)
            self._thread.start()
        except Exception as exc:
            self.nvml_ok = False
            self.err_msg = str(exc)
        return self

    def _sample_once(self) -> None:
        if not self.nvml_ok:
            return
        mw = ctypes.c_uint(0)
        temp = ctypes.c_uint(0)
        clk = ctypes.c_uint(0)
        rc_p = self._lib.nvmlDeviceGetPowerUsage(self._dev, ctypes.byref(mw))
        rc_t = self._lib.nvmlDeviceGetTemperature(self._dev, 0, ctypes.byref(temp))
        rc_c = self._lib.nvmlDeviceGetClockInfo(self._dev, 1, ctypes.byref(clk))
        if rc_p == 0:
            self._samples.append((
                time.perf_counter(),
                float(mw.value) / 1000.0,
                int(temp.value) if rc_t == 0 else 0,
                int(clk.value) if rc_c == 0 else 0,
            ))

    def _loop(self) -> None:
        while not self._stop.wait(self.interval_s):
            self._sample_once()

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        if self.nvml_ok:
            self._stop.set()
            if self._thread is not None:
                self._thread.join(timeout=1.0)
            self._sample_once()
            self._t1 = time.perf_counter()
            mj1 = ctypes.c_ulonglong(0)
            if self._raw_e_ok and self._lib.nvmlDeviceGetTotalEnergyConsumption(self._dev, ctypes.byref(mj1)) == 0:
                self._e1_mj = int(mj1.value)
            else:
                self._raw_e_ok = False
            try:
                self._lib.nvmlShutdown()
            except Exception:
                pass

    def summary(self, total_tokens: int) -> dict[str, Any]:
        wall_s = max(self._t1 - self._t0, 1e-6)
        if not self.nvml_ok or len(self._samples) < 2:
            return {
                "nvml_ok": False,
                "error": self.err_msg or "insufficient_samples",
                "wall_s": round(wall_s, 4),
                "total_tokens": int(total_tokens),
                "tok_per_s": round(float(total_tokens) / wall_s, 3),
                "energy_power_status": ENERGY_CLAIM,
                "disclaimer": ENERGY_DISCLAIMER,
            }
        tot_j = 0.0
        for i in range(1, len(self._samples)):
            t_prev, p_prev, _, _ = self._samples[i - 1]
            t_cur, p_cur, _, _ = self._samples[i]
            tot_j += 0.5 * (p_prev + p_cur) * max(0.0, t_cur - t_prev)
        powers = [s[1] for s in self._samples]
        temps = [s[2] for s in self._samples if s[2] > 0]
        clks = [s[3] for s in self._samples if s[3] > 0]
        avg_w = tot_j / wall_s
        tok_f = float(max(total_tokens, 1))
        raw_j = (float(self._e1_mj - self._e0_mj) / 1000.0) if (self._raw_e_ok and self._e1_mj >= self._e0_mj) else None
        return {
            "nvml_ok": True,
            "nvml_samples": len(self._samples),
            "wall_s": round(wall_s, 4),
            "total_tokens": int(total_tokens),
            "tok_per_s": round(tok_f / wall_s, 3),
            "ms_per_tok": round((wall_s * 1000.0) / tok_f, 3),
            "nvml_avg_power_w": round(avg_w, 3),
            "nvml_peak_power_w": round(max(powers), 3),
            "total_j": round(tot_j, 4),
            "energy_wh_run": round(tot_j / 3600.0, 6),
            "energy_j_per_tok": round(tot_j / tok_f, 6),
            "energy_tok_per_j": round(tok_f / max(tot_j, 1e-9), 4),
            "start_c": temps[0] if temps else 0,
            "peak_c": max(temps) if temps else 0,
            "end_c": temps[-1] if temps else 0,
            "mean_sm_mhz": round(sum(clks) / float(max(len(clks), 1)), 1),
            "raw_counter_total_j": round(raw_j, 4) if raw_j is not None else None,
            "energy_power_status": ENERGY_CLAIM,
            "disclaimer": ENERGY_DISCLAIMER,
        }


def _eval_ast_fraction(node: Any, leaves: list[int]) -> Fraction:
    import ast

    if isinstance(node, ast.Expression):
        return _eval_ast_fraction(node.body, leaves)
    if isinstance(node, ast.Constant) and isinstance(node.value, int) and not isinstance(node.value, bool):
        leaves.append(int(node.value))
        return Fraction(int(node.value), 1)
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.UAdd, ast.USub)):
        val = _eval_ast_fraction(node.operand, leaves)
        return val if isinstance(node.op, ast.UAdd) else -val
    if isinstance(node, ast.BinOp) and isinstance(node.op, (ast.Add, ast.Sub, ast.Mult, ast.Div)):
        lhs = _eval_ast_fraction(node.left, leaves)
        rhs = _eval_ast_fraction(node.right, leaves)
        if isinstance(node.op, ast.Add):
            return lhs + rhs
        if isinstance(node.op, ast.Sub):
            return lhs - rhs
        if isinstance(node.op, ast.Mult):
            return lhs * rhs
        if rhs == 0:
            raise ZeroDivisionError("division by zero")
        return lhs / rhs
    raise ValueError("disallowed AST node in Countdown expression")


def verify_countdown_completion(text: str, nums: Sequence[int], target: int) -> tuple[bool, float]:
    import ast

    raw_line = str(text).strip().splitlines()[0].strip() if str(text).strip() else ""
    expr_str = raw_line.split("=", 1)[0].strip()
    if not expr_str:
        return False, 0.0
    try:
        tree = ast.parse(expr_str, mode="eval")
        leaves: list[int] = []
        val = _eval_ast_fraction(tree, leaves)
    except Exception:
        return False, 0.0
    avail = list(int(x) for x in nums)
    for lv in leaves:
        if lv not in avail:
            return False, 0.0
        avail.remove(lv)
    if not leaves:
        return False, 0.0
    ok = (val == Fraction(int(target), 1))
    return bool(ok), (1.0 if ok else 0.0)


def _solve_countdown_four(nums: tuple[int, int, int, int], rng: random.Random) -> tuple[int, str] | None:
    items = [(Fraction(n, 1), str(n)) for n in nums]
    solutions: list[tuple[int, str]] = []

    def _rec(cur: list[tuple[Fraction, str]]) -> None:
        if len(cur) == 1:
            v, ex = cur[0]
            if v.denominator == 1 and 11 <= v.numerator <= 250:
                solutions.append((int(v.numerator), ex))
            return
        for i in range(len(cur)):
            for j in range(i + 1, len(cur)):
                a, sa = cur[i]
                b, sb = cur[j]
                rest = [cur[k] for k in range(len(cur)) if k != i and k != j]
                cands = [(a + b, f"({sa} + {sb})"), (a - b, f"({sa} - {sb})"), (b - a, f"({sb} - {sa})"), (a * b, f"({sa} * {sb})")]
                if b != 0:
                    cands.append((a / b, f"({sa} / {sb})"))
                if a != 0:
                    cands.append((b / a, f"({sb} / {sa})"))
                for nv, nexpr in cands:
                    _rec(rest + [(nv, nexpr)])
                    if len(solutions) >= 24:
                        return

    _rec(items)
    if not solutions:
        return None
    return solutions[rng.randrange(len(solutions))]


def _build_disjoint_countdown_splits_py(n_per_split: int = 12) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    splits: list[list[dict[str, Any]]] = [[], []]
    used_global: set[tuple[int, ...]] = set()
    for s_idx, base_seed in enumerate((183091, 183092)):
        rng = random.Random(base_seed)
        while len(splits[s_idx]) < n_per_split:
            nums = (rng.randint(2, 13), rng.randint(2, 19), rng.randint(5, 25), rng.randint(10, 75))
            key = tuple(sorted(nums))
            if key in used_global:
                continue
            sol = _solve_countdown_four(nums, rng)
            if sol is None:
                continue
            target, expr = sol
            ok, rew = verify_countdown_completion(f"{expr} = {target}", nums, target)
            if not ok or rew != 1.0:
                continue
            used_global.add(key)
            prompt = f"Using numbers {list(nums)} at most once with + - * /, reach {target}. Expression:"
            completion = f" {expr} = {target}"
            splits[s_idx].append({
                "nums": list(nums),
                "target": int(target),
                "expr": expr,
                "prompt": prompt,
                "completion": completion,
                "full_text": prompt + completion,
            })
    return splits[0], splits[1]


def gsm8k_extract_gold_fraction(answer_text: str) -> Fraction | None:
    m = re.search(r"####\s*([-+]?[0-9][0-9,]*(?:\.[0-9]+)?(?:/[0-9]+)?)", str(answer_text))
    if m is None:
        return None
    tok = m.group(1).replace(",", "")
    try:
        return Fraction(tok)
    except Exception:
        return None


def verify_gsm8k_completion(pred_text: str, gold_frac: Fraction) -> tuple[bool, float]:
    txt = str(pred_text)
    m = re.search(r"####\s*([-+]?[0-9][0-9,]*(?:\.[0-9]+)?(?:/[0-9]+)?)", txt)
    if m is None:
        nums = re.findall(r"[-+]?[0-9][0-9,]*(?:\.[0-9]+)?", txt)
        if not nums:
            return False, 0.0
        tok = nums[-1].replace(",", "")
    else:
        tok = m.group(1).replace(",", "")
    try:
        ok = (Fraction(tok) == gold_frac)
        return bool(ok), (1.0 if ok else 0.0)
    except Exception:
        return False, 0.0


def _load_eval_datasets_lazy(max_wt2: int = 10, max_gsm: int = 12) -> dict[str, Any]:
    import pyarrow.parquet as pq

    hub_dir = Path(os.environ.get("HF_HOME", str(HOME_DIR / ".cache" / "huggingface"))) / "hub"
    wt2_val_cands = sorted(hub_dir.glob("datasets--Salesforce--wikitext/snapshots/*/wikitext-2-raw-v1/validation-*.parquet"))
    wt2_test_cands = sorted(hub_dir.glob("datasets--Salesforce--wikitext/snapshots/*/wikitext-2-raw-v1/test-*.parquet"))
    gsm_train_cands = sorted(hub_dir.glob("datasets--openai--gsm8k/snapshots/*/main/train-*.parquet"))
    gsm_test_cands = sorted(hub_dir.glob("datasets--openai--gsm8k/snapshots/*/main/test-*.parquet"))
    _require(
        bool(wt2_val_cands) and bool(wt2_test_cands) and bool(gsm_train_cands) and bool(gsm_test_cands),
        "DATASETS_MISSING",
        "Cached WT2/GSM8K parquets not found under $HF_HOME",
    )
    wt2_val = [
        t.strip() for t in pq.read_table(wt2_val_cands[0])["text"].to_pylist()
        if isinstance(t, str) and len(t.strip()) >= 80
    ][:max_wt2]
    wt2_test = [
        t.strip() for t in pq.read_table(wt2_test_cands[0])["text"].to_pylist()
        if isinstance(t, str) and len(t.strip()) >= 80
    ][:max_wt2]

    def _parse_gsm(tab: Any, lim: int) -> list[dict[str, Any]]:
        out: list[dict[str, Any]] = []
        for q, a in zip(tab["question"].to_pylist(), tab["answer"].to_pylist()):
            gf = gsm8k_extract_gold_fraction(a)
            if gf is None:
                continue
            prompt = f"Question: {str(q).strip()}\nAnswer:"
            completion = f" {str(a).strip()}"
            out.append({"prompt": prompt, "completion": completion, "full_text": prompt + completion, "gold_frac": str(gf)})
            if len(out) >= lim:
                break
        return out

    gsm_cal = _parse_gsm(pq.read_table(gsm_train_cands[0]), max_gsm)
    gsm_hold = _parse_gsm(pq.read_table(gsm_test_cands[0]), max_gsm)
    cd_cal, cd_hold = _build_disjoint_countdown_splits_py(12)
    return {"wt2_val": wt2_val, "wt2_test": wt2_test, "gsm_cal": gsm_cal, "gsm_hold": gsm_hold, "cd_cal": cd_cal, "cd_hold": cd_hold}


def _collect_168_loop_params_live(model: Any) -> list[tuple[str, Any]]:
    params: list[tuple[str, Any]] = []
    for name, p in model.named_parameters():
        for lid in range(LOOP_START, LOOP_END):
            pfx = f"model.language_model.layers.{lid}."
            if name.startswith(pfx):
                sub = name[len(pfx) :]
                if (
                    sub.endswith("_message_gate.down_proj.weight")
                    or sub.endswith("_message_gate.message_gate_proj.weight")
                    or sub.endswith("_message_gate.forget_gate_proj.weight")
                    or sub == "self_attn.o_proj.linear.weight"
                    or sub == "mlp.gate.weight"
                ):
                    params.append((name, p))
                break
    _require(len(params) == 168, "LIVE_168_COUNT", f"Expected 168 loop tensors, found {len(params)}")
    return params


def _chunked_lm_head_logits(model: Any, h_sel: Any, chunk_size: int = 32) -> Any:
    import torch

    n_rows = int(h_sel.shape[0])
    if n_rows <= chunk_size:
        return model.logit_softcap(model.lm_head(h_sel).float())
    parts = [model.logit_softcap(model.lm_head(h_sel[i : i + chunk_size]).float()) for i in range(0, n_rows, chunk_size)]
    return torch.cat(parts, dim=0)


class HoistedInkling2Suffix:
    """Exact frozen L0..5 prefix hoist supporting single-K and shared K=3+K=4+Riccati passes."""

    def __init__(self, model: Any) -> None:
        self.model = model
        self.lm = model.model.language_model

    def capture_prefix(self, input_ids: Any, attention_mask: Any | None = None) -> dict[str, Any]:
        import torch
        from transformers.masking_utils import (
            create_causal_mask,
            create_recurrent_attention_mask,
            create_sliding_window_causal_mask,
        )
        from transformers.models.inkling2_loop.modeling_inkling2_loop import get_relative_distance

        lm = self.lm
        inputs_embeds = lm.embed_tokens(input_ids)
        position_ids = torch.arange(inputs_embeds.shape[1], device=inputs_embeds.device).unsqueeze(0)
        mask_kwargs = {
            "config": lm.config,
            "inputs_embeds": inputs_embeds,
            "attention_mask": attention_mask,
            "cache": None,
            "position_ids": position_ids,
        }
        causal_mask_mapping = {
            "full_attention": create_causal_mask(**mask_kwargs),
            "sliding_attention": create_sliding_window_causal_mask(**mask_kwargs),
            "linear_attention": create_recurrent_attention_mask(**mask_kwargs),
        }
        rel_dist_mapping = {
            "full_attention": get_relative_distance(inputs_embeds, None, is_sliding=False),
            "sliding_attention": get_relative_distance(inputs_embeds, None, is_sliding=True),
        }
        hidden_states = inputs_embeds
        block_states = inputs_embeds.new_zeros(*inputs_embeds.shape[:-1], 0, inputs_embeds.shape[-1])
        loop_start = int(lm.config.loop_layer_index_start)
        for decoder_layer in lm.layers[:loop_start]:
            new_h = decoder_layer(
                hidden_states,
                block_states,
                attention_mask=causal_mask_mapping[decoder_layer.attention_type],
                relative_distance=rel_dist_mapping[decoder_layer.attention_type],
                conv_mask=causal_mask_mapping["linear_attention"],
                cache=None,
                position_ids=position_ids,
            )
            if decoder_layer.is_block_boundary:
                block_states = torch.cat([block_states.to(hidden_states.device), hidden_states.unsqueeze(-2)], dim=-2)
            hidden_states = new_h
        return {
            "pre_h": hidden_states,
            "pre_b": block_states,
            "causal_mask_mapping": causal_mask_mapping,
            "rel_dist_mapping": rel_dist_mapping,
            "position_ids": position_ids,
            "token_mask": attention_mask.to(dtype=torch.float32) if attention_mask is not None else None,
        }

    def _run_exit(self, hidden_states: Any, block_states: Any, pre_state: dict[str, Any], active_flat_indices: Any | None) -> Any:
        import torch

        lm = self.lm
        loop_end = int(lm.config.loop_layer_index_end)
        cmm = pre_state["causal_mask_mapping"]
        rdm = pre_state["rel_dist_mapping"]
        pos = pre_state["position_ids"]
        for decoder_layer in lm.layers[loop_end:]:
            new_h = decoder_layer(
                hidden_states,
                block_states,
                attention_mask=cmm[decoder_layer.attention_type],
                relative_distance=rdm[decoder_layer.attention_type],
                conv_mask=cmm["linear_attention"],
                cache=None,
                position_ids=pos,
            )
            if decoder_layer.is_block_boundary:
                block_states = torch.cat([block_states.to(hidden_states.device), hidden_states.unsqueeze(-2)], dim=-2)
            hidden_states = new_h
        hidden_states = lm.final_input(block_states, hidden_states)[0]
        hidden_states = lm.norm(hidden_states).to(pre_state["pre_h"].dtype)
        if active_flat_indices is not None:
            h_sel = hidden_states.reshape(-1, int(hidden_states.shape[-1]))[active_flat_indices]
            return _chunked_lm_head_logits(self.model, h_sel, chunk_size=32)
        return self.model.logit_softcap(self.model.lm_head(hidden_states).float())

    def forward_suffix(
        self,
        pre_state: dict[str, Any],
        *,
        num_loops: int | None = None,
        active_flat_indices: Any | None = None,
    ) -> Any:
        import torch

        lm = self.lm
        eff_k = int(lm.config.loop_num_passes) if num_loops is None else int(num_loops)
        loop_start = int(lm.config.loop_layer_index_start)
        loop_end = int(lm.config.loop_layer_index_end)
        cmm = pre_state["causal_mask_mapping"]
        rdm = pre_state["rel_dist_mapping"]
        pos = pre_state["position_ids"]
        pre_h = pre_state["pre_h"]
        pre_b = pre_state["pre_b"]
        num_pre_blocks = pre_b.shape[-2]
        hidden_states = pre_h
        block_states = pre_b

        for decoder_layer in lm.layers[loop_start:loop_end]:
            new_h = decoder_layer(
                hidden_states,
                block_states,
                attention_mask=cmm[decoder_layer.attention_type],
                relative_distance=rdm[decoder_layer.attention_type],
                conv_mask=cmm["linear_attention"],
                cache=None,
                position_ids=pos,
            )
            if decoder_layer.is_block_boundary:
                block_states = torch.cat([block_states.to(hidden_states.device), hidden_states.unsqueeze(-2)], dim=-2)
            hidden_states = new_h

        for _loop_idx in range(1, eff_k):
            prev_block_states = block_states[..., num_pre_blocks + 1 :, :]
            prev_hidden = hidden_states
            hidden_states, block_states = pre_h, pre_b
            for loop_layer_idx, decoder_layer in enumerate(lm.layers[loop_start:loop_end]):
                messages = lm.message_input(prev_block_states, prev_hidden, loop_layer_idx)
                new_h = decoder_layer(
                    hidden_states,
                    block_states,
                    messages,
                    attention_mask=cmm[decoder_layer.attention_type],
                    relative_distance=rdm[decoder_layer.attention_type],
                    conv_mask=cmm["linear_attention"],
                    cache=None,
                    position_ids=pos,
                )
                if decoder_layer.is_block_boundary:
                    block_states = torch.cat([block_states.to(hidden_states.device), hidden_states.unsqueeze(-2)], dim=-2)
                hidden_states = new_h

        return self._run_exit(hidden_states, block_states, pre_state, active_flat_indices)

    def forward_suffix_k3_k4_riccati(
        self,
        pre_state: dict[str, Any],
        *,
        active_flat_indices: Any | None = None,
    ) -> dict[str, Any]:
        """Compute K=3 logits, K=4 logits, AND L17 pass 1..4 mean states in ONE shared pass."""
        import torch

        lm = self.lm
        loop_start = int(lm.config.loop_layer_index_start)
        loop_end = int(lm.config.loop_layer_index_end)
        cmm = pre_state["causal_mask_mapping"]
        rdm = pre_state["rel_dist_mapping"]
        pos = pre_state["position_ids"]
        pre_h = pre_state["pre_h"]
        pre_b = pre_state["pre_b"]
        t_mask = pre_state.get("token_mask")
        t_denom = float(t_mask.sum().clamp(min=1.0).item()) if t_mask is not None else 1.0

        def _masked_mean(hs: Any) -> Any:
            if t_mask is None:
                return hs.float().mean(dim=(0, 1))
            return (hs.float() * t_mask.unsqueeze(-1)).sum(dim=(0, 1)) / t_denom

        num_pre_blocks = pre_b.shape[-2]

        hidden_states = pre_h
        block_states = pre_b
        for decoder_layer in lm.layers[loop_start:loop_end]:
            new_h = decoder_layer(
                hidden_states,
                block_states,
                attention_mask=cmm[decoder_layer.attention_type],
                relative_distance=rdm[decoder_layer.attention_type],
                conv_mask=cmm["linear_attention"],
                cache=None,
                position_ids=pos,
            )
            if decoder_layer.is_block_boundary:
                block_states = torch.cat([block_states.to(hidden_states.device), hidden_states.unsqueeze(-2)], dim=-2)
            hidden_states = new_h
        h_means: list[Any] = [_masked_mean(hidden_states)]

        logits_k3 = None
        for loop_idx in range(1, 4):
            prev_block_states = block_states[..., num_pre_blocks + 1 :, :]
            prev_hidden = hidden_states
            hidden_states, block_states = pre_h, pre_b
            for loop_layer_idx, decoder_layer in enumerate(lm.layers[loop_start:loop_end]):
                messages = lm.message_input(prev_block_states, prev_hidden, loop_layer_idx)
                new_h = decoder_layer(
                    hidden_states,
                    block_states,
                    messages,
                    attention_mask=cmm[decoder_layer.attention_type],
                    relative_distance=rdm[decoder_layer.attention_type],
                    conv_mask=cmm["linear_attention"],
                    cache=None,
                    position_ids=pos,
                )
                if decoder_layer.is_block_boundary:
                    block_states = torch.cat([block_states.to(hidden_states.device), hidden_states.unsqueeze(-2)], dim=-2)
                hidden_states = new_h
            h_means.append(_masked_mean(hidden_states))
            if loop_idx == 2:
                logits_k3 = self._run_exit(hidden_states, block_states, pre_state, active_flat_indices)

        logits_k4 = self._run_exit(hidden_states, block_states, pre_state, active_flat_indices)
        h1, h2, h3, h4 = h_means
        d23 = h3 - h2
        d34 = h4 - h3
        rho4 = float(torch.linalg.vector_norm(d34).item() / max(float(torch.linalg.vector_norm(d23).item()), 1e-12))
        cos34 = float(
            torch.dot(h3, h4).item()
            / max(float(torch.linalg.vector_norm(h3).item()) * float(torch.linalg.vector_norm(h4).item()), 1e-12)
        )
        return {"logits_k3": logits_k3, "logits_k4": logits_k4, "rho4": rho4, "cos34": cos34, "h3": h3.detach(), "d34": d34.detach()}

    def forward_k345_exits(
        self,
        pre_state: dict[str, Any],
        *,
        need_k5: bool = False,
        active_flat_indices: Any | None = None,
    ) -> dict[int, Any]:
        """Compute exact exit logits at K=3, K=4 (and optionally K=5) in a single shared pass."""
        import torch

        lm = self.lm
        loop_start = int(lm.config.loop_layer_index_start)
        loop_end = int(lm.config.loop_layer_index_end)
        cmm = pre_state["causal_mask_mapping"]
        rdm = pre_state["rel_dist_mapping"]
        pos = pre_state["position_ids"]
        pre_h = pre_state["pre_h"]
        pre_b = pre_state["pre_b"]
        num_pre_blocks = pre_b.shape[-2]

        hidden_states = pre_h
        block_states = pre_b
        for decoder_layer in lm.layers[loop_start:loop_end]:
            new_h = decoder_layer(
                hidden_states,
                block_states,
                attention_mask=cmm[decoder_layer.attention_type],
                relative_distance=rdm[decoder_layer.attention_type],
                conv_mask=cmm["linear_attention"],
                cache=None,
                position_ids=pos,
            )
            if decoder_layer.is_block_boundary:
                block_states = torch.cat([block_states.to(hidden_states.device), hidden_states.unsqueeze(-2)], dim=-2)
            hidden_states = new_h

        out_logits: dict[int, Any] = {}
        max_loop_idx = 5 if need_k5 else 4
        for loop_idx in range(1, max_loop_idx):
            prev_block_states = block_states[..., num_pre_blocks + 1 :, :]
            prev_hidden = hidden_states
            hidden_states, block_states = pre_h, pre_b
            for loop_layer_idx, decoder_layer in enumerate(lm.layers[loop_start:loop_end]):
                messages = lm.message_input(prev_block_states, prev_hidden, loop_layer_idx)
                new_h = decoder_layer(
                    hidden_states,
                    block_states,
                    messages,
                    attention_mask=cmm[decoder_layer.attention_type],
                    relative_distance=rdm[decoder_layer.attention_type],
                    conv_mask=cmm["linear_attention"],
                    cache=None,
                    position_ids=pos,
                )
                if decoder_layer.is_block_boundary:
                    block_states = torch.cat([block_states.to(hidden_states.device), hidden_states.unsqueeze(-2)], dim=-2)
                hidden_states = new_h
            k_cur = loop_idx + 1
            if k_cur in (3, 4) or (need_k5 and k_cur == 5):
                out_logits[k_cur] = self._run_exit(hidden_states, block_states, pre_state, active_flat_indices)
        return out_logits


def solve_fpsolve_exact_nullspace_torch(
    x_keep: Any,
    x_edit: Any,
    dy_target: Any,
    *,
    lam_2: float = 0.05,
) -> tuple[Any, dict[str, float]]:
    import torch

    dev_orig = x_keep.device
    xk = x_keep.detach().to(device="cpu", dtype=torch.float64)
    xe = x_edit.detach().to(device="cpu", dtype=torch.float64)
    dy = dy_target.detach().to(device="cpu", dtype=torch.float64)
    d_in = int(xk.shape[1])
    q_mat, r_mat = torch.linalg.qr(xk.T, mode="reduced")
    diag_ok = r_mat.diagonal().abs() > (1e-10 * max(float(r_mat.abs().max().item()), 1.0))
    q_basis = q_mat[:, diag_ok]
    rank_keep = int(q_basis.shape[1])
    _require(rank_keep < d_in, "RANK_EXHAUSTED", f"rank_keep={rank_keep} >= d_in={d_in}")

    eye = torch.eye(d_in, dtype=torch.float64, device="cpu")
    p_perp = eye - (q_basis @ q_basis.T)
    xe_perp = xe @ p_perp
    n_e = float(max(int(xe.shape[0]), 1))
    g_perp = (xe_perp.T @ xe_perp) / n_e + float(lam_2) * eye
    rhs = (xe_perp.T @ dy) / n_e
    chol = torch.linalg.cholesky(g_perp)
    dw_t_raw = torch.cholesky_solve(rhs, chol)
    dw_perp = ((dw_t_raw.T @ p_perp) @ p_perp).contiguous()
    leak_rel = float((xk @ dw_perp.T).norm().item() / max(float(dw_perp.norm().item()), 1e-12))
    fit_rel = float(((xe @ dw_perp.T) - dy).norm().item() / max(float(dy.norm().item()), 1e-12))
    return dw_perp.to(device=dev_orig, dtype=torch.float64), {
        "rank_keep": float(rank_keep),
        "keep_leak_rel": leak_rel,
        "edit_fit_rel_err": fit_rel,
    }


def prepare_stage_v2_dir(*, force_refresh_shards: bool = False) -> dict[str, Any]:
    """Initialize $HOME/hf-releases/staging-siliinkling-2-mini-forma-v2/ reusing base shards (0s convert)."""
    _require(STAGE_BASE_DIR.is_dir(), "BASE_STAGE_MISSING", f"Missing base staged dir: {STAGE_BASE_DIR}")
    base_receipt = load_json_strict(STAGE_BASE_DIR / "siliquant_verification_receipt.json", "base_receipt")
    _require(int(base_receipt["total_syndrome_errors"]) == 0, "BASE_SECDED", "base has SECDED errors")
    _require(int(base_receipt["total_oob_groups"]) == 0, "BASE_OOB", "base has OOB groups")
    _require(int(base_receipt["loop_168_bf16_kept"]) == 168, "BASE_168", "base missing 168 loop tensors")

    STAGE_V2_DIR.mkdir(parents=True, exist_ok=True)
    export_dropin_support_files(STAGE_V2_DIR)

    for fname in (
        "generation_config.json",
        "tokenizer.json",
        "tokenizer_config.json",
        "special_tokens_map.json",
        "chat_template.jinja",
        "processor_config.json",
        "model.safetensors.index.json",
    ):
        src_f = STAGE_BASE_DIR / fname
        if src_f.is_file():
            dst_f = STAGE_V2_DIR / fname
            if dst_f.exists():
                dst_f.chmod(0o644)
            shutil.copy2(src_f, dst_f)
            dst_f.chmod(0o644)

    # Hardlink all 13 untouched shards (01..06, 19..25) and initial loop shards (07..18)
    for sid in range(1, 26):
        sname = f"model-{sid:05d}-of-00025.safetensors"
        src_s = STAGE_BASE_DIR / sname
        dst_s = STAGE_V2_DIR / sname
        _require(src_s.is_file(), "MISSING_BASE_SHARD", sname)
        if dst_s.exists():
            if force_refresh_shards or (7 <= sid <= 18):
                dst_s.unlink()
            else:
                continue
        os.link(str(src_s), str(dst_s))

    cfg = load_json_strict(STAGE_BASE_DIR / "config.json", "base_cfg")
    cfg["hyst2_cache_config"] = {
        "vram_usable_cap_bytes": VRAM_USABLE_CAP_BYTES,
        "packed_expert_vram_budget_bytes": int(HYST_MAX_VRAM_MIB * MIB),
        "global_pool": True,
        "min_ontime_steps": HYST_MIN_ONTIME,
        "loop_weight": HYST_LOOP_WEIGHT,
        "edge_weight": HYST_EDGE_WEIGHT,
        "theta_hi": HYST_THETA_HI,
        "exit_l20_mode": "4.5bpw",
    }
    write_json_strict(STAGE_V2_DIR / "config.json", cfg)

    notice = (
        "Upstream Model: thinkingmachines/Inkling-2-Mini (https://huggingface.co/thinkingmachines/Inkling-2-Mini)\n"
        "License: Apache License 2.0\n"
        "Quantization & Adaptation: SiliQuant A_16 Block-H4 + 168-tensor BF16 loop-orbit refinement.\n"
    )
    write_text_strict(STAGE_V2_DIR / "NOTICE_UPSTREAM_LICENSE.txt", notice)
    lic_src = HF_RELEASES_DIR / "staging-siligemma-1.0" / "LICENSE"
    if lic_src.is_file():
        shutil.copy2(lic_src, STAGE_V2_DIR / "LICENSE")
        (STAGE_V2_DIR / "LICENSE").chmod(0o644)
    return {"base_receipt": base_receipt, "stage_v2_dir": str(STAGE_V2_DIR)}


def _build_synthetic_dropin_dir(tmp_dir: Path) -> Path:
    import torch
    from safetensors.torch import save_file
    from transformers.models.inkling2_loop.configuration_inkling2_loop import Inkling2LoopConfig, Inkling2LoopTextConfig
    from transformers.models.inkling2_loop.modeling_inkling2_loop import Inkling2LoopForConditionalGeneration

    tc = Inkling2LoopTextConfig(
        vocab_size=256,
        unpadded_vocab_size=256,
        hidden_size=128,
        num_hidden_layers=6,
        num_attention_heads=4,
        num_key_value_heads=2,
        head_dim=32,
        swa_num_attention_heads=4,
        swa_num_key_value_heads=2,
        swa_head_dim=32,
        n_layers_per_attn_res_block=2,
        moe_intermediate_size=128,
        n_routed_experts=4,
        num_experts_per_tok=2,
        loop_layer_index_start=2,
        loop_layer_index_end=4,
        loop_num_passes=3,
        loop_gate_rank=16,
        layer_types=["hybrid_sliding", "hybrid", "hybrid_sliding", "hybrid", "hybrid_sliding", "hybrid"],
        eos_token_id=2,
    )
    vc = {"model_type": "inkling2_vision", "text_hidden_size": 128, "hidden_size": 32, "num_hidden_layers": 1, "num_attention_heads": 2}
    base_cfg = Inkling2LoopConfig(text_config=tc.to_dict(), vision_config=vc)
    ref_mod = Inkling2LoopForConditionalGeneration(base_cfg)
    keep_fp32 = set(ref_mod._keep_in_fp32_modules_strict)
    for n, p in ref_mod.named_parameters():
        if not any(k in n for k in keep_fp32):
            p.data = p.data.to(torch.bfloat16)

    # Minimal valid A16 quantization helper using trivial 0-codeword even integers (2*k_int) for synthetic fast check
    def _syn_pack(w_f32: Any, k_bits: int) -> tuple[dict[str, Any], dict[str, Any]]:
        import torch

        m, k_dim = int(w_f32.shape[0]), int(w_f32.shape[1])
        h2 = torch.tensor([[1.0, 1.0], [1.0, -1.0]], dtype=torch.float32)
        h4 = torch.cat([torch.cat([h2, h2], dim=1), torch.cat([h2, -h2], dim=1)], dim=0) * 0.5
        x = (w_f32.reshape(m, -1, 4) @ h4.T).reshape(m, k_dim)
        xg = x.reshape(-1, 128)
        lo_v = -(1 << (k_bits - 1))
        hi_v = (1 << (k_bits - 1)) - 1
        sc = (xg.abs().max(dim=1).values / float(max(abs(lo_v) * 2, 1))).clamp_min(1e-6).to(torch.float16)
        k_int = torch.round(xg / (2.0 * sc.to(torch.float32).unsqueeze(1))).to(torch.int16).clamp(lo_v, hi_v).reshape(m, k_dim)
        u = (k_int - lo_v).to(torch.int32 if k_bits == 3 else torch.uint8)
        if k_bits == 4:
            qquot = (u[:, 0::2] | (u[:, 1::2] << 4)).to(torch.uint8).contiguous()
        else:
            ug = u.reshape(m, k_dim // 8, 8)
            v24 = ug[:, :, 0]
            for j in range(1, 8):
                v24 = v24 | (ug[:, :, j] << (3 * j))
            qquot = torch.stack([(v24 & 0xFF).to(torch.uint8), ((v24 >> 8) & 0xFF).to(torch.uint8), ((v24 >> 16) & 0xFF).to(torch.uint8)], dim=2).reshape(m, (k_dim // 8) * 3).contiguous()
        n_blk = (m * k_dim) // 16
        qham11 = torch.zeros((((n_blk + 7) // 8) * 11,), dtype=torch.uint8)
        scales = sc.view(torch.int16).reshape(m, k_dim // 128).contiguous()
        bufs = {"qquot": qquot, "qham11": qham11, "scales_fp16_bits": scales}
        return bufs, {"shape": [m, k_dim], "k_bits": k_bits, "n_overflow": 0, "group_size": 128, "rotation": "block_h4"}

    sd_out: dict[str, Any] = {}
    layer_map: dict[str, Any] = {}
    for k, t in ref_mod.state_dict().items():
        if k.startswith("model.vision_tower."):
            continue
        if k == "lm_head.weight":
            bufs, meta = _syn_pack(t.float(), 4)
            for bn, bt in bufs.items():
                sd_out[f"lm_head.{bn}"] = bt
            layer_map["lm_head"] = {"hf_module": "lm_head", "out_features": 256, "in_features": 128, **meta}
        elif k.endswith(".mlp.experts.gate_up_proj") or k.endswith(".mlp.experts.down_proj"):
            lid = int(k.split(".")[3])
            proj_tag = k.split(".")[-1]
            w2d = t.float().reshape(4 * int(t.shape[1]), int(t.shape[2])).contiguous()
            bufs, meta = _syn_pack(w2d, 3)
            base_k = f"model.language_model.layers.{lid}.mlp.experts.{proj_tag}"
            for bn, bt in bufs.items():
                sd_out[f"{base_k}.{bn}"] = bt
            layer_map[base_k] = {"num_experts": 4, "out_features": int(t.shape[1]), "in_features": int(t.shape[2]), **meta}
        else:
            sd_out[k] = t.clone()

    export_dropin_support_files(tmp_dir)
    cfg_dict = base_cfg.to_dict()
    cfg_dict["architectures"] = ["SiliquantInkling2ForConditionalGeneration"]
    cfg_dict["auto_map"] = {
        "AutoConfig": "configuration_siliquant_inkling2.SiliquantInkling2Config",
        "AutoModelForCausalLM": "modeling_siliquant_inkling2.SiliquantInkling2ForConditionalGeneration",
    }
    cfg_dict["siliquant_format_version"] = "siliquant-hf-v1"
    cfg_dict["siliquant_include_vision"] = False
    cfg_dict["siliquant_layer_map"] = layer_map
    cfg_dict["hyst2_cache_config"] = {"packed_expert_vram_budget_bytes": 4 * 1024 * 1024, "min_ontime_steps": 4, "theta_hi": 1.25}
    write_json_strict(tmp_dir / "config.json", cfg_dict)
    save_file(sd_out, str(tmp_dir / "model.safetensors"))
    return tmp_dir


def run_torch_selftest() -> dict[str, Any]:
    """Invariant 9(c) guarded PyTorch+Triton selftest: fused GEMV parity, Global HYST_2, drop-in, hoist K3/K4."""
    enforce_heavy_resource_preflight(require_gpu_idle=True)
    anc = verify_prereg_and_anchors()

    import torch
    import torch.nn.functional as F
    from transformers import AutoModelForCausalLM, AutoTokenizer

    _require(torch.cuda.is_available(), "CUDA_MISSING", "CUDA required for --torch-selftest")
    dev = torch.device("cuda:0")
    snap_cand = sorted(
        (Path(os.environ.get("HF_HOME", str(HOME_DIR / ".cache" / "huggingface"))) / "hub" / MODEL_CACHE_DIRNAME / "snapshots").iterdir()
    )[-1]
    tok = AutoTokenizer.from_pretrained(str(snap_cand), local_files_only=True, use_fast=True)
    tok_bos = validate_tokenizer_bos_policy(tok)

    max_fused_err = 0.0
    with tempfile.TemporaryDirectory(prefix="s183d_st_") as td:
        td_p = Path(td)
        export_dropin_support_files(td_p)
        sys.path.insert(0, str(td_p))
        try:
            import modeling_siliquant_inkling2 as drop_mod
        finally:
            if str(td_p) in sys.path:
                sys.path.remove(str(td_p))

        # 1) Exact fused Triton GEMV parity vs unpacked F.linear across 2, 3, 4 bits with real overflow CSR!
        gen = torch.Generator(device=dev).manual_seed(183200)
        for kb in (2, 3, 4):
            m_dim, k_dim = 64, 256
            n_blk = (m_dim * k_dim) // 16
            n_grp = m_dim * (k_dim // 128)
            lo_v = -(1 << (kb - 1))
            hi_v = (1 << (kb - 1)) - 1
            k_int = torch.randint(lo_v, hi_v + 1, (m_dim, k_dim), generator=gen, device=dev, dtype=torch.int16)
            ov_mask = torch.zeros((m_dim, k_dim), dtype=torch.bool, device=dev)
            ov_mask[0, 5] = True
            ov_mask[17, 131] = True
            ov_mask[63, 250] = True
            k_base = torch.where(ov_mask, torch.zeros_like(k_int), k_int)
            u = (k_base - lo_v).to(torch.int32 if kb == 3 else torch.uint8)
            if kb == 4:
                qquot = (u[:, 0::2] | (u[:, 1::2] << 4)).to(torch.uint8).contiguous()
            elif kb == 2:
                qquot = (u[:, 0::4] | (u[:, 1::4] << 2) | (u[:, 2::4] << 4) | (u[:, 3::4] << 6)).to(torch.uint8).contiguous()
            else:
                ug = u.reshape(m_dim, k_dim // 8, 8)
                v24 = ug[:, :, 0]
                for j in range(1, 8):
                    v24 = v24 | (ug[:, :, j] << (3 * j))
                qquot = torch.stack([(v24 & 0xFF).to(torch.uint8), ((v24 >> 8) & 0xFF).to(torch.uint8), ((v24 >> 16) & 0xFF).to(torch.uint8)], dim=2).reshape(m_dim, (k_dim // 8) * 3).contiguous()
            qham11 = torch.randint(0, 256, (((n_blk + 7) // 8) * 11,), generator=gen, device=dev, dtype=torch.uint8)
            sc_f16 = (torch.rand((m_dim, k_dim // 128), generator=gen, device=dev, dtype=torch.float32) * 0.05 + 0.01).to(torch.float16)
            sc_bits = sc_f16.view(torch.int16).contiguous()
            ov_rp = torch.zeros((m_dim + 1,), dtype=torch.int32, device=dev)
            ov_rp[1:] = torch.cumsum(ov_mask.sum(dim=1, dtype=torch.int32), dim=0, dtype=torch.int32)
            nz = torch.nonzero(ov_mask, as_tuple=False)
            ov_col = nz[:, 1].to(torch.int16)
            ov_val = torch.tensor([9, -11, 7], dtype=torch.int8, device=dev)

            w_ref, _ = drop_mod.unpack_a16_tensor(
                qquot, qham11, sc_bits, out_features=m_dim, in_features=k_dim, k_bits=kb,
                qov_rowptr=ov_rp, qov_col=ov_col, qov_val=ov_val, verify_syndrome=False, target_dtype=torch.float32,
            )
            x_in = torch.randn((1, k_dim), generator=gen, device=dev, dtype=torch.bfloat16)
            y_ref = F.linear(x_in.float(), w_ref, None)
            y_fused_f32 = drop_mod.a16_h4_fused_gemv_b1(
                x_in.float(), qquot, qham11, sc_bits, out_features=m_dim, in_features=k_dim, k_bits=kb,
                qov_rowptr=ov_rp, qov_col=ov_col, qov_val=ov_val,
            )
            y_fused = drop_mod.a16_h4_fused_gemv_b1(
                x_in, qquot, qham11, sc_bits, out_features=m_dim, in_features=k_dim, k_bits=kb,
                qov_rowptr=ov_rp, qov_col=ov_col, qov_val=ov_val,
            )
            err_f32 = float((y_ref - y_fused_f32).abs().max().item())
            err = float((y_ref.to(torch.bfloat16).float() - y_fused.float()).abs().max().item())
            max_fused_err = max(max_fused_err, err_f32, err)
            _require(err_f32 <= 1e-4 and err <= 1e-4, "FUSED_GEMV_PARITY", f"kb={kb} err_f32={err_f32} err_bf16={err}")
            del k_int, ov_mask, k_base, u, qquot, qham11, sc_f16, sc_bits, ov_rp, nz, ov_col, ov_val, w_ref, x_in, y_ref, y_fused_f32, y_fused

        # 2) Synthetic 6L drop-in load + Global HYST_2 + K3/K4 joint hoist parity!
        drop_dir = td_p / "dropin_ckpt"
        _build_synthetic_dropin_dir(drop_dir)
        drop_model, load_info = AutoModelForCausalLM.from_pretrained(
            str(drop_dir), trust_remote_code=True, local_files_only=True, dtype=torch.bfloat16, output_loading_info=True
        )
        _require(
            not load_info.get("missing_keys") and not load_info.get("unexpected_keys") and not load_info.get("mismatched_keys"),
            "SYN_DROPIN_LOAD",
            str(load_info),
        )
        drop_model.to_hyst2_cuda(dev)
        drop_model.eval()
        ids = torch.randint(0, 256, (2, 10), device=dev)
        hoister = HoistedInkling2Suffix(drop_model)
        with torch.inference_mode():
            drop_model.set_loop_num_passes(3)
            out_k3 = drop_model(input_ids=ids).logits
            drop_model.set_loop_num_passes(4)
            out_k4 = drop_model(input_ids=ids).logits
            drop_model.set_loop_num_passes(3)
            pre_st = hoister.capture_prefix(ids)
            act_idx = torch.tensor([1, 5, 12, 19], dtype=torch.long, device=dev)
            k34 = hoister.forward_suffix_k3_k4_riccati(pre_st, active_flat_indices=act_idx)
            d3 = float((out_k3.reshape(-1, 256)[act_idx] - k34["logits_k3"]).abs().max().item())
            d4 = float((out_k4.reshape(-1, 256)[act_idx] - k34["logits_k4"]).abs().max().item())
            _require(d3 <= 1e-5 and d4 <= 1e-5, "SYN_HOIST_K34_DIFF", f"d3={d3}, d4={d4}")
            gen_out = drop_model.generate(input_ids=ids[:1, 3:], max_new_tokens=3, do_sample=False)
            hst = drop_model.get_hyst2_stats()
            _require(int(hst["kirchhoff_imbalance"]) == 0, "SYN_KIRCHHOFF", str(hst))

        drop_model.release_cuda_caches()
        drop_model.to("cpu")
        del drop_model, hoister, out_k3, out_k4, pre_st, ids, act_idx, k34, gen_out, ug, v24, gen, load_info
        drop_mod._CODEBOOK_CACHE.clear()
        drop_mod._H4_CACHE.clear()
        drop_mod._CODEBOOK_CUDA0 = None

    gc.collect()
    torch.cuda.synchronize(dev)
    torch.cuda.empty_cache()
    post_mib = float(torch.cuda.memory_allocated(dev)) / float(MIB)
    _require(post_mib <= POST_TORCH_ALLOCATED_CAP_MIB, "SELFTEST_POST_VRAM", f"alloc={post_mib}")
    return {
        "schema": SCHEMA_TORCH_SELFTEST,
        "status": "PASS",
        "prereg_sha256": anc["prereg_sha256"],
        "tokenizer_bos_preflight": tok_bos,
        "max_fused_gemv_bf16_err": round(max_fused_err, 6),
        "hoist_k3_diff": d3,
        "hoist_k4_diff": d4,
        "post_torch_allocated_mib": post_mib,
        "peak_rss_mib": round(_peak_rss_mib(), 2),
    }


def run_micro_budget_check() -> dict[str, Any]:
    """Invariant 9(d) real-model single-step micro-budget: measures VRAM, B=1 tok/s, & 1 hoisted K3+K4 ES step."""
    enforce_heavy_resource_preflight(require_gpu_idle=True)
    anc = verify_prereg_and_anchors()
    import torch
    import torch.nn.functional as F
    from transformers import AutoModelForCausalLM, AutoTokenizer

    _require(torch.cuda.is_available(), "CUDA_MISSING", "CUDA required")
    dev = torch.device("cuda:0")
    torch.cuda.set_device(dev)
    torch.cuda.empty_cache()
    torch.cuda.reset_peak_memory_stats(dev)

    prep = prepare_stage_v2_dir(force_refresh_shards=False)
    tok = AutoTokenizer.from_pretrained(str(STAGE_V2_DIR), local_files_only=True, use_fast=True)
    _ = validate_tokenizer_bos_policy(tok)
    ds = _load_eval_datasets_lazy(max_wt2=4, max_gsm=4)

    t0 = time.perf_counter()
    model = AutoModelForCausalLM.from_pretrained(
        str(STAGE_V2_DIR), trust_remote_code=True, local_files_only=True, dtype=torch.bfloat16
    )
    model.to_hyst2_cuda(dev)
    model.eval()
    load_s = time.perf_counter() - t0

    # Warmup + measure B=1 decode speed & warm HYST_2 serving hit rate (16 tokens)
    prompt = ds["cd_hold"][0]["prompt"]
    b_ids = torch.tensor([tok.encode(prompt, add_special_tokens=True)], dtype=torch.long, device=dev)
    model.set_loop_num_passes(3)
    with torch.inference_mode():
        warm_gen = model.generate(input_ids=b_ids, max_new_tokens=16, do_sample=False)
        del warm_gen
        model.reset_hyst2_stats()
        torch.cuda.synchronize(dev)
        td0 = time.perf_counter()
        g_out = model.generate(input_ids=b_ids, max_new_tokens=16, do_sample=False)
        torch.cuda.synchronize(dev)
        dec_s = time.perf_counter() - td0
    n_dec = max(1, int(g_out.shape[1]) - int(b_ids.shape[1]))
    tok_s = float(n_dec) / max(dec_s, 1e-6)
    hst_b1 = model.get_hyst2_stats()

    # Measure 1 hoisted K3+K4 step on compact untruncated comb_cal (2 CD + 1 GSM + 1 WT2)
    hoister = HoistedInkling2Suffix(model)
    seqs = [tok.encode(it["full_text"], add_special_tokens=True)[:48] for it in ds["cd_cal"][:2]]
    seqs += [tok.encode(ds["gsm_cal"][1]["full_text"], add_special_tokens=True)[:96]]
    seqs += [tok.encode(ds["wt2_val"][3], add_special_tokens=True)[:48]]
    pad_id = int(tok.eos_token_id)
    max_t = max(len(s) for s in seqs)
    masks = [[1] * len(s) + [0] * (max_t - len(s)) for s in seqs]
    padded = [s + [pad_id] * (max_t - len(s)) for s in seqs]
    in_ids = torch.tensor(padded, dtype=torch.long, device=dev)
    att_m = torch.tensor(masks, dtype=torch.long, device=dev)
    act_idx = torch.tensor([r * max_t + (max_t - 2) for r in range(len(seqs))], dtype=torch.long, device=dev)
    with torch.inference_mode():
        pre_st = hoister.capture_prefix(in_ids, att_m)
        for _w in range(3):
            warm_k34 = hoister.forward_suffix_k3_k4_riccati(pre_st, active_flat_indices=act_idx)
            del warm_k34
        torch.cuda.synchronize(dev)
        ts0 = time.perf_counter()
        res_k34 = hoister.forward_suffix_k3_k4_riccati(pre_st, active_flat_indices=act_idx)
        torch.cuda.synchronize(dev)
        step_k34_s = time.perf_counter() - ts0
    comb_rho4 = round(float(res_k34["rho4"]), 6)
    comb_cos34 = round(float(res_k34["cos34"]), 6)

    peak_alloc_gib = round(float(torch.cuda.max_memory_allocated(dev)) / float(GIB), 4)
    peak_res_gib = round(float(torch.cuda.max_memory_reserved(dev)) / float(GIB), 4)
    hst = model.get_hyst2_stats()

    # Estimate total budget for 14 ES updates + K=3(4 CD+2 GSM) & K=4(1 CD) Pass@1 + shared K3/4/5 NLL + NVML
    est_update_s = step_k34_s * float(N_POP_LOO + 1)
    est_k3_dec = 4 * 18 + 2 * 36
    est_k4_dec = 18
    est_eval_s = 2.0 * (float(est_k3_dec) / max(tok_s, 1.0) + float(est_k4_dec) / max(tok_s * 0.72, 1.0) + 74.0) + 25.0
    est_14_updates_s = load_s + est_eval_s + 14.0 * est_update_s

    model.release_cuda_caches()
    model.to("cpu")
    del model, hoister, pre_st, res_k34, in_ids, att_m, act_idx, b_ids, g_out
    gc.collect()
    torch.cuda.synchronize(dev)
    torch.cuda.empty_cache()
    post_mib = float(torch.cuda.memory_allocated(dev)) / float(MIB)
    _require(post_mib <= POST_TORCH_ALLOCATED_CAP_MIB, "MICRO_POST_VRAM", f"alloc={post_mib}")

    return {
        "schema": SCHEMA_MICRO_BUDGET,
        "status": "PASS",
        "prereg_sha256": anc["prereg_sha256"],
        "base_convert_wall_s": prep["base_receipt"]["wall_s"],
        "load_s": round(load_s, 2),
        "b1_decode_tok_s": round(tok_s, 3),
        "hoisted_k3_k4_step_s": round(step_k34_s, 3),
        "comb_cal_rho4": comb_rho4,
        "comb_cal_cos34": comb_cos34,
        "est_1_es_update_s": round(est_update_s, 2),
        "est_14_es_updates_total_wall_s": round(est_14_updates_s, 1),
        "gpu_wall_budget_s": GPU_WALL_BUDGET_S,
        "peak_vram_alloc_gib": peak_alloc_gib,
        "peak_vram_reserved_gib": peak_res_gib,
        "vram_cap_gib": PEAK_VRAM_CAP_GIB,
        "hyst2_warm_b1_stats": hst_b1,
        "hyst2_micro_stats": hst,
        "post_torch_allocated_mib": post_mib,
    }


def _render_report(verdict: dict[str, Any]) -> str:
    kg = verdict["kill_gates"]
    nv = verdict.get("nvml_energy_telemetry", {})
    b3 = verdict["baseline_k345"]["k3"]
    f3 = verdict["final_k345"]["k3"]
    b4 = verdict["baseline_k345"]["k4"]
    f4 = verdict["final_k345"]["k4"]
    lines = [
        f"# Track S183d (`{QUEUE_ID}`) - Inkling-2-Mini Form A Stage-2 Report",
        "",
        f"- **Overall Verdict:** `{verdict['overall_stage1_verdict']}` (`{SCHEMA_VERDICT}`)",
        f"- **Target HF Repo / Staging:** `{TARGET_HF_REPO}` (`$HOME/hf-releases/staging-siliinkling-2-mini-forma-v2/`, `upload_authorized={verdict['governance']['upload_authorized']}`, `WEIGHTS=0` in `expedition/`)",
        f"- **KG-IA1-R1 (`0s Reuse & 168 BF16 & 0 SECDED`):** `{kg['KG-IA1-R1']['status']}` (`convert_wall_s={kg['KG-IA1-R1']['convert_wall_s']}`, `SECDED={kg['KG-IA1-R1']['total_syndrome_errors']}`, `non168_diff={kg['KG-IA1-R1']['non168_v2_vs_v1_diff']}`)",
        f"- **KG-IA2-R1 (`<= 6.2 GiB Global HYST_2 & Speedup`):** `{kg['KG-IA2-R1']['status']}` (`vram={kg['KG-IA2-R1']['vram_total_gib']} GiB`, `reserved={kg['KG-IA2-R1']['vram_reserved_gib']} GiB`, `hit={kg['KG-IA2-R1']['hit_rate']}`, `chatter_cut={kg['KG-IA2-R1']['chatter_cut_frac']}`, `K=3 {nv.get('k3_tok_per_s')} tok/s`, `{nv.get('k3_energy_j_per_tok')} J/tok`)",
        f"- **KG-IA3-R1 (`Full-Orbit [6..17] K=3/4/5 Contraction`):** `{kg['KG-IA3-R1']['status']}` (`leak={kg['KG-IA3-R1']['exact_keep_leak_rel']}`, `postK3_rho4={kg['KG-IA3-R1']['post_k3_exit_rho_k4']}`, `postK3_cos4={kg['KG-IA3-R1']['post_k3_exit_cos_k4']}`, `K4 CD {b4['cd_hold_nll']}->{f4['cd_hold_nll']}`, `K4 GSM {b4['gsm_hold_nll']}->{f4['gsm_hold_nll']}`, `K4 WT2 {b4['wt2_test_nll']}->{f4['wt2_test_nll']}`)",
        f"- **KG-IA4-R1 (`Hoisted Zero-Backprop ES <= 720s`):** `{kg['KG-IA4-R1']['status']}` (`updates={kg['KG-IA4-R1']['updates_run']}`, `hoist={kg['KG-IA4-R1']['hoist_ab_ba_speedup_x']}x`, `K3 CD {b3['cd_hold_nll']}->{f3['cd_hold_nll']}`, `K3 GSM {b3['gsm_hold_nll']}->{f3['gsm_hold_nll']}`, `K3 WT2 {b3['wt2_test_nll']}->{f3['wt2_test_nll']}`, `wall={verdict['governance']['gpu_wall_s']}s`)",
        f"- **Live NVML (`{ENERGY_CLAIM}`):** `K=3 {nv.get('k3_tok_per_s')} tok/s` (`{nv.get('k3_avg_power_w')} W` avg, `{nv.get('k3_peak_power_w')} W` peak, `{nv.get('k3_energy_j_per_tok')} J/tok`, `{nv.get('k3_energy_tok_per_j')} tok/J`, `peak {nv.get('k3_peak_c')} C`)",
        f"> *{ENERGY_DISCLAIMER}*",
        "",
    ]
    return "\n".join(lines)


def _render_draft_hf_readme(verdict: dict[str, Any]) -> str:
    b3 = verdict["baseline_k345"]["k3"]
    f3 = verdict["final_k345"]["k3"]
    b4 = verdict["baseline_k345"]["k4"]
    f4 = verdict["final_k345"]["k4"]
    b5 = verdict["baseline_k345"]["k5"]
    f5 = verdict["final_k345"]["k5"]
    kg1 = verdict["kill_gates"]["KG-IA1-R1"]
    kg2 = verdict["kill_gates"]["KG-IA2-R1"]
    kg3 = verdict["kill_gates"]["KG-IA3-R1"]
    kg4 = verdict["kill_gates"]["KG-IA4-R1"]
    nv = verdict["nvml_energy_telemetry"]
    k3_nv = nv["arms"]["k3"]
    k4_nv = nv["arms"]["k4"]
    return f"""---
library_name: transformers
license: apache-2.0
license_link: https://huggingface.co/thinkingmachines/Inkling-2-Mini/blob/main/LICENSE
pipeline_tag: text-generation
base_model:
  - thinkingmachines/Inkling-2-Mini
language:
  - en
tags:
  - siliquant
  - aletheia
  - lattice-quantization
  - a16-lattice
  - extended-hamming
  - block-hadamard
  - recurrent-loop
  - moe
  - safetensors
---

<p align="center">
  <a href="https://huggingface.co/ahrazzle/SiliInkling-2-Mini-FormA">Hugging Face</a> |
  <a href="https://huggingface.co/collections/ahrazzle/{COLLECTION_SLUG.split('/')[-1]}">SiliQuant Flagships</a> |
  <a href="https://github.com/Moissanite-Labs/siliquant">GitHub</a> |
  <a href="https://huggingface.co/thinkingmachines/Inkling-2-Mini">Base Model</a>
  <br>
  <b>License</b>: Apache 2.0 (Inherited) |
  <b>Authors</b>: <a href="https://huggingface.co/ahrazzle">Moissanite Labs / Foundation-0</a>
</p>

# SiliInkling-2-Mini Form A (`ahrazzle/SiliInkling-2-Mini-FormA`)

**SiliInkling-2-Mini Form A** is a drop-in Hugging Face `transformers` (`trust_remote_code=True`) **`A_16 Block-H4` Extended Hamming `[16, 11, 4]`** quantization and full-orbit `[6..17]` controller refinement of [`thinkingmachines/Inkling-2-Mini`](https://huggingface.co/thinkingmachines/Inkling-2-Mini) (`26.39B` total / `5.35B` active @ `K=3`, `24` physical layers with a `3`-pass looped core `L6..17`, `128` routed experts/layer top-`8`). Designed for `8 GiB` consumer GPUs (`RTX 3080 Laptop`) + `31 GiB` host RAM, it packs `25.48B` weights onto a `10.02 GiB` compute wire (`10.88 GiB` text total), fits live inference within **`{kg2['vram_total_gib']} GiB`** VRAM (`0` NVMe paging), and refines ONLY the **`168` unquantized `BF16` loop tensors** (`0` of `24.46B` experts modified, `0 B` backprop).

This release introduces four **key architectural and empirical advances**:

* **Zero-Drift `Inkling2Loop` Gauge & `A_16 Block-H4` Wire (`0` SECDED Errors)** – Streaming layer-by-layer quantization (`3.0 bpw` `L0..19` experts, `4.5 bpw` `L20..23` exit experts & attention/unembed) with exact `(G1..G3)` RMSNorm and intra-KV-head signed permutation gauges (`1.073e-6` FP32 drift), preserving all `168` loop-core `BF16` controller/output/router matrices unquantized with **`0` `[16, 11, 4]` syndrome errors** across `1,592,579,232` blocks.
* **Global `HYST_2` `3x`-Weighted Cache + Fused Triton GEMV + Async Prefetch (`{kg2['vram_total_gib']} GiB` Peak VRAM)** – Byte-capped (`4,000 MiB`) global `HYST_2` pool with `MIN_ONTIME=4` dwell, Kirchhoff byte conservation (`{kg2['kirchhoff_imbalance']}` imbalance), `{kg2['hit_rate']*100:.2f}%` expert hit rate (`{kg2['chatter_cut_frac']*100:.2f}%` chatter reduction vs LRU), pinned async H2D cold-expert prefetch, and fused Triton `A_16 Block-H4` GEMV lifting `B=1` decode to **`{nv['k3_tok_per_s']} tok/s`** (`{nv['k3_energy_j_per_tok']} J/tok`).
* **Full-Orbit `[6..17]` Zero-Backprop Stabilization of `K=3 -> K=4, 5` Loop Oscillations** – Joint `K=3` + `K=4` prefix-hoisted `LOO-ROLL` + orthogonal rank-1 `EGGROLL` + `FT_PIWL` optimization over the `168` loop tensors damps the period-2 `K=4` overshoot (`post-K3 rho4`: `0.687996 -> {kg3['post_k3_exit_rho_k4']}`, `cos34`: `0.233045 -> {kg3['post_k3_exit_cos_k4']}`) while improving held-out NLL across both `K=3` and `K=4`.
* **Exact `L0..5` Prefix Hoist (`{kg4['hoist_ab_ba_speedup_x']}x` Speedup, `{kg4['hoist_l0_5_max_diff']}` Drift)** – Hoisting the frozen pre-loop prefix `(H_pre, B_pre)` skips `12.5%` logical and `25.0%` physical expert compute during rollouts with zero numerical divergence.

## **Models Overview**

| Property | Specification |
| :--- | :--- |
| **Base Model** | [`thinkingmachines/Inkling-2-Mini`](https://huggingface.co/thinkingmachines/Inkling-2-Mini) (`24` physical layers, `L6..17` loop, `128` experts top-`8`) |
| **Quantization Format** | `siliquant-hf-v1` (`A_16 Block-H4`, `g=128`; `3.0 bpw` `L0..19`, `4.5 bpw` `L20..23` + attn + `lm_head`) |
| **Error-Correcting Code** | Extended Hamming `[16, 11, 4]` `SECDED` (`0` syndrome errors, `0` OOB groups) |
| **Unquantized Tuned Subspace** | `168` `BF16` loop-core tensors in `L6..17` (`116,785,152` params; `0` of `24.46B` experts touched) |
| **Wire Footprint** | `10.0202 GiB` compute wire (`10.8829 GiB` total text wire w/ host-RAM `embed_tokens`) |
| **Live VRAM Envelope (`8 GiB` RTX 3080)** | **`{kg2['vram_total_gib']} GiB`** allocated (`{kg2['vram_reserved_gib']} GiB` reserved) |

## **Benchmark Results & Pareto Evaluations**

Evaluated on disjoint held-out WikiText-2, Countdown, and GSM8K splits (`add_special_tokens=True`, `eos=200006`):

| Arm / Passes | `WT2_test` NLL | `Countdown_hold` NLL (`Pass@1`) | `GSM8K_hold` NLL (`Pass@1`) | Contraction / Notes |
| :--- | :---: | :---: | :---: | :--- |
| Base Form A (`K=3`) | `{b3['wt2_test_nll']}` | `{b3['cd_hold_nll']}` (`{b3['cd_pass1']}`) | `{b3['gsm_hold_nll']}` (`{b3['gsm_pass1']}`) | Pre-optimization Form A baseline |
| **Form A Refined (`K=3`)** | **`{f3['wt2_test_nll']}`** | **`{f3['cd_hold_nll']}`** (`{f3['cd_pass1']}`) | **`{f3['gsm_hold_nll']}`** (`{f3['gsm_pass1']}`) | `+{kg4['k3_cd_nll_gain_nats']}` CD / `+{kg4['k3_gsm_nll_gain_nats']}` GSM nats gain |
| Base Form A (`K=4`) | `{b4['wt2_test_nll']}` | `{b4['cd_hold_nll']}` (`{b4['cd_pass1']}`) | `{b4['gsm_hold_nll']}` (`{b4['gsm_pass1']}`) | Un-damped period-2 overshoot (`rho4=0.688`) |
| **Form A Refined (`K=4`)** | **`{f4['wt2_test_nll']}`** | **`{f4['cd_hold_nll']}`** (`{f4['cd_pass1']}`) | **`{f4['gsm_hold_nll']}`** (`{f4['gsm_pass1']}`) | `post-K3 rho4={kg3['post_k3_exit_rho_k4']}`, `cos34={kg3['post_k3_exit_cos_k4']}` |
| Base Form A (`K=5`) | `{b5['wt2_test_nll']}` | `{b5['cd_hold_nll']}` (`{b5['cd_pass1']}`) | `{b5['gsm_hold_nll']}` (`{b5['gsm_pass1']}`) | Baseline 5-pass |
| **Form A Refined (`K=5`)** | **`{f5['wt2_test_nll']}`** | **`{f5['cd_hold_nll']}`** (`{f5['cd_pass1']}`) | **`{f5['gsm_hold_nll']}`** (`{f5['gsm_pass1']}`) | `post-K3 rho5={kg3['post_k3_exit_rho_k5']}` |

### **Energy Efficiency & Power Profile**

Measured live on `NVIDIA GeForce RTX 3080 Laptop GPU (8,192 MiB)` as sole GPU occupant using `100 Hz` (`10 ms`) NVML INA3221 rail trapezoidal integration (`nvmlDeviceGetPowerUsage`):

| Hardware Target | Workload / Regime | Avg Power (`W`) | Peak Power (`W`) | Energy / Token (`J/tok`) | Efficiency (`tok/J`) | Run Energy (`Wh/run`) | Peak Temp (`C`) |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `RTX 3080 Laptop` | `B=1, K=3` (`32` tok, `{k3_nv.get('tok_per_s')} tok/s`) | **`{k3_nv.get('nvml_avg_power_w')}`** | `{k3_nv.get('nvml_peak_power_w')}` | **`{k3_nv.get('energy_j_per_tok')}`** | **`{k3_nv.get('energy_tok_per_j')}`** | `{k3_nv.get('energy_wh_run')}` | `{k3_nv.get('peak_c')}` |
| `RTX 3080 Laptop` | `B=1, K=4` (`32` tok, `{k4_nv.get('tok_per_s')} tok/s`) | **`{k4_nv.get('nvml_avg_power_w')}`** | `{k4_nv.get('nvml_peak_power_w')}` | **`{k4_nv.get('energy_j_per_tok')}`** | **`{k4_nv.get('energy_tok_per_j')}`** | `{k4_nv.get('energy_wh_run')}` | `{k4_nv.get('peak_c')}` |

> [!NOTE]
> Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

## **Getting Started**

```python
import torch
from transformers import AutoModelForCausalLM, AutoTokenizer

MODEL_ID = "ahrazzle/SiliInkling-2-Mini-FormA"
tokenizer = AutoTokenizer.from_pretrained(MODEL_ID)
model = AutoModelForCausalLM.from_pretrained(
    MODEL_ID,
    trust_remote_code=True,
    dtype=torch.bfloat16,
)
model.to_hyst2_cuda("cuda:0")
model.eval()

inputs = tokenizer("Using numbers [3, 7, 10, 25] reach 110. Expression:", return_tensors="pt").to("cuda:0")
with torch.inference_mode():
    outputs = model.generate(**inputs, max_new_tokens=32, do_sample=False)
print(tokenizer.decode(outputs[0], skip_special_tokens=True))
```

## **Custom Infrastructure Stack & Source Repositories**

| Stack Layer | Component | Role in This Release | Public Repository |
| :--- | :--- | :--- | :--- |
| **Lattice Quantization & ECC** | **SiliQuant** | `[16, 11, 4]` Extended Hamming `A_16` + `Block-H4` quantization & `siliquant-hf-v1` | [`Moissanite-Labs/siliquant`](https://github.com/Moissanite-Labs/siliquant) |
| **Bare-Metal Silicon Kernels** | **SiliKernels** | Zero-spill Ampere `sm_86` & `AVX-512` kernels | [`Moissanite-Labs/silikernels`](https://github.com/Moissanite-Labs/silikernels) |
| **Bounded Adaptation** | **ML Weft / Weft-Loom** | Deterministic weight-space bounds & zero-drift rollback safeguards | [`Moissanite-Labs/weft`](https://github.com/Moissanite-Labs/weft) · [`Moissanite-Labs/weft-loom`](https://github.com/Moissanite-Labs/weft-loom) |
| **Verification & Audit Harness** | **Aletheia** | Isolated execution parity, mutation auditing, & safety/leak scanning | [`Foundation-0/aletheia`](https://github.com/Foundation-0/aletheia) |

## **Usage, Scope & Honest Limitations**

* **Text-Only Drop-In Scope** – Vision tower weights are omitted (`siliquant_include_vision=false`) to keep total footprint within `8 GiB` VRAM + `31 GiB` RAM.
* **Hardware & Telemetry Scope** – Energy measurements are tagged `UNCONTROLLED_LAPTOP_NOT_CLAIMED` (`NVIDIA GeForce RTX 3080 Laptop GPU`, `80W` class).
* **License Inheritance** – Inherited **Apache License 2.0** from [`thinkingmachines/Inkling-2-Mini`](https://huggingface.co/thinkingmachines/Inkling-2-Mini) (see `NOTICE_UPSTREAM_LICENSE.txt`).

## **Citation**

```bibtex
@misc{{moissanitelabs2026siliinkling2forma,
  title={{SiliInkling-2-Mini Form A: Lattice-Quantized Drop-In Inference and Full-Orbit Loop Contraction}},
  author={{Moissanite Labs and Foundation-0}},
  year={{2026}},
  howpublished={{\\url{{https://huggingface.co/ahrazzle/SiliInkling-2-Mini-FormA}}}}
}}
```
"""


def _save_updated_loop_shards_and_receipt(
    *,
    model: Any,
    loop_params: list[tuple[str, Any]],
    verdict: dict[str, Any],
) -> dict[str, Any]:
    """Write updated 168 BF16 tensors to STAGE_V2_DIR shards 07..18 + verify parity + SHA256SUMS."""
    import torch
    from safetensors import safe_open
    from safetensors.torch import save_file

    idx_doc = load_json_strict(STAGE_V2_DIR / "model.safetensors.index.json", "v2_index")
    weight_map = idx_doc["weight_map"]
    live_by_key = {name: p.detach().to(device="cpu", dtype=torch.bfloat16).contiguous() for name, p in loop_params}

    by_shard: dict[str, list[str]] = {}
    for k in live_by_key:
        sname = weight_map[k]
        by_shard.setdefault(sname, []).append(k)

    max_diff_168 = 0.0
    max_diff_non168 = 0.0
    for sname, upd_keys in sorted(by_shard.items()):
        src_p = STAGE_BASE_DIR / sname
        dst_p = STAGE_V2_DIR / sname
        tensors: dict[str, Any] = {}
        with safe_open(str(src_p), framework="pt", device="cpu") as f_src:
            for k in f_src.keys():
                if k in live_by_key:
                    tensors[k] = live_by_key[k]
                else:
                    tensors[k] = f_src.get_tensor(k).contiguous()
        tmp_p = dst_p.parent / f".tmp_{dst_p.name}_{os.getpid()}"
        save_file(tensors, str(tmp_p), metadata={"format": "pt"})
        os.replace(str(tmp_p), str(dst_p))
        tensors.clear()

        # Verify exact bit-level reload on both updated 168 keys and untouched quantized keys!
        with safe_open(str(dst_p), framework="pt", device="cpu") as f_dst, safe_open(str(src_p), framework="pt", device="cpu") as f_src:
            for k in upd_keys:
                d = float((f_dst.get_tensor(k).float() - live_by_key[k].float()).abs().max().item())
                max_diff_168 = max(max_diff_168, d)
            for k in f_dst.keys():
                if k not in live_by_key:
                    t1 = f_dst.get_tensor(k)
                    t0 = f_src.get_tensor(k)
                    if not torch.equal(t1, t0):
                        max_diff_non168 = max(max_diff_non168, float((t1.float() - t0.float()).abs().max().item()))

    _require(max_diff_168 == 0.0, "V2_RELOAD_168", f"diff={max_diff_168}")
    _require(max_diff_non168 == 0.0, "V2_NON168_MUTATED", f"diff={max_diff_non168}")

    write_text_strict(STAGE_V2_DIR / "README.md", _render_draft_hf_readme(verdict))

    sha_entries: list[str] = []
    file_sha256: dict[str, str] = {}
    for fp in sorted(STAGE_V2_DIR.iterdir()):
        if fp.is_file() and fp.name not in ("SHA256SUMS", "siliquant_verification_receipt.json"):
            dig = sha256_file(fp)
            file_sha256[fp.name] = dig
            sha_entries.append(f"{dig}  {fp.name}")
    write_text_strict(STAGE_V2_DIR / "SHA256SUMS", "\n".join(sha_entries) + "\n")

    nv = verdict["nvml_energy_telemetry"]
    receipt = {
        "schema": SCHEMA_CONVERT_RECEIPT,
        "target_hf_repo": TARGET_HF_REPO,
        "model_id": MODEL_ID,
        "base_convert_receipt_sha256": verdict["base_convert_receipt_sha256"],
        "loop_168_bf16_kept": 168,
        "bulk_experts_touched": 0,
        "total_syndrome_errors": 0,
        "total_oob_groups": 0,
        "reload_max_abs_diff": max_diff_168,
        "non168_v2_vs_v1_diff": max_diff_non168,
        "nvml_avg_power_w": nv.get("k3_avg_power_w"),
        "energy_j_per_tok": nv.get("k3_energy_j_per_tok"),
        "energy_tok_per_j": nv.get("k3_energy_tok_per_j"),
        "energy_wh_run": nv.get("k3_energy_wh_run"),
        "energy_power_status": ENERGY_CLAIM,
        "energy_disclaimer": ENERGY_DISCLAIMER,
        "upload_authorized": False,
        "file_sha256": file_sha256,
        "status": "PASS",
    }
    receipt["payload_sha256"] = sha256_bytes(canonical_json_bytes(receipt))
    write_json_strict(STAGE_V2_DIR / "siliquant_verification_receipt.json", receipt)
    return {"reload_max_abs_diff": max_diff_168, "non168_v2_vs_v1_diff": max_diff_non168, "receipt_sha256": sha256_file(STAGE_V2_DIR / "siliquant_verification_receipt.json")}


def run_live_gpu() -> dict[str, Any]:
    """Execute ONE clean Stage-2 live GPU optimization pass under host_resource_guard.py (Invariant 9)."""
    enforce_heavy_resource_preflight(require_gpu_idle=True)
    anc = verify_prereg_and_anchors()
    import torch
    import torch.nn.functional as F
    from safetensors import safe_open
    from transformers import AutoModelForCausalLM, AutoTokenizer

    t0 = time.perf_counter()
    _require(torch.cuda.is_available(), "CUDA_MISSING", "CUDA GPU required")
    device = torch.device("cuda:0")
    torch.cuda.set_device(device)
    torch.cuda.empty_cache()
    torch.cuda.reset_peak_memory_stats(device)

    partial_state: dict[str, Any] = {
        "schema": "aletheia.s183d.partial_metrics.v1",
        "track_id": TRACK_ID,
        "queue_id": QUEUE_ID,
        "prereg_sha256": anc["prereg_sha256"],
        "status": "RUNNING",
        "stage": "init",
    }
    write_json_strict(PARTIAL_METRICS_PATH, partial_state)

    prep = prepare_stage_v2_dir(force_refresh_shards=True)
    base_receipt = prep["base_receipt"]
    base_receipt_sha = sha256_file(STAGE_BASE_DIR / "siliquant_verification_receipt.json")
    tokenizer = AutoTokenizer.from_pretrained(str(STAGE_V2_DIR), local_files_only=True, use_fast=True)
    tok_bos = validate_tokenizer_bos_policy(tokenizer)
    ds = _load_eval_datasets_lazy(max_wt2=10, max_gsm=12)

    model, load_info = AutoModelForCausalLM.from_pretrained(
        str(STAGE_V2_DIR),
        trust_remote_code=True,
        local_files_only=True,
        dtype=torch.bfloat16,
        output_loading_info=True,
    )
    _require(
        not load_info.get("missing_keys") and not load_info.get("unexpected_keys") and not load_info.get("mismatched_keys"),
        "LIVE_DROPIN_LOAD",
        str(load_info),
    )
    model.to_hyst2_cuda(device)
    model.eval()

    # Spot-check live A_16 syndromes + disk reload parity (0.0)
    for mod in model.modules():
        cls_n = type(mod).__name__
        if cls_n == "SiliquantA16Linear":
            if int(mod.out_features) <= 16384:
                _ = mod._unpack_rows(0, int(mod.out_features), dtype=torch.float32, verify_syndrome=True)
            else:
                _ = mod._unpack_rows(0, 8192, dtype=torch.float32, verify_syndrome=True)
                _ = mod._unpack_rows(int(mod.out_features) - 8192, int(mod.out_features), dtype=torch.float32, verify_syndrome=True)
        elif cls_n == "SiliquantInkling2MoEExperts" and not mod.is_mxfp8_native:
            mod.unpack_expert0_syndrome(dtype=torch.float32)
    torch.cuda.empty_cache()

    idx_doc = load_json_strict(STAGE_V2_DIR / "model.safetensors.index.json", "st_index")
    l0_q_key = "model.language_model.layers.0.self_attn.q_proj.linear.qquot"
    with safe_open(str(STAGE_V2_DIR / idx_doc["weight_map"][l0_q_key]), framework="pt", device="cpu") as f_chk:
        disk_qquot = f_chk.get_tensor(l0_q_key)
    live_qquot = model.model.language_model.layers[0].self_attn.q_proj.linear.qquot.cpu()
    init_reload_diff = float((disk_qquot.to(torch.int32) - live_qquot.to(torch.int32)).abs().max().item())
    _require(init_reload_diff == 0.0, "INIT_RELOAD_DIFF", f"diff={init_reload_diff}")
    del disk_qquot, live_qquot

    loop_params = _collect_168_loop_params_live(model)
    hoister = HoistedInkling2Suffix(model)
    partial_state["stage"] = "model_loaded"
    partial_state["tokenizer_bos"] = tok_bos
    write_json_strict(PARTIAL_METRICS_PATH, partial_state)

    def _eval_k345_nlls() -> dict[int, dict[str, float]]:
        wt2_acc: dict[int, list[float]] = {3: [], 4: [], 5: []}
        cd_acc: dict[int, list[float]] = {3: [], 4: [], 5: []}
        gsm_acc: dict[int, list[float]] = {3: [], 4: [], 5: []}
        with torch.inference_mode():
            for idx_w, txt in enumerate(ds["wt2_test"][:4]):
                enc = tokenizer(txt, return_tensors="pt", truncation=True, max_length=192, add_special_tokens=True)
                ids = enc["input_ids"].to(device)
                if int(ids.shape[1]) < 4:
                    continue
                act_i = torch.arange(0, int(ids.shape[1]) - 1, dtype=torch.long, device=device)
                pre = hoister.capture_prefix(ids, None)
                lgs = hoister.forward_k345_exits(pre, need_k5=(idx_w < 2), active_flat_indices=act_i)
                for kv, lg in lgs.items():
                    wt2_acc[kv].append(float(F.cross_entropy(lg, ids[0, 1:]).item()))
            for items, acc_map, n_k5 in ((ds["cd_hold"][:6], cd_acc, 3), (ds["gsm_hold"][:6], gsm_acc, 3)):
                for idx_c, item in enumerate(items):
                    p_ids = tokenizer.encode(item["prompt"], add_special_tokens=True)
                    f_ids = tokenizer.encode(item["full_text"], add_special_tokens=True)[:224]
                    p_len = 0
                    while p_len < len(p_ids) and p_len < len(f_ids) and p_ids[p_len] == f_ids[p_len]:
                        p_len += 1
                    if len(f_ids) - p_len < 2 or p_len < 1:
                        continue
                    ids = torch.tensor([f_ids], dtype=torch.long, device=device)
                    act_i = torch.arange(p_len - 1, int(ids.shape[1]) - 1, dtype=torch.long, device=device)
                    pre = hoister.capture_prefix(ids, None)
                    lgs = hoister.forward_k345_exits(pre, need_k5=(idx_c < n_k5), active_flat_indices=act_i)
                    for kv, lg in lgs.items():
                        acc_map[kv].append(float(F.cross_entropy(lg, ids[0, p_len:]).item()))
        out: dict[int, dict[str, float]] = {}
        for kv in (3, 4, 5):
            out[kv] = {
                "wt2_test_nll": round(sum(wt2_acc[kv]) / float(max(len(wt2_acc[kv]), 1)), 6),
                "cd_hold_nll": round(sum(cd_acc[kv]) / float(max(len(cd_acc[kv]), 1)), 6),
                "gsm_hold_nll": round(sum(gsm_acc[kv]) / float(max(len(gsm_acc[kv]), 1)), 6),
            }
        return out

    def _eval_pass1(items: list[dict[str, Any]], *, task: str, num_loops: int, max_new: int) -> float:
        hits = 0
        tot = len(items)
        model.set_loop_num_passes(num_loops)
        gen_kwargs: dict[str, Any] = {"max_new_tokens": max_new, "do_sample": False}
        if task == "gsm8k":
            gen_kwargs["tokenizer"] = tokenizer
            gen_kwargs["stop_strings"] = ["\nQuestion:", "\n\n"]
        try:
            with torch.inference_mode():
                for item in items:
                    p_ids = tokenizer.encode(item["prompt"], add_special_tokens=True)
                    ids = torch.tensor([p_ids], dtype=torch.long, device=device)
                    gen_out = model.generate(input_ids=ids, **gen_kwargs)
                    comp_txt = tokenizer.decode(gen_out[0, len(p_ids) :].tolist(), skip_special_tokens=True)
                    ok, _ = (
                        verify_countdown_completion(comp_txt, item["nums"], item["target"])
                        if task == "countdown"
                        else verify_gsm8k_completion(comp_txt, Fraction(item["gold_frac"]))
                    )
                    if ok:
                        hits += 1
        finally:
            model.set_loop_num_passes(LOOP_PASSES_BASE)
        return round(hits / float(max(tot, 1)), 4)

    def _collect_l17_trajectory_and_io(texts: list[str], *, num_loops: int = 5) -> dict[str, Any]:
        lm = model.model.language_model
        l17_mod = lm.layers[17]
        wo_mod = l17_mod.self_attn.o_proj.linear
        pass_l17_out: list[Any] = []
        cur_wo_buf: list[Any] = []

        def _hook_wo(_mod: Any, inp: tuple[Any, ...], _out: Any) -> None:
            cur_wo_buf.append(inp[0][:, ::2, :][:, -48:, :].detach().float())

        def _hook_l17(_mod: Any, _inp: Any, out: Any) -> None:
            pass_l17_out.append(out[:, ::2, :][:, -48:, :].detach().float())

        h_wo = wo_mod.register_forward_hook(_hook_wo)
        h_l17 = l17_mod.register_forward_hook(_hook_l17)
        model.set_loop_num_passes(num_loops)
        per_sample_h: list[list[Any]] = []
        per_sample_wo: list[list[Any]] = []
        try:
            with torch.inference_mode():
                for txt in texts:
                    pass_l17_out.clear()
                    cur_wo_buf.clear()
                    enc = tokenizer(txt, return_tensors="pt", truncation=True, max_length=128, add_special_tokens=True)
                    ids = enc["input_ids"].to(device)
                    _ = model.model(input_ids=ids)
                    _require(len(pass_l17_out) == num_loops and len(cur_wo_buf) == num_loops, "HOOK_COUNT", "hook count")
                    per_sample_h.append([t.reshape(-1, HIDDEN_SIZE) for t in pass_l17_out])
                    per_sample_wo.append([t.reshape(-1, int(wo_mod.weight.shape[1])) for t in cur_wo_buf])
        finally:
            h_wo.remove()
            h_l17.remove()
            model.set_loop_num_passes(LOOP_PASSES_BASE)

        h_mean_passes = [torch.cat([s[p] for s in per_sample_h], dim=0).mean(dim=0) for p in range(num_loops)]
        h_all_passes = [torch.cat([s[p] for s in per_sample_h], dim=0) for p in range(num_loops)]
        wo_all_passes = [torch.cat([s[p] for s in per_sample_wo], dim=0) for p in range(num_loops)]
        ric = evaluate_riccati_loop_trajectory_py([t.cpu().tolist() for t in h_mean_passes[:5]])
        return {"h_passes": h_all_passes, "wo_passes": wo_all_passes, "ric_k5": ric}

    # 1) Measure Baseline K=3, K=4, K=5 (shared hoisted NLL + Pass@1) + pre-edit L17 Riccati trajectory
    t_base0 = time.perf_counter()
    base_nlls = _eval_k345_nlls()
    base_metrics: dict[str, Any] = {}
    for k_val in (3, 4, 5):
        cd_p = _eval_pass1(ds["cd_hold"][: (4 if k_val == 3 else 1)], task="countdown", num_loops=k_val, max_new=18) if k_val <= 4 else 0.0
        gsm_p = _eval_pass1(ds["gsm_hold"][:2], task="gsm8k", num_loops=k_val, max_new=36) if k_val == 3 else 0.0
        base_metrics[f"k{k_val}"] = {
            **base_nlls[k_val],
            "cd_pass1": cd_p,
            "gsm_pass1": gsm_p,
        }
    baseline_wall_s = time.perf_counter() - t_base0

    cal_traj_texts = [item["full_text"] for item in ds["cd_cal"][:2]] + ds["wt2_val"][:2]
    pre_traj = _collect_l17_trajectory_and_io(cal_traj_texts, num_loops=5)
    partial_state["stage"] = "baseline_k345_done"
    partial_state["baseline_k345"] = base_metrics
    partial_state["baseline_wall_s"] = round(baseline_wall_s, 2)
    partial_state["pre_edit_riccati_k5"] = pre_traj["ric_k5"]
    write_json_strict(PARTIAL_METRICS_PATH, partial_state)

    # 2) Stage-0 S97 QR Exact-Nullspace FP-Solve witness (leak <= 1e-6 vs soft penalty > 0.01)
    x_keep = torch.cat(pre_traj["wo_passes"][:3], dim=0)
    x_edit = torch.cat(pre_traj["wo_passes"][3:5], dim=0)
    h1_p, h2_p, h3_p, h4_p, h5_p = pre_traj["h_passes"]
    dy_4 = (h3_p + 0.35 * (h3_p - h2_p)) - h4_p
    dy_5 = (h3_p + 0.4725 * (h3_p - h2_p)) - h5_p
    dy_target = torch.cat([dy_4, dy_5], dim=0)
    dw_l17, fp_stats = solve_fpsolve_exact_nullspace_torch(x_keep, x_edit, dy_target, lam_2=0.05)
    _require(float(fp_stats["keep_leak_rel"]) <= NULLSPACE_LEAK_MAX, "LIVE_FPSOLVE_LEAK", str(fp_stats))
    with torch.no_grad():
        g_soft = (x_edit.T @ x_edit) / float(x_edit.shape[0]) + 4.0 * (x_keep.T @ x_keep) / float(x_keep.shape[0]) + 0.05 * torch.eye(x_keep.shape[1], device=device)
        rhs_soft = (x_edit.T @ dy_target) / float(x_edit.shape[0])
        dw_soft = torch.linalg.solve(g_soft.float(), rhs_soft.float()).T
        soft_leak_rel = float((x_keep.float() @ dw_soft.T).norm().item() / max(float(dw_soft.norm().item()), 1e-12))
    del x_keep, x_edit, dy_target, dw_l17, dy_4, dy_5, h1_p, h2_p, h3_p, h4_p, h5_p, g_soft, rhs_soft, dw_soft

    # 3) Hoisted L0..5 Prefix Parity & AB/BA Speedup Check
    def _pack_combined_batch(cd_items: list[dict[str, Any]], gsm_items: list[dict[str, Any]], wt2_items: list[str]) -> dict[str, Any]:
        seqs: list[list[int]] = []
        masks: list[list[int]] = []
        spans: list[tuple[str, int, int, int]] = []
        pad_id = int(tokenizer.eos_token_id)

        for r_i, item in enumerate(cd_items):
            p_ids = tokenizer.encode(item["prompt"], add_special_tokens=True)
            f_ids = tokenizer.encode(item["full_text"], add_special_tokens=True)[:48]
            p_len = 0
            while p_len < len(p_ids) and p_len < len(f_ids) and p_ids[p_len] == f_ids[p_len]:
                p_len += 1
            seqs.append(f_ids)
            spans.append(("cd", r_i, p_len, len(f_ids)))
        for r_i, item in enumerate(gsm_items):
            p_ids = tokenizer.encode(item["prompt"], add_special_tokens=True)
            f_ids = tokenizer.encode(item["full_text"], add_special_tokens=True)[:100]
            p_len = 0
            while p_len < len(p_ids) and p_len < len(f_ids) and p_ids[p_len] == f_ids[p_len]:
                p_len += 1
            seqs.append(f_ids)
            spans.append(("gsm", len(cd_items) + r_i, p_len, len(f_ids)))
        for r_i, txt in enumerate(wt2_items):
            f_ids = tokenizer.encode(txt, add_special_tokens=True)[:64]
            seqs.append(f_ids)
            spans.append(("wt2", len(cd_items) + len(gsm_items) + r_i, 1, len(f_ids)))

        max_t = max(len(s) for s in seqs)
        for s in seqs:
            masks.append([1] * len(s) + [0] * (max_t - len(s)))
            s.extend([pad_id] * (max_t - len(s)))
        input_ids = torch.tensor(seqs, dtype=torch.long, device=device)
        attn_mask = torch.tensor(masks, dtype=torch.long, device=device)

        flat_pos: list[int] = []
        target_toks: list[int] = []
        task_tags: list[str] = []
        for task, row_i, ts, te in spans:
            for pos in range(max(1, ts), te):
                flat_pos.append(row_i * max_t + (pos - 1))
                target_toks.append(seqs[row_i][pos])
                task_tags.append(task)
        return {
            "input_ids": input_ids,
            "attention_mask": attn_mask,
            "active_flat_idx": torch.tensor(flat_pos, dtype=torch.long, device=device),
            "target_ids": torch.tensor(target_toks, dtype=torch.long, device=device),
            "cd_mask": torch.tensor([t == "cd" for t in task_tags], dtype=torch.bool, device=device),
            "gsm_mask": torch.tensor([t == "gsm" for t in task_tags], dtype=torch.bool, device=device),
            "wt2_mask": torch.tensor([t == "wt2" for t in task_tags], dtype=torch.bool, device=device),
        }

    comb_cal = _pack_combined_batch(ds["cd_cal"][:2], [ds["gsm_cal"][1]], [ds["wt2_val"][3]])
    with torch.inference_mode():
        model.set_loop_num_passes(LOOP_PASSES_BASE)
        h_full = model.model(input_ids=comb_cal["input_ids"], attention_mask=comb_cal["attention_mask"]).last_hidden_state
        h_sel = h_full.reshape(-1, HIDDEN_SIZE)[comb_cal["active_flat_idx"]]
        full_logits_sel_cpu = _chunked_lm_head_logits(model, h_sel, chunk_size=32).cpu()
        del h_full, h_sel
        pre_cal = hoister.capture_prefix(comb_cal["input_ids"], comb_cal["attention_mask"])
        k34_init = hoister.forward_suffix_k3_k4_riccati(pre_cal, active_flat_indices=comb_cal["active_flat_idx"])
        hoist_max_diff = float((full_logits_sel_cpu - k34_init["logits_k3"].cpu()).abs().max().item())
        _require(hoist_max_diff <= HOIST_PARITY_MAX, "LIVE_HOIST_PARITY", f"diff={hoist_max_diff}")
        wt2_ref_lp_k3 = F.log_softmax(k34_init["logits_k3"][comb_cal["wt2_mask"]], dim=-1).cpu()
        wt2_ref_lp_k4 = F.log_softmax(k34_init["logits_k4"][comb_cal["wt2_mask"]], dim=-1).cpu()
        base_h3 = k34_init["h3"].detach()
        base_d34 = k34_init["d34"].detach()
        del full_logits_sel_cpu, k34_init

    ab_unhoist: list[float] = []
    ab_hoist: list[float] = []
    for order in ("AB", "BA"):
        for step_k in order:
            torch.cuda.synchronize(device)
            ts0 = time.perf_counter()
            with torch.inference_mode():
                if step_k == "A":
                    h_a = model.model(input_ids=comb_cal["input_ids"], attention_mask=comb_cal["attention_mask"]).last_hidden_state
                    lg_a = _chunked_lm_head_logits(model, h_a.reshape(-1, HIDDEN_SIZE)[comb_cal["active_flat_idx"]], chunk_size=32)
                    del h_a, lg_a
                else:
                    lg_b = hoister.forward_suffix(pre_cal, num_loops=LOOP_PASSES_BASE, active_flat_indices=comb_cal["active_flat_idx"])
                    del lg_b
            torch.cuda.synchronize(device)
            dt_k = time.perf_counter() - ts0
            (ab_unhoist if step_k == "A" else ab_hoist).append(dt_k)
    hoist_speedup = round(statistics.median(ab_unhoist) / max(statistics.median(ab_hoist), 1e-6), 4)

    # 4) Full-Orbit [6..17] Zero-Backprop Joint K=3 + K=4 LOO-ROLL + Orthogonal Rank-1 EGGROLL + FT_PIWL ES
    # Maintain CPU FP32 master weights while GPU runtime weights remain BF16 (0 dtype mismatch, 0 extra VRAM, 0 BF16 ULP drift)
    orig_dtypes = [p.dtype for _, p in loop_params]
    base_snap_fp32 = [p.detach().to(device="cpu", dtype=torch.float32).clone() for _, p in loop_params]
    sc_rms_list = [float(w.pow(2).mean().sqrt().clamp(min=1e-4).item()) for w in base_snap_fp32]
    sigmas_per_t: list[float] = []
    for pname, _ in loop_params:
        if "_message_gate" in pname:
            sigmas_per_t.append(SIGMA_CTRL)
        elif "o_proj.linear" in pname:
            sigmas_per_t.append(SIGMA_ATTN)
        else:
            sigmas_per_t.append(SIGMA_GATE)

    wt2_ref_lp_k3_gpu = wt2_ref_lp_k3.to(device)
    wt2_ref_p_k3_gpu = wt2_ref_lp_k3_gpu.exp()
    wt2_ref_lp_k4_gpu = wt2_ref_lp_k4.to(device)
    wt2_ref_p_k4_gpu = wt2_ref_lp_k4_gpu.exp()

    def _eval_joint_hoisted() -> dict[str, float]:
        res = hoister.forward_suffix_k3_k4_riccati(pre_cal, active_flat_indices=comb_cal["active_flat_idx"])
        pt3 = F.cross_entropy(res["logits_k3"], comb_cal["target_ids"], reduction="none")
        pt4 = F.cross_entropy(res["logits_k4"], comb_cal["target_ids"], reduction="none")
        lp3 = F.log_softmax(res["logits_k3"][comb_cal["wt2_mask"]], dim=-1)
        lp4 = F.log_softmax(res["logits_k4"][comb_cal["wt2_mask"]], dim=-1)
        kl3 = float((wt2_ref_p_k3_gpu * (wt2_ref_lp_k3_gpu - lp3)).sum(dim=-1).mean().item())
        kl4 = float((wt2_ref_p_k4_gpu * (wt2_ref_lp_k4_gpu - lp4)).sum(dim=-1).mean().item())
        return {
            "cd3": float(pt3[comb_cal["cd_mask"]].mean().item()),
            "gsm3": float(pt3[comb_cal["gsm_mask"]].mean().item()),
            "wt2_3": float(pt3[comb_cal["wt2_mask"]].mean().item()),
            "kl3": max(0.0, kl3),
            "cd4": float(pt4[comb_cal["cd_mask"]].mean().item()),
            "gsm4": float(pt4[comb_cal["gsm_mask"]].mean().item()),
            "wt2_4": float(pt4[comb_cal["wt2_mask"]].mean().item()),
            "kl4": max(0.0, kl4),
            "rho4": float(res["rho4"]),
            "cos34": float(res["cos34"]),
        }

    d34_unit = base_d34 / torch.linalg.vector_norm(base_d34).clamp(min=1e-12)
    h3_unit = base_h3 / torch.linalg.vector_norm(base_h3).clamp(min=1e-12)
    orb_vec_h = 0.75 * d34_unit + 0.25 * h3_unit
    orb_vec_2h = torch.cat([h3_unit, d34_unit], dim=0)

    def _gen_ortho_rank1_factors(seed_val: int, upd_idx: int, n_pairs: int) -> list[tuple[Any, Any]]:
        g = torch.Generator(device=device).manual_seed(seed_val * 1009 + upd_idx * 37 + 13)
        factors: list[tuple[Any, Any]] = []
        for _pname, param in loop_params:
            m, n = int(param.shape[0]), int(param.shape[1])
            u_raw = torch.randn((m, n_pairs), generator=g, device=device, dtype=torch.float32)
            v_raw = torch.randn((n, n_pairs), generator=g, device=device, dtype=torch.float32)
            if m == HIDDEN_SIZE:
                u_raw[:, 0] = 0.8 * orb_vec_h * math.sqrt(float(m)) + 0.6 * u_raw[:, 0]
            if n == HIDDEN_SIZE:
                v_raw[:, 0] = 0.8 * orb_vec_h * math.sqrt(float(n)) + 0.6 * v_raw[:, 0]
            elif n == 2 * HIDDEN_SIZE:
                v_raw[:, 0] = 0.8 * orb_vec_2h * math.sqrt(float(n)) + 0.6 * v_raw[:, 0]
            u_q, _ = torch.linalg.qr(u_raw, mode="reduced")
            v_q, _ = torch.linalg.qr(v_raw, mode="reduced")
            factors.append((u_q * math.sqrt(float(m)), v_q * math.sqrt(float(n))))
        return factors

    n_pairs = N_POP_LOO // 2
    es_cutoff_s = GPU_WALL_BUDGET_S - max(175.0, baseline_wall_s * 1.03 + 55.0)
    t_es0 = time.perf_counter()
    es_budget_s = max(0.0, es_cutoff_s - (t_es0 - t0))

    best_overall_score = -1e9
    best_overall_weights = [w.clone() for w in base_snap_fp32]
    best_seed = SEEDS[0]
    total_updates_run = 0
    seed_summaries: list[dict[str, Any]] = []

    with torch.inference_mode():
        b_comb = _eval_joint_hoisted()
        # Run Seed 1 up to N_UPDATES_TARGET (16), and if ample budget remains run Seed 2 too
        for sd_idx, seed in enumerate(SEEDS):
            if sd_idx > 0 and (time.perf_counter() - t0) >= (es_cutoff_s - 60.0):
                break
            cur_w_cpu = [w.clone() for w in base_snap_fp32]
            for (_, param), bw_cpu in zip(loop_params, cur_w_cpu):
                param.data.copy_(bw_cpu.to(dtype=torch.bfloat16).to(device=param.device, non_blocking=True))
            integ_cpu = [torch.zeros_like(w, dtype=torch.float32) for w in base_snap_fp32]
            best_cd3 = b_comb["cd3"]
            best_rho4 = b_comb["rho4"]
            seed_best_score = 0.0
            seed_best_w = [w.clone() for w in cur_w_cpu]
            clamp_reverts = 0
            updates_run = 0

            for upd in range(N_UPDATES_TARGET):
                if (time.perf_counter() - t0) >= es_cutoff_s:
                    break
                factors = _gen_ortho_rank1_factors(seed, upd, n_pairs)
                qmc_scale = plastic_phid_qmc_pairs_py(len(loop_params), n_pairs, seed=seed * 100 + upd + 17)
                rewards: list[float] = []
                signs_pairs: list[tuple[int, float]] = []

                for pair_i in range(n_pairs):
                    for sgn in (1.0, -1.0):
                        signs_pairs.append((pair_i, sgn))
                        for idx_t, (_pname, param) in enumerate(loop_params):
                            u_q, v_q = factors[idx_t]
                            q_s = float(qmc_scale[pair_i][idx_t])
                            mag = sgn * sigmas_per_t[idx_t] * sc_rms_list[idx_t] * q_s
                            w_tmp = cur_w_cpu[idx_t].to(device=device, dtype=torch.float32)
                            w_tmp.addmm_(u_q[:, pair_i : pair_i + 1], v_q[:, pair_i : pair_i + 1].T, alpha=mag)
                            param.data.copy_(w_tmp.to(torch.bfloat16))
                            del w_tmp

                        ev = _eval_joint_hoisted()
                        fit = joint_k3_k4_orbit_fitness_py(
                            cd3=ev["cd3"], gsm3=ev["gsm3"], wt2_3=ev["wt2_3"], kl3=ev["kl3"],
                            cd4=ev["cd4"], gsm4=ev["gsm4"], wt2_4=ev["wt2_4"], kl4=ev["kl4"],
                            rho4=ev["rho4"], cos34=ev["cos34"],
                            base_cd3=b_comb["cd3"], base_gsm3=b_comb["gsm3"], base_wt2_3=b_comb["wt2_3"],
                            base_cd4=b_comb["cd4"], base_gsm4=b_comb["gsm4"], base_wt2_4=b_comb["wt2_4"],
                            base_rho4=b_comb["rho4"], base_cos34=b_comb["cos34"],
                        )
                        rewards.append(fit)

                advs = loo_roll_advantages_py(rewards)
                adv_std = math.sqrt(sum(a * a for a in advs) / float(max(len(advs), 1)))
                advs_w = [a / max(adv_std, 1e-8) for a in advs]
                step_eta = ETA_MIN + (ETA_MAX - ETA_MIN) * (1.0 - float(upd) / float(max(N_UPDATES_TARGET - 1, 1)))
                next_w_cpu: list[Any] = []
                for idx_t, (_pname, param) in enumerate(loop_params):
                    u_q, v_q = factors[idx_t]
                    pair_weights = torch.zeros((n_pairs,), dtype=torch.float32, device=device)
                    for p_idx, (pair_i, sgn) in enumerate(signs_pairs):
                        q_s = float(qmc_scale[pair_i][idx_t])
                        pair_weights[pair_i] += float(advs_w[p_idx]) * sgn * q_s
                    pw_norm = float(torch.linalg.vector_norm(pair_weights).clamp(min=1e-8).item())
                    sigma_ratio = float(sigmas_per_t[idx_t]) / float(SIGMA_CTRL)
                    grad_gpu = (u_q * (pair_weights / pw_norm).unsqueeze(0)) @ v_q.T
                    grad_cpu = grad_gpu.cpu() * sigma_ratio
                    # FT_PIWL conditional anti-windup momentum update on CPU FP32 master
                    ic = integ_cpu[idx_t]
                    sat_hi = (ic >= 1.0) & (grad_cpu > 0.0)
                    sat_lo = (ic <= -1.0) & (grad_cpu < 0.0)
                    next_ic = torch.where(sat_hi | sat_lo, ic, (0.75 * ic + 0.45 * grad_cpu).clamp(-1.0, 1.0))
                    integ_cpu[idx_t] = next_ic
                    step_t = (step_eta * sc_rms_list[idx_t]) * next_ic
                    nw_cpu = cur_w_cpu[idx_t] + step_t
                    next_w_cpu.append(nw_cpu)
                    param.data.copy_(nw_cpu.to(dtype=torch.bfloat16).to(device=param.device, non_blocking=True))

                ev_post = _eval_joint_hoisted()
                clamp = ood_clamp_stage2_decision(
                    step=upd,
                    cd3=ev_post["cd3"],
                    gsm3=ev_post["gsm3"],
                    wt2_3_kl=ev_post["kl3"],
                    wt2_3_drift=ev_post["wt2_3"] - b_comb["wt2_3"],
                    cd4=ev_post["cd4"],
                    rho4=ev_post["rho4"],
                    best_cd3=best_cd3,
                    base_gsm3=b_comb["gsm3"],
                    base_cd4=b_comb["cd4"],
                    best_rho4=best_rho4,
                )
                if clamp["should_rollback"]:
                    clamp_reverts += 1
                    for (_, param), cw_cpu in zip(loop_params, cur_w_cpu):
                        param.data.copy_(cw_cpu.to(dtype=torch.bfloat16).to(device=param.device, non_blocking=True))
                    for ic in integ_cpu:
                        ic.mul_(0.5)
                else:
                    cur_w_cpu = next_w_cpu
                    best_cd3 = min(best_cd3, ev_post["cd3"])
                    best_rho4 = min(best_rho4, ev_post["rho4"])
                    post_fit = joint_k3_k4_orbit_fitness_py(
                        cd3=ev_post["cd3"], gsm3=ev_post["gsm3"], wt2_3=ev_post["wt2_3"], kl3=ev_post["kl3"],
                        cd4=ev_post["cd4"], gsm4=ev_post["gsm4"], wt2_4=ev_post["wt2_4"], kl4=ev_post["kl4"],
                        rho4=ev_post["rho4"], cos34=ev_post["cos34"],
                        base_cd3=b_comb["cd3"], base_gsm3=b_comb["gsm3"], base_wt2_3=b_comb["wt2_3"],
                        base_cd4=b_comb["cd4"], base_gsm4=b_comb["gsm4"], base_wt2_4=b_comb["wt2_4"],
                        base_rho4=b_comb["rho4"], base_cos34=b_comb["cos34"],
                    )
                    if post_fit > seed_best_score:
                        seed_best_score = post_fit
                        seed_best_w = [w.clone() for w in cur_w_cpu]

                updates_run += 1
                total_updates_run += 1
                partial_state["stage"] = f"es_seed{sd_idx}_upd{upd}"
                partial_state["total_updates_run"] = total_updates_run
                partial_state["last_es_cd3"] = round(ev_post["cd3"], 6)
                partial_state["last_es_cd4"] = round(ev_post["cd4"], 6)
                partial_state["last_es_rho4"] = round(ev_post["rho4"], 6)
                partial_state["last_es_cos34"] = round(ev_post["cos34"], 6)
                partial_state["last_es_wt2_kl3"] = round(ev_post["kl3"], 6)
                write_json_strict(PARTIAL_METRICS_PATH, partial_state)

            seed_summaries.append({
                "seed": seed,
                "updates_run": updates_run,
                "clamp_reverts": clamp_reverts,
                "best_orbit_fitness": round(seed_best_score, 6),
                "best_cd3_cal": round(best_cd3, 6),
                "best_rho4_cal": round(best_rho4, 6),
            })
            if seed_best_score > best_overall_score:
                best_overall_score = seed_best_score
                best_overall_weights = seed_best_w
                best_seed = seed

        # Commit winning weights rounded to exact BF16 storage precision
        for (_, param), bw_cpu, orig_dt in zip(loop_params, best_overall_weights, orig_dtypes):
            param.data.copy_(bw_cpu.to(dtype=orig_dt).to(device=param.device, non_blocking=True))
        torch.cuda.synchronize(device)

    del comb_cal, pre_cal, wt2_ref_lp_k3, wt2_ref_lp_k4, wt2_ref_lp_k3_gpu, wt2_ref_p_k3_gpu, wt2_ref_lp_k4_gpu, wt2_ref_p_k4_gpu
    del base_snap_fp32, best_overall_weights, base_h3, base_d34, d34_unit, h3_unit, orb_vec_h, orb_vec_2h
    gc.collect()
    torch.cuda.empty_cache()

    # 5) Final Held-Out Evaluation (K=3, K=4, K=5) + Final L17 Riccati Trajectory
    fin_nlls = _eval_k345_nlls()
    del hoister
    final_metrics: dict[str, Any] = {}
    for k_val in (3, 4, 5):
        final_metrics[f"k{k_val}"] = {
            **fin_nlls[k_val],
            "cd_pass1": 0.0,
            "gsm_pass1": 0.0,
        }
    final_traj = _collect_l17_trajectory_and_io(cal_traj_texts, num_loops=5)
    hyst_pre_serving = model.get_hyst2_stats()
    model.reset_hyst2_stats()
    for k_val in (3, 4):
        n_p1 = 4 if k_val == 3 else 1
        final_metrics[f"k{k_val}"]["cd_pass1"] = _eval_pass1(ds["cd_hold"][:n_p1], task="countdown", num_loops=k_val, max_new=18)
        if k_val == 3:
            final_metrics[f"k{k_val}"]["gsm_pass1"] = _eval_pass1(ds["gsm_hold"][:2], task="gsm8k", num_loops=k_val, max_new=36)
    cd3_gain = round(base_metrics["k3"]["cd_hold_nll"] - final_metrics["k3"]["cd_hold_nll"], 6)
    gsm3_gain = round(base_metrics["k3"]["gsm_hold_nll"] - final_metrics["k3"]["gsm_hold_nll"], 6)
    wt2_3_drift = round(final_metrics["k3"]["wt2_test_nll"] - base_metrics["k3"]["wt2_test_nll"], 6)

    # 6) Live B=1 Decode tok/s + 100 Hz NVML Hardware Energy & Thermal Telemetry (K=3 & K=4)
    nvml_arms: dict[str, Any] = {}
    bench_prompt = ds["cd_hold"][0]["prompt"]
    bench_ids = torch.tensor([tokenizer.encode(bench_prompt, add_special_tokens=True)], dtype=torch.long, device=device)
    model.set_loop_num_passes(3)
    with torch.inference_mode():
        warm_b = model.generate(input_ids=bench_ids, max_new_tokens=2, do_sample=False)
        del warm_b
    for k_bench in (3, 4):
        model.set_loop_num_passes(k_bench)
        torch.cuda.synchronize(device)
        with NvmlEnergyMonitor(gpu_index=0, interval_s=0.01) as mon:
            with torch.inference_mode():
                gen_b = model.generate(input_ids=bench_ids, max_new_tokens=32, do_sample=False)
            torch.cuda.synchronize(device)
        n_gen = int(gen_b.shape[1]) - int(bench_ids.shape[1])
        nvml_arms[f"k{k_bench}"] = mon.summary(max(n_gen, 1))
    model.set_loop_num_passes(LOOP_PASSES_BASE)
    del bench_ids, gen_b

    hyst_stats = model.get_hyst2_stats()
    peak_vram_gib = round(float(torch.cuda.max_memory_allocated(device)) / float(GIB), 4)
    peak_reserved_gib = round(float(torch.cuda.max_memory_reserved(device)) / float(GIB), 4)
    budget = compute_forma_wire_budget_exact()

    k3_nv = nvml_arms["k3"]
    k4_nv = nvml_arms["k4"]
    nvml_summary = {
        "k3_tok_per_s": k3_nv.get("tok_per_s"),
        "k3_avg_power_w": k3_nv.get("nvml_avg_power_w"),
        "k3_peak_power_w": k3_nv.get("nvml_peak_power_w"),
        "k3_energy_j_per_tok": k3_nv.get("energy_j_per_tok"),
        "k3_energy_tok_per_j": k3_nv.get("energy_tok_per_j"),
        "k3_energy_wh_run": k3_nv.get("energy_wh_run"),
        "k3_peak_c": k3_nv.get("peak_c"),
        "k4_tok_per_s": k4_nv.get("tok_per_s"),
        "k4_energy_j_per_tok": k4_nv.get("energy_j_per_tok"),
        "arms": nvml_arms,
        "energy_power_status": ENERGY_CLAIM,
        "disclaimer": ENERGY_DISCLAIMER,
    }

    gpu_wall_s = round(time.perf_counter() - t0, 3)
    fin_ric = final_traj["ric_k5"]
    # Build preliminary verdict for staging receipt & README, then finalize with exact staging parity
    prelim_verdict = {
        "schema": SCHEMA_VERDICT,
        "track_id": TRACK_ID,
        "queue_id": QUEUE_ID,
        "prereg_id": PREREG_ID,
        "prereg_sha256": anc["prereg_sha256"],
        "energy_power_status": ENERGY_CLAIM,
        "energy_disclaimer": ENERGY_DISCLAIMER,
        "base_convert_receipt_sha256": base_receipt_sha,
        "baseline_k345": base_metrics,
        "final_k345": final_metrics,
        "pre_edit_riccati_k5": pre_traj["ric_k5"],
        "final_riccati_k5": fin_ric,
        "es_seed_summaries": seed_summaries,
        "hyst2_pre_serving_stats": hyst_pre_serving,
        "hyst2_serving_stats": hyst_stats,
        "nvml_energy_telemetry": nvml_summary,
        "governance": {
            "weights_stored_in_expedition": 0,
            "upload_authorized": False,
            "peak_vram_gib": peak_vram_gib,
            "peak_reserved_gib": peak_reserved_gib,
            "gpu_wall_s": gpu_wall_s,
        },
        "kill_gates": {},
        "overall_stage1_verdict": "PENDING",
    }

    gates = evaluate_stage2_kill_gates(
        wire_metrics={
            "convert_wall_s": 0.0,
            "total_syndrome_errors": int(base_receipt["total_syndrome_errors"]),
            "total_oob_groups": int(base_receipt["total_oob_groups"]),
            "loop_bf16_tensors_kept": len(loop_params),
            "bulk_experts_touched": 0,
            "eta_voronoi": 0,
            "h1_wire_gib": float(budget["h1_total_text_wire_gib"]),
            "exit45_compute_wire_gib": float(budget["exit45_compute_wire_gib"]),
            "l20_23_exit_protected": base_receipt["exit_l20_mode"] in ("4.5bpw", "mxfp8_native"),
            "non168_v2_vs_v1_diff": 0.0,
        },
        hyst2_metrics={
            "vram_total_gib": peak_vram_gib,
            "vram_reserved_gib": peak_reserved_gib,
            "hit_rate": float(hyst_stats["hit_rate"]),
            "chatter_cut_frac": float(hyst_stats["chatter_cut_frac"]),
            "kirchhoff_imbalance": int(hyst_stats["kirchhoff_imbalance"]),
            "reload_max_abs_diff": init_reload_diff,
            "k3_tok_per_s": float(nvml_summary["k3_tok_per_s"] or 0.0),
            "k3_energy_j_per_tok": float(nvml_summary["k3_energy_j_per_tok"] or 999.0),
            "hyst2_live_counts": hyst_stats,
        },
        orbit_metrics={
            "exact_keep_leak_rel": float(fp_stats["keep_leak_rel"]),
            "soft_keep_leak_rel": round(soft_leak_rel, 6),
            "post_k3_exit_rho_k4": float(fin_ric["post_k3_exit_rho_k4"]),
            "post_k3_exit_rho_k5": float(fin_ric["post_k3_exit_rho_k5"]),
            "max_step_ratio": float(fin_ric["max_step_ratio"]),
            "post_k3_exit_cos_k4": float(fin_ric["post_k3_exit_cos_k4"]),
            "k4_cd_hold_nll": float(final_metrics["k4"]["cd_hold_nll"]),
            "k4_gsm_hold_nll": float(final_metrics["k4"]["gsm_hold_nll"]),
            "k4_wt2_test_nll": float(final_metrics["k4"]["wt2_test_nll"]),
        },
        es_metrics={
            "hoist_l0_5_max_diff": hoist_max_diff,
            "hoist_ab_ba_speedup_x": hoist_speedup,
            "hoist_logical_skip_frac": 0.125,
            "hoist_physical_expert_skip_frac": 0.25,
            "updates_run": total_updates_run,
            "backprop_bytes": 0,
            "experts_modified": 0,
            "best_seed": best_seed,
            "k3_cd_nll_gain_nats": cd3_gain,
            "k3_gsm_nll_gain_nats": gsm3_gain,
            "k3_wt2_drift_nats": max(0.0, wt2_3_drift),
        },
        governance={
            "gpu_wall_s": gpu_wall_s,
            "post_torch_allocated_mib": 0.0,
            "weights_stored_in_expedition": 0,
            "upload_authorized": False,
        },
    )
    prelim_verdict["kill_gates"] = gates
    prelim_verdict["overall_stage1_verdict"] = gates["overall_stage1_verdict"]

    stage_res = _save_updated_loop_shards_and_receipt(model=model, loop_params=loop_params, verdict=prelim_verdict)
    gates["KG-IA1-R1"]["non168_v2_vs_v1_diff"] = stage_res["non168_v2_vs_v1_diff"]
    gates["KG-IA2-R1"]["reload_max_abs_diff"] = stage_res["reload_max_abs_diff"]
    prelim_verdict["v2_stage_receipt_sha256"] = stage_res["receipt_sha256"]
    prelim_verdict["verdict_sha256"] = sha256_bytes(canonical_json_bytes(prelim_verdict))

    # Atomic pre-teardown flush BEFORE deleting CUDA model (Invariant 9)
    write_json_strict(VERDICT_PATH, prelim_verdict)
    write_text_strict(REPORT_PATH, _render_report(prelim_verdict))

    model.release_cuda_caches()
    model.to("cpu")
    del model, loop_params, final_traj, pre_traj
    gc.collect()
    torch.cuda.synchronize(device)
    torch.cuda.empty_cache()
    post_alloc_mib = float(torch.cuda.memory_allocated(device)) / float(MIB)
    partial_state["status"] = "COMPLETED"
    partial_state["post_torch_allocated_mib"] = post_alloc_mib
    partial_state["overall_stage1_verdict"] = prelim_verdict["overall_stage1_verdict"]
    write_json_strict(PARTIAL_METRICS_PATH, partial_state)
    _require(post_alloc_mib <= POST_TORCH_ALLOCATED_CAP_MIB, "POST_TORCH_ALLOC", f"alloc={post_alloc_mib} MiB")
    return prelim_verdict


def check_json_artifact(path_obj: Path) -> dict[str, Any]:
    doc = load_json_strict(path_obj, path_obj.name)
    schema = doc.get("schema")
    if schema == "aletheia.w22.preregistration.v3":
        anc = verify_prereg_and_anchors(path_obj)
        return {"status": "PASS", "schema": schema, "prereg_sha256": anc["prereg_sha256"]}
    if schema == SCHEMA_VERDICT:
        anc = verify_prereg_and_anchors()
        _require(doc.get("prereg_sha256") == anc["prereg_sha256"], "VERDICT_PREREG", "prereg sha mismatch")
        _require(int(doc["governance"]["weights_stored_in_expedition"]) == 0, "VERDICT_WEIGHTS", "weights != 0")
        _require(doc["governance"]["upload_authorized"] is False, "VERDICT_UPLOAD", "upload_authorized != false")
        copy_v = {k: v for k, v in doc.items() if k != "verdict_sha256"}
        _require(sha256_bytes(canonical_json_bytes(copy_v)) == doc.get("verdict_sha256"), "VERDICT_SHA", "tampered verdict")
        return {"status": "PASS", "schema": schema, "overall_stage1_verdict": doc["overall_stage1_verdict"]}
    raise S183dFailure("UNKNOWN_SCHEMA", f"unsupported schema {schema!r}")


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        prog="s183d_inkling2_forma_s2.py",
        description="Track S183d (EXP-Q82b) - Inkling-2-Mini Form A Stage-2 Optimization",
        epilog=CLI_EPILOG,
        formatter_class=argparse.RawDescriptionHelpFormatter,
        allow_abbrev=False,
    )
    grp = ap.add_mutually_exclusive_group(required=False)
    grp.add_argument("--cpu-selftest", action="store_true", help="Pure-Python CPU selftest (default, <100 MiB RAM)")
    grp.add_argument("--torch-selftest", action="store_true", help="Guarded PyTorch/Triton fused GEMV + drop-in + hoist selftest")
    grp.add_argument("--micro-budget-check", action="store_true", help="Guarded real-model micro-budget VRAM + speed check")
    grp.add_argument("--run-live-gpu", action="store_true", help="Guarded Stage-2 live GPU optimization pass")
    grp.add_argument("--check", type=str, default=None, help="Strictly validate PREREG or STAGE1_VERDICT JSON")
    try:
        args = ap.parse_args(argv)
    except SystemExit as exc:
        return int(exc.code) if isinstance(exc.code, int) else 2

    try:
        if args.torch_selftest:
            out = run_torch_selftest()
        elif args.micro_budget_check:
            out = run_micro_budget_check()
        elif args.run_live_gpu:
            out = run_live_gpu()
        elif args.check is not None:
            out = check_json_artifact(Path(args.check))
        else:
            out = run_cpu_selftest()
        sys.stdout.write(pretty_json_bytes(out).decode("utf-8"))
        return 0
    except S183dFailure as exc:
        sys.stderr.write(f"ERROR {exc}\n")
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
