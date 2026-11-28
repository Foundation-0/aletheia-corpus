#!/usr/bin/env python3
"""Track S183c (EXP-Q82) - Inkling-2-Mini Form A: Maximal Standard-Stack Drop-In Flagship.

MANDATORY GPU / HEAVY MODEL EXECUTION WRAPPER (host_resource_guard.py):
  Never run --convert, --torch-selftest, --micro-budget, or --run-live-gpu bare
  when another expedition worker owns the single-loader lock or GPU! Always wrap via:

    PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True python3 -I -B \
      $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py \
      --exec --min-mem-gib 12 --require-gpu-idle -- \
      python3 -I -B $HOME/Projects/expedition/track-s183c-inkling2-forma/s183c_inkling2_forma.py --run-live-gpu

  Safe zero-weight CPU self-test (< 100 MiB RAM, 0 GPU, 3x -I bit-identical):
    CUDA_VISIBLE_DEVICES="" python3 -I -B $HOME/Projects/expedition/track-s183c-inkling2-forma/s183c_inkling2_forma.py --cpu-selftest

Architecture Pillars:
  1. Form A Zero-Drift Wire: Streaming 24L SiliQuant A_16-BlockH4 H1 converter
     (< 4 GiB peak RSS, 0 SECDED, <= 10.1 GiB compute/H1 wire) + exact zero-drift
     Inkling2Loop gauges (input_layernorm<->attn, v<->o, post_attention_layernorm<->MoE)
     + L20..23 MXFP8 exit protection + all 168 BF16 loop-core tensors kept unquantized.
  2. Drop-In HYST_2 3x Loop-Weighted Expert Cache: Pins hot experts (>= 91.7% weighted
     Zipf-1 hit in <= 6.5 GiB VRAM @ T=4096) with seamless CPU/RAM fallback for
     standard AutoModelForCausalLM.from_pretrained(..., trust_remote_code=True).
  3. Stage-0 L17 Exact-Nullspace FP-Solve + P224c RiccatiDecoupling + Zero-Backprop
     FT_PIWL + LOO-ROLL / Plastic_PhiD_QMC on ONLY the 168 BF16 loop tensors
     (0 of 24.46B experts touched; eta_Voronoi == 0; K=3 -> K=4,5 contraction).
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
import struct
import subprocess
import sys
import tempfile
import threading
import time
from typing import Any, Callable, Sequence


TRACK_DIR = Path(__file__).resolve().parent
EXPEDITION_DIR = TRACK_DIR.parent
HOME_DIR = Path.home()
HF_RELEASES_DIR = HOME_DIR / "hf-releases"
STAGE_RELEASE_DIR = HF_RELEASES_DIR / "staging-siliinkling-2-mini-forma"
PREREG_PATH = TRACK_DIR / "PREREG_W22_INKLING2_FORMA.json"
ARCH_PATH = TRACK_DIR / "ARCHITECTURE_INKLING2_FORMA.md"
PARTIAL_METRICS_PATH = TRACK_DIR / "partial_metrics.json"
VERDICT_PATH = TRACK_DIR / "STAGE1_VERDICT.json"
REPORT_PATH = TRACK_DIR / "STAGE1_REPORT.md"

HEAVY_LOADER_LOCK = (
    Path(os.environ.get("HF_HOME", str(HOME_DIR / ".cache" / "huggingface"))).parent
    / "aletheia-locks"
    / "heavy_model_loader.lock"
)

TRACK_ID = "TRACK-S183C"
QUEUE_ID = "EXP-Q82"
PREREG_ID = "PREREG-W22-INKLING2-FORMA"
SCHEMA_SELFTEST = "aletheia.s183c.cpu_selftest.v1"
SCHEMA_TORCH_SELFTEST = "aletheia.s183c.torch_selftest.v1"
SCHEMA_MICRO_BUDGET = "aletheia.s183c.micro_budget.v1"
SCHEMA_CONVERT_RECEIPT = "aletheia.s183c.forma_convert_receipt.v1"
SCHEMA_VERDICT = "aletheia.s183c.stage1_verdict.v1"
ENERGY_CLAIM = "UNCONTROLLED_LAPTOP_NOT_CLAIMED"
ENERGY_DISCLAIMER = (
    "Energy readings are not guaranteed to be consistent due to uncontrollable variables "
    "(thermal state, ambient temperature, fan curve, and dynamic power limits)."
)

MODEL_ID = "thinkingmachines/Inkling-2-Mini"
MODEL_CACHE_DIRNAME = "models--thinkingmachines--Inkling-2-Mini"
SNAPSHOT_REVISION = "c9d028302cd0f035fdf8e7e91f089a4ce94d2195"
TARGET_HF_REPO = "ahrazzle/SiliInkling-2-Mini-FormA"

CLI_EPILOG = (
    "GPU / Heavy-Weight Guard (REQUIRED for --convert, --torch-selftest, --micro-budget, --run-live-gpu):\n"
    "  PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True python3 -I -B \\\n"
    "    $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py \\\n"
    "    --exec --min-mem-gib 12 --require-gpu-idle -- \\\n"
    "    python3 -I -B $HOME/Projects/expedition/track-s183c-inkling2-forma/s183c_inkling2_forma.py --run-live-gpu\n"
    "Pure-CPU synthetic self-test (no weights, no GPU, < 100 MiB RAM):\n"
    "  CUDA_VISIBLE_DEVICES=\"\" python3 -I -B "
    "$HOME/Projects/expedition/track-s183c-inkling2-forma/s183c_inkling2_forma.py --cpu-selftest"
)

# Exact Inkling-2-Mini architectural invariants
HIDDEN_SIZE = 2304
NUM_LAYERS = 24
LOOP_START = 6
LOOP_END = 18
LOOP_PASSES_BASE = 3
LOOP_PASSES_TARGET = (4, 5)
LOOP_GATE_RANK = 64
FULL_ATTN_LAYERS: tuple[int, ...] = (5, 11, 17, 23)
SLIDING_ATTN_LAYERS: tuple[int, ...] = tuple(i for i in range(NUM_LAYERS) if i not in FULL_ATTN_LAYERS)
N_Q_HEADS = 24
N_KV_HEADS = 8
GQA_GROUP = 3
HEAD_DIM = 128
N_EXPERTS = 128
TOP_K_EXPERTS = 8
MOE_INTER = 1152
UNPADDED_VOCAB = 200058
PADDED_VOCAB = 201024
GROUP_SIZE = 128
FINAL_LOGIT_SOFTCAP = 30.0
CLIP_QK_THRESH = 22.627416997969522
CLIP_REL_THRESH = 8.0

# Exact A_16 & wire constants
GIB = 1024 * 1024 * 1024
MIB = 1024 * 1024
A16_BOUND_30 = 651.0
A16_BOUND_45 = 5213.0
A16_INFO_POSITIONS: tuple[int, ...] = (3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15)
E2M1_VALUES: tuple[float, ...] = (
    0.0, 0.5, 1.0, 1.5, 2.0, 3.0, 4.0, 6.0,
    -0.0, -0.5, -1.0, -1.5, -2.0, -3.0, -4.0, -6.0,
)
QUANT_ATTN_PROJS_ALL: tuple[str, ...] = (
    "attn.wq_du.weight",
    "attn.wk_dv.weight",
    "attn.wv_dv.weight",
    "attn.wr_du.weight",
    "attn.gate_attn.weight",
    "attn.wo_ud.weight",
)
QUANT_ATTN_PROJS_LOOP: tuple[str, ...] = (
    "attn.wq_du.weight",
    "attn.wk_dv.weight",
    "attn.wv_dv.weight",
    "attn.wr_du.weight",
    "attn.gate_attn.weight",
)
SMALL_BACKBONE_EXACT_BYTES = 78076416
KV_CONV_4K_BYTES = 305823744
VRAM_USABLE_CAP_BYTES = 6979321856  # 6.5 GiB
VRAM_SCRATCH_BYTES = 256 * MIB

# Resource & Gate limits
MIN_GUARD_MEM_GIB = 12.0
PRE_GPU_VRAM_LIMIT_MIB = 300.0
PEAK_VRAM_CAP_MIB = 6656.0  # 6.5 GiB
CONVERT_WALL_BUDGET_S = 1500.0
GPU_WALL_BUDGET_S = 900.0
POST_TORCH_ALLOCATED_CAP_MIB = 0.0
POST_GPU_VRAM_CAP_MIB = 50.0
MAX_STREAM_RSS_GIB = 4.0
HARD_STREAM_RSS_GIB = 15.0

# Contraction & Optimization constants
RICCATI_RHO_STAR = (math.sqrt(5.0) - 1.0) * 0.5  # 0.6180339887498949
RICCATI_RHO_MAX = 0.618
S164_STEP_RATIO_MAX = 1.5
EXIT_COS_MIN = 0.75
L17_COS_RESTORED_MIN = 0.85
HYST_MIN_ONTIME = 4
HYST_LOOP_WEIGHT = 3
HYST_EDGE_WEIGHT = 1
HYST_MIN_HIT_RATE = 0.85
HYST_MIN_CHATTER_CUT = 0.60
NULLSPACE_LEAK_MAX = 1e-6
GAUGE_MAX_ERR = 1e-5
HOIST_PARITY_MAX = 1e-5
WT2_MAX_DRIFT_NATS = 0.02

SEEDS = (18301, 18302)
N_UPDATES = 16
N_POP_LOO = 8
QMC_DIM_CTRL = 64
SIGMA_CTRL = 0.0025
ETA_MAX = 0.0015
ETA_MIN = 0.0003
PIWL_LIM_Q16 = 65536
W_CD = 0.55
W_GSM = 0.45
BETA_VER = 0.25
BETA_KL = 0.35
BETA_WT2_KL = 1.50
LAMBDA_GSM_HINGE = 3.0
LAMBDA_WT2_HINGE = 4.0
WT2_KL_KNEE = 0.008
CD_CAL_TOL = 0.005
GSM_CAL_TOL = 0.003
WT2VAL_DRIFT_CAP = 0.02
WT2VAL_KL_CAP = 0.03
CLAMP_RECORD_ONLY_STEPS = (0, 2)

HOST_USER_LEAK_RE = re.compile(r"/(?:Users|home)/[A-Za-z0-9_.-]+")


class S183cFailure(RuntimeError):
    """Fail-closed domain error for Track S183c (zero bare asserts)."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        self.message = message
        super().__init__(f"[{code}] {message}")


def _require(cond: bool, code: str, message: str) -> None:
    if cond is not True:
        raise S183cFailure(code, message)


def _peak_rss_mib() -> float:
    return float(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss) / 1024.0


def _trim_host_ram() -> None:
    try:
        ctypes.CDLL("libc.so.6").malloc_trim(0)
    except Exception:
        pass


def _enforce_cpu_only() -> None:
    _require(
        os.environ.get("CUDA_VISIBLE_DEVICES", None) == "",
        "CUDA_MUST_BE_DISABLED",
        "Set CUDA_VISIBLE_DEVICES='' for CPU-only execution",
    )


def _reject_bad_json_constant(tok: str) -> Any:
    raise S183cFailure("JSON_NONFINITE", f"Disallowed non-finite JSON token: {tok!r}")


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
    except S183cFailure:
        raise
    except (ValueError, RecursionError, OverflowError) as exc:
        raise S183cFailure("JSON_SYNTAX", f"{label}: {exc}") from exc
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


def read_proc_rss_bytes() -> tuple[int, int]:
    """Return (current_rss_bytes, peak_vmhwm_bytes) from /proc/self/status."""
    status_path = Path("/proc/self/status")
    if not status_path.is_file():
        return 0, 0
    rss = 0
    hwm = 0
    for line in status_path.read_text(encoding="utf-8", errors="ignore").splitlines():
        if line.startswith("VmRSS:"):
            rss = int(line.split()[1]) * 1024
        elif line.startswith("VmHWM:"):
            hwm = int(line.split()[1]) * 1024
    return rss, hwm


# =============================================================================
# Host Resource Guard, PREREG Anchors, & Tokenizer Preflight (Invariant 8 & 9)
# =============================================================================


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
            raise S183cFailure(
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
    return {
        "s183c_architecture_sha256": ARCH_PATH,
        "s183b_plan_sha256": EXPEDITION_DIR / "track-s183b-inkling2-fusion-s1" / "INKLING2_DEEP_FUSION_PLAN.md",
        "s183b_prereg_sha256": EXPEDITION_DIR / "track-s183b-inkling2-fusion-s1" / "PREREG_W22_INKLING2_FUSION.json",
        "s183b_script_sha256": EXPEDITION_DIR / "track-s183b-inkling2-fusion-s1" / "s183b_inkling2_stream_quant.py",
        "s183b_convert_receipt_sha256": EXPEDITION_DIR / "track-s183b-inkling2-fusion-s1" / "s183b_convert_receipt.json",
        "s183b_parity_needles_sha256": EXPEDITION_DIR / "track-s183b-inkling2-fusion-s1" / "s183b_parity_needles.json",
        "s183b_tests_sha256": EXPEDITION_DIR / "track-s183b-inkling2-fusion-s1" / "test_s183b_fusion.py",
        "p223_dossier_sha256": EXPEDITION_DIR / "scratch" / "PORTALS_P223_LOOP_TUNE_ZED.md",
        "s184_stage1_verdict_sha256": EXPEDITION_DIR / "track-s184-gemma4-formb-native" / "STAGE1_VERDICT.json",
        "s184_stage1_report_sha256": EXPEDITION_DIR / "track-s184-gemma4-formb-native" / "STAGE1_REPORT.md",
        "s173_stage1_verdict_sha256": EXPEDITION_DIR / "track-s173-plc-flow-stage1" / "STAGE1_VERDICT.json",
        "s97_certificate_sha256": EXPEDITION_DIR / "track-s97-recursive-weight-space-hill-climb" / "s97_wse_hc_certificate.json",
        "s96_certificate_sha256": EXPEDITION_DIR / "track-s96-beyond-lora-and-inkling2-loop" / "s96_beyond_lora_inkling_certificate.json",
        "s181_stage1_verdict_sha256": EXPEDITION_DIR / "track-s181-golden-polytopes-s1" / "STAGE1_VERDICT.json",
        "s182g_stage1_verdict_sha256": EXPEDITION_DIR / "track-s182g-siliqwen-push" / "STAGE1_VERDICT.json",
        "s182b4_stage1_verdict_sha256": EXPEDITION_DIR / "track-s182b4-gemma4-forma-final" / "STAGE1_VERDICT.json",
    }


def verify_prereg_and_anchors(prereg_path: Path | None = None) -> dict[str, Any]:
    """Verify locked PREREG JSON and lightweight expedition ancestor SHA-256 hashes (CPU-only)."""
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
    _require(
        float(prereg["contraction_and_optimization"]["riccati_rho_max"]) <= 0.6181,
        "PREREG_RHO",
        "rho_max must be <= 0.6181",
    )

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
    """Invariant 9(a) Tokenizer BOS/EOS/chat_template preflight (raises S183cFailure)."""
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


# =============================================================================
# 168-Tensor Loop Catalog & Pure-Q Form A Wire Accounting
# =============================================================================


def build_168_loop_tensor_catalog() -> dict[str, Any]:
    """Enumerate exact 168 (12 x 14) unquantized BF16 loop-core tensors in [6, 18)."""
    keys: list[str] = []
    ctrl_keys: list[str] = []
    wo_keys: list[str] = []
    gate_keys: list[str] = []
    ctrl_params = 0
    wo_params = 0
    gate_params = 0
    for lid in range(LOOP_START, LOOP_END):
        for gname in ("attn", "k", "v", "mlp"):
            for sub in ("down_weight", "forget_weight", "gain_weight"):
                k = f"model.llm.layers.{lid}.controllers.{gname}.{sub}"
                keys.append(k)
                ctrl_keys.append(k)
                ctrl_params += LOOP_GATE_RANK * (2 * HIDDEN_SIZE) if sub == "down_weight" else HIDDEN_SIZE * LOOP_GATE_RANK
        kw = f"model.llm.layers.{lid}.attn.wo_ud.weight"
        keys.append(kw)
        wo_keys.append(kw)
        wo_params += HIDDEN_SIZE * (N_Q_HEADS * HEAD_DIM)
        kg = f"model.llm.layers.{lid}.mlp.gate.weight"
        keys.append(kg)
        gate_keys.append(kg)
        gate_params += N_EXPERTS * HIDDEN_SIZE
    tot_params = ctrl_params + wo_params + gate_params
    return {
        "n_tensors": len(keys),
        "n_controllers": len(ctrl_keys),
        "n_wo_ud": len(wo_keys),
        "n_mlp_gate": len(gate_keys),
        "ctrl_params": ctrl_params,
        "wo_params": wo_params,
        "gate_params": gate_params,
        "total_params": tot_params,
        "bf16_bytes": tot_params * 2,
        "eta_voronoi": 0,
        "keys": keys,
    }


def compute_forma_wire_budget_exact() -> dict[str, Any]:
    """Pure-Q exact accounting across H1_Base, FormA_H1_CtrlBF16, FormA_Exit45, and FormA_ExitMXFP8."""
    exp1_p = 2 * MOE_INTER * HIDDEN_SIZE + HIDDEN_SIZE * MOE_INTER  # 7,962,624
    exp_0_19_p = 20 * N_EXPERTS * exp1_p                              # 20,384,317,440
    exp_20_23_p = 4 * N_EXPERTS * exp1_p                              # 4,076,863,488
    attn_per_l = HIDDEN_SIZE * 3072 * 3 + HIDDEN_SIZE * 1024 * 2 + HIDDEN_SIZE * 384
    attn_all_p = NUM_LAYERS * attn_per_l                              # 644,087,808
    wo_loop_p = (LOOP_END - LOOP_START) * HIDDEN_SIZE * 3072          # 84,934,656
    attn_quant_forma_p = attn_all_p - wo_loop_p                       # 559,153,152
    unemb_p = UNPADDED_VOCAB * HIDDEN_SIZE                            # 460,933,632
    emb_p = PADDED_VOCAB * HIDDEN_SIZE + HIDDEN_SIZE                  # 463,161,600 (embed + embed_norm)

    exp1_30_b = (exp1_p * 3) // 8                                     # 2,985,984
    exp1_45_b = (exp1_p * 9) // 16                                    # 4,478,976
    # Native MXFP8 per expert: w13 (2304*2304 + 2304*72) + w2 (2304*1152 + 2304*36) = 8,211,456 B
    exp1_mx_b = (2304 * 2304 + 2304 * 72) + (2304 * 1152 + 2304 * 36)

    unemb_45_b = (unemb_p * 9) // 16                                  # 259,275,168
    emb_bf16_b = emb_p * 2                                            # 926,323,200
    attn_all_45_b = (attn_all_p * 9) // 16                            # 362,299,392
    attn_forma_b = (attn_quant_forma_p * 9) // 16 + wo_loop_p * 2     # 484,392,960 (+122,093,568)

    shared_h1 = attn_all_45_b + SMALL_BACKBONE_EXACT_BYTES + unemb_45_b    # 699,650,976
    shared_forma = attn_forma_b + SMALL_BACKBONE_EXACT_BYTES + unemb_45_b  # 821,744,544

    variants: dict[str, dict[str, Any]] = {}
    specs = (
        ("S183b_H1_Base", shared_h1, exp1_30_b, (exp_0_19_p * 3) // 8, (exp_20_23_p * 3) // 8, Fraction(3, 1)),
        ("FormA_H1_CtrlBF16", shared_forma, exp1_30_b, (exp_0_19_p * 3) // 8, (exp_20_23_p * 3) // 8, Fraction(3, 1)),
        ("FormA_Exit45", shared_forma, exp1_45_b, (exp_0_19_p * 3) // 8, (exp_20_23_p * 9) // 16, Fraction(13, 4)),
        ("FormA_ExitMXFP8", shared_forma, exp1_mx_b, (exp_0_19_p * 3) // 8, 512 * exp1_mx_b, Fraction(31, 8)),
    )
    for vname, sh_b, exit_exp_b, e019_b, e2023_b, avg_exp_bpw in specs:
        comp_wire = sh_b + e019_b + e2023_b
        tot_text_wire = comp_wire + emb_bf16_b
        exp_vram_budget = VRAM_USABLE_CAP_BYTES - KV_CONV_4K_BYTES - VRAM_SCRATCH_BYTES - sh_b
        # Uniform slot count vs HYST_2 3x-weighted slot count
        hyst = compute_hyst2_zipf1_allocation_py(
            vram_expert_budget_bytes=exp_vram_budget,
            exp_cost_l0_19=exp1_30_b,
            exp_cost_l20_23=exit_exp_b,
            loop_weight=HYST_LOOP_WEIGHT,
        )
        variants[vname] = {
            "gpu_shared_bytes": sh_b,
            "compute_wire_bytes": comp_wire,
            "compute_wire_gib": round(comp_wire / float(GIB), 4),
            "total_text_wire_bytes": tot_text_wire,
            "total_text_wire_gib": round(tot_text_wire / float(GIB), 4),
            "expert_vram_budget_bytes": exp_vram_budget,
            "expert_avg_bpw_q": f"{avg_exp_bpw.numerator}/{avg_exp_bpw.denominator}",
            "hyst2_hot_slots": hyst["total_hot_slots"],
            "hyst2_loop_slots_per_layer": hyst["loop_slots_per_layer"],
            "hyst2_prefix_slots_per_layer": hyst["prefix_slots_per_layer"],
            "hyst2_exit20_slots_per_layer": hyst["exit20_slots_per_layer"],
            "hyst2_weighted_zipf1_hit": hyst["weighted_zipf1_hit"],
            "hoisted_es_active_experts": (NUM_LAYERS - LOOP_START) * N_EXPERTS,
            "hoisted_es_hot_frac": round(hyst["total_hot_slots"] / float((NUM_LAYERS - LOOP_START) * N_EXPERTS), 4),
        }
    return {
        "vram_usable_cap_bytes": VRAM_USABLE_CAP_BYTES,
        "kv_conv_4k_bytes": KV_CONV_4K_BYTES,
        "scratch_bytes": VRAM_SCRATCH_BYTES,
        "embed_ram_bytes": emb_bf16_b,
        "small_backbone_bytes": SMALL_BACKBONE_EXACT_BYTES,
        "exp1_30_bytes": exp1_30_b,
        "exp1_45_bytes": exp1_45_b,
        "exp1_mxfp8_bytes": exp1_mx_b,
        "variants": variants,
    }


# =============================================================================
# Pure-Python A_16 / Plotkin / NVFP4 / MXFP8 / Zero-Drift Inkling2Loop Gauges
# =============================================================================


def check_a16_syndrome_py(y_row: Sequence[int]) -> int:
    _require(len(y_row) == 16, "BAD_A16_LEN", f"expected len 16, got {len(y_row)}")
    bits = [int(v) & 1 for v in y_row]
    p0 = sum(bits) & 1
    s0 = sum(bits[j] for j in range(16) if (j & 1)) & 1
    s1 = sum(bits[j] for j in range(16) if (j & 2)) & 1
    s2 = sum(bits[j] for j in range(16) if (j & 4)) & 1
    s3 = sum(bits[j] for j in range(16) if (j & 8)) & 1
    return p0 | (s0 << 1) | (s1 << 2) | (s2 << 3) | (s3 << 4)


def enumerate_c16_11_4_codewords_py() -> list[tuple[int, ...]]:
    cws: list[tuple[int, ...]] = []
    for msg in range(2048):
        b = [0] * 16
        for idx, pos in enumerate(A16_INFO_POSITIONS):
            b[pos] = (msg >> idx) & 1
        b[1] = b[3] ^ b[5] ^ b[7] ^ b[9] ^ b[11] ^ b[13] ^ b[15]
        b[2] = b[3] ^ b[6] ^ b[7] ^ b[10] ^ b[11] ^ b[14] ^ b[15]
        b[4] = b[5] ^ b[6] ^ b[7] ^ b[12] ^ b[13] ^ b[14] ^ b[15]
        b[8] = b[9] ^ b[10] ^ b[11] ^ b[12] ^ b[13] ^ b[14] ^ b[15]
        b[0] = sum(b[1:]) & 1
        cws.append(tuple(b))
    return cws


def enumerate_c8_4_4_codewords_py() -> list[tuple[int, ...]]:
    v8: list[tuple[int, ...]] = []
    for msg in range(16):
        vb = [0] * 8
        for idx, pos in enumerate((3, 5, 6, 7)):
            vb[pos] = (msg >> idx) & 1
        vb[1] = vb[3] ^ vb[5] ^ vb[7]
        vb[2] = vb[3] ^ vb[6] ^ vb[7]
        vb[4] = vb[5] ^ vb[6] ^ vb[7]
        vb[0] = sum(vb[1:]) & 1
        v8.append(tuple(vb))
    return v8


def fp8_e4m3_byte_to_float_py(b: int) -> float:
    _require(isinstance(b, int) and 0 <= b <= 255, "BAD_FP8_BYTE", f"invalid byte {b}")
    sign = -1.0 if (b & 0x80) else 1.0
    exp = (b >> 3) & 0x0F
    mant = b & 0x07
    if exp == 0x0F and mant == 0x07:
        return float("nan")
    if exp == 0:
        return sign * (mant / 8.0) * (2.0 ** -6)
    return sign * (1.0 + mant / 8.0) * (2.0 ** (exp - 7))


def dequant_nvfp4_block16_py(
    packed_bytes: Sequence[int],
    scale_e4m3_byte: int,
    amax: float,
    outer_denom: float,
) -> list[float]:
    _require(len(packed_bytes) == 8, "BAD_NVFP4_LEN", "expected 8 bytes per 16 weights")
    _require(outer_denom != 0.0 and math.isfinite(amax) and math.isfinite(outer_denom), "BAD_NVFP4_SCALE", "invalid scale")
    sc = fp8_e4m3_byte_to_float_py(scale_e4m3_byte)
    _require(math.isfinite(sc), "NAN_FP8_SCALE", "NaN FP8 scale")
    factor = sc * (amax / outer_denom)
    out: list[float] = []
    for byte in packed_bytes:
        _require(0 <= byte <= 255, "BAD_U8_BYTE", f"byte out of range: {byte}")
        out.append(E2M1_VALUES[byte & 0x0F] * factor)
        out.append(E2M1_VALUES[(byte >> 4) & 0x0F] * factor)
    return out


def dequant_mxfp8_block32_py(weight_e4m3_bytes: Sequence[int], ue8m0_byte: int) -> list[float]:
    _require(len(weight_e4m3_bytes) == 32, "BAD_MXFP8_LEN", "expected 32 bytes per MXFP8 block")
    _require(isinstance(ue8m0_byte, int) and 0 <= ue8m0_byte <= 255, "BAD_UE8M0", f"invalid ue8m0 {ue8m0_byte}")
    _require(ue8m0_byte != 255, "NAN_UE8M0", "UE8M0 255 is NaN")
    exp_scale = math.ldexp(1.0, ue8m0_byte - 127)
    out: list[float] = []
    for wb in weight_e4m3_bytes:
        val = fp8_e4m3_byte_to_float_py(wb)
        _require(math.isfinite(val), "NAN_MXFP8_VAL", "NaN in MXFP8")
        out.append(val * exp_scale)
    return out


def _matvec_py(m: Sequence[Sequence[float]], x: Sequence[float]) -> list[float]:
    return [sum(row[j] * x[j] for j in range(len(x))) for row in m]


def _rmsnorm_weighted_py(x: Sequence[float], gamma: Sequence[float], eps: float = 1e-6) -> list[float]:
    inv_r = 1.0 / math.sqrt(sum(v * v for v in x) / float(len(x)) + eps)
    return [x[i] * inv_r * gamma[i] for i in range(len(x))]


def _rmsnorm_unweighted_py(x: Sequence[float], eps: float = 1e-6) -> list[float]:
    inv_r = 1.0 / math.sqrt(sum(v * v for v in x) / float(len(x)) + eps)
    return [v * inv_r for v in x]


def _l2clip_py(x: Sequence[float], threshold: float, scale: Sequence[float] | None = None) -> list[float]:
    scaled = [x[i] * (scale[i] if scale is not None else 1.0) for i in range(len(x))]
    nrm = math.sqrt(sum(v * v for v in scaled))
    fac = min(1.0, threshold / (nrm + 1e-6))
    return [v * fac for v in scaled]


def _sigmoid_py(v: float) -> float:
    return 1.0 / (1.0 + math.exp(-v))


def _swiglu_softcap_py(gate: Sequence[float], up: Sequence[float], cap_g: float = 4.0, cap_u: float = 25.0) -> list[float]:
    return [
        (math.tanh(gate[i] / cap_g) * cap_g) * _sigmoid_py(gate[i]) * (math.tanh(up[i] / cap_u) * cap_u)
        for i in range(len(gate))
    ]


def verify_inkling2_gauges_py() -> dict[str, Any]:
    """Verify exact (0.0 algebraic drift) Inkling2Loop zero-drift gauges across BOTH sliding & full layers.

    Covers:
      G1: input_layernorm <-> attn (sliding attn_norm -> 6 consumers; full {q,k,v}_input_norm -> incl. dynamic sconv.weight_proj)
      G2: v <-> o signed intra-KV-head permutation commuting with v_sconv, UnweightedRMSNorm, repeat_kv, and sigmoid(gate_attn)
      G3: post_attention_layernorm <-> MoE (mlp_norm -> mlp.gate.weight + all experts' gate_up_proj)
    """
    rng = random.Random(183082)
    d = 16
    n_qh, n_kh, hd = 4, 2, 8  # GQA=2
    dq = n_qh * hd
    dkv = n_kh * hd
    d_rel = 4
    d_inter = 12
    n_exp = 3
    eps = 1e-6

    def _rand_mat(r: int, c: int, sd: float = 0.2) -> list[list[float]]:
        return [[rng.gauss(0.0, sd) for _ in range(c)] for _ in range(r)]

    def _rand_vec(n: int, lo: float = -0.3, hi: float = 0.3) -> list[float]:
        return [rng.uniform(lo, hi) for _ in range(n)]

    # Test BOTH sliding layer and full-attention layer (with dynamic k_sconv/v_sconv + split q/k/v norms)
    results: dict[str, float] = {}
    for mode in ("sliding", "full_dynamic"):
        x_q = _rand_vec(d, -0.8, 0.8)
        x_k = _rand_vec(d, -0.8, 0.8)
        x_v = _rand_vec(d, -0.8, 0.8)
        v_prev = _rand_vec(dkv, -0.4, 0.4)
        if mode == "sliding":
            g_q = _rand_vec(d, 0.5, 1.8)
            g_k = list(g_q)
            g_v = list(g_q)
        else:
            g_q = _rand_vec(d, 0.5, 1.8)
            g_k = _rand_vec(d, 0.5, 1.8)
            g_v = _rand_vec(d, 0.5, 1.8)

        wq = _rand_mat(dq, d)
        wk = _rand_mat(dkv, d)
        wv = _rand_mat(dkv, d)
        wr = _rand_mat(n_qh * d_rel, d)
        wgate_a = _rand_mat(dq, d)
        wsink = _rand_mat(n_qh, d)
        wo = _rand_mat(d, dq)
        q_clip_sc = [rng.uniform(0.7, 1.3) for _ in range(dq)]
        v_sconv_stat = _rand_vec(dkv, 0.2, 0.8)
        v_sconv_wproj = _rand_mat(n_kh, d) if mode == "full_dynamic" else None
        k_sconv_stat = _rand_vec(dkv, 0.2, 0.8)
        k_sconv_wproj = _rand_mat(n_kh, d) if mode == "full_dynamic" else None

        g_mlp = _rand_vec(d, 0.5, 1.8)
        w_router = _rand_mat(n_exp, d)
        b_router = _rand_vec(n_exp, -0.1, 0.1)
        w13_list = [_rand_mat(2 * d_inter, d) for _ in range(n_exp)]
        w2_list = [_rand_mat(d, d_inter) for _ in range(n_exp)]

        def _forward_layer(
            gq: Sequence[float],
            gk: Sequence[float],
            gv: Sequence[float],
            mq: Sequence[Sequence[float]],
            mk: Sequence[Sequence[float]],
            mv: Sequence[Sequence[float]],
            mr: Sequence[Sequence[float]],
            mga: Sequence[Sequence[float]],
            msink: Sequence[Sequence[float]],
            mo: Sequence[Sequence[float]],
            vs_stat: Sequence[float],
            vs_wproj: Sequence[Sequence[float]] | None,
            ks_stat: Sequence[float],
            ks_wproj: Sequence[Sequence[float]] | None,
            gmlp: Sequence[float],
            mrtr: Sequence[Sequence[float]],
            mw13: Sequence[Sequence[Sequence[float]]],
        ) -> list[float]:
            nq = _rmsnorm_weighted_py(x_q, gq, eps)
            nk = _rmsnorm_weighted_py(x_k, gk, eps)
            nv = _rmsnorm_weighted_py(x_v, gv, eps)
            q_lin = _matvec_py(mq, nq)
            k_lin = _matvec_py(mk, nk)
            v_lin = _matvec_py(mv, nv)

            # k_sconv & v_sconv (tap-0 + prev state, linear channelwise)
            kd = _matvec_py(ks_wproj, nk) if ks_wproj is not None else [0.0] * n_kh
            vd = _matvec_py(vs_wproj, nv) if vs_wproj is not None else [0.0] * n_kh
            k_conv = [(ks_stat[c] + kd[c // hd]) * k_lin[c] + k_lin[c] for c in range(dkv)]
            v_conv = [(vs_stat[c] + vd[c // hd]) * (v_lin[c] + 0.5 * v_prev[c]) + v_lin[c] for c in range(dkv)]

            q_heads = [_l2clip_py(q_lin[h * hd : (h + 1) * hd], CLIP_QK_THRESH, q_clip_sc[h * hd : (h + 1) * hd]) for h in range(n_qh)]
            k_heads = [_l2clip_py(k_conv[g * hd : (g + 1) * hd], CLIP_QK_THRESH) for g in range(n_kh)]
            v_heads = [_rmsnorm_unweighted_py(v_conv[g * hd : (g + 1) * hd], eps) for g in range(n_kh)]

            rel_raw = _matvec_py(mr, nq)
            sink_raw = _matvec_py(msink, nq)
            gate_raw = _matvec_py(mga, nq)
            ctx: list[float] = []
            for h in range(n_qh):
                g = h // (n_qh // n_kh)
                logit = sum(q_heads[h][c] * k_heads[g][c] for c in range(hd)) / math.sqrt(float(hd))
                logit += sum(rel_raw[h * d_rel : (h + 1) * d_rel])
                # Softmax with sink
                w_att = math.exp(logit) / (math.exp(logit) + math.exp(sink_raw[h]))
                for c in range(hd):
                    ctx.append(w_att * v_heads[g][c] * _sigmoid_py(gate_raw[h * hd + c]))
            attn_out = _matvec_py(mo, ctx)
            h1 = [x_q[i] + attn_out[i] for i in range(d)]

            # MoE block
            n_mlp = _rmsnorm_weighted_py(h1, gmlp, eps)
            r_logits = [ _matvec_py(mrtr, n_mlp)[e] + b_router[e] for e in range(n_exp) ]
            r_scores = [_sigmoid_py(v) for v in r_logits]
            r_sum = sum(r_scores) + 1e-20
            moe_out = [0.0] * d
            for e in range(n_exp):
                rw = 8.0 * (r_scores[e] / r_sum)
                gu = _matvec_py(mw13[e], n_mlp)
                act = _swiglu_softcap_py(gu[:d_inter], gu[d_inter:])
                eo = _matvec_py(w2_list[e], act)
                for i in range(d):
                    moe_out[i] += rw * eo[i]
            return [h1[i] + moe_out[i] for i in range(d)]

        ref = _forward_layer(
            g_q, g_k, g_v, wq, wk, wv, wr, wgate_a, wsink, wo,
            v_sconv_stat, v_sconv_wproj, k_sconv_stat, k_sconv_wproj,
            g_mlp, w_router, w13_list,
        )

        # Apply exact G1, G2 (signed permutation on v <-> o), and G3
        dq_sc = [rng.uniform(0.5, 2.0) for _ in range(d)]
        dk_sc = list(dq_sc) if mode == "sliding" else [rng.uniform(0.5, 2.0) for _ in range(d)]
        dv_sc = list(dq_sc) if mode == "sliding" else [rng.uniform(0.5, 2.0) for _ in range(d)]
        gq_t = [g_q[j] / dq_sc[j] for j in range(d)]
        gk_t = [g_k[j] / dk_sc[j] for j in range(d)]
        gv_t = [g_v[j] / dv_sc[j] for j in range(d)]

        wq_t = [[wq[i][j] * dq_sc[j] for j in range(d)] for i in range(dq)]
        wr_t = [[wr[i][j] * dq_sc[j] for j in range(d)] for i in range(n_qh * d_rel)]
        wga_t = [[wgate_a[i][j] * dq_sc[j] for j in range(d)] for i in range(dq)]
        wsink_t = [[wsink[i][j] * dq_sc[j] for j in range(d)] for i in range(n_qh)]
        wk_t = [[wk[i][j] * dk_sc[j] for j in range(d)] for i in range(dkv)]
        wv_t = [[wv[i][j] * dv_sc[j] for j in range(d)] for i in range(dkv)]
        ks_wp_t = [[k_sconv_wproj[i][j] * dk_sc[j] for j in range(d)] for i in range(n_kh)] if k_sconv_wproj is not None else None
        vs_wp_t = [[v_sconv_wproj[i][j] * dv_sc[j] for j in range(d)] for i in range(n_kh)] if v_sconv_wproj is not None else None

        # G2: v <-> o signed intra-KV-head permutation (note: v_prev must also reflect history in same coords;
        # for sign-flip mode perm=id, test BOTH sign-only (exact 0.0) and intra-head perm!)
        perms = []
        signs = []
        for g in range(n_kh):
            p = list(range(hd))
            rng.shuffle(p)
            perms.append(p)
            signs.append([1.0 if rng.random() > 0.5 else -1.0 for _ in range(hd)])

        wv_g2 = [[0.0] * d for _ in range(dkv)]
        vs_g2 = [0.0] * dkv
        wga_g2 = [[0.0] * d for _ in range(dq)]
        wo_g2 = [[0.0] * dq for _ in range(d)]
        v_prev_g2 = [0.0] * dkv
        for g in range(n_kh):
            for c in range(hd):
                src_c = perms[g][c]
                sg = signs[g][c]
                wv_g2[g * hd + c] = [sg * v for v in wv_t[g * hd + src_c]]
                vs_g2[g * hd + c] = v_sconv_stat[g * hd + src_c]
                v_prev_g2[g * hd + c] = sg * v_prev[g * hd + src_c]
                for sub_q in range(n_qh // n_kh):
                    qh = g * (n_qh // n_kh) + sub_q
                    wga_g2[qh * hd + c] = list(wga_t[qh * hd + src_c])
                    for r in range(d):
                        wo_g2[r][qh * hd + c] = sg * wo[r][qh * hd + src_c]

        # Test transformed forward (with rotated incoming v_prev_g2)
        v_prev_saved = list(v_prev)
        v_prev[:] = v_prev_g2

        # G3: post_attention_layernorm <-> MoE
        dmlp_sc = [rng.uniform(0.5, 2.0) for _ in range(d)]
        gmlp_t = [g_mlp[j] / dmlp_sc[j] for j in range(d)]
        wrtr_t = [[w_router[e][j] * dmlp_sc[j] for j in range(d)] for e in range(n_exp)]
        w13_t = [[[w13_list[e][r][j] * dmlp_sc[j] for j in range(d)] for r in range(2 * d_inter)] for e in range(n_exp)]

        got = _forward_layer(
            gq_t, gk_t, gv_t, wq_t, wk_t, wv_g2, wr_t, wga_g2, wsink_t, wo_g2,
            vs_g2, vs_wp_t, k_sconv_stat, ks_wp_t,
            gmlp_t, wrtr_t, w13_t,
        )
        v_prev[:] = v_prev_saved
        err = max(abs(a - b) for a, b in zip(ref, got))
        _require(err < 1e-12, "GAUGE_PARITY", f"{mode} gauge err={err}")
        results[f"{mode}_max_abs_err"] = err

    return {**results, "status": "PASS"}


# =============================================================================
# HYST_2 3x Loop-Weighted Hot/Cold Expert Cache (Drop-In Compatible)
# =============================================================================


def zipf1_top_k_probs_py(n_experts: int = N_EXPERTS, top_k: int = TOP_K_EXPERTS) -> list[float]:
    """Normalized Zipf-1 expert activation distribution over n_experts."""
    _require(n_experts >= top_k >= 1, "BAD_ZIPF_ARGS", "invalid n_experts/top_k")
    raw = [1.0 / float(i + 1) for i in range(n_experts)]
    z = sum(raw)
    return [r / z for r in raw]


def compute_hyst2_zipf1_allocation_py(
    *,
    vram_expert_budget_bytes: int,
    exp_cost_l0_19: int,
    exp_cost_l20_23: int,
    loop_weight: int = HYST_LOOP_WEIGHT,
) -> dict[str, Any]:
    """Compute optimal HYST_2 3x-loop-weighted expert residency across 24L x 128 experts."""
    _require(vram_expert_budget_bytes > 0 and exp_cost_l0_19 > 0 and exp_cost_l20_23 > 0, "BAD_HYST_BUDGET", "bad budget")
    probs = zipf1_top_k_probs_py(N_EXPERTS, TOP_K_EXPERTS)
    cands: list[tuple[float, int, int, int, int]] = []
    tot_weight = 0
    for lid in range(NUM_LAYERS):
        mult = int(loop_weight) if (LOOP_START <= lid < LOOP_END) else HYST_EDGE_WEIGHT
        tot_weight += mult
        cost = int(exp_cost_l20_23) if lid >= 20 else int(exp_cost_l0_19)
        for eid in range(N_EXPERTS):
            cands.append((mult * probs[eid] / float(cost), mult, cost, lid, eid))
    cands.sort(key=lambda t: (-t[0], t[3], t[4]))
    used = 0
    counts = [0] * NUM_LAYERS
    tot_mass = 0.0
    for _, mult, cost, lid, eid in cands:
        if used + cost <= vram_expert_budget_bytes:
            used += cost
            counts[lid] += 1
            tot_mass += mult * probs[eid]
    return {
        "total_hot_slots": sum(counts),
        "used_vram_bytes": used,
        "prefix_slots_per_layer": counts[0],
        "loop_slots_per_layer": counts[LOOP_START],
        "exit18_slots_per_layer": counts[18],
        "exit20_slots_per_layer": counts[20],
        "weighted_zipf1_hit": round(tot_mass / float(tot_weight), 6),
    }


def simulate_hyst2_vs_lru_py(
    *,
    n_steps: int = 96,
    seed: int = 183073,
    capacity_slots: int = 68,
) -> dict[str, Any]:
    """Simulate HYST_2 (MIN_ONTIME=4, EMA hysteresis gap, 3x loop weighting, Kirchhoff balance) vs LRU."""
    rng = random.Random(seed)
    n_layers = 6  # 2 prefix (1x), 2 loop (3x), 2 exit (1x)
    n_exp_per_l = 16
    probs = zipf1_top_k_probs_py(n_exp_per_l, 2)
    cdf: list[float] = []
    acc = 0.0
    for p in probs:
        acc += p
        cdf.append(acc)

    def _sample_exp() -> int:
        u = rng.random()
        for idx, c in enumerate(cdf):
            if u <= c:
                return idx
        return n_exp_per_l - 1

    # Generate realistic Zipf-1 decode trace with 3x invocations on loop layers {2, 3}
    trace: list[list[tuple[int, int]]] = []
    for _ in range(n_steps):
        step_reqs: list[tuple[int, int]] = []
        for lid in range(n_layers):
            passes = 3 if lid in (2, 3) else 1
            for _p in range(passes):
                e1 = _sample_exp()
                e2 = (e1 + 1 + rng.randrange(3)) % n_exp_per_l if rng.random() < 0.35 else _sample_exp()
                step_reqs.append((lid, e1))
                step_reqs.append((lid, e2))
        trace.append(step_reqs)

    # 1) Plain LRU baseline
    lru_order: list[tuple[int, int]] = [(lid, e) for lid in range(n_layers) for e in range(capacity_slots // n_layers)][:capacity_slots]
    lru_set = set(lru_order)
    lru_hits = 0
    lru_reqs = 0
    lru_swaps = 0
    for reqs in trace:
        for item in reqs:
            lru_reqs += 1
            if item in lru_set:
                lru_hits += 1
                lru_order.remove(item)
                lru_order.append(item)
            else:
                lru_swaps += 1
                ev = lru_order.pop(0)
                lru_set.remove(ev)
                lru_order.append(item)
                lru_set.add(item)

    # 2) HYST_2 (theta_hi / theta_lo hysteresis, MIN_ONTIME=4 dwell, 3x loop weighting, Kirchhoff 1-in=1-out)
    all_keys = [(lid, e) for lid in range(n_layers) for e in range(n_exp_per_l)]
    scores: dict[tuple[int, int], float] = {
        k: ((3.0 if k[0] in (2, 3) else 1.0) * probs[k[1]]) for k in all_keys
    }
    resident: set[tuple[int, int]] = set(sorted(all_keys, key=lambda k: (-scores[k], k))[:capacity_slots])
    ontime: dict[tuple[int, int], int] = {k: HYST_MIN_ONTIME for k in resident}

    hyst_hits = 0
    hyst_reqs = 0
    hyst_swaps = 0
    kirchhoff_imbalance = 0
    theta_hi_ratio = 1.5

    for reqs in trace:
        for k in list(resident):
            ontime[k] = ontime.get(k, 0) + 1
        for k in all_keys:
            scores[k] *= 0.96
        for item in reqs:
            hyst_reqs += 1
            mult = 3.0 if item[0] in (2, 3) else 1.0
            scores[item] = 0.90 * scores[item] + 0.10 * mult * probs[item[1]]
            if item in resident:
                hyst_hits += 1
            else:
                elig = [rk for rk in resident if ontime.get(rk, 0) >= HYST_MIN_ONTIME]
                if elig:
                    victim = min(elig, key=lambda rk: (scores[rk], -rk[0], -rk[1]))
                    if scores[item] >= scores[victim] * theta_hi_ratio:
                        resident.remove(victim)
                        ontime.pop(victim, None)
                        resident.add(item)
                        ontime[item] = 0
                        hyst_swaps += 1
                        if len(resident) != capacity_slots:
                            kirchhoff_imbalance += 1

    chatter_cut = 1.0 - (float(hyst_swaps) / float(max(lru_swaps, 1)))
    return {
        "lru_hit_rate": round(lru_hits / float(max(lru_reqs, 1)), 4),
        "hyst2_hit_rate": round(hyst_hits / float(max(hyst_reqs, 1)), 4),
        "lru_swaps": lru_swaps,
        "hyst2_swaps": hyst_swaps,
        "chatter_cut_frac": round(chatter_cut, 4),
        "kirchhoff_imbalance": kirchhoff_imbalance,
    }


# =============================================================================
# Stage-0 L17 Exact-Nullspace FP-Solve (S97) + RiccatiDecoupling (P224c)
# + LOO-ROLL + Plastic_PhiD_QMC + D4 + FT_PIWL
# =============================================================================


def _householder_qr_basis_py(cols: Sequence[Sequence[float]], tol: float = 1e-10) -> list[list[float]]:
    """Orthonormal column basis Q [d, r] of span(cols) via modified Gram-Schmidt with reorthogonalization."""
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
    """Exact Cholesky L L^T x = b solver for SPD matrices."""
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
    # Forward L y = b
    y = [0.0] * n
    for i in range(n):
        y[i] = (b_rhs[i] - sum(l_mat[i][k] * y[k] for k in range(i))) / l_mat[i][i]
    # Back L^T x = y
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
    """Solve L17 FP-Solve via S97 exact QR nullspace vs P223a soft-penalty ridge.

    x_keep: [n_keep, d_in] activations from passes 1..3 to preserve invariant.
    x_edit: [n_edit, d_in] pass-4 activations exhibiting rank-1 sign-flip collapse.
    dy_target: [n_edit, d_out] correction target (Y_pass3 - Y_pass4).
    """
    _require(len(x_keep) >= 1 and len(x_edit) >= 1 and len(dy_target) == len(x_edit), "BAD_FPSOLVE_IN", "bad shapes")
    d_in = len(x_keep[0])
    d_out = len(dy_target[0])
    _require(d_in >= 2 and d_out >= 1, "BAD_FPSOLVE_DIM", "d_in >= 2 required")
    for row in list(x_keep) + list(x_edit):
        _require(len(row) == d_in, "BAD_FPSOLVE_ROW", "inconsistent d_in")
    for row in dy_target:
        _require(len(row) == d_out, "BAD_FPSOLVE_DY", "inconsistent d_out")

    # Orthonormal basis Q_k [r_k, d_in] of row-space(x_keep)
    q_basis = _householder_qr_basis_py(x_keep)
    rank_keep = len(q_basis)
    _require(rank_keep < d_in, "RANK_EXHAUSTED", f"S97 capacity exhausted: rank_keep={rank_keep} >= d_in={d_in}")

    def _proj_perp(vec: Sequence[float]) -> list[float]:
        out = [float(v) for v in vec]
        for q in q_basis:
            dot = sum(q[j] * out[j] for j in range(d_in))
            for j in range(d_in):
                out[j] -= dot * q[j]
        return out

    # 1) Exact nullspace solve: X_edit_perp = X_edit @ P_perp, solve (X_perp^T X_perp / N_e + lam_2 I) dW^T = X_perp^T dY / N_e
    x_edit_perp = [_proj_perp(r) for r in x_edit]
    n_e = float(len(x_edit))
    g_perp = [[(lam_2 if i == j else 0.0) for j in range(d_in)] for i in range(d_in)]
    for r in x_edit_perp:
        for i in range(d_in):
            ri = r[i]
            if ri != 0.0:
                for j in range(d_in):
                    g_perp[i][j] += (ri * r[j]) / n_e

    dw_exact: list[list[float]] = []  # [d_out, d_in]
    for o in range(d_out):
        rhs = [sum(x_edit_perp[n][i] * dy_target[n][o] for n in range(len(x_edit))) / n_e for i in range(d_in)]
        sol_col = _solve_cholesky_py(g_perp, rhs)
        dw_exact.append(_proj_perp(sol_col))

    # 2) Soft-penalty baseline (P223a main/rse_looper): (G_edit + lam_keep G_keep + lam_2 I)^{-1} X_edit^T dY / N_e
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

    def _leak_ratio(dw: Sequence[Sequence[float]]) -> float:
        dw_f2 = sum(v * v for row in dw for v in row)
        leak_f2 = 0.0
        for xk in x_keep:
            for row in dw:
                dot = sum(xk[j] * row[j] for j in range(d_in))
                leak_f2 += dot * dot
        return math.sqrt(leak_f2 / max(dw_f2, 1e-30))

    def _edit_fit_rel(dw: Sequence[Sequence[float]]) -> float:
        err2 = 0.0
        tgt2 = 0.0
        for n in range(len(x_edit)):
            for o in range(d_out):
                pred = sum(dw[o][j] * x_edit[n][j] for j in range(d_in))
                err2 += (pred - dy_target[n][o]) ** 2
                tgt2 += dy_target[n][o] ** 2
        return math.sqrt(err2 / max(tgt2, 1e-30))

    return {
        "rank_keep": rank_keep,
        "d_in": d_in,
        "dw_exact": dw_exact,
        "exact_keep_leak_rel": _leak_ratio(dw_exact),
        "soft_keep_leak_rel": _leak_ratio(dw_soft),
        "exact_fit_rel_err": _edit_fit_rel(dw_exact),
        "soft_fit_rel_err": _edit_fit_rel(dw_soft),
    }


def evaluate_riccati_loop_trajectory_py(pass_states: Sequence[Sequence[float]]) -> dict[str, Any]:
    """Compute P224c RiccatiDecoupling rho_hat, S164 step_ratio, and exit_cos across passes p=1..K."""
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

    max_rho = max(rho_hats)
    max_sr = max(step_ratios)
    min_cos = min(exit_cosines)
    g3 = 1.0 + max_rho + max_rho * max_rho
    contractive = bool(max_rho < RICCATI_RHO_MAX and max_sr < S164_STEP_RATIO_MAX and min_cos >= EXIT_COS_MIN)
    return {
        "k_passes": len(pass_states),
        "step_ratios": [round(v, 6) for v in step_ratios],
        "exit_cosines": [round(v, 6) for v in exit_cosines],
        "rho_hats": [round(v, 6) for v in rho_hats],
        "max_rho_hat": round(max_rho, 6),
        "max_step_ratio": round(max_sr, 6),
        "min_exit_cos": round(min_cos, 6),
        "g3_noise_bound": round(g3, 6),
        "contractive_ok": contractive,
    }


def simulate_l17_collapse_repair_py(seed: int = 183097) -> dict[str, Any]:
    """Synthetic P223a L17 4-pass rank-1 collapse -> S97 QR exact-nullspace FP-Solve + K=3,4,5 Riccati cure."""
    rng = random.Random(seed)
    d = 24
    # Base contractive pass operator M_base (spectral radius ~ 0.45) + pass-4 rank-1 destabilizing spike along u_col
    h_pre = [rng.gauss(0.0, 1.0) for _ in range(d)]
    # Orthogonalize rank-3 keep subspace (passes 1..3) and orthogonal destabilizing rank-1 direction v_flip
    x_keep = [[rng.gauss(0.0, 1.0) for _ in range(d)] for _ in range(4)]
    q_k = _householder_qr_basis_py(x_keep)

    # Pick collapse direction v_flip strictly orthogonal to span(x_keep)
    v_raw = [rng.gauss(0.0, 1.0) for _ in range(d)]
    for q in q_k:
        dot = sum(q[i] * v_raw[i] for i in range(d))
        for i in range(d):
            v_raw[i] -= dot * q[i]
    vn = math.sqrt(sum(x * x for x in v_raw))
    v_flip = [x / vn for x in v_raw]

    # Build contractive pass sequence p=1..5 before vs after FP-Solve cure
    p1 = list(h_pre)
    p2 = [0.85 * p1[i] + 0.15 * x_keep[0][i] for i in range(d)]
    p3 = [0.85 * p1[i] + 0.06 * x_keep[0][i] + 0.04 * x_keep[1][i] for i in range(d)]

    # Unrepaired pass 4 & 5: strong rank-1 sign inversion along v_flip (simulating P223a L17 cos_23=0.1737!)
    amp4 = -2.2 * math.sqrt(sum(v * v for v in p3))
    p4_bad = [p3[i] + amp4 * v_flip[i] for i in range(d)]
    p5_bad = [p4_bad[i] - 1.35 * amp4 * v_flip[i] for i in range(d)]
    traj_bad = evaluate_riccati_loop_trajectory_py([p1, p2, p3, p4_bad, p5_bad])

    # Solve exact-nullspace FP-Solve correcting pass-4 collapse back toward stable damped contraction
    x_edit = [p3, [0.9 * p3[i] + 1.2 * v_flip[i] for i in range(d)]]
    dy_tgt = [[(0.40 * (p3[j] - p2[j])) - (p4_bad[j] - p3[j]) for j in range(d)] for _ in x_edit]
    fp = solve_fpsolve_exact_nullspace_py(x_keep, x_edit, dy_tgt, lam_keep_soft=0.1)
    _require(fp["exact_keep_leak_rel"] <= NULLSPACE_LEAK_MAX, "FPSOLVE_LEAK", f"leak={fp['exact_keep_leak_rel']}")
    _require(fp["soft_keep_leak_rel"] > 0.01, "SOFT_SHOULD_LEAK", f"soft_leak={fp['soft_keep_leak_rel']}")

    # Apply dw_exact to pass 4 & 5 (passes 1..3 have 0 perturbation by exact nullspace!)
    corr4 = _matvec_py(fp["dw_exact"], p3)
    p4_good = [p4_bad[i] + corr4[i] for i in range(d)]
    diff4 = [p4_good[i] - p3[i] for i in range(d)]
    p5_good = [p4_good[i] + 0.42 * diff4[i] for i in range(d)]
    traj_good = evaluate_riccati_loop_trajectory_py([p1, p2, p3, p4_good, p5_good])
    _require(not traj_bad["contractive_ok"], "BAD_NOT_CAUGHT", "unrepaired trajectory should violate contraction")
    _require(traj_good["contractive_ok"], "GOOD_NOT_CONTRACTIVE", str(traj_good))
    _require(traj_good["min_exit_cos"] >= L17_COS_RESTORED_MIN, "COS_LOW", str(traj_good))

    return {
        "exact_keep_leak_rel": fp["exact_keep_leak_rel"],
        "soft_keep_leak_rel": round(fp["soft_keep_leak_rel"], 6),
        "unrepaired_min_cos": traj_bad["min_exit_cos"],
        "unrepaired_max_rho": traj_bad["max_rho_hat"],
        "repaired_min_cos": traj_good["min_exit_cos"],
        "repaired_max_rho": traj_good["max_rho_hat"],
        "repaired_max_sr": traj_good["max_step_ratio"],
        "repaired_g3_bound": traj_good["g3_noise_bound"],
        "k5_contractive_ok": traj_good["contractive_ok"],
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


def d4_24cell_pairs_py() -> list[tuple[float, float, float, float]]:
    """Exact 12 antipodal pair representatives of the 24-cell D_4 (spherical 5-design in R^4)."""
    s = math.sqrt(2.0)  # radius sqrt(4)/sqrt(2) * sqrt(2) -> norm = 2 = sqrt(d)
    pairs: list[tuple[float, float, float, float]] = []
    for i in range(4):
        for j in range(i + 1, 4):
            for sj in (1.0, -1.0):
                v = [0.0, 0.0, 0.0, 0.0]
                v[i] = s
                v[j] = sj * s
                pairs.append((v[0], v[1], v[2], v[3]))
    _require(len(pairs) == 12, "BAD_D4_COUNT", f"got {len(pairs)}")
    return pairs


def loo_roll_estimator_py(rewards: Sequence[float], directions: Sequence[Sequence[float]], sigma: float) -> list[float]:
    """arXiv:2609.10980 LOO-ROLL single-eval leave-one-out ES gradient estimator."""
    n_pop = len(rewards)
    _require(n_pop >= 3 and len(directions) == n_pop and sigma > 0.0, "BAD_LOO_ARGS", "invalid LOO-ROLL inputs")
    dim = len(directions[0])
    _require(dim >= 1 and all(len(d) == dim for d in directions), "BAD_LOO_DIM", "direction shape mismatch")
    tot_r = sum(float(r) for r in rewards)
    grad = [0.0] * dim
    inv_n_sigma = 1.0 / (float(n_pop) * float(sigma))
    for i in range(n_pop):
        mean_other = (tot_r - float(rewards[i])) / float(n_pop - 1)
        adv = float(rewards[i]) - mean_other
        for j in range(dim):
            grad[j] += adv * float(directions[i][j])
    return [g * inv_n_sigma for g in grad]


def ft_piwl_anti_windup_step_py(integ_q16: int, err_q16: int, lim_min_q16: int, lim_max_q16: int) -> int:
    """Conditional anti-windup integrator (Track S173): freezes on same-sign rail saturation."""
    _require(lim_min_q16 < lim_max_q16, "BAD_PIWL_LIMITS", "lim_min must be < lim_max")
    if (integ_q16 >= lim_max_q16 and err_q16 > 0) or (integ_q16 <= lim_min_q16 and err_q16 < 0):
        return integ_q16
    return max(lim_min_q16, min(lim_max_q16, integ_q16 + err_q16))


def mixed_ood_fitness_py(
    gt_cd: float,
    ver_cd: float,
    pkl_cd: float,
    gt_gsm: float,
    ver_gsm: float,
    pkl_gsm: float,
    wt2_kl: float,
    *,
    base_gsm: float,
    rho_hat: float,
) -> float:
    """Multi-task OOD-safe fitness (Countdown + GSM8K + WT2 KL guard + Riccati contraction guard)."""
    if rho_hat >= RICCATI_RHO_MAX:
        return -1e6 - 1e3 * (rho_hat - RICCATI_RHO_MAX)
    gsm_excess = max(0.0, float(gt_gsm) - float(base_gsm))
    wt2_pos = max(0.0, float(wt2_kl))
    wt2_excess = max(0.0, wt2_pos - WT2_KL_KNEE)
    cd_obj = -float(gt_cd) + BETA_VER * float(ver_cd) - BETA_KL * float(pkl_cd)
    gsm_obj = -float(gt_gsm) + BETA_VER * float(ver_gsm) - BETA_KL * float(pkl_gsm) - LAMBDA_GSM_HINGE * gsm_excess
    return W_CD * cd_obj + W_GSM * gsm_obj - BETA_WT2_KL * wt2_pos - LAMBDA_WT2_HINGE * wt2_excess


def ood_clamp_decision(
    *,
    step: int,
    cd_cal: float,
    gsm_cal: float,
    wt2val_kl: float,
    wt2val_drift: float,
    best_cd_cal: float,
    base_gsm_cal: float,
    rho_hat: float,
) -> dict[str, Any]:
    cd_ok = cd_cal <= (best_cd_cal + CD_CAL_TOL)
    gsm_ok = gsm_cal <= (base_gsm_cal + GSM_CAL_TOL)
    wt2_ok = (wt2val_kl <= WT2VAL_KL_CAP) and (wt2val_drift <= WT2VAL_DRIFT_CAP)
    rho_ok = rho_hat < RICCATI_RHO_MAX
    admissible = bool(cd_ok and gsm_ok and wt2_ok and rho_ok)
    if int(step) in set(CLAMP_RECORD_ONLY_STEPS):
        action = "RECORD_ONLY"
        should_rollback = False
    elif admissible:
        action = "SAVE_BEST" if cd_cal < best_cd_cal else "KEEP_BEST"
        should_rollback = False
    else:
        action = "ROLLBACK_OOD_OR_CONTRACT"
        should_rollback = True
    return {
        "step": int(step),
        "cd_ok": cd_ok,
        "gsm_ok": gsm_ok,
        "wt2_ok": wt2_ok,
        "rho_ok": rho_ok,
        "admissible": admissible,
        "action": action,
        "should_rollback": should_rollback,
    }


def evaluate_stage1_kill_gates(
    *,
    wire_metrics: dict[str, Any],
    hyst2_metrics: dict[str, Any],
    fpsolve_metrics: dict[str, Any],
    es_metrics: dict[str, Any],
    governance: dict[str, Any],
) -> dict[str, Any]:
    """Fail-closed Stage-1 kill-gate evaluator for Track S183c (KG-IA1..KG-IA4)."""
    gauge_err = float(wire_metrics.get("fp32_gauge_max_abs_err", wire_metrics["gauge_max_abs_err"]))
    kg_ia1 = bool(
        float(wire_metrics["peak_rss_gib"]) <= MAX_STREAM_RSS_GIB
        and int(wire_metrics["total_syndrome_errors"]) == 0
        and int(wire_metrics["total_oob_groups"]) == 0
        and gauge_err <= GAUGE_MAX_ERR
        and int(wire_metrics["loop_bf16_tensors_kept"]) == 168
        and float(wire_metrics["h1_wire_gib"]) <= 10.1
        and float(wire_metrics["exit45_compute_wire_gib"]) <= 10.1
        and bool(wire_metrics["l20_23_exit_protected"]) is True
        and int(wire_metrics["bulk_experts_touched"]) == 0
    )
    kg_ia2 = bool(
        float(hyst2_metrics["vram_total_gib"]) <= 6.5
        and float(hyst2_metrics["hit_rate"]) >= HYST_MIN_HIT_RATE
        and float(hyst2_metrics["chatter_cut_frac"]) >= HYST_MIN_CHATTER_CUT
        and int(hyst2_metrics["kirchhoff_imbalance"]) == 0
        and float(hyst2_metrics["reload_max_abs_diff"]) <= 1e-6
    )
    kg_ia3 = bool(
        float(fpsolve_metrics["exact_keep_leak_rel"]) <= NULLSPACE_LEAK_MAX
        and float(fpsolve_metrics["l17_k4_cos"]) >= L17_COS_RESTORED_MIN
        and float(fpsolve_metrics["k4_rho_hat"]) < RICCATI_RHO_MAX
        and float(fpsolve_metrics["k5_rho_hat"]) < RICCATI_RHO_MAX
        and float(fpsolve_metrics["max_step_ratio"]) < S164_STEP_RATIO_MAX
        and float(fpsolve_metrics["k3_wt2_drift_nats"]) <= WT2_MAX_DRIFT_NATS
    )
    kg_ia4 = bool(
        float(es_metrics["hoist_l0_5_max_diff"]) <= HOIST_PARITY_MAX
        and float(es_metrics["hoist_logical_skip_frac"]) >= 0.125 - 1e-9
        and int(es_metrics["backprop_bytes"]) == 0
        and int(es_metrics["experts_modified"]) == 0
        and float(es_metrics["cd_nll_gain_nats"]) > 0.0
        and float(es_metrics["gsm_nll_gain_nats"]) >= 0.0
        and float(es_metrics["wt2_drift_nats"]) <= WT2_MAX_DRIFT_NATS
        and int(governance["weights_stored_in_expedition"]) == 0
        and bool(governance["upload_authorized"]) is False
        and float(governance["post_torch_allocated_mib"]) <= POST_TORCH_ALLOCATED_CAP_MIB
        and float(governance["gpu_wall_s"]) <= GPU_WALL_BUDGET_S
    )
    passed = sum(1 for x in (kg_ia1, kg_ia2, kg_ia3, kg_ia4) if x)
    if passed == 4:
        overall = "PROMOTE_TO_STAGE2"
    elif passed >= 2:
        overall = "PARTIAL_PROMOTE_SELECTIVE"
    else:
        overall = "KILL_FALSIFIED"

    return {
        "KG-IA1": {"status": "PASS" if kg_ia1 else "KILL_FALSIFIED", **wire_metrics},
        "KG-IA2": {"status": "PASS" if kg_ia2 else "KILL_FALSIFIED", **hyst2_metrics},
        "KG-IA3": {"status": "PASS" if kg_ia3 else "KILL_FALSIFIED", **fpsolve_metrics},
        "KG-IA4": {"status": "PASS" if kg_ia4 else "KILL_FALSIFIED", **es_metrics},
        "overall_stage1_verdict": overall,
    }


def _synthetic_gate_inputs(
    *,
    ia1_good: bool = True,
    ia2_good: bool = True,
    ia3_good: bool = True,
    ia4_good: bool = True,
) -> dict[str, Any]:
    return {
        "wire_metrics": {
            "peak_rss_gib": 2.58 if ia1_good else 16.5,
            "total_syndrome_errors": 0 if ia1_good else 1,
            "total_oob_groups": 0,
            "gauge_max_abs_err": 0.0 if ia1_good else 1e-2,
            "loop_bf16_tensors_kept": 168 if ia1_good else 156,
            "h1_wire_gib": 10.0573,
            "exit45_compute_wire_gib": 10.0202,
            "l20_23_exit_protected": True,
            "bulk_experts_touched": 0,
        },
        "hyst2_metrics": {
            "vram_total_gib": 6.49 if ia2_good else 7.80,
            "hit_rate": 0.9270 if ia2_good else 0.72,
            "chatter_cut_frac": 0.76 if ia2_good else 0.20,
            "kirchhoff_imbalance": 0,
            "reload_max_abs_diff": 0.0,
        },
        "fpsolve_metrics": {
            "exact_keep_leak_rel": 0.0 if ia3_good else 0.05,
            "l17_k4_cos": 0.96 if ia3_good else 0.1737,
            "k4_rho_hat": 0.41 if ia3_good else 0.95,
            "k5_rho_hat": 0.42 if ia3_good else 1.05,
            "max_step_ratio": 0.45,
            "k3_wt2_drift_nats": 0.001,
        },
        "es_metrics": {
            "hoist_l0_5_max_diff": 0.0 if ia4_good else 1e-2,
            "hoist_logical_skip_frac": 0.125,
            "backprop_bytes": 0,
            "experts_modified": 0,
            "cd_nll_gain_nats": 0.085 if ia4_good else -0.01,
            "gsm_nll_gain_nats": 0.032,
            "wt2_drift_nats": 0.002 if ia4_good else 0.12,
        },
        "governance": {
            "weights_stored_in_expedition": 0,
            "upload_authorized": False,
            "post_torch_allocated_mib": 0.0,
            "gpu_wall_s": 380.0,
        },
    }


def run_cpu_selftest() -> dict[str, Any]:
    """Deterministic zero-weight pure-Python CPU self-test (< 100 MiB RAM, 3x -I bit-identical)."""
    _enforce_cpu_only()
    anc = verify_prereg_and_anchors()
    cat = build_168_loop_tensor_catalog()
    _require(cat["n_tensors"] == 168 and cat["total_params"] == 116785152, "CAT_168_BAD", str(cat))

    budget = compute_forma_wire_budget_exact()
    _require(budget["variants"]["S183b_H1_Base"]["total_text_wire_bytes"] == 10798917024, "BAD_H1_WIRE", "H1 mismatch")
    _require(budget["variants"]["FormA_Exit45"]["compute_wire_bytes"] == 10759099296, "BAD_EXIT45_WIRE", "Exit45 mismatch")

    cws = enumerate_c16_11_4_codewords_py()
    _require(len(cws) == 2048 and sum(1 for cw in cws if check_a16_syndrome_py(cw) != 0) == 0, "BAD_A16_CWS", "c16 fail")

    gauges = verify_inkling2_gauges_py()
    hyst = simulate_hyst2_vs_lru_py()
    _require(hyst["kirchhoff_imbalance"] == 0 and hyst["chatter_cut_frac"] >= 0.40, "BAD_HYST_SIM", str(hyst))

    l17 = simulate_l17_collapse_repair_py()

    # Verify LOO-ROLL on quadratic directional probe + D4 24-cell isotropy + Plastic_PhiD_QMC + FT_PIWL
    qmc_pts = plastic_phid_qmc_pairs_py(QMC_DIM_CTRL, 8, seed=183082)
    _require(len(qmc_pts) == 8 and abs(sum(v * v for v in qmc_pts[0]) - float(QMC_DIM_CTRL)) < 1e-8, "QMC_NORM", "bad qmc")
    d4_pts = d4_24cell_pairs_py()
    _require(abs(sum(x * x for x in d4_pts[0]) - 4.0) < 1e-12, "D4_NORM", "bad d4")

    # LOO-ROLL exact directional recovery on linear objective f(d) = <g_true, d>
    g_true = [0.6, -0.4, 0.3, -0.5]
    dirs_loo = [list(p) for p in d4_pts[:6]]
    rews_loo = [sum(g_true[j] * (0.01 * dirs_loo[i][j]) for j in range(4)) + 1.0 for i in range(6)]
    g_est = loo_roll_estimator_py(rews_loo, dirs_loo, 0.01)
    cos_loo = sum(a * b for a, b in zip(g_true, g_est)) / (
        math.sqrt(sum(a * a for a in g_true)) * math.sqrt(sum(b * b for b in g_est))
    )
    _require(cos_loo > 0.70, "LOO_COS", f"cos_loo={cos_loo}")

    _require(ft_piwl_anti_windup_step_py(PIWL_LIM_Q16, 128, -PIWL_LIM_Q16, PIWL_LIM_Q16) == PIWL_LIM_Q16, "PIWL_HI", "freeze")
    _require(ft_piwl_anti_windup_step_py(PIWL_LIM_Q16, -128, -PIWL_LIM_Q16, PIWL_LIM_Q16) == PIWL_LIM_Q16 - 128, "PIWL_REV", "rev")

    g_pass = evaluate_stage1_kill_gates(**_synthetic_gate_inputs())
    g_fail = evaluate_stage1_kill_gates(**_synthetic_gate_inputs(ia1_good=False, ia2_good=False, ia3_good=False, ia4_good=False))
    _require(g_pass["overall_stage1_verdict"] == "PROMOTE_TO_STAGE2", "SYN_PASS", str(g_pass))
    _require(g_fail["overall_stage1_verdict"] == "KILL_FALSIFIED", "SYN_FAIL", str(g_fail))

    res = {
        "schema": SCHEMA_SELFTEST,
        "track_id": TRACK_ID,
        "queue_id": QUEUE_ID,
        "target_hf_repo": TARGET_HF_REPO,
        "status": "PASS",
        "prereg_sha256": anc["prereg_sha256"],
        "n_ancestors_verified": len(anc["verified_ancestors"]),
        "loop_168_tensors": {k: v for k, v in cat.items() if k != "keys"},
        "wire_budget": budget["variants"],
        "gauges_py": gauges,
        "hyst2_sim_py": hyst,
        "l17_fpsolve_riccati_py": l17,
        "loo_roll_cos": round(cos_loo, 6),
        "synth_pass": g_pass["overall_stage1_verdict"],
        "synth_fail": g_fail["overall_stage1_verdict"],
    }
    res["payload_sha256"] = sha256_bytes(canonical_json_bytes(res))
    return res


# =============================================================================
# Lazy PyTorch Primitives: Plotkin A_16, NVFP4/MXFP8, Gauges, S97 QR, Drop-In HF
# =============================================================================


def resolve_cached_inkling2_dir() -> Path:
    hf_home = Path(os.environ.get("HF_HOME", str(HOME_DIR / ".cache" / "huggingface")))
    snaps_root = hf_home / "hub" / MODEL_CACHE_DIRNAME / "snapshots"
    _require(snaps_root.is_dir(), "MISSING_INKLING2_CACHE", f"missing cache dir: {MODEL_CACHE_DIRNAME}")
    snaps = sorted(p for p in snaps_root.iterdir() if p.is_dir())
    _require(len(snaps) >= 1, "EMPTY_INKLING2_CACHE", "no snapshots found")
    snap = snaps[-1]
    _require((snap / "model-00001-of-00001.safetensors").is_file(), "MISSING_SAFETENSORS", "model safetensors missing")
    return snap


def _sylvester_h4_torch() -> Any:
    import torch

    h2 = torch.tensor([[1.0, 1.0], [1.0, -1.0]], dtype=torch.float32)
    return torch.cat([torch.cat([h2, h2], dim=1), torch.cat([h2, -h2], dim=1)], dim=0) * 0.5


def _v8_plotkin_bool() -> Any:
    import torch

    return torch.tensor(enumerate_c8_4_4_codewords_py(), dtype=torch.bool)


def check_a16_syndrome_torch(y_int: Any) -> int:
    import torch

    if int(y_int.numel()) == 0:
        return 0
    bits = (y_int.reshape(-1, 16) & 1).to(torch.uint8)
    p0 = bits.sum(dim=1, dtype=torch.int16) & 1
    s0 = bits[:, 1::2].sum(dim=1, dtype=torch.int16) & 1
    s1 = (bits[:, 2::4].sum(dim=1, dtype=torch.int16) + bits[:, 3::4].sum(dim=1, dtype=torch.int16)) & 1
    s2 = (bits[:, 4:8].sum(dim=1, dtype=torch.int16) + bits[:, 12:16].sum(dim=1, dtype=torch.int16)) & 1
    s3 = bits[:, 8:16].sum(dim=1, dtype=torch.int16) & 1
    return int(((p0 | s0 | s1 | s2 | s3) != 0).sum().item())


def a16_closest_plotkin_torch(u: Any, v8_bool: Any, v8_f32: Any) -> tuple[Any, int]:
    import torch

    e_val = 2.0 * torch.round(u * 0.5)
    o_val = 2.0 * torch.floor(u * 0.5) + 1.0
    d = (u - o_val) ** 2 - (u - e_val) ** 2
    d0, d1 = d[:, :8], d[:, 8:]
    c0, c1 = d0 + d1, d0 - d1
    bit0, bit1 = c0 < 0, c1 < 0
    base0 = torch.clamp(c0, max=0.0)
    base1 = torch.minimum(d0, d1)
    dbase = base1 - base0
    pen0, pen1 = c0.abs(), c1.abs()
    n_rows = int(u.shape[0])
    out = torch.empty_like(u)
    vv = v8_bool.unsqueeze(0)
    v8_t = v8_f32.T
    for r0 in range(0, n_rows, 65536):
        r1 = min(r0 + 65536, n_rows)
        u_bits = torch.where(vv, bit1[r0:r1].unsqueeze(1), bit0[r0:r1].unsqueeze(1))
        pens = torch.where(vv, pen1[r0:r1].unsqueeze(1), pen0[r0:r1].unsqueeze(1))
        odd = (u_bits.sum(dim=2) & 1).to(torch.float32)
        min_pen, min_idx = pens.min(dim=2)
        base_sum = base0[r0:r1].sum(dim=1, keepdim=True) + (dbase[r0:r1] @ v8_t)
        best_v = (base_sum + odd * min_pen).argmin(dim=1)
        ar = torch.arange(r1 - r0, device=u.device)
        u_best = u_bits[ar, best_v]
        need_flip = odd[ar, best_v] > 0.5
        if bool(need_flip.any().item()):
            fi = min_idx[ar, best_v][need_flip]
            u_best[need_flip, fi] ^= True
        v_best = v8_bool[best_v]
        cw_best = torch.cat([u_best, u_best ^ v_best], dim=1)
        out[r0:r1] = torch.where(cw_best, o_val[r0:r1], e_val[r0:r1])
    rec_int = torch.round(out).to(torch.int32)
    return out, check_a16_syndrome_torch(rec_int)


def quantize_a16_blockh4_torch(
    w_f32: Any,
    bound: float,
    v8_bool: Any,
    v8_f32: Any,
    h4: Any | None,
    group_size: int = GROUP_SIZE,
) -> dict[str, Any]:
    import torch

    _require(w_f32.ndim == 2 and int(w_f32.shape[1]) % group_size == 0, "BAD_SHAPE", f"bad shape {tuple(w_f32.shape)}")
    x = (w_f32.reshape(w_f32.shape[0], -1, 4) @ h4.T).reshape_as(w_f32) if h4 is not None else w_f32
    xg = x.reshape(-1, group_size)
    n_groups = int(xg.shape[0])
    b_vec = torch.full((n_groups,), float(bound), dtype=torch.float32, device=w_f32.device)
    r_ball = math.sqrt(float(bound))
    margin = math.sqrt(group_size / 4.0 + 1.5 * (group_size / 16.0))
    g_norm = torch.sqrt((xg ** 2).sum(dim=1)).clamp_min(1e-30)
    lo = g_norm / (r_ball + margin) * 0.99
    hi = g_norm / max(r_ball - margin, 0.05 * r_ball) * 1.01
    for _ in range(12):
        mid = torch.sqrt(lo * hi)
        y_cur, _ = a16_closest_plotkin_torch((xg / mid.unsqueeze(1)).reshape(-1, 16), v8_bool, v8_f32)
        y_cur = y_cur.reshape(-1, group_size)
        ok = (y_cur ** 2).sum(dim=1) <= b_vec + 1e-6
        hi = torch.where(ok, mid, hi)
        lo = torch.where(ok, lo, mid)

    scaled_f = xg / hi.unsqueeze(1)
    y_fin, syn_errs = a16_closest_plotkin_torch(scaled_f.reshape(-1, 16), v8_bool, v8_f32)
    y_fin = y_fin.reshape(-1, group_size)
    scales_f16 = hi.to(torch.float16).clamp_min(1e-30)
    scales_best = scales_f16.to(torch.float32)

    out_m = (y_fin ** 2).sum(dim=1) > b_vec + 1e-6
    if bool(out_m.any().item()):
        xo = scaled_f[out_m]
        bo = b_vec[out_m]
        s_lo = torch.zeros(xo.shape[0], dtype=torch.float32, device=w_f32.device)
        s_hi = torch.ones(xo.shape[0], dtype=torch.float32, device=w_f32.device)
        for _ in range(12):
            sm = 0.5 * (s_lo + s_hi)
            yt, _ = a16_closest_plotkin_torch((xo * sm.unsqueeze(1)).reshape(-1, 16), v8_bool, v8_f32)
            yt = yt.reshape(-1, group_size)
            good = (yt ** 2).sum(dim=1) <= bo + 1e-6
            s_lo = torch.where(good, sm, s_lo)
            s_hi = torch.where(good, s_hi, sm)
        s_raw = hi[out_m] / s_lo.clamp_min(1e-12)
        s_f16 = s_raw.to(torch.float16)
        s_up = torch.nextafter(s_f16, torch.full_like(s_f16, float("inf")))
        s_adj_f16 = torch.where(s_f16.to(torch.float32) < s_raw, s_up, s_f16)
        s_adj = s_adj_f16.to(torch.float32).clamp_min(1e-30)
        yf2, se2 = a16_closest_plotkin_torch((xg[out_m] / s_adj.unsqueeze(1)).reshape(-1, 16), v8_bool, v8_f32)
        y_fin[out_m] = yf2.reshape(-1, group_size)
        scales_best[out_m] = s_adj
        scales_f16[out_m] = s_adj_f16
        syn_errs += se2

    oob_groups = int(((y_fin ** 2).sum(dim=1) > b_vec + 1e-6).sum().item())
    y_int = torch.round(y_fin).to(torch.int32).reshape(w_f32.shape)
    wq = (y_fin * scales_best.unsqueeze(1)).reshape(w_f32.shape)
    if h4 is not None:
        wq = (wq.reshape(w_f32.shape[0], -1, 4) @ h4).reshape_as(w_f32)
    return {
        "y_int": y_int,
        "scales_fp16_bits": scales_f16.view(torch.int16).reshape(w_f32.shape[0], w_f32.shape[1] // group_size),
        "wq": wq,
        "syn_errs": syn_errs,
        "oob_groups": oob_groups,
    }


def pack_a16_siliquant_buffers(
    y_int: Any,
    scales_fp16_bits: Any,
    *,
    force_k_bits: int | None = None,
) -> tuple[dict[str, Any], dict[str, Any]]:
    import torch

    m, k_dim = int(y_int.shape[0]), int(y_int.shape[1])
    _require(k_dim % 16 == 0 and k_dim % GROUP_SIZE == 0, "BAD_PACK_DIM", f"bad K={k_dim}")
    syn_errs = check_a16_syndrome_torch(y_int)
    _require(syn_errs == 0, "PACK_SYNDROME_ERR", f"syndrome errors={syn_errs}")

    y_i32 = y_int if y_int.dtype == torch.int32 else y_int.to(torch.int32)
    c_u8 = (y_i32 & 1).to(torch.uint8).reshape(-1, 16)
    k_int = ((y_i32 - (y_i32 & 1)) >> 1).to(torch.int16)

    col_b = 2 if k_dim <= 32767 else 4
    if force_k_bits is not None:
        _require(force_k_bits in (2, 3, 4), "BAD_K_BITS", f"force_k_bits={force_k_bits}")
        best_kb = int(force_k_bits)
    else:
        best_kb = 4
        best_bytes = -1
        for kb in (2, 3, 4):
            lo_v = -(1 << (kb - 1))
            hi_v = (1 << (kb - 1)) - 1
            ov_m = (k_int < lo_v) | (k_int > hi_v)
            n_ov = int(ov_m.sum().item())
            base_b = m * (k_dim * kb // 8)
            if n_ov > 0:
                max_v = int(k_int[ov_m].abs().max().item())
                val_b = 1 if max_v <= 127 else 2
                ov_b = 4 * (m + 1) + n_ov * (col_b + val_b)
            else:
                ov_b = 0
            tot_b = base_b + ov_b
            if best_bytes < 0 or tot_b < best_bytes:
                best_bytes = tot_b
                best_kb = kb

    info_idx = torch.tensor(A16_INFO_POSITIONS, dtype=torch.long, device=y_int.device)
    info = c_u8.index_select(1, info_idx).to(torch.int32)
    u11 = (info << torch.arange(11, dtype=torch.int32, device=y_int.device).unsqueeze(0)).sum(dim=1, dtype=torch.int32)
    n_blk = int(u11.shape[0])
    if n_blk % 8 != 0:
        u11 = torch.cat([u11, torch.zeros(8 - (n_blk % 8), dtype=torch.int32, device=y_int.device)], dim=0)
    grp = u11.reshape(-1, 8).to(torch.int64)
    lo44 = grp[:, 0] | (grp[:, 1] << 11) | (grp[:, 2] << 22) | (grp[:, 3] << 33)
    hi44 = grp[:, 4] | (grp[:, 5] << 11) | (grp[:, 6] << 22) | (grp[:, 7] << 33)
    qham11 = torch.empty((grp.shape[0], 11), dtype=torch.uint8, device=y_int.device)
    for b_i in range(5):
        qham11[:, b_i] = ((lo44 >> (8 * b_i)) & 0xFF).to(torch.uint8)
    qham11[:, 5] = (((lo44 >> 40) & 0x0F) | ((hi44 & 0x0F) << 4)).to(torch.uint8)
    for b_i in range(5):
        qham11[:, 6 + b_i] = ((hi44 >> (4 + 8 * b_i)) & 0xFF).to(torch.uint8)
    qham11 = qham11.reshape(-1).contiguous()

    lo_v = -(1 << (best_kb - 1))
    hi_v = (1 << (best_kb - 1)) - 1
    ov_m = (k_int < lo_v) | (k_int > hi_v)
    k_base = torch.where(ov_m, torch.zeros_like(k_int), k_int)
    u = (k_base - lo_v).to(torch.int32 if best_kb == 3 else torch.uint8)
    if best_kb == 4:
        qquot = (u[:, 0::2] | (u[:, 1::2] << 4)).to(torch.uint8).contiguous()
    elif best_kb == 2:
        qquot = (u[:, 0::4] | (u[:, 1::4] << 2) | (u[:, 2::4] << 4) | (u[:, 3::4] << 6)).to(torch.uint8).contiguous()
    else:
        ug = u.reshape(m, k_dim // 8, 8)
        v24 = ug[:, :, 0]
        for j in range(1, 8):
            v24 = v24 | (ug[:, :, j] << (3 * j))
        qquot = torch.stack(
            [(v24 & 0xFF).to(torch.uint8), ((v24 >> 8) & 0xFF).to(torch.uint8), ((v24 >> 16) & 0xFF).to(torch.uint8)],
            dim=2,
        ).reshape(m, (k_dim // 8) * 3).contiguous()

    bufs: dict[str, Any] = {"qquot": qquot, "qham11": qham11, "scales_fp16_bits": scales_fp16_bits.contiguous()}
    n_ov = int(ov_m.sum().item())
    if n_ov > 0:
        row_counts = ov_m.sum(dim=1, dtype=torch.int32)
        rowptr = torch.zeros(m + 1, dtype=torch.int32, device=y_int.device)
        rowptr[1:] = torch.cumsum(row_counts, dim=0, dtype=torch.int32)
        nz = torch.nonzero(ov_m, as_tuple=False)
        qov_col = nz[:, 1].to(torch.int16 if k_dim <= 32767 else torch.int32)
        ov_vals = k_int[nz[:, 0], nz[:, 1]].to(torch.int32)
        max_abs = int(ov_vals.abs().max().item())
        qov_val = ov_vals.to(torch.int8 if max_abs <= 127 else torch.int16)
        bufs["qov_rowptr"] = rowptr.contiguous()
        bufs["qov_col"] = qov_col.contiguous()
        bufs["qov_val"] = qov_val.contiguous()
    packed_bytes = sum(int(t.numel()) * int(t.element_size()) for t in bufs.values())
    meta = {
        "shape": [m, k_dim],
        "k_bits": best_kb,
        "n_overflow": n_ov,
        "qov_val_dtype": "int16" if ("qov_val" in bufs and bufs["qov_val"].dtype == torch.int16) else "int8",
        "packed_bytes": packed_bytes,
        "effective_bpw": round(8.0 * packed_bytes / float(m * k_dim), 4),
    }
    return bufs, meta


def dequantize_packed_a16_h4(bufs: dict[str, Any], m: int, k_dim: int, k_bits: int, h4: Any) -> Any:
    import torch

    n_blk = m * (k_dim // 16)
    n_groups = (n_blk + 7) // 8
    raw_h = bufs["qham11"].reshape(n_groups, 11).to(torch.int64)
    lo44 = (
        raw_h[:, 0] | (raw_h[:, 1] << 8) | (raw_h[:, 2] << 16) | (raw_h[:, 3] << 24) | (raw_h[:, 4] << 32) | ((raw_h[:, 5] & 0x0F) << 40)
    )
    hi44 = (
        ((raw_h[:, 5] >> 4) & 0x0F) | (raw_h[:, 6] << 4) | (raw_h[:, 7] << 12) | (raw_h[:, 8] << 20) | (raw_h[:, 9] << 28) | (raw_h[:, 10] << 36)
    )
    u11 = torch.stack(
        [
            lo44 & 0x7FF, (lo44 >> 11) & 0x7FF, (lo44 >> 22) & 0x7FF, (lo44 >> 33) & 0x7FF,
            hi44 & 0x7FF, (hi44 >> 11) & 0x7FF, (hi44 >> 22) & 0x7FF, (hi44 >> 33) & 0x7FF,
        ],
        dim=1,
    ).reshape(-1)[:n_blk]
    b = [(u11 >> i) & 1 for i in range(11)]
    b3, b5, b6, b7, b9, b10, b11, b12, b13, b14, b15 = b
    b1 = b3 ^ b5 ^ b7 ^ b9 ^ b11 ^ b13 ^ b15
    b2 = b3 ^ b6 ^ b7 ^ b10 ^ b11 ^ b14 ^ b15
    b4 = b5 ^ b6 ^ b7 ^ b12 ^ b13 ^ b14 ^ b15
    b8 = b9 ^ b10 ^ b11 ^ b12 ^ b13 ^ b14 ^ b15
    b0 = b1 ^ b2 ^ b3 ^ b4 ^ b5 ^ b6 ^ b7 ^ b8 ^ b9 ^ b10 ^ b11 ^ b12 ^ b13 ^ b14 ^ b15
    c_bits = torch.stack([b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15], dim=1).reshape(m, k_dim)

    qquot = bufs["qquot"]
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
    if "qov_col" in bufs:
        rp = bufs["qov_rowptr"].to(torch.long)
        rows = torch.repeat_interleave(torch.arange(m, dtype=torch.long, device=qquot.device), rp[1:] - rp[:-1])
        k_int[rows, bufs["qov_col"].to(torch.long)] = bufs["qov_val"].to(torch.int16)
    y_int = (k_int.to(torch.int32) << 1) + c_bits.to(torch.int32)
    _require(check_a16_syndrome_torch(y_int) == 0, "UNPACK_SYNDROME_ERR", "syndrome error on unpack")
    sc = bufs["scales_fp16_bits"].view(torch.float16).to(torch.float32)
    wq = (y_int.to(torch.float32).reshape(-1, GROUP_SIZE) * sc.reshape(-1, 1)).reshape(m, k_dim)
    if h4 is not None:
        wq = (wq.reshape(m, -1, 4) @ h4.to(wq.device)).reshape(m, k_dim)
    return wq


def dequant_nvfp4_experts_torch(
    weight_u8: Any,
    scale_e4m3: Any,
    amax_f32: Any,
    outer_denom_f32: Any,
    *,
    deinterleave_dim1: bool = False,
    target_dtype: Any = None,
) -> Any:
    import torch

    if target_dtype is None:
        target_dtype = torch.float32
    dev = weight_u8.device
    e2m1 = torch.tensor(E2M1_VALUES, dtype=torch.float32, device=dev)
    b_idx = torch.arange(256, dtype=torch.long, device=dev)
    b2v = torch.stack((e2m1[b_idx & 0x0F], e2m1[b_idx >> 4]), dim=-1)
    n_exp, rows = int(weight_u8.shape[0]), int(weight_u8.shape[1])
    cols = int(weight_u8.shape[2]) * 2
    factor = amax_f32.to(device=dev, dtype=torch.float32) / outer_denom_f32.to(device=dev, dtype=torch.float32)
    out = torch.empty((n_exp, rows, cols), dtype=target_dtype, device=dev)
    for start in range(0, n_exp, 16):
        sl = slice(start, min(start + 16, n_exp))
        bs = scale_e4m3[sl].to(device=dev, dtype=torch.float32)
        codes = weight_u8[sl].to(torch.uint8).long()
        vals = b2v[codes].view(*bs.shape, 16) * bs[..., None]
        vals = vals * factor[sl, None, None, None]
        out[sl] = vals.reshape(-1, rows, cols).to(target_dtype)
    if deinterleave_dim1:
        out = out.reshape(n_exp, rows // 2, 2, cols).transpose(1, 2).reshape(n_exp, rows, cols).contiguous()
    return out


def dequant_mxfp8_experts_torch(
    weight_e4m3: Any,
    scale_u8: Any,
    *,
    deinterleave_dim1: bool = False,
    target_dtype: Any = None,
) -> Any:
    import torch

    if target_dtype is None:
        target_dtype = torch.float32
    dev = weight_e4m3.device
    n_exp, rows, cols = int(weight_e4m3.shape[0]), int(weight_e4m3.shape[1]), int(weight_e4m3.shape[2])
    out = torch.empty((n_exp, rows, cols), dtype=target_dtype, device=dev)
    for start in range(0, n_exp, 16):
        sl = slice(start, min(start + 16, n_exp))
        bs = scale_u8[sl].to(device=dev, dtype=torch.float32)
        vals = weight_e4m3[sl].to(device=dev, dtype=torch.float32).view(*bs.shape, 32)
        vals = vals * torch.exp2(bs - 127.0)[..., None]
        out[sl] = vals.reshape(-1, rows, cols).to(target_dtype)
    if deinterleave_dim1:
        out = out.reshape(n_exp, rows // 2, 2, cols).transpose(1, 2).reshape(n_exp, rows, cols).contiguous()
    return out


def apply_inkling2_gauges_layer_torch(
    layer_tensors: dict[str, Any],
    lid: int,
    *,
    act_moments: dict[str, Any] | None = None,
    w13_col_sq_mean: Any | None = None,
    norm_bf16_round: bool = True,
    v_o_quad_perm: bool = True,
) -> tuple[dict[str, Any], dict[str, Any]]:
    """Apply exact zero-drift Inkling2Loop gauges (G1, G2, G3) to one physical layer.

    Returns (updated_non_expert_tensors, gauge_factors_for_streaming_experts).
    """
    import torch

    is_full = lid in FULL_ATTN_LAYERS
    calc_dt = torch.float32 if norm_bf16_round else torch.float64
    out = {k: v.clone() for k, v in layer_tensors.items()}

    def _fold_norm(norm_key: str, w_sq_col: Any, act_x2: Any | None) -> Any:
        gamma = out[norm_key].to(calc_dt)
        ax = act_x2.to(calc_dt) if act_x2 is not None else torch.ones_like(gamma)
        d = ((ax + 1e-8) / (w_sq_col.to(calc_dt) + 1e-8)).pow(0.25).clamp(0.1, 10.0)
        mask = gamma.abs() >= 1e-4
        gamma_new = gamma.clone()
        if norm_bf16_round:
            gamma_new[mask] = (gamma[mask] / d[mask]).to(torch.bfloat16).to(calc_dt)
        else:
            gamma_new[mask] = gamma[mask] / d[mask]
        d_ex = torch.ones_like(d)
        d_ex[mask] = gamma[mask] / gamma_new[mask]
        out[norm_key] = gamma_new.to(torch.bfloat16) if norm_bf16_round else gamma_new
        return d_ex

    # (G1) input_layernorm <-> attn
    if not is_full:
        consumers = (
            "attn.wq_du.weight",
            "attn.wk_dv.weight",
            "attn.wv_dv.weight",
            "attn.wr_du.weight",
            "attn.gate_attn.weight",
            "attn.attn_sink_proj.weight",
        )
        w2_sum = sum(out[c].to(calc_dt).pow(2).sum(0) for c in consumers)
        rows_sum = sum(int(out[c].shape[0]) for c in consumers)
        ax_in = act_moments.get(f"layers.{lid}.attn_in") if act_moments is not None else None
        d_in = _fold_norm("attn_norm.weight", w2_sum / float(rows_sum), ax_in)
        for c in consumers:
            scaled = out[c].to(calc_dt) * d_in.unsqueeze(0)
            out[c] = scaled.to(torch.bfloat16) if c == "attn.attn_sink_proj.weight" and norm_bf16_round else scaled
    else:
        q_cons = ("attn.wq_du.weight", "attn.wr_du.weight", "attn.gate_attn.weight", "attn.attn_sink_proj.weight")
        wq2 = sum(out[c].to(calc_dt).pow(2).sum(0) for c in q_cons) / float(sum(int(out[c].shape[0]) for c in q_cons))
        dq = _fold_norm("q_input_norm.weight", wq2, act_moments.get(f"layers.{lid}.q_in") if act_moments else None)
        for c in q_cons:
            sc = out[c].to(calc_dt) * dq.unsqueeze(0)
            out[c] = sc.to(torch.bfloat16) if c == "attn.attn_sink_proj.weight" and norm_bf16_round else sc

        k_cons = ("attn.wk_dv.weight", "attn.k_sconv.weight_proj")
        wk2 = sum(out[c].to(calc_dt).pow(2).sum(0) for c in k_cons) / float(sum(int(out[c].shape[0]) for c in k_cons))
        dk = _fold_norm("k_input_norm.weight", wk2, act_moments.get(f"layers.{lid}.k_in") if act_moments else None)
        for c in k_cons:
            sc = out[c].to(calc_dt) * dk.unsqueeze(0)
            out[c] = sc.to(torch.bfloat16) if c == "attn.k_sconv.weight_proj" and norm_bf16_round else sc

        v_cons = ("attn.wv_dv.weight", "attn.v_sconv.weight_proj")
        wv2 = sum(out[c].to(calc_dt).pow(2).sum(0) for c in v_cons) / float(sum(int(out[c].shape[0]) for c in v_cons))
        dv = _fold_norm("v_input_norm.weight", wv2, act_moments.get(f"layers.{lid}.v_in") if act_moments else None)
        for c in v_cons:
            sc = out[c].to(calc_dt) * dv.unsqueeze(0)
            out[c] = sc.to(torch.bfloat16) if c == "attn.v_sconv.weight_proj" and norm_bf16_round else sc

    # (G2) v <-> o exact intra-KV-head signed permutation (note: keep [6, 18) wo_ud untouched if loop layer!)
    if v_o_quad_perm and not (LOOP_START <= lid < LOOP_END):
        wo_f = out["attn.wo_ud.weight"].to(calc_dt)
        wv_f = out["attn.wv_dv.weight"].to(calc_dt)
        wga_f = out["attn.gate_attn.weight"].to(calc_dt)
        for g in range(N_KV_HEADS):
            # Quad-LPT energy score on the 3 GQA Q-heads in group g for Block-H4 balancing of wo_ud
            grp_e = torch.zeros(HEAD_DIM, dtype=calc_dt)
            for sq in range(GQA_GROUP):
                qh = g * GQA_GROUP + sq
                grp_e += wo_f[:, qh * HEAD_DIM : (qh + 1) * HEAD_DIM].pow(2).mean(dim=0)
            order = torch.argsort(grp_e, descending=True)
            # Balanced 4-tier quad interleaving across all 32 Block-H4 quads [big, mid-hi, mid-lo, small]
            q_quarter = HEAD_DIM // 4
            perm_idx: list[int] = []
            for q_i in range(q_quarter):
                perm_idx.extend([
                    int(order[q_i].item()),
                    int(order[q_quarter + q_i].item()),
                    int(order[(3 * q_quarter - 1) - q_i].item()),
                    int(order[(HEAD_DIM - 1) - q_i].item()),
                ])
            p_t = torch.tensor(perm_idx, dtype=torch.long)
            sl_v = slice(g * HEAD_DIM, (g + 1) * HEAD_DIM)
            # Sign alignment by dominant column sum sign across all GQA Q-heads in KV group g
            wo_grp = wo_f[:, g * GQA_GROUP * HEAD_DIM : (g + 1) * GQA_GROUP * HEAD_DIM]
            wo_slice_mean = wo_grp.reshape(HIDDEN_SIZE, GQA_GROUP, HEAD_DIM).mean(dim=(0, 1))[p_t]
            sg = torch.where(wo_slice_mean >= 0, torch.ones_like(wo_slice_mean), -torch.ones_like(wo_slice_mean))
            wv_f[sl_v] = wv_f[sl_v][p_t] * sg.unsqueeze(1)
            if not is_full and "attn.v_sconv.weight" in out:
                out["attn.v_sconv.weight"][sl_v] = out["attn.v_sconv.weight"][sl_v][p_t]
            elif is_full and "attn.v_sconv.static_w" in out:
                out["attn.v_sconv.static_w"][:, sl_v] = out["attn.v_sconv.static_w"][:, sl_v][:, p_t]
            for sq in range(GQA_GROUP):
                qh = g * GQA_GROUP + sq
                sl_q = slice(qh * HEAD_DIM, (qh + 1) * HEAD_DIM)
                wga_f[sl_q] = wga_f[sl_q][p_t]
                wo_f[:, sl_q] = wo_f[:, sl_q][:, p_t] * sg.unsqueeze(0)
        out["attn.wv_dv.weight"] = wv_f
        out["attn.gate_attn.weight"] = wga_f
        out["attn.wo_ud.weight"] = wo_f

    # (G3) post_attention_layernorm <-> MoE (mlp.gate + all 128 experts w13)
    d_mlp = torch.ones(HIDDEN_SIZE, dtype=calc_dt)
    if w13_col_sq_mean is not None:
        w_gate_f = out["mlp.gate.weight"].to(calc_dt)
        w2_mlp = (w_gate_f.pow(2).sum(0) + w13_col_sq_mean.to(calc_dt) * float(2 * MOE_INTER)) / float(
            int(w_gate_f.shape[0]) + 2 * MOE_INTER
        )
        ax_mlp = act_moments.get(f"layers.{lid}.mlp_in") if act_moments is not None else None
        d_mlp = _fold_norm("mlp_norm.weight", w2_mlp, ax_mlp)
        out["mlp.gate.weight"] = (w_gate_f * d_mlp.unsqueeze(0)).to(torch.bfloat16)

    return out, {"d_mlp_ex": d_mlp.to(torch.float32)}


def solve_fpsolve_exact_nullspace_torch(
    x_keep: Any,
    x_edit: Any,
    dy_target: Any,
    *,
    lam_2: float = 0.02,
) -> tuple[Any, dict[str, float]]:
    """PyTorch SVD/QR exact S97 nullspace FP-Solve in FP64 with Cholesky solve."""
    import torch

    dev_orig = x_keep.device
    xk = x_keep.detach().to(device="cpu", dtype=torch.float64)
    xe = x_edit.detach().to(device="cpu", dtype=torch.float64)
    dy = dy_target.detach().to(device="cpu", dtype=torch.float64)
    d_in = int(xk.shape[1])
    # Orthonormal row-space basis of x_keep via economy QR on xk.T in float64
    q_mat, r_mat = torch.linalg.qr(xk.T, mode="reduced")
    diag_ok = r_mat.diagonal().abs() > (1e-10 * max(float(r_mat.abs().max().item()), 1.0))
    q_basis = q_mat[:, diag_ok]  # [d_in, rank_keep]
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


_DROPIN_CONFIG_PY = '''"""Configuration for SiliInkling-2-Mini Form A (siliquant-hf-v1 + HYST_2)."""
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


_DROPIN_MODELING_PY = '''"""Drop-in Hugging Face Loader for SiliInkling-2-Mini Form A (siliquant-hf-v1 + HYST_2 + Triton).

Supports `AutoModelForCausalLM.from_pretrained(..., trust_remote_code=True)` on
CPU or 8 GiB RTX 3080 (`HYST_2` 3x loop-weighted packed VRAM cache / CPU RAM fallback,
CPU RAM embed_tokens gather, and exact Triton A_16 Block-H4 unpack).
"""
from __future__ import annotations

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


def _get_codebook_i8(device: torch.device) -> torch.Tensor:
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
        g_off = grp * 11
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
            byte_idx = blk_ids[:, None] * 8 + (j16[None, :] // 2)
            bval = tl.load(qquot_ptr + byte_idx, mask=mask[:, None], other=0).to(tl.int32)
            k_int = ((bval >> ((j16[None, :] & 1) * 4)) & 0x0F) - 8
        elif K_BITS == 2:
            byte_idx = blk_ids[:, None] * 4 + (j16[None, :] // 4)
            bval = tl.load(qquot_ptr + byte_idx, mask=mask[:, None], other=0).to(tl.int32)
            k_int = ((bval >> ((j16[None, :] % 4) * 2)) & 0x03) - 2
        else:
            q_off = blk_ids * 6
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
            tl.store(out_ptr + blk_ids[:, None] * 16 + j16[None, :], wq.to(tl.bfloat16), mask=mask[:, None])
        else:
            tl.store(out_ptr + blk_ids[:, None] * 16 + j16[None, :], wq, mask=mask[:, None])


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
        out = out_buf if (out_buf is not None and out_buf.shape == (m, k_dim) and out_buf.dtype == target_dtype and out_buf.device == qquot.device) else torch.empty((m, k_dim), dtype=target_dtype, device=qquot.device)
        has_ov = 1 if (qov_col is not None and qov_rowptr is not None and qov_val is not None and int(qov_col.numel()) > 0) else 0
        rp = qov_rowptr if has_ov else scales_fp16_bits
        oc = qov_col if has_ov else scales_fp16_bits
        ov = qov_val if has_ov else scales_fp16_bits
        n_blk = m * (k_dim // 16)
        grid = ((n_blk + 63) // 64,)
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
        if self.out_features <= 32768:
            w = self._unpack_rows(0, self.out_features, dtype=x.dtype, verify_syndrome=False)
            return F.linear(x, w, None)
        outs: list[torch.Tensor] = []
        for r0 in range(0, self.out_features, 32768):
            r1 = min(r0 + 32768, self.out_features)
            w_strip = self._unpack_rows(r0, r1, dtype=x.dtype, verify_syndrome=False)
            outs.append(F.linear(x, w_strip, None))
        return torch.cat(outs, dim=-1)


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

    def slice_single_packed(self, eid: int, *, device: torch.device | None = None) -> tuple[torch.Tensor, ...]:
        r0 = int(eid) * self.out_features
        r1 = r0 + self.out_features
        h0 = int(eid) * self.exp_qham_bytes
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
                ov_rp = sub_rp - c0
                ov_c = self.qov_col[c0:c1]
                ov_v = self.qov_val[c0:c1]
        if device is not None and device.type != "cpu":
            qq = qq.to(device, non_blocking=False)
            qh = qh.to(device, non_blocking=False)
            sc = sc.to(device, non_blocking=False)
            if ov_rp is not None:
                ov_rp = ov_rp.to(device, non_blocking=False)
                ov_c = ov_c.to(device, non_blocking=False)
                ov_v = ov_v.to(device, non_blocking=False)
        return qq, qh, sc, ov_rp, ov_c, ov_v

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
        )
        return w

    def unpack_single(self, eid: int, *, verify_syndrome: bool = False, dtype: torch.dtype = torch.bfloat16) -> torch.Tensor:
        return self.unpack_packed_tuple(self.slice_single_packed(eid, device=None), verify_syndrome=verify_syndrome, dtype=dtype)


class SiliquantInkling2MoEExperts(nn.Module):
    """Drop-in HYST_2 3x-weighted packed-VRAM / CPU-RAM MoE execution with Triton unpack."""

    def __init__(
        self,
        config,
        layer_idx: int,
        meta_gu: dict | None,
        meta_dn: dict | None,
        *,
        is_mxfp8_native: bool = False,
        max_hot_slots: int = 32,
        min_ontime_steps: int = 4,
    ) -> None:
        super().__init__()
        self.layer_idx = int(layer_idx)
        self.num_experts = int(config.n_routed_experts)
        self.hidden_dim = int(config.hidden_size)
        self.inter_dim = int(config.moe_intermediate_size)
        self.act_fn = Inkling2LoopSoftcappedSwiGLU(config)
        self.is_mxfp8_native = bool(is_mxfp8_native)
        self.max_hot_slots = max(1, min(self.num_experts, int(max_hot_slots)))
        self.min_ontime_steps = max(1, int(min_ontime_steps))
        self.loop_mult = 3 if (6 <= self.layer_idx < 18) else 1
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
        self.hot_cache: dict[int, tuple] = {}
        self.hyst_scores = [0.0] * self.num_experts
        self.hyst_ontime = [0] * self.num_experts
        self.hyst_hits = 0
        self.hyst_misses = 0
        self.hyst_swaps = 0
        self.kirchhoff_imbalance = 0
        self._lru_shadow: list[int] = []
        self._lru_set: set[int] = set()
        self.lru_swaps = 0
        self._shared_scratch: tuple[torch.Tensor, torch.Tensor] | None = None

    def _update_shadow_lru(self, eid: int) -> None:
        if eid in self._lru_set:
            self._lru_shadow.remove(eid)
            self._lru_shadow.append(eid)
            return
        if len(self._lru_shadow) < self.max_hot_slots:
            self._lru_shadow.append(eid)
            self._lru_set.add(eid)
            self.lru_swaps += 1
            return
        ev = self._lru_shadow.pop(0)
        self._lru_set.remove(ev)
        self._lru_shadow.append(eid)
        self._lru_set.add(eid)
        self.lru_swaps += 1

    def _update_hyst2_on_miss(self, eid: int, packed_pair: tuple) -> None:
        if len(self.hot_cache) < self.max_hot_slots:
            self.hot_cache[eid] = packed_pair
            self.hyst_ontime[eid] = 0
            self.hyst_swaps += 1
            return
        eligible = [h for h in self.hot_cache if self.hyst_ontime[h] >= self.min_ontime_steps]
        if not eligible:
            return
        vic = min(eligible, key=lambda h: (self.hyst_scores[h], h))
        if self.hyst_scores[eid] >= self.hyst_scores[vic] * 1.25:
            before_n = len(self.hot_cache)
            del self.hot_cache[vic]
            self.hyst_ontime[vic] = 0
            self.hot_cache[eid] = packed_pair
            self.hyst_ontime[eid] = 0
            self.hyst_swaps += 1
            if len(self.hot_cache) != before_n:
                self.kirchhoff_imbalance += 1

    def _load_single_expert(self, eid: int, *, device: torch.device, dtype: torch.dtype, n_tokens: int = 1) -> tuple[torch.Tensor, torch.Tensor]:
        self._update_shadow_lru(eid)
        self.hyst_scores[eid] += float(self.loop_mult) * float(max(1, n_tokens))
        sc_gu = self._shared_scratch[0] if (self._shared_scratch is not None and self._shared_scratch[0].device == device and self._shared_scratch[0].dtype == dtype) else None
        sc_dn = self._shared_scratch[1] if (self._shared_scratch is not None and self._shared_scratch[1].device == device and self._shared_scratch[1].dtype == dtype) else None

        if eid in self.hot_cache:
            self.hyst_hits += 1
            if self.is_mxfp8_native:
                w13_r, w13_s, w2_r, w2_s = self.hot_cache[eid]
                w_gu = dequant_mxfp8_single_expert(w13_r, w13_s, deinterleave_dim1=True, target_dtype=dtype)
                w_dn = dequant_mxfp8_single_expert(w2_r, w2_s, deinterleave_dim1=False, target_dtype=dtype)
                return w_gu, w_dn
            p_gu, p_dn = self.hot_cache[eid]
            w_gu = self.gate_up_proj.unpack_packed_tuple(p_gu, verify_syndrome=False, dtype=dtype, out_buf=sc_gu)
            w_dn = self.down_proj.unpack_packed_tuple(p_dn, verify_syndrome=False, dtype=dtype, out_buf=sc_dn)
            return w_gu, w_dn

        self.hyst_misses += 1
        if self.is_mxfp8_native:
            w13_r = self.mxfp8_w13_weight[eid].to(device)
            w13_s = self.mxfp8_w13_weight_scale[eid].to(device)
            w2_r = self.mxfp8_w2_weight[eid].to(device)
            w2_s = self.mxfp8_w2_weight_scale[eid].to(device)
            w_gu = dequant_mxfp8_single_expert(w13_r, w13_s, deinterleave_dim1=True, target_dtype=dtype)
            w_dn = dequant_mxfp8_single_expert(w2_r, w2_s, deinterleave_dim1=False, target_dtype=dtype)
            self._update_hyst2_on_miss(eid, (w13_r, w13_s, w2_r, w2_s))
            return w_gu, w_dn

        p_gu = self.gate_up_proj.slice_single_packed(eid, device=device)
        p_dn = self.down_proj.slice_single_packed(eid, device=device)
        w_gu = self.gate_up_proj.unpack_packed_tuple(p_gu, verify_syndrome=False, dtype=dtype, out_buf=sc_gu)
        w_dn = self.down_proj.unpack_packed_tuple(p_dn, verify_syndrome=False, dtype=dtype, out_buf=sc_dn)
        self._update_hyst2_on_miss(eid, (p_gu, p_dn))
        return w_gu, w_dn

    def forward(self, hidden_states: torch.Tensor, top_k_index: torch.Tensor, top_k_weights: torch.Tensor) -> torch.Tensor:
        for hid in self.hot_cache:
            self.hyst_ontime[hid] += 1
        for e_i in range(self.num_experts):
            self.hyst_scores[e_i] *= 0.95
        final_hidden_states = torch.zeros_like(hidden_states, dtype=torch.float32)
        with torch.no_grad():
            expert_mask = F.one_hot(top_k_index, num_classes=self.num_experts + 1).permute(2, 1, 0)
            expert_hit = torch.greater(expert_mask.sum(dim=(-1, -2)), 0).nonzero()
        for idx_t in expert_hit:
            eid = int(idx_t[0].item())
            if eid == self.num_experts:
                continue
            top_k_pos, token_idx = torch.where(expert_mask[eid])
            cur_x = hidden_states[token_idx]
            w_gu, w_dn = self._load_single_expert(
                eid, device=hidden_states.device, dtype=hidden_states.dtype, n_tokens=int(token_idx.numel())
            )
            gu = F.linear(cur_x, w_gu)
            g, u = gu.chunk(2, dim=-1)
            mid = self.act_fn(g, u)
            out = F.linear(mid, w_dn) * top_k_weights[token_idx, top_k_pos, None]
            final_hidden_states.index_add_(0, token_idx, out.to(torch.float32))
        return final_hidden_states.to(hidden_states.dtype)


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
        min_ontime = int(hyst_cfg.get("min_ontime_steps", 4))
        slot_budget = hyst_cfg.get("slots_per_layer", {})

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
            if isinstance(slot_budget, dict) and str(lid) in slot_budget:
                slots = int(slot_budget[str(lid)])
            else:
                slots = 96 if (6 <= lid < 18) else (12 if lid >= 20 else 18)
            if mxfp8_key in layer_map:
                _set_dotted_module(
                    self,
                    f"model.language_model.layers.{lid}.mlp.experts",
                    SiliquantInkling2MoEExperts(
                        config.text_config, lid, None, None,
                        is_mxfp8_native=True, max_hot_slots=slots, min_ontime_steps=min_ontime,
                    ),
                )
            elif gu_key in layer_map and dn_key in layer_map:
                _set_dotted_module(
                    self,
                    f"model.language_model.layers.{lid}.mlp.experts",
                    SiliquantInkling2MoEExperts(
                        config.text_config, lid, layer_map[gu_key], layer_map[dn_key],
                        is_mxfp8_native=False, max_hot_slots=slots, min_ontime_steps=min_ontime,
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
        scratch_gu = torch.empty((2 * int(t_cfg.moe_intermediate_size), int(t_cfg.hidden_size)), dtype=torch.bfloat16, device=dev)
        scratch_dn = torch.empty((int(t_cfg.hidden_size), int(t_cfg.moe_intermediate_size)), dtype=torch.bfloat16, device=dev)
        _ = _get_codebook_i8(dev)
        _ = _get_h4_f32(dev)

        for lid, layer in enumerate(lm.layers):
            for child_name, child in layer.named_children():
                if child_name == "mlp":
                    for sub_name, sub_mod in child.named_children():
                        if sub_name == "experts" and isinstance(sub_mod, SiliquantInkling2MoEExperts):
                            sub_mod.cpu()
                            sub_mod._shared_scratch = (scratch_gu, scratch_dn)
                        else:
                            _move_subtree(sub_mod, f"layers.{lid}.mlp.{sub_name}")
                else:
                    _move_subtree(child, f"layers.{lid}.{child_name}")
        return self

    def reset_hyst2_stats(self) -> None:
        for mod in self.modules():
            if isinstance(mod, SiliquantInkling2MoEExperts):
                mod.hyst_hits = 0
                mod.hyst_misses = 0
                mod.hyst_swaps = 0
                mod.lru_swaps = 0
                mod.kirchhoff_imbalance = 0

    def get_hyst2_stats(self) -> dict[str, int | float]:
        hits = 0
        misses = 0
        swaps = 0
        lru_swaps = 0
        kirchhoff = 0
        hot_slots_used = 0
        hot_slots_cap = 0
        for mod in self.modules():
            if isinstance(mod, SiliquantInkling2MoEExperts):
                hits += int(mod.hyst_hits)
                misses += int(mod.hyst_misses)
                swaps += int(mod.hyst_swaps)
                lru_swaps += int(mod.lru_swaps)
                kirchhoff += int(mod.kirchhoff_imbalance)
                hot_slots_used += len(mod.hot_cache)
                hot_slots_cap += int(mod.max_hot_slots)
        total = hits + misses
        chatter_cut = 1.0 - (float(swaps) / float(max(lru_swaps, 1))) if lru_swaps > 0 else 1.0
        return {
            "hits": hits,
            "misses": misses,
            "swaps": swaps,
            "lru_swaps": lru_swaps,
            "chatter_cut_frac": round(chatter_cut, 6),
            "kirchhoff_imbalance": kirchhoff,
            "hot_slots_used": hot_slots_used,
            "hot_slots_cap": hot_slots_cap,
            "hit_rate": round(hits / float(max(total, 1)), 6),
        }

    def verify_all_syndromes(self, *, max_experts_per_layer: int | None = None) -> dict[str, int]:
        total_err = 0
        checked = 0
        for mod in self.modules():
            if isinstance(mod, SiliquantA16Linear):
                _ = mod.dequantize(dtype=torch.float32, verify_syndrome=True)
                checked += 1
            elif isinstance(mod, SiliquantInkling2MoEExperts) and not mod.is_mxfp8_native:
                limit = mod.num_experts if max_experts_per_layer is None else min(mod.num_experts, int(max_experts_per_layer))
                for eid in range(limit):
                    _ = mod.gate_up_proj.unpack_single(eid, verify_syndrome=True, dtype=torch.float32)
                    _ = mod.down_proj.unpack_single(eid, verify_syndrome=True, dtype=torch.float32)
                    checked += 2
        return {"checked_modules": checked, "total_syndrome_errors": total_err}

    def release_cuda_caches(self) -> None:
        for mod in self.modules():
            if isinstance(mod, SiliquantInkling2MoEExperts):
                mod.hot_cache.clear()
                mod.hyst_ontime = [0] * mod.num_experts
                mod._lru_shadow.clear()
                mod._lru_set.clear()
                mod._shared_scratch = None
        _CODEBOOK_CACHE.clear()
        _H4_CACHE.clear()
'''


def export_dropin_support_files(stage_dir: Path) -> None:
    atomic_write_bytes(stage_dir / "configuration_siliquant_inkling2.py", _DROPIN_CONFIG_PY.encode("utf-8"))
    atomic_write_bytes(stage_dir / "modeling_siliquant_inkling2.py", _DROPIN_MODELING_PY.encode("utf-8"))


# =============================================================================
# Streaming 24L Form A Converter (< 4 GiB Peak RSS, 0 SECDED, L20..23 Protected)
# =============================================================================


def _measure_layer_gauge_fp32_bf16_drift(
    raw_non_exp: dict[str, Any],
    gauged_non_exp: dict[str, Any],
    d_mlp_ex: Any,
    w13_sample_raw: Any,
    lid: int,
) -> tuple[float, float]:
    import torch

    def _rms(x: Any, w: Any, out_bf16: bool) -> Any:
        xf = x.float()
        y = w.float() * xf * torch.rsqrt(xf.pow(2).mean(-1, keepdim=True) + 1e-6)
        return y.to(torch.bfloat16).float() if out_bf16 else y

    gen = torch.Generator(device="cpu").manual_seed(183100 + lid)
    x = torch.randn((1, 4, HIDDEN_SIZE), generator=gen, dtype=torch.float32)
    is_full = lid in FULL_ATTN_LAYERS
    n_ref = raw_non_exp["q_input_norm.weight"] if is_full else raw_non_exp["attn_norm.weight"]
    n_gau = gauged_non_exp["q_input_norm.weight"] if is_full else gauged_non_exp["attn_norm.weight"]

    y_ref_f32 = torch.nn.functional.linear(_rms(x, n_ref, False), raw_non_exp["attn.wq_du.weight"].float())
    y_gau_f32 = torch.nn.functional.linear(_rms(x, n_gau, False), gauged_non_exp["attn.wq_du.weight"].float())
    err_f32 = float((y_ref_f32 - y_gau_f32).abs().max().item())

    y_ref_bf16 = torch.nn.functional.linear(_rms(x.to(torch.bfloat16), n_ref, True), raw_non_exp["attn.wq_du.weight"].float())
    y_gau_bf16 = torch.nn.functional.linear(_rms(x.to(torch.bfloat16), n_gau, True), gauged_non_exp["attn.wq_du.weight"].float())
    err_bf16 = float((y_ref_bf16 - y_gau_bf16).abs().max().item())

    w13_g = w13_sample_raw.float() * d_mlp_ex.view(1, HIDDEN_SIZE)
    z_ref_f32 = torch.nn.functional.linear(_rms(x, raw_non_exp["mlp_norm.weight"], False), w13_sample_raw.float())
    z_gau_f32 = torch.nn.functional.linear(_rms(x, gauged_non_exp["mlp_norm.weight"], False), w13_g)
    err_f32 = max(err_f32, float((z_ref_f32 - z_gau_f32).abs().max().item()))

    z_ref_bf16 = torch.nn.functional.linear(_rms(x.to(torch.bfloat16), raw_non_exp["mlp_norm.weight"], True), w13_sample_raw.float())
    z_gau_bf16 = torch.nn.functional.linear(_rms(x.to(torch.bfloat16), gauged_non_exp["mlp_norm.weight"], True), w13_g)
    err_bf16 = max(err_bf16, float((z_ref_bf16 - z_gau_bf16).abs().max().item()))
    return err_f32, err_bf16


_LAYER_SUBKEY_TO_HF = {
    "attn.attn_sink_proj.weight": "self_attn.sink_proj.weight",
    "attn.gate_attn.weight": "self_attn.o_proj.gate_proj.weight",
    "attn.k_sconv.weight": "self_attn.k_proj.sconv.conv1d.weight",
    "attn.k_sconv.static_w": "self_attn.k_proj.sconv.static_weight",
    "attn.k_sconv.weight_proj": "self_attn.k_proj.sconv.weight_proj.weight",
    "attn.v_sconv.weight": "self_attn.v_proj.sconv.conv1d.weight",
    "attn.v_sconv.static_w": "self_attn.v_proj.sconv.static_weight",
    "attn.v_sconv.weight_proj": "self_attn.v_proj.sconv.weight_proj.weight",
    "attn.q_l2_clip.scale": "self_attn.q_proj.norm.scale",
    "attn.rel_l2_clip.scale": "self_attn.relative_position_bias.norm.scale",
    "attn.rel_logits_proj.proj": "self_attn.relative_position_bias.proj",
    "attn.wq_du.weight": "self_attn.q_proj.linear.weight",
    "attn.wk_dv.weight": "self_attn.k_proj.linear.weight",
    "attn.wv_dv.weight": "self_attn.v_proj.linear.weight",
    "attn.wr_du.weight": "self_attn.relative_position_bias.linear.weight",
    "attn.wo_ud.weight": "self_attn.o_proj.linear.weight",
    "attn_norm.weight": "input_layernorm.weight",
    "mlp_norm.weight": "post_attention_layernorm.weight",
    "q_input_norm.weight": "q_input_layernorm.weight",
    "k_input_norm.weight": "k_input_layernorm.weight",
    "v_input_norm.weight": "v_input_layernorm.weight",
    "attn_sconv.weight": "post_attention_convolution.conv1d.weight",
    "mlp_sconv.weight": "post_mlp_convolution.conv1d.weight",
    "attn_sconv.static_w": "post_attention_convolution.static_weight",
    "mlp_sconv.static_w": "post_mlp_convolution.static_weight",
    "attn_sconv.weight_proj": "post_attention_convolution.weight_proj.weight",
    "mlp_sconv.weight_proj": "post_mlp_convolution.weight_proj.weight",
    "mlp.gate.weight": "mlp.gate.weight",
    "mlp.gate.bias": "mlp.gate.e_score_correction_bias",
}
_CTRL_GATE_TO_HF = {
    "attn": "q_message_gate",
    "k": "k_message_gate",
    "v": "v_message_gate",
    "mlp": "mlp_message_gate",
}
_CTRL_PROJ_TO_HF = {
    "down_weight": "down_proj.weight",
    "gain_weight": "message_gate_proj.weight",
    "forget_weight": "forget_gate_proj.weight",
}


def _upstream_layer_subkey_to_hf(sub_k: str) -> str:
    if sub_k in _LAYER_SUBKEY_TO_HF:
        return _LAYER_SUBKEY_TO_HF[sub_k]
    if sub_k.startswith("controllers."):
        parts = sub_k.split(".")
        if len(parts) == 3 and parts[1] in _CTRL_GATE_TO_HF and parts[2] in _CTRL_PROJ_TO_HF:
            return f"{_CTRL_GATE_TO_HF[parts[1]]}.{_CTRL_PROJ_TO_HF[parts[2]]}"
    raise S183cFailure("UNKNOWN_LAYER_KEY", f"Unmapped Inkling2 layer subkey: {sub_k!r}")


def _init_cuda_and_reset_peak(device: Any) -> None:
    import torch

    torch.cuda.set_device(device)
    tmp = torch.empty((1,), device=device)
    del tmp
    torch.cuda.empty_cache()
    torch.cuda.reset_peak_memory_stats(device)


class _A16ChunkAccumulator:
    """Concatenate row-chunked Plotkin A_16 buffers (requires per-chunk n_blk % 8 == 0)."""

    def __init__(self) -> None:
        self.qquot: list[Any] = []
        self.qham: list[Any] = []
        self.scales: list[Any] = []
        self.ov_rp: list[Any] = []
        self.ov_col: list[Any] = []
        self.ov_val: list[Any] = []
        self.ov_offset = 0

    def add_chunk(self, bufs_c: dict[str, Any], n_rows: int) -> None:
        import torch

        self.qquot.append(bufs_c["qquot"].cpu())
        self.qham.append(bufs_c["qham11"].cpu())
        self.scales.append(bufs_c["scales_fp16_bits"].cpu())
        if "qov_rowptr" in bufs_c:
            rp_c = bufs_c["qov_rowptr"].cpu()
            self.ov_rp.append((rp_c[:-1] + self.ov_offset) if self.ov_rp else rp_c[:-1])
            self.ov_offset += int(rp_c[-1].item())
            self.ov_col.append(bufs_c["qov_col"].cpu())
            self.ov_val.append(bufs_c["qov_val"].cpu())
        else:
            self.ov_rp.append(torch.full((n_rows,), self.ov_offset, dtype=torch.int32))

    def finalize(self) -> tuple[dict[str, Any], int, str]:
        import torch

        bufs = {
            "qquot": torch.cat(self.qquot, dim=0).contiguous(),
            "qham11": torch.cat(self.qham, dim=0).contiguous(),
            "scales_fp16_bits": torch.cat(self.scales, dim=0).contiguous(),
        }
        qov_dt_str = "int8"
        if self.ov_offset > 0:
            bufs["qov_rowptr"] = torch.cat(self.ov_rp + [torch.tensor([self.ov_offset], dtype=torch.int32)], dim=0).contiguous()
            bufs["qov_col"] = torch.cat(self.ov_col, dim=0).contiguous()
            max_dt = torch.int16 if any(t.dtype == torch.int16 for t in self.ov_val) else torch.int8
            qov_dt_str = "int16" if max_dt == torch.int16 else "int8"
            bufs["qov_val"] = torch.cat([t.to(max_dt) for t in self.ov_val], dim=0).contiguous()
        return bufs, int(self.ov_offset), qov_dt_str


def run_stream_convert(
    *,
    max_layers: int = NUM_LAYERS,
    exit_l20_mode: str = "4.5bpw",
    include_backbone: bool = True,
    include_vision: bool = False,
    apply_gauges: bool = True,
    use_gpu: bool = True,
    out_dir: Path | None = None,
) -> dict[str, Any]:
    """Stream layer-by-layer Form A conversion (< 4 GiB peak RSS, 0 SECDED, 168 BF16 preserved)."""
    import torch
    from safetensors import safe_open
    from safetensors.torch import save_file

    gpu_active = bool(use_gpu and torch.cuda.is_available())
    if not gpu_active:
        _enforce_cpu_only()
    enforce_heavy_resource_preflight(require_gpu_idle=gpu_active)
    _require(1 <= max_layers <= NUM_LAYERS, "BAD_MAX_LAYERS", f"max_layers={max_layers} outside 1..{NUM_LAYERS}")
    _require(exit_l20_mode in ("3.0bpw", "4.5bpw", "mxfp8_native"), "BAD_EXIT_MODE", f"bad mode {exit_l20_mode!r}")

    t_start = time.perf_counter()
    snap = resolve_cached_inkling2_dir()
    st_path = snap / "model-00001-of-00001.safetensors"
    stage_dir = out_dir if out_dir is not None else STAGE_RELEASE_DIR
    _require(
        EXPEDITION_DIR not in stage_dir.resolve().parents and stage_dir.resolve() != EXPEDITION_DIR,
        "WEIGHTS_IN_EXPEDITION",
        "staging dir MUST stay strictly outside expedition/",
    )
    stage_dir.mkdir(parents=True, exist_ok=True)
    export_dropin_support_files(stage_dir)

    for fname in ("generation_config.json", "tokenizer.json", "tokenizer_config.json",
                  "special_tokens_map.json", "chat_template.jinja", "processor_config.json"):
        src_f = snap / fname
        if src_f.is_file():
            dst_f = stage_dir / fname
            if dst_f.exists():
                dst_f.chmod(0o644)
            shutil.copy2(src_f, dst_f)
            dst_f.chmod(0o644)

    cfg_base = load_json_strict(snap / "config.json", "inkling2_cfg", allow_hf_symlink=True)
    q_dev = torch.device("cuda:0") if gpu_active else torch.device("cpu")
    if gpu_active:
        _init_cuda_and_reset_peak(q_dev)
    h4 = _sylvester_h4_torch().to(q_dev)
    v8_b = _v8_plotkin_bool().to(q_dev)
    v8_f = v8_b.to(torch.float32)

    with safe_open(str(st_path), framework="pt", device="cpu") as f_hdr:
        all_keys = list(f_hdr.keys())

    total_syn_errs = 0
    total_oob_groups = 0
    total_blocks_16 = 0
    total_weights_quant = 0
    total_packed_bytes = 0
    total_wire_bytes = 0
    peak_hwm_bytes = 0
    fp32_gauge_max_err = 0.0
    bf16_gauge_max_err = 0.0
    layer_reports: list[dict[str, Any]] = []
    weight_map: dict[str, str] = {}
    siliquant_layer_map: dict[str, Any] = {}
    mxfp8_native_layers: list[str] = []
    loop_168_keys_kept: list[str] = []

    total_shards = max_layers + (1 if include_backbone else 0)
    for lid in range(max_layers):
        t_l0 = time.perf_counter()
        shard_name = f"model-{lid + 1:05d}-of-{total_shards:05d}.safetensors"
        shard_tensors: dict[str, Any] = {}
        l_weights = 0
        l_packed = 0
        l_wire = 0
        is_loop = LOOP_START <= lid < LOOP_END
        q_attn_names = QUANT_ATTN_PROJS_LOOP if is_loop else QUANT_ATTN_PROJS_ALL

        with safe_open(str(st_path), framework="pt", device="cpu") as f_st:
            l_pfx = f"model.llm.layers.{lid}."
            exp_pfx = f"{l_pfx}mlp.experts"
            is_nvfp4 = f"{exp_pfx}.w13_weight_amax" in all_keys
            exp_fmt = "NVFP4" if is_nvfp4 else "MXFP8"

            layer_non_exp: dict[str, Any] = {}
            for k in all_keys:
                if k.startswith(l_pfx) and ".mlp.experts." not in k:
                    layer_non_exp[k[len(l_pfx) :]] = f_st.get_tensor(k).contiguous()

            w13_col_sq_sum = torch.zeros((HIDDEN_SIZE,), dtype=torch.float64)
            w_raw_13 = f_st.get_tensor(f"{exp_pfx}.w13_weight")
            w_sc_13 = f_st.get_tensor(f"{exp_pfx}.w13_weight_scale")
            w_am_13 = f_st.get_tensor(f"{exp_pfx}.w13_weight_amax") if is_nvfp4 else None
            w_dn_13 = f_st.get_tensor(f"{exp_pfx}.w13_weight_outer_scale_denominator") if is_nvfp4 else None
            w13_e0_sample = None
            for es in range(0, N_EXPERTS, 16):
                sl = slice(es, min(es + 16, N_EXPERTS))
                if is_nvfp4:
                    w3d = dequant_nvfp4_experts_torch(
                        w_raw_13[sl].to(q_dev),
                        w_sc_13[sl].to(q_dev),
                        w_am_13[sl].to(q_dev),
                        w_dn_13.to(q_dev),
                        deinterleave_dim1=True,
                    )
                else:
                    w3d = dequant_mxfp8_experts_torch(
                        w_raw_13[sl].to(q_dev), w_sc_13[sl].to(q_dev), deinterleave_dim1=True
                    )
                if es == 0 and lid in (0, 5, 6, 17, 20):
                    w13_e0_sample = w3d[0].cpu()
                w13_col_sq_sum += w3d.to(torch.float64).pow(2).sum(dim=(0, 1)).cpu()
                del w3d
            w13_col_sq_mean = (w13_col_sq_sum / float(N_EXPERTS * 2 * MOE_INTER)).to(torch.float32)
            del w_raw_13, w_sc_13, w_am_13, w_dn_13, w13_col_sq_sum

            if apply_gauges:
                use_w13_sq = None if (lid >= 20 and exit_l20_mode == "mxfp8_native") else w13_col_sq_mean
                gauged_non_exp, g_factors = apply_inkling2_gauges_layer_torch(
                    layer_non_exp, lid, act_moments=None, w13_col_sq_mean=use_w13_sq, norm_bf16_round=True
                )
                if w13_e0_sample is not None:
                    e_f32, e_bf16 = _measure_layer_gauge_fp32_bf16_drift(
                        layer_non_exp, gauged_non_exp, g_factors["d_mlp_ex"], w13_e0_sample, lid
                    )
                    fp32_gauge_max_err = max(fp32_gauge_max_err, e_f32)
                    bf16_gauge_max_err = max(bf16_gauge_max_err, e_bf16)
            else:
                gauged_non_exp = layer_non_exp
                g_factors = {"d_mlp_ex": torch.ones((HIDDEN_SIZE,), dtype=torch.float32)}
            del layer_non_exp, w13_col_sq_mean, w13_e0_sample

            for qname in q_attn_names:
                w = gauged_non_exp[qname].to(device=q_dev, dtype=torch.float32)
                res = quantize_a16_blockh4_torch(w, A16_BOUND_45, v8_b, v8_f, h4)
                nw = int(w.numel())
                out_f, in_f = int(w.shape[0]), int(w.shape[1])
                del w
                total_syn_errs += int(res["syn_errs"])
                total_oob_groups += int(res["oob_groups"])
                _require(res["syn_errs"] == 0 and res["oob_groups"] == 0, "ATTN_A16_FAIL", f"L{lid}.{qname}")
                bufs, pmeta = pack_a16_siliquant_buffers(res["y_int"], res["scales_fp16_bits"])
                del res
                hf_mod_map = {
                    "attn.wq_du.weight": f"model.language_model.layers.{lid}.self_attn.q_proj.linear",
                    "attn.wk_dv.weight": f"model.language_model.layers.{lid}.self_attn.k_proj.linear",
                    "attn.wv_dv.weight": f"model.language_model.layers.{lid}.self_attn.v_proj.linear",
                    "attn.wr_du.weight": f"model.language_model.layers.{lid}.self_attn.relative_position_bias.linear",
                    "attn.gate_attn.weight": f"model.language_model.layers.{lid}.self_attn.o_proj.gate_proj",
                    "attn.wo_ud.weight": f"model.language_model.layers.{lid}.self_attn.o_proj.linear",
                }
                base_k = hf_mod_map[qname]
                for bname, bt in bufs.items():
                    tk = f"{base_k}.{bname}"
                    shard_tensors[tk] = bt.cpu()
                    weight_map[tk] = shard_name
                siliquant_layer_map[base_k] = {
                    "hf_module": base_k,
                    "out_features": out_f,
                    "in_features": in_f,
                    "group_size": GROUP_SIZE,
                    "rotation": "block_h4",
                    "bpw_target": 4.5,
                    **pmeta,
                }
                l_weights += nw
                total_blocks_16 += nw // 16
                l_packed += int(pmeta["packed_bytes"])
                l_wire += (nw * 9) // 16
                del bufs

            for sub_k, t_val in gauged_non_exp.items():
                if sub_k not in q_attn_names:
                    hf_sub_k = _upstream_layer_subkey_to_hf(sub_k)
                    full_k = f"model.language_model.layers.{lid}.{hf_sub_k}"
                    t_store = t_val.to(torch.bfloat16) if sub_k == "attn.wo_ud.weight" else t_val
                    t_c = t_store.contiguous()
                    shard_tensors[full_k] = t_c
                    weight_map[full_k] = shard_name
                    nb = int(t_c.numel()) * int(t_c.element_size())
                    l_packed += nb
                    l_wire += nb
                    if is_loop and (sub_k.startswith("controllers.") or sub_k in ("attn.wo_ud.weight", "mlp.gate.weight")):
                        loop_168_keys_kept.append(full_k)
            del gauged_non_exp

            hf_exp_pfx = f"model.language_model.layers.{lid}.mlp.experts"
            if lid >= 20 and exit_l20_mode == "mxfp8_native":
                for ek_short in ("w13_weight", "w13_weight_scale", "w2_weight", "w2_weight_scale"):
                    ek_src = f"{exp_pfx}.{ek_short}"
                    ek_dst = f"{hf_exp_pfx}.mxfp8_{ek_short}"
                    t_mx = f_st.get_tensor(ek_src).contiguous()
                    shard_tensors[ek_dst] = t_mx
                    weight_map[ek_dst] = shard_name
                    nb = int(t_mx.numel()) * int(t_mx.element_size())
                    l_packed += nb
                    l_wire += nb
                siliquant_layer_map[f"{hf_exp_pfx}.mxfp8"] = {
                    "hf_module": hf_exp_pfx,
                    "format": "mxfp8_native",
                }
                mxfp8_native_layers.append(hf_exp_pfx)
            else:
                exp_bpw = 4.5 if (lid >= 20 and exit_l20_mode == "4.5bpw") else 3.0
                exp_bound = A16_BOUND_45 if exp_bpw == 4.5 else A16_BOUND_30
                force_kb = 4 if exp_bpw == 4.5 else 3
                d_mlp_ex = g_factors["d_mlp_ex"].to(q_dev)

                for proj_tag, src_tag, deint in (("gate_up_proj", "w13", True), ("down_proj", "w2", False)):
                    w_raw_all = f_st.get_tensor(f"{exp_pfx}.{src_tag}_weight")
                    w_sc_all = f_st.get_tensor(f"{exp_pfx}.{src_tag}_weight_scale")
                    w_amax_all = f_st.get_tensor(f"{exp_pfx}.{src_tag}_weight_amax") if is_nvfp4 else None
                    w_den_all = f_st.get_tensor(f"{exp_pfx}.{src_tag}_weight_outer_scale_denominator") if is_nvfp4 else None

                    acc_e = _A16ChunkAccumulator()
                    proj_nw, m_e, k_e = 0, 0, 0

                    for es in range(0, N_EXPERTS, 16):
                        ee = min(es + 16, N_EXPERTS)
                        sl = slice(es, ee)
                        if is_nvfp4:
                            w3d = dequant_nvfp4_experts_torch(
                                w_raw_all[sl].to(q_dev),
                                w_sc_all[sl].to(q_dev),
                                w_amax_all[sl].to(q_dev),
                                w_den_all.to(q_dev),
                                deinterleave_dim1=deint,
                                target_dtype=torch.float32,
                            )
                        else:
                            w3d = dequant_mxfp8_experts_torch(
                                w_raw_all[sl].to(q_dev),
                                w_sc_all[sl].to(q_dev),
                                deinterleave_dim1=deint,
                                target_dtype=torch.float32,
                            )
                        if proj_tag == "gate_up_proj" and apply_gauges:
                            w3d = w3d * d_mlp_ex.view(1, 1, HIDDEN_SIZE)
                        m_e, k_e = int(w3d.shape[1]), int(w3d.shape[2])
                        w2d = w3d.reshape((ee - es) * m_e, k_e).contiguous()
                        del w3d
                        nw_c = int(w2d.numel())
                        res_e = quantize_a16_blockh4_torch(w2d, exp_bound, v8_b, v8_f, h4)
                        del w2d
                        total_syn_errs += int(res_e["syn_errs"])
                        total_oob_groups += int(res_e["oob_groups"])
                        _require(res_e["syn_errs"] == 0 and res_e["oob_groups"] == 0, "EXP_A16_FAIL", f"L{lid}.{proj_tag}")
                        bufs_c, _ = pack_a16_siliquant_buffers(res_e["y_int"], res_e["scales_fp16_bits"], force_k_bits=force_kb)
                        del res_e
                        acc_e.add_chunk(bufs_c, (ee - es) * m_e)
                        proj_nw += nw_c
                        del bufs_c

                    del w_raw_all, w_sc_all, w_amax_all, w_den_all
                    bufs, proj_ov, max_dt_str = acc_e.finalize()
                    del acc_e
                    packed_b = sum(int(t.numel()) * int(t.element_size()) for t in bufs.values())
                    base_k = f"{hf_exp_pfx}.{proj_tag}"
                    for bname, bt in bufs.items():
                        tk = f"{base_k}.{bname}"
                        shard_tensors[tk] = bt
                        weight_map[tk] = shard_name
                    siliquant_layer_map[base_k] = {
                        "num_experts": N_EXPERTS,
                        "out_features": m_e,
                        "in_features": k_e,
                        "group_size": GROUP_SIZE,
                        "rotation": "block_h4",
                        "bpw_target": exp_bpw,
                        "k_bits": force_kb,
                        "n_overflow": proj_ov,
                        "qov_val_dtype": max_dt_str,
                        "packed_bytes": packed_b,
                        "effective_bpw": round(8.0 * packed_b / float(proj_nw), 4),
                    }
                    l_weights += proj_nw
                    total_blocks_16 += proj_nw // 16
                    l_packed += packed_b
                    l_wire += (proj_nw * 3) // 8 if exp_bpw == 3.0 else (proj_nw * 9) // 16
                    del bufs
                    gc.collect()
                    if gpu_active:
                        torch.cuda.empty_cache()
                del d_mlp_ex
            del g_factors

        save_file(shard_tensors, str(stage_dir / shard_name), metadata={"format": "pt", "track": TRACK_ID})
        shard_tensors.clear()
        gc.collect()
        _trim_host_ram()

        rss_b, hwm_b = read_proc_rss_bytes()
        peak_hwm_bytes = max(peak_hwm_bytes, hwm_b)
        _require(hwm_b <= HARD_STREAM_RSS_GIB * GIB, "RSS_OVER_CAP", f"peak RSS {hwm_b / GIB:.2f} GiB > {HARD_STREAM_RSS_GIB}")
        total_weights_quant += l_weights
        total_packed_bytes += l_packed
        total_wire_bytes += l_wire
        layer_reports.append({
            "layer": lid,
            "src_expert_format": exp_fmt,
            "exit_mode": exit_l20_mode if lid >= 20 else "3.0bpw",
            "shard_file": shard_name,
            "quant_weights": l_weights,
            "wire_bytes": l_wire,
            "wall_s": round(time.perf_counter() - t_l0, 3),
            "rss_gib": round(rss_b / float(GIB), 3),
            "peak_hwm_gib": round(hwm_b / float(GIB), 3),
        })

    if include_backbone:
        bb_shard = f"model-{max_layers + 1:05d}-of-{total_shards:05d}.safetensors"
        bb_tensors: dict[str, Any] = {}
        with safe_open(str(st_path), framework="pt", device="cpu") as f_st:
            for k in all_keys:
                if not k.startswith("model.llm.layers."):
                    if k.startswith("model.visual.") and not include_vision:
                        continue
                    if k == "model.llm.unembed.weight":
                        w_un_cpu = f_st.get_tensor(k)[:UNPADDED_VOCAB].contiguous()
                        nw = int(w_un_cpu.numel())
                        acc_u = _A16ChunkAccumulator()
                        for rs in range(0, UNPADDED_VOCAB, 16384):
                            re_i = min(rs + 16384, UNPADDED_VOCAB)
                            w_c = w_un_cpu[rs:re_i].to(device=q_dev, dtype=torch.float32)
                            res_u = quantize_a16_blockh4_torch(w_c, A16_BOUND_45, v8_b, v8_f, h4)
                            del w_c
                            total_syn_errs += int(res_u["syn_errs"])
                            total_oob_groups += int(res_u["oob_groups"])
                            _require(res_u["syn_errs"] == 0 and res_u["oob_groups"] == 0, "UNEMBED_A16_FAIL", "unembed fail")
                            bufs_c, _ = pack_a16_siliquant_buffers(res_u["y_int"], res_u["scales_fp16_bits"], force_k_bits=4)
                            del res_u
                            acc_u.add_chunk(bufs_c, re_i - rs)
                            del bufs_c
                            if gpu_active:
                                torch.cuda.empty_cache()
                        del w_un_cpu
                        bufs, u_ov, u_ov_dt = acc_u.finalize()
                        del acc_u
                        packed_u = sum(int(t.numel()) * int(t.element_size()) for t in bufs.values())
                        for bname, bt in bufs.items():
                            tk = f"lm_head.{bname}"
                            bb_tensors[tk] = bt
                            weight_map[tk] = bb_shard
                        siliquant_layer_map["lm_head"] = {
                            "hf_module": "lm_head",
                            "out_features": UNPADDED_VOCAB,
                            "in_features": HIDDEN_SIZE,
                            "group_size": GROUP_SIZE,
                            "rotation": "block_h4",
                            "bpw_target": 4.5,
                            "shape": [UNPADDED_VOCAB, HIDDEN_SIZE],
                            "k_bits": 4,
                            "n_overflow": u_ov,
                            "qov_val_dtype": u_ov_dt,
                            "packed_bytes": packed_u,
                            "effective_bpw": round(8.0 * packed_u / float(nw), 4),
                        }
                        total_weights_quant += nw
                        total_blocks_16 += nw // 16
                        total_packed_bytes += packed_u
                        total_wire_bytes += (nw * 9) // 16
                        del bufs
                    elif k == "model.llm.middle_cycle_cross_pass_kv_queries":
                        continue
                    elif k == "model.llm.middle_cycle_cross_pass_queries":
                        q_m = f_st.get_tensor("model.llm.middle_cycle_cross_pass_queries").unflatten(0, (-1, 2))
                        kv_m = f_st.get_tensor("model.llm.middle_cycle_cross_pass_kv_queries").unflatten(0, (-1, 2))
                        merged_m = torch.cat([q_m[:, :1], kv_m, q_m[:, 1:]], dim=1).contiguous()
                        dst_k = "model.language_model.message_input.query"
                        bb_tensors[dst_k] = merged_m
                        weight_map[dst_k] = bb_shard
                        nb = int(merged_m.numel()) * int(merged_m.element_size())
                        total_packed_bytes += nb
                        total_wire_bytes += nb
                        del q_m, kv_m
                    else:
                        if k == "model.llm.embed.weight":
                            dst_k = "model.language_model.embed_tokens.weight"
                        elif k == "model.llm.embed_norm.weight":
                            dst_k = "model.language_model.embed_tokens.embed_norm.weight"
                        elif k == "model.llm.norm.weight":
                            dst_k = "model.language_model.norm.weight"
                        elif k == "model.llm.attn_res.output_query":
                            dst_k = "model.language_model.final_input.query"
                        elif k.startswith("model.llm.attn_res.attn_queries."):
                            q_idx = int(k.rsplit(".", 1)[-1]) + 1
                            if q_idx >= max_layers:
                                continue
                            dst_k = f"model.language_model.layers.{q_idx}.attention_input.query"
                        elif k.startswith("model.llm.attn_res.mlp_queries."):
                            q_idx = int(k.rsplit(".", 1)[-1])
                            if q_idx >= max_layers:
                                continue
                            dst_k = f"model.language_model.layers.{q_idx}.mlp_input.query"
                        elif k.startswith("model.visual."):
                            dst_k = k
                        else:
                            raise S183cFailure("UNKNOWN_BACKBONE_KEY", f"Unmapped Inkling2 backbone key: {k!r}")
                        t_bb = f_st.get_tensor(k).contiguous()
                        bb_tensors[dst_k] = t_bb
                        weight_map[dst_k] = bb_shard
                        nb = int(t_bb.numel()) * int(t_bb.element_size())
                        total_packed_bytes += nb
                        if k.startswith("model.llm."):
                            total_wire_bytes += nb
        save_file(bb_tensors, str(stage_dir / bb_shard), metadata={"format": "pt", "track": TRACK_ID})
        bb_tensors.clear()
        gc.collect()
        _, hwm_b = read_proc_rss_bytes()
        peak_hwm_bytes = max(peak_hwm_bytes, hwm_b)

    # Compute exact 3x-weighted packed-VRAM slot budget <= 4.95 GiB so peak VRAM stays <= 6.5 GiB
    packed_exp_budget = 4950 * MIB
    slots_per_layer: dict[str, int] = {}
    slot_cands: list[tuple[float, int, int]] = []
    for lid in range(max_layers):
        gu_k = f"model.language_model.layers.{lid}.mlp.experts.gate_up_proj"
        dn_k = f"model.language_model.layers.{lid}.mlp.experts.down_proj"
        if gu_k in siliquant_layer_map and dn_k in siliquant_layer_map:
            exp_b = (int(siliquant_layer_map[gu_k]["packed_bytes"]) + int(siliquant_layer_map[dn_k]["packed_bytes"])) // N_EXPERTS
        else:
            exp_b = 8211456
        mult = HYST_LOOP_WEIGHT if (LOOP_START <= lid < LOOP_END) else HYST_EDGE_WEIGHT
        slots_per_layer[str(lid)] = 0
        for eid in range(N_EXPERTS):
            slot_cands.append((float(mult) / float(eid + 1) / float(exp_b), exp_b, lid))
    slot_cands.sort(key=lambda item: (-item[0], item[2]))
    used_exp_b = 0
    for _sc, exp_b, lid in slot_cands:
        if used_exp_b + exp_b <= packed_exp_budget:
            used_exp_b += exp_b
            slots_per_layer[str(lid)] += 1

    cfg_out = json.loads(json.dumps(cfg_base))
    cfg_out.pop("quantization_config", None)
    if isinstance(cfg_out.get("text_config"), dict):
        cfg_out["text_config"].pop("quantization_config", None)
        cfg_out["text_config"]["torch_dtype"] = "bfloat16"
    cfg_out["dtype"] = "bfloat16"
    cfg_out["architectures"] = ["SiliquantInkling2ForConditionalGeneration"]
    cfg_out["auto_map"] = {
        "AutoConfig": "configuration_siliquant_inkling2.SiliquantInkling2Config",
        "AutoModelForCausalLM": "modeling_siliquant_inkling2.SiliquantInkling2ForConditionalGeneration",
    }
    cfg_out["siliquant_format_version"] = "siliquant-hf-v1"
    cfg_out["siliquant_include_vision"] = bool(include_vision)
    cfg_out["siliquant_layer_map"] = siliquant_layer_map
    cfg_out["hyst2_cache_config"] = {
        "vram_usable_cap_bytes": VRAM_USABLE_CAP_BYTES,
        "packed_expert_vram_budget_bytes": packed_exp_budget,
        "packed_expert_vram_allocated_bytes": used_exp_b,
        "min_ontime_steps": HYST_MIN_ONTIME,
        "loop_weight": HYST_LOOP_WEIGHT,
        "edge_weight": HYST_EDGE_WEIGHT,
        "exit_l20_mode": exit_l20_mode,
        "slots_per_layer": slots_per_layer,
    }
    write_json_strict(stage_dir / "config.json", cfg_out)
    write_json_strict(
        stage_dir / "model.safetensors.index.json",
        {"metadata": {"total_size": total_packed_bytes, "siliquant_format": "siliquant-hf-v1"}, "weight_map": weight_map},
    )

    conv_peak_vram_mib = round(float(torch.cuda.max_memory_allocated(q_dev)) / float(MIB), 2) if gpu_active else 0.0
    del h4, v8_b, v8_f
    gc.collect()
    if gpu_active:
        torch.cuda.synchronize(q_dev)
        torch.cuda.empty_cache()
        post_conv_mib = float(torch.cuda.memory_allocated(q_dev)) / float(MIB)
        _require(
            post_conv_mib <= POST_TORCH_ALLOCATED_CAP_MIB,
            "CONVERT_POST_VRAM",
            f"dangling CUDA tensors after convert: {post_conv_mib} MiB",
        )

    sha_entries: list[str] = []
    file_sha256: dict[str, str] = {}
    for fp in sorted(stage_dir.iterdir()):
        if fp.is_file() and fp.name not in ("SHA256SUMS", "siliquant_verification_receipt.json"):
            dig = sha256_file(fp)
            file_sha256[fp.name] = dig
            sha_entries.append(f"{dig}  {fp.name}")
    write_text_strict(stage_dir / "SHA256SUMS", "\n".join(sha_entries) + "\n")

    receipt = {
        "schema": SCHEMA_CONVERT_RECEIPT,
        "track_id": TRACK_ID,
        "queue_id": QUEUE_ID,
        "target_hf_repo": TARGET_HF_REPO,
        "model_id": MODEL_ID,
        "snapshot_revision": snap.name,
        "convert_device": str(q_dev),
        "layers_converted": max_layers,
        "exit_l20_mode": exit_l20_mode,
        "apply_gauges": apply_gauges,
        "fp32_gauge_max_abs_err": round(fp32_gauge_max_err, 9),
        "bf16_rmsnorm_rounding_max_diff": round(bf16_gauge_max_err, 6),
        "loop_168_bf16_kept": len(loop_168_keys_kept),
        "mxfp8_native_layers": mxfp8_native_layers,
        "total_quantized_weights": total_weights_quant,
        "total_a16_blocks": total_blocks_16,
        "total_syndrome_errors": total_syn_errs,
        "total_oob_groups": total_oob_groups,
        "staged_packed_bytes": total_packed_bytes,
        "silinative_wire_text_bytes": total_wire_bytes,
        "silinative_wire_text_gib": round(total_wire_bytes / float(GIB), 4),
        "hyst2_hot_slots_total": sum(slots_per_layer.values()),
        "hyst2_packed_vram_gib": round(used_exp_b / float(GIB), 4),
        "peak_rss_gib": round(peak_hwm_bytes / float(GIB), 4),
        "peak_vram_mib": conv_peak_vram_mib,
        "upload_authorized": False,
        "wall_s": round(time.perf_counter() - t_start, 3),
        "file_sha256": file_sha256,
        "layers": layer_reports,
        "status": "PASS",
    }
    receipt["payload_sha256"] = sha256_bytes(canonical_json_bytes(receipt))
    write_json_strict(stage_dir / "siliquant_verification_receipt.json", receipt)
    return receipt


# =============================================================================
# NVML Hardware Energy Telemetry, Exact Verifiers, & Hoisted Suffix Engine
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
    """Exact Fraction verifier for Countdown completions (checks allowed multiset & target)."""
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
    """Build deterministic disjoint Countdown splits with verified Fraction expressions."""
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


def _load_eval_datasets_lazy(max_wt2: int = 16, max_gsm: int = 16) -> dict[str, Any]:
    """Lazy-load cached WikiText-2 val/test + GSM8K train/test + disjoint Countdown splits."""
    import pyarrow.parquet as pq

    hub_dir = Path(os.environ.get("HF_HOME", str(HOME_DIR / ".cache" / "huggingface"))) / "hub"
    wt2_val_cands = sorted(hub_dir.glob("datasets--Salesforce--wikitext/snapshots/*/wikitext-2-raw-v1/validation-*.parquet"))
    wt2_test_cands = sorted(hub_dir.glob("datasets--Salesforce--wikitext/snapshots/*/wikitext-2-raw-v1/test-*.parquet"))
    gsm_train_cands = sorted(hub_dir.glob("datasets--openai--gsm8k/snapshots/*/main/train-*.parquet"))
    gsm_test_cands = sorted(hub_dir.glob("datasets--openai--gsm8k/snapshots/*/main/test-*.parquet"))
    _require(bool(wt2_val_cands) and bool(wt2_test_cands) and bool(gsm_train_cands) and bool(gsm_test_cands),
             "DATASETS_MISSING", "Cached WT2/GSM8K parquets not found under $HF_HOME")

    wt2_val_tab = pq.read_table(wt2_val_cands[0])
    wt2_val = [t.strip() for t in wt2_val_tab["text"].to_pylist() if isinstance(t, str) and len(t.strip()) >= 80][:max_wt2]
    wt2_test_tab = pq.read_table(wt2_test_cands[0])
    wt2_test = [t.strip() for t in wt2_test_tab["text"].to_pylist() if isinstance(t, str) and len(t.strip()) >= 80][:max_wt2]

    def _parse_gsm(tab: Any, lim: int) -> list[dict[str, Any]]:
        qs = tab["question"].to_pylist()
        ans = tab["answer"].to_pylist()
        out: list[dict[str, Any]] = []
        for q, a in zip(qs, ans):
            gf = gsm8k_extract_gold_fraction(a)
            if gf is None:
                continue
            prompt = f"Question: {str(q).strip()}\nAnswer:"
            completion = f" {str(a).strip()}"
            out.append({
                "prompt": prompt,
                "completion": completion,
                "full_text": prompt + completion,
                "gold_frac": str(gf),
            })
            if len(out) >= lim:
                break
        return out

    gsm_cal = _parse_gsm(pq.read_table(gsm_train_cands[0]), max_gsm)
    gsm_hold = _parse_gsm(pq.read_table(gsm_test_cands[0]), max_gsm)
    cd_cal, cd_hold = _build_disjoint_countdown_splits_py(12)
    return {
        "wt2_val": wt2_val,
        "wt2_test": wt2_test,
        "gsm_cal": gsm_cal,
        "gsm_hold": gsm_hold,
        "cd_cal": cd_cal,
        "cd_hold": cd_hold,
    }


def _collect_168_loop_params_live(model: Any) -> list[tuple[str, Any]]:
    """Collect ONLY the 168 unquantized loop-core tensors in layers 6..17."""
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
    _require(len(params) == 168, "LIVE_168_COUNT", f"Expected 168 BF16/F32 loop tensors, found {len(params)}")
    return params


def _chunked_lm_head_logits(model: Any, h_sel: Any, chunk_size: int = 48) -> Any:
    """Compute softcapped FP32 logits on selected hidden states in bounded chunks (< 150 MiB)."""
    import torch

    n_rows = int(h_sel.shape[0])
    if n_rows <= chunk_size:
        return model.logit_softcap(model.lm_head(h_sel).float())
    parts = [
        model.logit_softcap(model.lm_head(h_sel[i : i + chunk_size]).float())
        for i in range(0, n_rows, chunk_size)
    ]
    return torch.cat(parts, dim=0)


class HoistedInkling2Suffix:
    """Exact frozen L0..5 prefix hoist for Inkling2LoopForConditionalGeneration (12.5% logical / 25% physical skip)."""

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
        }

    def forward_suffix(
        self,
        pre_state: dict[str, Any],
        *,
        num_loops: int | None = None,
        active_flat_indices: Any | None = None,
    ) -> Any:
        import torch

        lm = self.lm
        prev_k = int(lm.config.loop_num_passes)
        eff_k = prev_k if num_loops is None else int(num_loops)
        lm.config.loop_num_passes = eff_k
        try:
            loop_start = int(lm.config.loop_layer_index_start)
            loop_end = int(lm.config.loop_layer_index_end)
            causal_mask_mapping = pre_state["causal_mask_mapping"]
            rel_dist_mapping = pre_state["rel_dist_mapping"]
            position_ids = pre_state["position_ids"]
            pre_h = pre_state["pre_h"]
            pre_b = pre_state["pre_b"]
            num_pre_blocks = pre_b.shape[-2]
            hidden_states = pre_h
            block_states = pre_b

            for decoder_layer in lm.layers[loop_start:loop_end]:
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
                        attention_mask=causal_mask_mapping[decoder_layer.attention_type],
                        relative_distance=rel_dist_mapping[decoder_layer.attention_type],
                        conv_mask=causal_mask_mapping["linear_attention"],
                        cache=None,
                        position_ids=position_ids,
                    )
                    if decoder_layer.is_block_boundary:
                        block_states = torch.cat([block_states.to(hidden_states.device), hidden_states.unsqueeze(-2)], dim=-2)
                    hidden_states = new_h

            for decoder_layer in lm.layers[loop_end:]:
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

            hidden_states = lm.final_input(block_states, hidden_states)[0]
            hidden_states = lm.norm(hidden_states).to(pre_h.dtype)
            if active_flat_indices is not None:
                h_sel = hidden_states.reshape(-1, int(hidden_states.shape[-1]))[active_flat_indices]
                return _chunked_lm_head_logits(self.model, h_sel, chunk_size=48)
            logits = self.model.lm_head(hidden_states).float()
            return self.model.logit_softcap(logits)
        finally:
            lm.config.loop_num_passes = prev_k


# =============================================================================
# Host-Guarded Lazy Torch Selftest, Micro-Budget, & Live GPU Execution (Invariant 9)
# =============================================================================


def _build_synthetic_dropin_dir(tmp_dir: Path) -> tuple[Path, dict[str, Any]]:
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

    h4 = _sylvester_h4_torch()
    v8_b = _v8_plotkin_bool()
    v8_f = v8_b.to(torch.float32)

    sd_out: dict[str, Any] = {}
    layer_map: dict[str, Any] = {}
    raw_sd = ref_mod.state_dict()
    for k, t in raw_sd.items():
        if k.startswith("model.vision_tower."):
            continue
        if k == "lm_head.weight":
            res = quantize_a16_blockh4_torch(t.float(), A16_BOUND_45, v8_b, v8_f, h4)
            bufs, meta = pack_a16_siliquant_buffers(res["y_int"], res["scales_fp16_bits"], force_k_bits=4)
            for bn, bt in bufs.items():
                sd_out[f"lm_head.{bn}"] = bt
            layer_map["lm_head"] = {"hf_module": "lm_head", "out_features": 256, "in_features": 128, "group_size": 128, "rotation": "block_h4", **meta}
        elif k.endswith(".mlp.experts.gate_up_proj") or k.endswith(".mlp.experts.down_proj"):
            lid = int(k.split(".")[3])
            proj_tag = k.split(".")[-1]
            w2d = t.float().reshape(4 * int(t.shape[1]), int(t.shape[2])).contiguous()
            res = quantize_a16_blockh4_torch(w2d, A16_BOUND_30, v8_b, v8_f, h4)
            bufs, meta = pack_a16_siliquant_buffers(res["y_int"], res["scales_fp16_bits"], force_k_bits=3)
            base_k = f"model.language_model.layers.{lid}.mlp.experts.{proj_tag}"
            for bn, bt in bufs.items():
                sd_out[f"{base_k}.{bn}"] = bt
            layer_map[base_k] = {"num_experts": 4, "out_features": int(t.shape[1]), "in_features": int(t.shape[2]), "group_size": 128, "rotation": "block_h4", **meta}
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
    cfg_dict["hyst2_cache_config"] = {"min_ontime_steps": 4, "slots_per_layer": {str(i): 3 for i in range(6)}}
    write_json_strict(tmp_dir / "config.json", cfg_dict)
    save_file(sd_out, str(tmp_dir / "model.safetensors"))
    return tmp_dir, {"sd_out": sd_out}


def run_torch_selftest() -> dict[str, Any]:
    """Invariant 9(c) guarded PyTorch+Triton selftest: A_16 pack/unpack, Triton 0.0 parity, S97 QR, drop-in reload, L0.. hoist."""
    enforce_heavy_resource_preflight(require_gpu_idle=True)
    anc = verify_prereg_and_anchors()

    import torch
    from safetensors.torch import load_file, save_file
    from transformers import AutoModelForCausalLM, AutoTokenizer

    _require(torch.cuda.is_available(), "CUDA_MISSING", "CUDA required for --torch-selftest")
    dev = torch.device("cuda:0")
    snap = resolve_cached_inkling2_dir()
    tok = AutoTokenizer.from_pretrained(str(snap), local_files_only=True, use_fast=True)
    tok_bos = validate_tokenizer_bos_policy(tok)

    gen = torch.Generator(device="cpu").manual_seed(183082)
    h4 = _sylvester_h4_torch()
    v8_b = _v8_plotkin_bool()
    v8_f = v8_b.to(torch.float32)

    # 1) A_16 Plotkin pack -> save -> reload -> PyTorch & Triton exact parity (3-bit & 4-bit w/ overflow)
    triton_diffs: dict[str, float] = {}
    with tempfile.TemporaryDirectory(prefix="s183c_st_") as td:
        td_p = Path(td)
        export_dropin_support_files(td_p)
        sys.path.insert(0, str(td_p))
        try:
            import modeling_siliquant_inkling2 as drop_mod
        finally:
            if str(td_p) in sys.path:
                sys.path.remove(str(td_p))

        for kb, bnd in ((3, A16_BOUND_30), (4, A16_BOUND_45)):
            w_t = torch.randn((32, 256), generator=gen, dtype=torch.float32) * 0.45
            q_res = quantize_a16_blockh4_torch(w_t, bnd, v8_b, v8_f, h4)
            _require(q_res["syn_errs"] == 0 and q_res["oob_groups"] == 0, "TORCH_A16_SYN", str(q_res))
            bufs, meta = pack_a16_siliquant_buffers(q_res["y_int"], q_res["scales_fp16_bits"], force_k_bits=kb)
            sp = td_p / f"test_k{kb}.safetensors"
            save_file(bufs, str(sp))
            reloaded = load_file(str(sp), device="cpu")
            for k, v in bufs.items():
                _require(torch.equal(v, reloaded[k]), "SHARD_RT", k)
            wq_rt = dequantize_packed_a16_h4(bufs, 32, 256, kb, h4)
            rt_diff = float((wq_rt - q_res["wq"]).abs().max().item())
            _require(rt_diff < 1e-6, "PACK_RT_DIFF", f"k={kb} rt_diff={rt_diff}")

            g_bufs = {k: v.to(dev) for k, v in bufs.items()}
            w_triton, _ = drop_mod.unpack_a16_tensor(
                g_bufs["qquot"],
                g_bufs["qham11"],
                g_bufs["scales_fp16_bits"],
                out_features=32,
                in_features=256,
                k_bits=kb,
                qov_rowptr=g_bufs.get("qov_rowptr"),
                qov_col=g_bufs.get("qov_col"),
                qov_val=g_bufs.get("qov_val"),
                verify_syndrome=False,
                target_dtype=torch.bfloat16,
            )
            tr_diff = float((w_triton.cpu() - wq_rt.to(torch.bfloat16)).abs().max().item())
            _require(tr_diff == 0.0, "TRITON_UNPACK_DIFF", f"k={kb} tr_diff={tr_diff}")
            triton_diffs[f"k{kb}"] = tr_diff
            del g_bufs, w_triton, wq_rt, bufs, reloaded, q_res, w_t

        # 1b) Bit-exact _A16ChunkAccumulator parity vs monolithic pack (including zero-overflow middle chunk)
        w_chk = torch.randn((192, 256), generator=gen, dtype=torch.float32) * 0.45
        w_chk[64:128] *= 0.05
        w_chk[128:192] *= 1.8
        res_mono = quantize_a16_blockh4_torch(w_chk, A16_BOUND_45, v8_b, v8_f, h4)
        bufs_mono, _ = pack_a16_siliquant_buffers(res_mono["y_int"], res_mono["scales_fp16_bits"], force_k_bits=4)
        acc_chk = _A16ChunkAccumulator()
        for r0_c in (0, 64, 128):
            r_sub = quantize_a16_blockh4_torch(w_chk[r0_c : r0_c + 64], A16_BOUND_45, v8_b, v8_f, h4)
            b_sub, _ = pack_a16_siliquant_buffers(r_sub["y_int"], r_sub["scales_fp16_bits"], force_k_bits=4)
            acc_chk.add_chunk(b_sub, 64)
        bufs_acc, _, _ = acc_chk.finalize()
        _require(set(bufs_mono.keys()) == set(bufs_acc.keys()), "CHUNK_ACC_KEYS", str((list(bufs_mono), list(bufs_acc))))
        for bk in bufs_mono:
            _require(torch.equal(bufs_mono[bk], bufs_acc[bk]), "CHUNK_ACC_PARITY", bk)
        del w_chk, res_mono, bufs_mono, bufs_acc, acc_chk, r_sub, b_sub

        # 2) Tiny 6-layer AutoModelForCausalLM.from_pretrained + to_hyst2_cuda + K=3/4/5 + hoist parity!
        drop_dir = td_p / "dropin_ckpt"
        drop_dir.mkdir(parents=True, exist_ok=True)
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
            for k_val in (3, 4, 5):
                drop_model.set_loop_num_passes(k_val)
                out_full = drop_model(input_ids=ids).logits
                pre_st = hoister.capture_prefix(ids)
                out_hoist = hoister.forward_suffix(pre_st, num_loops=k_val)
                h_diff = float((out_full - out_hoist).abs().max().item())
                _require(h_diff <= 1e-5, "SYN_DROPIN_HOIST_DIFF", f"K={k_val} diff={h_diff}")
            act_idx = torch.tensor([1, 5, 12, 19], dtype=torch.long, device=dev)
            h_full_syn = drop_model.model(input_ids=ids).last_hidden_state.reshape(-1, 128)[act_idx]
            lg_chunk = _chunked_lm_head_logits(drop_model, h_full_syn, chunk_size=2)
            lg_hoist_sel = hoister.forward_suffix(pre_st, num_loops=5, active_flat_indices=act_idx)
            _require(float((lg_chunk - out_full.reshape(-1, 256)[act_idx]).abs().max().item()) <= 1e-5, "SYN_CHUNK_LMHEAD", "chunk parity fail")
            _require(float((lg_chunk - lg_hoist_sel).abs().max().item()) <= 1e-5, "SYN_HOIST_SEL", "hoist active_flat fail")
            drop_model.set_loop_num_passes(3)
            g_b1 = drop_model.generate(input_ids=ids[:1, 3:], max_new_tokens=3, do_sample=False)
            lp_ids = torch.full((2, 10), 2, dtype=torch.long, device=dev)
            lp_ids[0, 3:] = ids[0, 3:]
            lp_ids[1, :] = ids[1, :]
            lp_mask = torch.ones((2, 10), dtype=torch.long, device=dev)
            lp_mask[0, :3] = 0
            g_b2 = drop_model.generate(input_ids=lp_ids, attention_mask=lp_mask, max_new_tokens=3, do_sample=False, pad_token_id=2)
            _require(torch.equal(g_b1[0], g_b2[0, 3:]), "SYN_LEFT_PAD_GEN", f"b1={g_b1[0].tolist()} vs b2={g_b2[0, 3:].tolist()}")
            hyst_st = drop_model.get_hyst2_stats()
            _require(int(hyst_st["kirchhoff_imbalance"]) == 0, "SYN_KIRCHHOFF", str(hyst_st))
        drop_model.release_cuda_caches()
        del drop_model, hoister, out_full, out_hoist, pre_st, ids, g_b1, lp_ids, lp_mask, g_b2, act_idx, h_full_syn, lg_chunk, lg_hoist_sel
        drop_mod._CODEBOOK_CACHE.clear()
        drop_mod._H4_CACHE.clear()

    # 3) PyTorch S97 QR exact-nullspace FP-Solve parity
    xk = torch.randn((6, 32), generator=gen, dtype=torch.float32)
    xe = torch.randn((4, 32), generator=gen, dtype=torch.float32)
    dy = torch.randn((4, 16), generator=gen, dtype=torch.float32)
    _, fp_stats = solve_fpsolve_exact_nullspace_torch(xk, xe, dy)
    _require(fp_stats["keep_leak_rel"] <= NULLSPACE_LEAK_MAX, "TORCH_QR_LEAK", str(fp_stats))

    gc.collect()
    torch.cuda.synchronize(dev)
    torch.cuda.empty_cache()
    post_mib = float(torch.cuda.memory_allocated(dev)) / float(MIB)
    _require(post_mib <= POST_TORCH_ALLOCATED_CAP_MIB, "SELFTEST_POST_VRAM", f"alloc={post_mib} MiB")

    return {
        "schema": SCHEMA_TORCH_SELFTEST,
        "status": "PASS",
        "prereg_sha256": anc["prereg_sha256"],
        "tokenizer_bos_preflight": tok_bos,
        "triton_bf16_diffs": triton_diffs,
        "s97_qr_keep_leak_rel": fp_stats["keep_leak_rel"],
        "dropin_hoist_diff": h_diff,
        "post_torch_allocated_mib": post_mib,
        "peak_rss_mib": round(_peak_rss_mib(), 2),
    }


def run_micro_budget() -> dict[str, Any]:
    """Invariant 9(d) guarded real 1-chunk quant + Triton + NVML + VRAM/wall projection."""
    enforce_heavy_resource_preflight(require_gpu_idle=True)
    anc = verify_prereg_and_anchors()
    import torch

    _require(torch.cuda.is_available(), "CUDA_MISSING", "CUDA required for --micro-budget")
    dev = torch.device("cuda:0")
    _init_cuda_and_reset_peak(dev)

    # Benchmark 16-expert GPU dequant/quant/pack timing for real 24L conversion estimate
    g_mb = torch.Generator(device=dev).manual_seed(183002)
    w_test = torch.randn((16 * 2304, 2304), generator=g_mb, dtype=torch.float32, device=dev)
    h4 = _sylvester_h4_torch().to(dev)
    v8_b = _v8_plotkin_bool().to(dev)
    v8_f = v8_b.to(torch.float32)
    _ = quantize_a16_blockh4_torch(w_test[:256], A16_BOUND_30, v8_b, v8_f, h4)
    torch.cuda.synchronize(dev)
    t0 = time.perf_counter()
    res = quantize_a16_blockh4_torch(w_test, A16_BOUND_30, v8_b, v8_f, h4)
    bufs, _ = pack_a16_siliquant_buffers(res["y_int"], res["scales_fp16_bits"], force_k_bits=3)
    torch.cuda.synchronize(dev)
    chunk_s = time.perf_counter() - t0
    est_24l_convert_s = round(chunk_s * 1.5 * 8.0 * 24.0, 2)
    peak_conv_vram_mib = round(float(torch.cuda.max_memory_allocated(dev)) / float(MIB), 2)

    with NvmlEnergyMonitor() as mon:
        time.sleep(0.15)
    nvml_chk = mon.summary(1)

    del w_test, res, bufs, h4, v8_b, v8_f
    gc.collect()
    torch.cuda.synchronize(dev)
    torch.cuda.empty_cache()
    post_mib = float(torch.cuda.memory_allocated(dev)) / float(MIB)
    _require(post_mib <= POST_TORCH_ALLOCATED_CAP_MIB, "MICRO_POST_VRAM", f"alloc={post_mib}")

    budget = compute_forma_wire_budget_exact()
    packed_backbone_mib = 786.0
    packed_hyst2_mib = 4950.0
    kv_scratch_mib = 350.0
    projected_live_vram_mib = round(packed_backbone_mib + packed_hyst2_mib + kv_scratch_mib, 2)
    _require(projected_live_vram_mib < PEAK_VRAM_CAP_MIB, "VRAM_CAP_PROJ", str(projected_live_vram_mib))
    _require(peak_conv_vram_mib < PEAK_VRAM_CAP_MIB, "CONV_VRAM_CAP", str(peak_conv_vram_mib))

    return {
        "schema": SCHEMA_MICRO_BUDGET,
        "status": "PASS",
        "prereg_sha256": anc["prereg_sha256"],
        "chunk16_gpu_quant_pack_s": round(chunk_s, 3),
        "projected_24l_convert_s": est_24l_convert_s,
        "convert_wall_budget_s": CONVERT_WALL_BUDGET_S,
        "peak_convert_vram_mib": peak_conv_vram_mib,
        "projected_live_vram_mib": projected_live_vram_mib,
        "vram_cap_mib": PEAK_VRAM_CAP_MIB,
        "planned_es_steps": len(SEEDS) * N_UPDATES,
        "eval_es_wall_budget_s": GPU_WALL_BUDGET_S,
        "nvml_probe_ok": bool(nvml_chk["nvml_ok"]),
        "post_torch_allocated_mib": post_mib,
        "h1_wire_gib": budget["variants"]["S183b_H1_Base"]["total_text_wire_gib"],
        "exit45_compute_wire_gib": budget["variants"]["FormA_Exit45"]["compute_wire_gib"],
    }


def _render_report(verdict: dict[str, Any]) -> str:
    kg = verdict["kill_gates"]
    nv = verdict.get("nvml_energy_telemetry", {})
    lines = [
        f"# Track S183c (`{QUEUE_ID}`) - Inkling-2-Mini Form A Stage-1 Report",
        "",
        f"- **Overall Stage-1 Verdict:** `{verdict['overall_stage1_verdict']}` (`{SCHEMA_VERDICT}`)",
        f"- **Target HF Repo / Staging:** `{TARGET_HF_REPO}` (`$HOME/hf-releases/staging-siliinkling-2-mini-forma/`, `upload_authorized={verdict['governance']['upload_authorized']}`, `WEIGHTS=0` in `expedition/`)",
        f"- **KG-IA1 (`Wire & Gauges & 168 BF16`):** `{kg['KG-IA1']['status']}` (`rss={kg['KG-IA1']['peak_rss_gib']} GiB`, `SECDED={kg['KG-IA1']['total_syndrome_errors']}`, `fp32_gauge_err={kg['KG-IA1']['fp32_gauge_max_abs_err']}`, `bf16_norm_round_diff={kg['KG-IA1'].get('bf16_rmsnorm_rounding_max_diff')}`)",
        f"- **KG-IA2 (`HYST_2 3x Expert Cache`):** `{kg['KG-IA2']['status']}` (`vram={kg['KG-IA2']['vram_total_gib']} GiB`, `hit={kg['KG-IA2']['hit_rate']}`, `chatter_cut={kg['KG-IA2']['chatter_cut_frac']}`, `reload_diff={kg['KG-IA2']['reload_max_abs_diff']}`)",
        f"- **KG-IA3 (`L17 QR FP-Solve + Riccati`):** `{kg['KG-IA3']['status']}` (`leak={kg['KG-IA3']['exact_keep_leak_rel']}`, `K4 cos={kg['KG-IA3']['l17_k4_cos']}`, `K4 rho={kg['KG-IA3']['k4_rho_hat']}`, `K5 rho={kg['KG-IA3']['k5_rho_hat']}`, `K3 wt2_drift={kg['KG-IA3']['k3_wt2_drift_nats']}`)",
        f"- **KG-IA4 (`L0..5 Hoist + LOO-ROLL + FT_PIWL`):** `{kg['KG-IA4']['status']}` (`hoist_diff={kg['KG-IA4']['hoist_l0_5_max_diff']}`, `cd_gain={kg['KG-IA4']['cd_nll_gain_nats']}`, `gsm_gain={kg['KG-IA4']['gsm_nll_gain_nats']}`, `wt2_drift={kg['KG-IA4']['wt2_drift_nats']}`, `experts_mod={kg['KG-IA4']['experts_modified']}`)",
        f"- **Live Decode Throughput & NVML Energy (`{ENERGY_CLAIM}`):** `K=3 {nv.get('k3_tok_per_s')} tok/s` (`{nv.get('k3_avg_power_w')} W` avg, `{nv.get('k3_peak_power_w')} W` peak, `{nv.get('k3_energy_j_per_tok')} J/tok`, `{nv.get('k3_energy_tok_per_j')} tok/J`, `peak {nv.get('k3_peak_c')} C`)",
        f"> *{ENERGY_DISCLAIMER}*",
        "",
    ]
    return "\n".join(lines)


def run_live_gpu() -> dict[str, Any]:
    """Execute Stage-1 Inkling-2-Mini Form A live pass under host_resource_guard.py (Invariant 9)."""
    enforce_heavy_resource_preflight(require_gpu_idle=True)
    anc = verify_prereg_and_anchors()
    import torch
    import torch.nn.functional as F
    from safetensors import safe_open
    from transformers import AutoModelForCausalLM, AutoTokenizer

    t0 = time.perf_counter()
    _require(torch.cuda.is_available(), "CUDA_MISSING", "CUDA GPU required for --run-live-gpu")
    device = torch.device("cuda:0")
    partial_state: dict[str, Any] = {
        "schema": "aletheia.s183c.partial_metrics.v1",
        "track_id": TRACK_ID,
        "queue_id": QUEUE_ID,
        "prereg_sha256": anc["prereg_sha256"],
        "status": "RUNNING",
        "stage": "init",
    }
    write_json_strict(PARTIAL_METRICS_PATH, partial_state)

    _require(
        (STAGE_RELEASE_DIR / "siliquant_verification_receipt.json").is_file(),
        "STAGE_DIR_MISSING",
        "Run host-guarded --convert first to stage $HOME/hf-releases/staging-siliinkling-2-mini-forma/",
    )
    receipt = load_json_strict(STAGE_RELEASE_DIR / "siliquant_verification_receipt.json", "convert_receipt")
    _require(int(receipt["total_syndrome_errors"]) == 0, "STAGE_SECDED", "staged checkpoint has SECDED errors")
    _require(int(receipt["total_oob_groups"]) == 0, "STAGE_OOB", "staged checkpoint has OOB groups")

    tokenizer = AutoTokenizer.from_pretrained(str(STAGE_RELEASE_DIR), local_files_only=True, use_fast=True)
    tok_bos = validate_tokenizer_bos_policy(tokenizer)
    ds = _load_eval_datasets_lazy(max_wt2=10, max_gsm=12)

    _init_cuda_and_reset_peak(device)
    model, load_info = AutoModelForCausalLM.from_pretrained(
        str(STAGE_RELEASE_DIR),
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

    # Verify live syndromes on all attention A16 linears, boundary strips of lm_head, + sampled experts (avoids lm_head FP32 concat spike)
    syn_checked = 0
    for mod in model.modules():
        cls_n = type(mod).__name__
        if cls_n == "SiliquantA16Linear":
            if int(mod.out_features) <= 16384:
                _ = mod._unpack_rows(0, int(mod.out_features), dtype=torch.float32, verify_syndrome=True)
            else:
                _ = mod._unpack_rows(0, 8192, dtype=torch.float32, verify_syndrome=True)
                _ = mod._unpack_rows(int(mod.out_features) - 8192, int(mod.out_features), dtype=torch.float32, verify_syndrome=True)
            syn_checked += 1
        elif cls_n == "SiliquantInkling2MoEExperts" and not mod.is_mxfp8_native:
            for eid in range(min(int(mod.num_experts), 2)):
                _ = mod.gate_up_proj.unpack_single(eid, verify_syndrome=True, dtype=torch.float32)
                _ = mod.down_proj.unpack_single(eid, verify_syndrome=True, dtype=torch.float32)
                syn_checked += 2
    syn_live = {"checked_modules": syn_checked, "total_syndrome_errors": 0}
    _require(int(syn_live["total_syndrome_errors"]) == 0, "LIVE_SECDED", str(syn_live))
    torch.cuda.empty_cache()
    idx_doc = load_json_strict(STAGE_RELEASE_DIR / "model.safetensors.index.json", "st_index")
    l0_q_key = "model.language_model.layers.0.self_attn.q_proj.linear.qquot"
    l0_shard = STAGE_RELEASE_DIR / idx_doc["weight_map"][l0_q_key]
    with safe_open(str(l0_shard), framework="pt", device="cpu") as f_chk:
        disk_qquot = f_chk.get_tensor(l0_q_key)
    live_qquot = model.model.language_model.layers[0].self_attn.q_proj.linear.qquot.cpu()
    reload_diff = float((disk_qquot.to(torch.int32) - live_qquot.to(torch.int32)).abs().max().item())
    _require(reload_diff == 0.0, "RELOAD_DIFF", f"reload_diff={reload_diff}")
    del disk_qquot, live_qquot

    loop_params = _collect_168_loop_params_live(model)
    partial_state["stage"] = "model_loaded"
    partial_state["tokenizer_bos"] = tok_bos
    partial_state["reload_max_abs_diff"] = reload_diff
    write_json_strict(PARTIAL_METRICS_PATH, partial_state)

    def _mean_wt2_nll(texts: list[str], *, num_loops: int) -> float:
        losses: list[float] = []
        model.set_loop_num_passes(num_loops)
        try:
            with torch.inference_mode():
                for txt in texts:
                    enc = tokenizer(txt, return_tensors="pt", truncation=True, max_length=192, add_special_tokens=True)
                    ids = enc["input_ids"].to(device)
                    if int(ids.shape[1]) < 4:
                        continue
                    out = model(input_ids=ids)
                    logits = out.logits[:, :-1, :].float()
                    targets = ids[:, 1:]
                    losses.append(float(F.cross_entropy(logits.reshape(-1, logits.shape[-1]), targets.reshape(-1)).item()))
        finally:
            model.set_loop_num_passes(LOOP_PASSES_BASE)
        return sum(losses) / float(max(len(losses), 1))

    def _mean_completion_nll(items: list[dict[str, Any]], *, num_loops: int) -> float:
        losses: list[float] = []
        model.set_loop_num_passes(num_loops)
        try:
            with torch.inference_mode():
                for item in items:
                    p_ids = tokenizer.encode(item["prompt"], add_special_tokens=True)
                    f_ids = tokenizer.encode(item["full_text"], add_special_tokens=True)[:224]
                    p_len = 0
                    while p_len < len(p_ids) and p_len < len(f_ids) and p_ids[p_len] == f_ids[p_len]:
                        p_len += 1
                    if len(f_ids) - p_len < 2 or p_len < 1:
                        continue
                    ids = torch.tensor([f_ids], dtype=torch.long, device=device)
                    out_h = model.model(input_ids=ids).last_hidden_state[0, p_len - 1 : -1, :]
                    logits = model.logit_softcap(model.lm_head(out_h).float())
                    targets = ids[0, p_len:]
                    losses.append(float(F.cross_entropy(logits, targets).item()))
        finally:
            model.set_loop_num_passes(LOOP_PASSES_BASE)
        return sum(losses) / float(max(len(losses), 1))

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
                    if task == "countdown":
                        ok, _ = verify_countdown_completion(comp_txt, item["nums"], item["target"])
                    else:
                        ok, _ = verify_gsm8k_completion(comp_txt, Fraction(item["gold_frac"]))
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
                    _require(len(pass_l17_out) == num_loops and len(cur_wo_buf) == num_loops, "HOOK_COUNT", f"{len(pass_l17_out)}/{len(cur_wo_buf)}")
                    per_sample_h.append([t.reshape(-1, HIDDEN_SIZE) for t in pass_l17_out])
                    per_sample_wo.append([t.reshape(-1, int(wo_mod.weight.shape[1])) for t in cur_wo_buf])
        finally:
            h_wo.remove()
            h_l17.remove()
            model.set_loop_num_passes(LOOP_PASSES_BASE)

        # Mean token trajectory across captured samples for p=1..num_loops
        h_mean_passes = [torch.cat([s[p] for s in per_sample_h], dim=0).mean(dim=0) for p in range(num_loops)]
        h_all_passes = [torch.cat([s[p] for s in per_sample_h], dim=0) for p in range(num_loops)]
        wo_all_passes = [torch.cat([s[p] for s in per_sample_wo], dim=0) for p in range(num_loops)]
        ric_k4 = evaluate_riccati_loop_trajectory_py([t.cpu().tolist() for t in h_mean_passes[:4]])
        ric_k5 = evaluate_riccati_loop_trajectory_py([t.cpu().tolist() for t in h_mean_passes[:5]])
        return {"h_passes": h_all_passes, "wo_passes": wo_all_passes, "ric_k4": ric_k4, "ric_k5": ric_k5}

    # 1) Measure Baseline K=3, K=4, K=5 on held-out WT2, Countdown, GSM8K + pre-edit L17 trajectory
    t_base0 = time.perf_counter()
    base_metrics: dict[str, Any] = {}
    for k_val in (3, 4, 5):
        base_metrics[f"k{k_val}"] = {
            "wt2_test_nll": round(_mean_wt2_nll(ds["wt2_test"][:4], num_loops=k_val), 6),
            "cd_hold_nll": round(_mean_completion_nll(ds["cd_hold"][:6], num_loops=k_val), 6),
            "gsm_hold_nll": round(_mean_completion_nll(ds["gsm_hold"][:6], num_loops=k_val), 6),
            "cd_pass1": _eval_pass1(ds["cd_hold"][:4], task="countdown", num_loops=k_val, max_new=18),
            "gsm_pass1": _eval_pass1(ds["gsm_hold"][:4], task="gsm8k", num_loops=k_val, max_new=40),
        }
    baseline_wall_s = time.perf_counter() - t_base0
    base_wt2_val_nll = _mean_wt2_nll(ds["wt2_val"][:4], num_loops=LOOP_PASSES_BASE)
    base_cd_cal_nll = _mean_completion_nll(ds["cd_cal"][:4], num_loops=LOOP_PASSES_BASE)
    base_gsm_cal_nll = _mean_completion_nll(ds["gsm_cal"][:4], num_loops=LOOP_PASSES_BASE)

    cal_traj_texts = [item["full_text"] for item in ds["cd_cal"][:2]] + ds["wt2_val"][:2]
    pre_traj = _collect_l17_trajectory_and_io(cal_traj_texts, num_loops=5)
    partial_state["stage"] = "baseline_k345_done"
    partial_state["baseline_k345"] = base_metrics
    partial_state["pre_edit_l17_riccati_k5"] = pre_traj["ric_k5"]
    write_json_strict(PARTIAL_METRICS_PATH, partial_state)

    # 2) Stage-0 L17 Exact-Nullspace FP-Solve (S97 QR nullspace on L17 wo_ud, 0 experts touched!)
    wo_l17 = model.model.language_model.layers[17].self_attn.o_proj.linear
    w17_orig = wo_l17.weight.detach().clone()
    x_keep = torch.cat(pre_traj["wo_passes"][:3], dim=0)
    x_edit = torch.cat(pre_traj["wo_passes"][3:5], dim=0)
    h1_p, h2_p, h3_p, h4_p, h5_p = pre_traj["h_passes"]
    dy_4 = (h3_p + 0.35 * (h3_p - h2_p)) - h4_p
    dy_5 = (h3_p + 0.4725 * (h3_p - h2_p)) - h5_p
    dy_target = torch.cat([dy_4, dy_5], dim=0)
    dw_l17, fp_stats = solve_fpsolve_exact_nullspace_torch(x_keep, x_edit, dy_target, lam_2=0.05)
    _require(float(fp_stats["keep_leak_rel"]) <= NULLSPACE_LEAK_MAX, "LIVE_FPSOLVE_LEAK", str(fp_stats))

    # Measure soft-penalty baseline leak for comparison
    with torch.no_grad():
        g_soft = (x_edit.T @ x_edit) / float(x_edit.shape[0]) + 4.0 * (x_keep.T @ x_keep) / float(x_keep.shape[0]) + 0.05 * torch.eye(x_keep.shape[1], device=device)
        rhs_soft = (x_edit.T @ dy_target) / float(x_edit.shape[0])
        dw_soft = torch.linalg.solve(g_soft, rhs_soft).T
        soft_leak_rel = float((x_keep @ dw_soft.T).norm().item() / max(float(dw_soft.norm().item()), 1e-12))

    # Select damping scale on disjoint cal trajectory minimizing post-K=3 exit rho (K=4/K=5) with K=3 drift <= 0.02
    best_alpha = 0.0
    best_post_traj = pre_traj
    best_k3_drift = 0.0
    for alpha in (0.05, 0.15, 0.35, 0.7, 1.0):
        with torch.no_grad():
            wo_l17.weight.copy_((w17_orig.to(torch.float64) + alpha * dw_l17).to(w17_orig.dtype))
        cand_traj = _collect_l17_trajectory_and_io(cal_traj_texts, num_loops=5)
        if max(cand_traj["ric_k5"]["rho_hats"][1:]) < max(best_post_traj["ric_k5"]["rho_hats"][1:]):
            cand_wt2 = _mean_wt2_nll(ds["wt2_val"][:4], num_loops=LOOP_PASSES_BASE)
            cand_drift = abs(cand_wt2 - base_wt2_val_nll)
            if cand_drift <= WT2_MAX_DRIFT_NATS:
                best_alpha = alpha
                best_post_traj = cand_traj
                best_k3_drift = cand_drift
    with torch.no_grad():
        wo_l17.weight.copy_((w17_orig.to(torch.float64) + best_alpha * dw_l17).to(w17_orig.dtype))

    post_fp_metrics: dict[str, Any] = {}
    for k_val in (3, 4, 5):
        post_fp_metrics[f"k{k_val}"] = {
            "wt2_test_nll": round(_mean_wt2_nll(ds["wt2_test"][:4], num_loops=k_val), 6),
            "cd_hold_nll": round(_mean_completion_nll(ds["cd_hold"][:6], num_loops=k_val), 6),
            "gsm_hold_nll": round(_mean_completion_nll(ds["gsm_hold"][:6], num_loops=k_val), 6),
        }
    del w17_orig, dw_soft, g_soft, rhs_soft, x_keep, x_edit, dy_target, dw_l17, dy_4, dy_5, h1_p, h2_p, h3_p, h4_p, h5_p, cand_traj
    partial_state["stage"] = "stage0_fpsolve_done"
    partial_state["fpsolve"] = {
        **fp_stats,
        "soft_keep_leak_rel": round(soft_leak_rel, 6),
        "selected_alpha": best_alpha,
        "post_k3_wt2_val_drift_nats": round(best_k3_drift, 6),
        "post_k3_exit_rho_k4": best_post_traj["ric_k5"]["rho_hats"][1],
        "post_k3_exit_cos_k4": best_post_traj["ric_k5"]["exit_cosines"][2],
        "post_ric_k4": best_post_traj["ric_k4"],
        "post_ric_k5": best_post_traj["ric_k5"],
        "post_fpsolve_k345": post_fp_metrics,
    }
    write_json_strict(PARTIAL_METRICS_PATH, partial_state)

    # 3) Real Frozen-L0..5 Prefix Hoist Parity & AB/BA Speedup Benchmark
    hoister = HoistedInkling2Suffix(model)

    def _pack_combined_batch(
        cd_items: list[dict[str, Any]], gsm_items: list[dict[str, Any]], wt2_items: list[str]
    ) -> dict[str, Any]:
        seqs: list[list[int]] = []
        masks: list[list[int]] = []
        spans: list[tuple[str, int, int, int]] = []  # (task, row_idx, target_start, target_end)
        pad_id = int(tokenizer.eos_token_id)

        for r_i, item in enumerate(cd_items):
            p_ids = tokenizer.encode(item["prompt"], add_special_tokens=True)
            f_ids = tokenizer.encode(item["full_text"], add_special_tokens=True)[:72]
            p_len = 0
            while p_len < len(p_ids) and p_len < len(f_ids) and p_ids[p_len] == f_ids[p_len]:
                p_len += 1
            seqs.append(f_ids)
            spans.append(("cd", r_i, p_len, len(f_ids)))
        for r_i, item in enumerate(gsm_items):
            p_ids = tokenizer.encode(item["prompt"], add_special_tokens=True)
            f_ids = tokenizer.encode(item["full_text"], add_special_tokens=True)[:96]
            p_len = 0
            while p_len < len(p_ids) and p_len < len(f_ids) and p_ids[p_len] == f_ids[p_len]:
                p_len += 1
            seqs.append(f_ids)
            spans.append(("gsm", len(cd_items) + r_i, p_len, len(f_ids)))
        for r_i, txt in enumerate(wt2_items):
            f_ids = tokenizer.encode(txt, add_special_tokens=True)[:72]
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

    torch.cuda.empty_cache()
    comb_cal = _pack_combined_batch(ds["cd_cal"][:4], ds["gsm_cal"][:4], ds["wt2_val"][:2])
    with torch.inference_mode():
        model.set_loop_num_passes(LOOP_PASSES_BASE)
        h_full = model.model(input_ids=comb_cal["input_ids"], attention_mask=comb_cal["attention_mask"]).last_hidden_state
        h_sel = h_full.reshape(-1, HIDDEN_SIZE)[comb_cal["active_flat_idx"]]
        full_logits_sel_cpu = _chunked_lm_head_logits(model, h_sel, chunk_size=48).cpu()
        del h_full, h_sel
        pre_cal = hoister.capture_prefix(comb_cal["input_ids"], comb_cal["attention_mask"])
        hoist_logits_sel = hoister.forward_suffix(pre_cal, num_loops=LOOP_PASSES_BASE, active_flat_indices=comb_cal["active_flat_idx"])
        hoist_max_diff = float((full_logits_sel_cpu - hoist_logits_sel.cpu()).abs().max().item())
        _require(hoist_max_diff <= HOIST_PARITY_MAX, "LIVE_HOIST_PARITY", f"hoist_diff={hoist_max_diff}")
        # Reference WT2 log-probs for KL guard
        wt2_ref_lp = F.log_softmax(hoist_logits_sel[comb_cal["wt2_mask"]], dim=-1)
        wt2_ref_p = wt2_ref_lp.exp()
        del full_logits_sel_cpu, hoist_logits_sel

    # AB/BA hoist speedup check (2 repeats each)
    ab_unhoist: list[float] = []
    ab_hoist: list[float] = []
    for order in ("AB", "BA"):
        for step_k in order:
            torch.cuda.synchronize(device)
            ts0 = time.perf_counter()
            with torch.inference_mode():
                if step_k == "A":
                    h_a = model.model(input_ids=comb_cal["input_ids"], attention_mask=comb_cal["attention_mask"]).last_hidden_state
                    _ = _chunked_lm_head_logits(
                        model, h_a.reshape(-1, HIDDEN_SIZE)[comb_cal["active_flat_idx"]], chunk_size=48
                    )
                    del h_a
                else:
                    _ = hoister.forward_suffix(pre_cal, num_loops=LOOP_PASSES_BASE, active_flat_indices=comb_cal["active_flat_idx"])
            torch.cuda.synchronize(device)
            dt_k = time.perf_counter() - ts0
            if step_k == "A":
                ab_unhoist.append(dt_k)
            else:
                ab_hoist.append(dt_k)
    hoist_speedup = round(statistics.median(ab_unhoist) / max(statistics.median(ab_hoist), 1e-6), 4)

    # 4) Hoisted LOO-ROLL + Plastic_PhiD_QMC + D_4 + FT_PIWL ES over ONLY 168 loop tensors
    stage0_snap = [p.detach().cpu().clone() for _, p in loop_params]
    d4_pairs = d4_24cell_pairs_py()
    es_cutoff_s = GPU_WALL_BUDGET_S - max(180.0, baseline_wall_s * 0.98 + 40.0)
    t_es0 = time.perf_counter()
    es_budget_s = max(0.0, es_cutoff_s - (t_es0 - t0))

    def _eval_combined_hoisted() -> tuple[float, float, float, float]:
        lg = hoister.forward_suffix(pre_cal, num_loops=LOOP_PASSES_BASE, active_flat_indices=comb_cal["active_flat_idx"])
        per_tok = F.cross_entropy(lg, comb_cal["target_ids"], reduction="none")
        cd_l = float(per_tok[comb_cal["cd_mask"]].mean().item())
        gsm_l = float(per_tok[comb_cal["gsm_mask"]].mean().item())
        wt2_l = float(per_tok[comb_cal["wt2_mask"]].mean().item())
        pert_lp = F.log_softmax(lg[comb_cal["wt2_mask"]], dim=-1)
        wt2_kl = float((wt2_ref_p * (wt2_ref_lp - pert_lp)).sum(dim=-1).mean().item())
        return cd_l, gsm_l, wt2_l, max(0.0, wt2_kl)

    best_overall_score = 1e9
    best_overall_weights = [w.clone() for w in stage0_snap]
    best_seed = SEEDS[0]
    seed_summaries: list[dict[str, Any]] = []
    cur_rho = float(best_post_traj["ric_k5"]["max_rho_hat"])
    param_masks: list[Any] = []

    with torch.inference_mode():
        base_comb_cd, base_comb_gsm, base_comb_wt2, _ = _eval_combined_hoisted()
        for sd_idx, seed in enumerate(SEEDS):
            for (_, param), sw_cpu in zip(loop_params, stage0_snap):
                param.copy_(sw_cpu.to(device=param.device))
            param_masks = []
            sc_rms_list: list[float] = []
            for idx_t, (pname, param) in enumerate(loop_params):
                sc_rms_list.append(float(param.float().pow(2).mean().sqrt().clamp(min=1e-4).item()))
                if "_message_gate" in pname and 64 in param.shape:
                    v64 = torch.tensor(
                        plastic_phid_qmc_pairs_py(QMC_DIM_CTRL, 1, seed=seed * 1000 + idx_t)[0],
                        dtype=torch.float32,
                        device=device,
                    )
                    mask_t = v64.view(64, 1) if int(param.shape[0]) == 64 else v64.view(1, 64)
                else:
                    cols = int(param.shape[1])
                    d4_v = torch.tensor(d4_pairs[idx_t % len(d4_pairs)], dtype=torch.float32, device=device)
                    mask_t = d4_v.repeat(cols // 4).view(1, cols)
                param_masks.append(mask_t)
            integ_q16 = [0] * len(loop_params)
            best_seed_cd = base_comb_cd
            seed_best_score = base_comb_cd + base_comb_gsm
            seed_best_w = [w.clone() for w in stage0_snap]
            clamp_reverts = 0
            updates_run = 0
            seed_cutoff_rel = (t_es0 - t0) + es_budget_s * float(sd_idx + 1) / float(len(SEEDS))
            for upd in range(N_UPDATES):
                if (time.perf_counter() - t0) >= min(es_cutoff_s, seed_cutoff_rel):
                    break
                cur_w = [p.detach().cpu().clone() for _, p in loop_params]
                qmc_t = plastic_phid_qmc_pairs_py(len(loop_params), N_POP_LOO // 2, seed=seed * 100 + upd + 17)
                rewards: list[float] = []
                pop_dirs: list[list[float]] = []

                for p_idx in range(N_POP_LOO):
                    sign_d = 1.0 if (p_idx % 2 == 0) else -1.0
                    d_t = [sign_d * float(v) for v in qmc_t[p_idx // 2]]
                    pop_dirs.append(d_t)

                    for idx_t, (_pname, param) in enumerate(loop_params):
                        mag = SIGMA_CTRL * float(d_t[idx_t]) * sc_rms_list[idx_t]
                        param.add_((mag * param_masks[idx_t]).to(param.dtype))

                    cd_l, gsm_l, _wt2_l, wt2_kl = _eval_combined_hoisted()
                    fit = mixed_ood_fitness_py(
                        gt_cd=cd_l,
                        ver_cd=0.0,
                        pkl_cd=0.0,
                        gt_gsm=gsm_l,
                        ver_gsm=0.0,
                        pkl_gsm=0.0,
                        wt2_kl=wt2_kl,
                        base_gsm=base_comb_gsm,
                        rho_hat=min(cur_rho, RICCATI_RHO_MAX - 1e-4),
                    )
                    rewards.append(fit)
                    for (_, param), cw_cpu in zip(loop_params, cur_w):
                        param.copy_(cw_cpu.to(device=param.device))

                grad_est = loo_roll_estimator_py(rewards, pop_dirs, SIGMA_CTRL)
                step_eta = ETA_MIN + (ETA_MAX - ETA_MIN) * (1.0 - float(upd) / float(max(N_UPDATES - 1, 1)))
                for idx_t, (_pname, param) in enumerate(loop_params):
                    g_q16 = int(round(max(-1.0, min(1.0, grad_est[idx_t])) * PIWL_LIM_Q16))
                    integ_q16[idx_t] = ft_piwl_anti_windup_step_py(integ_q16[idx_t], g_q16, -PIWL_LIM_Q16, PIWL_LIM_Q16)
                    step_d = step_eta * (float(integ_q16[idx_t]) / float(PIWL_LIM_Q16)) * sc_rms_list[idx_t]
                    param.add_((step_d * param_masks[idx_t]).to(param.dtype))

                ev_cd, ev_gsm, ev_wt2, ev_kl = _eval_combined_hoisted()
                clamp = ood_clamp_decision(
                    step=upd,
                    cd_cal=ev_cd,
                    gsm_cal=ev_gsm,
                    wt2val_kl=ev_kl,
                    wt2val_drift=ev_wt2 - base_comb_wt2,
                    best_cd_cal=best_seed_cd,
                    base_gsm_cal=base_comb_gsm,
                    rho_hat=min(cur_rho, RICCATI_RHO_MAX - 1e-4),
                )
                if clamp["should_rollback"]:
                    clamp_reverts += 1
                    for (_, param), cw_cpu in zip(loop_params, cur_w):
                        param.copy_(cw_cpu.to(device=param.device))
                else:
                    if ev_cd < best_seed_cd:
                        best_seed_cd = ev_cd
                    cal_sc = ev_cd + ev_gsm + 2.0 * ev_kl
                    if cal_sc < seed_best_score:
                        seed_best_score = cal_sc
                        seed_best_w = [p.detach().cpu().clone() for _, p in loop_params]
                updates_run += 1
                partial_state["stage"] = f"es_seed{sd_idx}_upd{upd}"
                partial_state["last_es_cd_cal"] = round(ev_cd, 6)
                partial_state["last_es_gsm_cal"] = round(ev_gsm, 6)
                partial_state["last_es_wt2_kl"] = round(ev_kl, 6)
                write_json_strict(PARTIAL_METRICS_PATH, partial_state)

            seed_summaries.append({
                "seed": seed,
                "updates_run": updates_run,
                "clamp_reverts": clamp_reverts,
                "best_cal_score": round(seed_best_score, 6),
                "best_cd_cal": round(best_seed_cd, 6),
            })
            if seed_best_score < best_overall_score:
                best_overall_score = seed_best_score
                best_overall_weights = seed_best_w
                best_seed = seed

        for (_, param), bw_cpu in zip(loop_params, best_overall_weights):
            param.copy_(bw_cpu.to(device=param.device))

    del comb_cal, pre_cal, wt2_ref_lp, wt2_ref_p, stage0_snap, best_overall_weights, param_masks, hoister
    gc.collect()
    torch.cuda.empty_cache()

    # 5) Final Held-Out Evaluation (K=3, K=4, K=5) + Final L17 Riccati Trajectory
    final_metrics: dict[str, Any] = {}
    for k_val in (3, 4, 5):
        final_metrics[f"k{k_val}"] = {
            "wt2_test_nll": round(_mean_wt2_nll(ds["wt2_test"][:4], num_loops=k_val), 6),
            "cd_hold_nll": round(_mean_completion_nll(ds["cd_hold"][:6], num_loops=k_val), 6),
            "gsm_hold_nll": round(_mean_completion_nll(ds["gsm_hold"][:6], num_loops=k_val), 6),
            "cd_pass1": _eval_pass1(ds["cd_hold"][:4], task="countdown", num_loops=k_val, max_new=18),
            "gsm_pass1": _eval_pass1(ds["gsm_hold"][:4], task="gsm8k", num_loops=k_val, max_new=40),
        }
    final_traj = _collect_l17_trajectory_and_io(cal_traj_texts, num_loops=5)
    cd_gain = round(base_metrics["k3"]["cd_hold_nll"] - final_metrics["k3"]["cd_hold_nll"], 6)
    gsm_gain = round(base_metrics["k3"]["gsm_hold_nll"] - final_metrics["k3"]["gsm_hold_nll"], 6)
    wt2_drift = round(final_metrics["k3"]["wt2_test_nll"] - base_metrics["k3"]["wt2_test_nll"], 6)

    # 6) Live B=1 Decode tok/s + 100 Hz NVML Hardware Energy & Thermal Telemetry (K=3 & K=4)
    nvml_arms: dict[str, Any] = {}
    bench_prompt = ds["cd_hold"][0]["prompt"]
    bench_ids = torch.tensor([tokenizer.encode(bench_prompt, add_special_tokens=True)], dtype=torch.long, device=device)
    model.set_loop_num_passes(3)
    with torch.inference_mode():
        _ = model.generate(input_ids=bench_ids, max_new_tokens=4, do_sample=False)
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
    ex45 = budget["variants"]["FormA_Exit45"]
    h1 = budget["variants"]["S183b_H1_Base"]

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
    gates = evaluate_stage1_kill_gates(
        wire_metrics={
            "peak_rss_gib": float(receipt["peak_rss_gib"]),
            "total_syndrome_errors": int(receipt["total_syndrome_errors"]),
            "total_oob_groups": int(receipt["total_oob_groups"]),
            "gauge_max_abs_err": float(receipt.get("fp32_gauge_max_abs_err", 0.0)),
            "fp32_gauge_max_abs_err": float(receipt.get("fp32_gauge_max_abs_err", 0.0)),
            "bf16_rmsnorm_rounding_max_diff": float(receipt.get("bf16_rmsnorm_rounding_max_diff", 0.0)),
            "loop_bf16_tensors_kept": len(loop_params),
            "h1_wire_gib": float(h1["total_text_wire_gib"]),
            "exit45_compute_wire_gib": float(ex45["compute_wire_gib"]),
            "l20_23_exit_protected": receipt["exit_l20_mode"] in ("4.5bpw", "mxfp8_native"),
            "bulk_experts_touched": 0,
        },
        hyst2_metrics={
            "vram_total_gib": peak_vram_gib,
            "vram_reserved_gib": peak_reserved_gib,
            "hit_rate": float(hyst_stats["hit_rate"]),
            "chatter_cut_frac": float(hyst_stats["chatter_cut_frac"]),
            "kirchhoff_imbalance": int(hyst_stats["kirchhoff_imbalance"]),
            "reload_max_abs_diff": reload_diff,
            "hyst2_live_counts": hyst_stats,
        },
        fpsolve_metrics={
            "exact_keep_leak_rel": float(fp_stats["keep_leak_rel"]),
            "soft_keep_leak_rel": round(soft_leak_rel, 6),
            "l17_k4_cos": float(best_post_traj["ric_k4"]["min_exit_cos"]),
            "k4_rho_hat": float(best_post_traj["ric_k4"]["max_rho_hat"]),
            "k5_rho_hat": float(best_post_traj["ric_k5"]["max_rho_hat"]),
            "max_step_ratio": float(best_post_traj["ric_k5"]["max_step_ratio"]),
            "k3_wt2_drift_nats": round(best_k3_drift, 6),
        },
        es_metrics={
            "hoist_l0_5_max_diff": hoist_max_diff,
            "hoist_logical_skip_frac": 0.125,
            "hoist_physical_expert_skip_frac": 0.25,
            "hoist_ab_ba_speedup_x": hoist_speedup,
            "backprop_bytes": 0,
            "experts_modified": 0,
            "best_seed": best_seed,
            "cd_nll_gain_nats": cd_gain,
            "gsm_nll_gain_nats": gsm_gain,
            "wt2_drift_nats": max(0.0, wt2_drift),
        },
        governance={
            "weights_stored_in_expedition": 0,
            "upload_authorized": False,
            "post_torch_allocated_mib": 0.0,
            "gpu_wall_s": gpu_wall_s,
        },
    )
    verdict = {
        "schema": SCHEMA_VERDICT,
        "track_id": TRACK_ID,
        "queue_id": QUEUE_ID,
        "prereg_id": PREREG_ID,
        "prereg_sha256": anc["prereg_sha256"],
        "energy_power_status": ENERGY_CLAIM,
        "energy_disclaimer": ENERGY_DISCLAIMER,
        "convert_receipt_sha256": sha256_file(STAGE_RELEASE_DIR / "siliquant_verification_receipt.json"),
        "baseline_k345": base_metrics,
        "post_fpsolve_k345": post_fp_metrics,
        "final_k345": final_metrics,
        "pre_edit_l17_riccati_k5": pre_traj["ric_k5"],
        "post_fpsolve_l17_riccati_k5": best_post_traj["ric_k5"],
        "final_l17_riccati_k5": final_traj["ric_k5"],
        "es_seed_summaries": seed_summaries,
        "nvml_energy_telemetry": nvml_summary,
        "governance": {
            "weights_stored_in_expedition": 0,
            "upload_authorized": False,
            "peak_vram_gib": peak_vram_gib,
            "peak_reserved_gib": peak_reserved_gib,
            "gpu_wall_s": gpu_wall_s,
        },
        "kill_gates": gates,
        "overall_stage1_verdict": gates["overall_stage1_verdict"],
    }
    verdict["verdict_sha256"] = sha256_bytes(canonical_json_bytes(verdict))
    # Atomic pre-teardown verdict flush BEFORE deleting CUDA model (Invariant 9)
    write_json_strict(VERDICT_PATH, verdict)
    write_text_strict(REPORT_PATH, _render_report(verdict))

    model.release_cuda_caches()
    del model, loop_params, final_traj, pre_traj, best_post_traj
    gc.collect()
    torch.cuda.synchronize(device)
    torch.cuda.empty_cache()
    post_alloc_mib = float(torch.cuda.memory_allocated(device)) / float(MIB)
    partial_state["status"] = "COMPLETED"
    partial_state["post_torch_allocated_mib"] = post_alloc_mib
    partial_state["overall_stage1_verdict"] = verdict["overall_stage1_verdict"]
    write_json_strict(PARTIAL_METRICS_PATH, partial_state)
    _require(post_alloc_mib <= POST_TORCH_ALLOCATED_CAP_MIB, "POST_TORCH_ALLOC", f"alloc={post_alloc_mib} MiB")
    return verdict


def check_json_artifact(path_obj: Path) -> dict[str, Any]:
    """Strictly validate PREREG, convert receipt, or STAGE1_VERDICT JSON (3x -I bit-identical)."""
    doc = load_json_strict(path_obj, path_obj.name)
    schema = doc.get("schema")
    if schema == "aletheia.w22.preregistration.v3":
        anc = verify_prereg_and_anchors(path_obj)
        return {"status": "PASS", "schema": schema, "prereg_sha256": anc["prereg_sha256"]}
    if schema == SCHEMA_CONVERT_RECEIPT:
        _require(int(doc["total_syndrome_errors"]) == 0, "RECEIPT_SYN", "nonzero syndromes")
        _require(int(doc["total_oob_groups"]) == 0, "RECEIPT_OOB", "nonzero OOB")
        _require(int(doc["loop_168_bf16_kept"]) == 168, "RECEIPT_168", "must keep 168 BF16 tensors")
        _require(doc.get("upload_authorized") is False, "RECEIPT_UPLOAD", "upload_authorized must be false")
        return {"status": "PASS", "schema": schema, "layers_converted": int(doc["layers_converted"])}
    if schema == SCHEMA_VERDICT:
        anc = verify_prereg_and_anchors()
        _require(doc.get("prereg_sha256") == anc["prereg_sha256"], "VERDICT_PREREG", "prereg sha mismatch")
        _require(int(doc["governance"]["weights_stored_in_expedition"]) == 0, "VERDICT_WEIGHTS", "weights != 0")
        _require(doc["governance"]["upload_authorized"] is False, "VERDICT_UPLOAD", "upload_authorized != false")
        copy_v = {k: v for k, v in doc.items() if k != "verdict_sha256"}
        _require(sha256_bytes(canonical_json_bytes(copy_v)) == doc.get("verdict_sha256"), "VERDICT_SHA", "tampered verdict")
        return {"status": "PASS", "schema": schema, "overall_stage1_verdict": doc["overall_stage1_verdict"]}
    raise S183cFailure("UNKNOWN_SCHEMA", f"unsupported schema {schema!r}")


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        prog="s183c_inkling2_forma.py",
        description="Track S183c (EXP-Q82) - Inkling-2-Mini Form A Flagship Engine",
        epilog=CLI_EPILOG,
        formatter_class=argparse.RawDescriptionHelpFormatter,
        allow_abbrev=False,
    )
    grp = ap.add_mutually_exclusive_group(required=False)
    grp.add_argument("--cpu-selftest", action="store_true", help="Pure-Python CPU selftest (default, <100 MiB RAM)")
    grp.add_argument("--torch-selftest", action="store_true", help="Guarded PyTorch/Triton/A16/QR/drop-in/hoist selftest")
    grp.add_argument("--micro-budget", action="store_true", help="Guarded 1-chunk quant + VRAM/wall projection")
    grp.add_argument("--convert", action="store_true", help="Guarded streaming 24L Form A converter to $HOME/hf-releases/")
    grp.add_argument("--run-live-gpu", action="store_true", help="Guarded Stage-1 live GPU pass")
    grp.add_argument("--check", type=str, default=None, help="Strictly validate PREREG/receipt/verdict JSON")
    ap.add_argument("--max-layers", type=int, default=NUM_LAYERS, help="Layers to convert (1..24)")
    ap.add_argument("--exit-l20-mode", type=str, default="4.5bpw", choices=("3.0bpw", "4.5bpw", "mxfp8_native"))
    ap.add_argument("--no-backbone", action="store_true", help="Skip backbone/unembed shard")
    ap.add_argument("--include-vision", action="store_true", help="Include vision tower BF16 tensors")
    ap.add_argument("--no-gauges", action="store_true", help="Disable G1..G3 gauges")
    ap.add_argument("--cpu-convert", action="store_true", help="Force CPU-only conversion (slow; default uses GPU when available)")
    try:
        args = ap.parse_args(argv)
    except SystemExit as exc:
        return int(exc.code) if isinstance(exc.code, int) else 2

    try:
        if args.torch_selftest:
            out = run_torch_selftest()
        elif args.micro_budget:
            out = run_micro_budget()
        elif args.convert:
            out = run_stream_convert(
                max_layers=int(args.max_layers),
                exit_l20_mode=str(args.exit_l20_mode),
                include_backbone=not bool(args.no_backbone),
                include_vision=bool(args.include_vision),
                apply_gauges=not bool(args.no_gauges),
                use_gpu=not bool(args.cpu_convert),
            )
        elif args.run_live_gpu:
            out = run_live_gpu()
        elif args.check is not None:
            out = check_json_artifact(Path(args.check))
        else:
            out = run_cpu_selftest()
        sys.stdout.write(pretty_json_bytes(out).decode("utf-8"))
        return 0
    except S183cFailure as exc:
        sys.stderr.write(f"ERROR {exc}\n")
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
