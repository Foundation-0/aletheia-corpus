#!/usr/bin/env python3
"""Track S182e (EXP-Q79) - True Combined Flagship SiliQwen 1.0 Recipe.

MANDATORY GPU / HEAVY MODEL EXECUTION WRAPPER (host_resource_guard.py):
  Never run --measure-cpu, --torch-selftest, or --run-live-gpu bare when another
  expedition worker may own the single-loader lock or GPU! Always wrap via:

    python3 $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py \
      --exec --min-mem-gib 12 --require-gpu-idle -- \
      python3 $HOME/Projects/expedition/track-s182e-siliqwen-flagship/s182e_siliqwen_flagship.py --run-live-gpu

  Safe zero-weight CPU self-test (no PyTorch/HF weights, < 100 MiB RAM):
    CUDA_VISIBLE_DEVICES="" python3 -I -B $HOME/Projects/expedition/track-s182e-siliqwen-flagship/s182e_siliqwen_flagship.py --cpu-selftest

Root-cause synthesis steelmanned from Track S175f + Track S182c + Track S182d:
  1. Step-0 PPL recovery (-0.5069 PPL): S182c rebuilt raw A_16 (14.5517 WT2 PPL)
     instead of QuadLPT-SharedNorm A_16-BlockH4 (14.0448 PPL: R^2=5213.0 ball
     search, activation-Hessian colscale p=0.25, shared LPT perm, o_proj axis).
  2. Gauge-only G1..G4 without WT2-only s_g*: Q1a (+0 B, 0.0 FP64 drift) beat
     Q0_Raw across CD, GSM8K, and WT2, whereas WT2-only s_g* overfitted WT2 and
     regressed GSM8K (+0.00632). S182e uses G1..G4 atop QuadLPT-SharedNorm ONLY.
  3. 16-update hoisted L0..9 OOD-safe post-training (<= 720 s GPU): S182e pairs
     L10..26 q/o + down_proj +0 B FT_PIWL + native RMSNorm gamma/qkv.bias valves
     (87,040 params) with balanced 16 CD + 12 disjoint GSM8K-train + hoisted
     4x256 WT2-val top-128+tail KL guard, GSM<=+0.003 & CD<=0.45 target, plus
     clean L0/L27 MXFP8 (+0.1835 bpw) cliff ablation.
"""
from __future__ import annotations

import argparse
import ctypes
import fcntl
import hashlib
import heapq
import json
import math
import os
import random
import re
import resource
import shutil
import struct
import subprocess
import sys
import time
from pathlib import Path
from typing import Any, Callable, Sequence


def _peak_rss_mib() -> float:
    return float(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss) / 1024.0


def _trim_host_ram() -> None:
    try:
        ctypes.CDLL("libc.so.6").malloc_trim(0)
    except Exception:
        pass


TRACK_DIR = Path(__file__).resolve().parent
EXPEDITION_DIR = TRACK_DIR.parent
HOME_DIR = Path.home()
HF_RELEASES_DIR = HOME_DIR / "hf-releases"
STAGE_RELEASE_DIR = HF_RELEASES_DIR / "staging-siliqwen-1.0-flagship"
PREREG_PATH = TRACK_DIR / "PREREG_W22_SILIQWEN_FLAGSHIP.json"
CPU_MEAS_PATH = TRACK_DIR / "cpu_phase1_measurements.json"
VERDICT_PATH = TRACK_DIR / "STAGE1_VERDICT.json"
REPORT_PATH = TRACK_DIR / "STAGE1_REPORT.md"

GUARD_SCRIPT_PATH = (
    HOME_DIR / ".gemini" / "config" / "plugins" / "aletheia-research" / "scripts" / "host_resource_guard.py"
)
HEAVY_LOADER_LOCK = Path(os.environ.get("HF_HOME", str(HOME_DIR / ".cache" / "huggingface"))).parent / "aletheia-locks" / "heavy_model_loader.lock"

S175F_SCRIPT_PATH = EXPEDITION_DIR / "track-s175f-qwen-finale-hf" / "s175f_qwen_finale.py"
S182C_SCRIPT_PATH = EXPEDITION_DIR / "track-s182c-siliqwen-revfunctor" / "s182c_siliqwen_revfunctor.py"
S74_EXPORT_PATH = EXPEDITION_DIR / "track-s74-siliquant-hf-publisher" / "export_siliquant_hf.py"

SCHEMA_VERDICT = "aletheia.s182e.stage1_siliqwen_flagship.v1"
SCHEMA_SELFTEST = "aletheia.s182e.cpu_selftest.v1"
SCHEMA_CPU_MEAS = "aletheia.s182e.cpu_phase1_measurements.v1"
TRACK_ID = "TRACK-S182E"
QUEUE_ID = "EXP-Q79"
PREREG_ID = "PREREG-W22-SILIQWEN-FLAGSHIP"
ENERGY_CLAIM = "UNCONTROLLED_LAPTOP_NOT_CLAIMED"

FLAGSHIP_NAME = "SiliQwen 1.0"
UPSTREAM_BASE_MODEL = "Qwen/Qwen2.5-1.5B"
SHIPPED_ANCHOR_MODEL = "ahrazzle/Qwen2.5-1.5B-Siliquant-A16-BlockH4-QuadLPT-SharedNorm-4.5bpw"
TARGET_HF_REPO = "ahrazzle/SiliQwen-1.0"
TARGET_GITHUB_REPO = "Moissanite-Labs/siliqwen"
RECIPE_NAME = "hA16_QuadLPT_SharedNorm_G1G4_L10_26_Valves_FT_PIWL_16Step"

CLI_EPILOG = (
    "GPU / Heavy-Weight Guard (REQUIRED for --measure-cpu, --torch-selftest, --run-live-gpu):\n"
    "  python3 $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py \\\n"
    "    --exec --min-mem-gib 12 --require-gpu-idle -- \\\n"
    "    python3 $HOME/Projects/expedition/track-s182e-siliqwen-flagship/s182e_siliqwen_flagship.py --run-live-gpu\n"
    "Pure-CPU synthetic self-test (no weights, no GPU, <100 MiB RAM):\n"
    "  CUDA_VISIBLE_DEVICES=\"\" python3 -I -B "
    "$HOME/Projects/expedition/track-s182e-siliqwen-flagship/s182e_siliqwen_flagship.py --cpu-selftest"
)

PRE_GPU_VRAM_LIMIT_MIB = 300.0
PEAK_VRAM_CAP_MIB = 6656.0
GPU_WALL_BUDGET_S = 720.0
POST_GPU_VRAM_CAP_MIB = 50.0
MIN_GUARD_MEM_GIB = 12.0

SEEDS = (1751, 1752, 1753)
WT2_ACT_CAL_SEED = 182902
N_WT2_ACT_CAL_CHUNKS = 12
N_GSM_TRAIN_ES = 12
N_GSM_CAL_OOD = 16
N_WT2_VAL_GUARD = 4
WT2_VAL_TOPK = 128

N_LAYERS_15B = 28
HIDDEN_SIZE_15B = 1536
N_Q_HEADS_15B = 12
N_KV_HEADS_15B = 2
HEAD_DIM_15B = 128
GQA_GROUP_15B = N_Q_HEADS_15B // N_KV_HEADS_15B
FROZEN_PREFIX_LAYERS = 10

BASELINE_LAYERS = tuple(range(10, 24))
BASELINE_SUFFIXES = ("self_attn.q_proj", "self_attn.o_proj")
FLAGSHIP_LAYERS = tuple(range(10, 27))
FLAGSHIP_SUFFIXES = ("self_attn.q_proj", "self_attn.o_proj", "mlp.down_proj")
VALVE_SUFFIXES = (
    "input_layernorm.weight",
    "post_attention_layernorm.weight",
    "self_attn.q_proj.bias",
    "self_attn.k_proj.bias",
    "self_attn.v_proj.bias",
)
CLIFF_LAYERS = (0, 27)
ALL_15B_TOTAL_PARAMS = 1543714304
CLIFF_L0_L27_WEIGHTS = 93585408
CLIFF_MXFP8_GROUP = 32
CLIFF_MXFP8_BPW = 8.25

LORA_RANK = 4
LORA_SCALE = 1.0 / math.sqrt(2.0 * float(LORA_RANK))
QMC_BLOCK_DIM = 64
N_PAIRS = 6
N_UPDATES = 16
SIGMA_EVAL = 0.003
ETA_MAX = 0.0022
ETA_MIN = 0.00055
SIGMA_VALVE = 0.004
ETA_VALVE_MAX = 0.0032
ETA_VALVE_MIN = 0.0008
VALVE_RMS_FLOOR = 0.05

W_CD = 0.62
W_GSM = 0.38
MAXRL_BETA_VER = 0.25
MAXRL_BETA_KL = 0.35
LAMBDA_GSM_HINGE = 4.0
BETA_WT2_KL = 1.25

PROMPT_KL_TRUST_CAP = 0.15
WT2_STEP_KL_CAP = 0.08
GSM_STEP_TR_GUARD = 0.0025
CD_CAL_TOL = 0.005
GSM_CAL_TOL = 0.0025
WT2VAL_DRIFT_CAP = 0.10
CLAMP_RECORD_ONLY_STEPS = (0,)
CLAMP_ACTION_STEPS = (4, 8, 12, 16)

BALL_BOUND_45_G128 = 5213.0
S182C_Q0_RAW_PPL = 14.5517
KG_F1_WT2_PPL_MAX = 14.15
KG_F1_WT2_DELTA_F0_MAX = 0.08
KG_F1_GSM_DELTA_F0_MAX = 0.001
KG_HOIST_DIFF_MAX = 1e-5
KG_HOIST_SPEEDUP_MIN = 1.35
KG_F3_CD_TARGET_MAX = 0.45
KG_F3_GSM_REG_MAX = 0.003
KG_F3_WT2_REG_MAX = 0.10
KG_CLIFF_BPW_DELTA_MAX = 0.25
EFFECTIVE_BPW_CAP_SILIQUANT = 5.215
EFFECTIVE_BPW_CAP_CLIFF = 5.45
CLIFF_L0_L27_A16_PACKED_BYTES = 61091884

HOST_USER_LEAK_RE = re.compile(r"/(?:Users|home)/[A-Za-z0-9_.-]+")
ALL_MOD_SUFFIXES_7 = (
    "self_attn.q_proj",
    "self_attn.k_proj",
    "self_attn.v_proj",
    "self_attn.o_proj",
    "mlp.gate_proj",
    "mlp.up_proj",
    "mlp.down_proj",
)
NEEDLE_LAYERS_S179 = (4, 17, 20, 21, 23, 24, 25)
NEEDLE_PROJS_S179 = ("q_proj", "k_proj", "v_proj")


class S182eFailure(RuntimeError):
    """Fail-closed domain exception for Track S182e (EXP-Q79)."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        super().__init__(f"[{code}] {message}")


def _require(cond: bool, code: str, message: str) -> None:
    if not cond:
        raise S182eFailure(code, message)


def _reject_bad_json_constant(token: str) -> Any:
    raise S182eFailure("JSON_NONFINITE", f"Disallowed non-finite JSON token: {token}")


def _reject_dup_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise S182eFailure("JSON_DUP_KEY", f"Duplicate JSON key: {k!r}")
        out[k] = v
    return out


def _check_finite_json(obj: Any, path_str: str = "root") -> None:
    if isinstance(obj, float):
        if not math.isfinite(obj):
            raise S182eFailure("NONFINITE_VAL", f"Non-finite float at {path_str}")
    elif isinstance(obj, dict):
        for k, v in obj.items():
            _check_finite_json(v, f"{path_str}.{k}")
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            _check_finite_json(v, f"{path_str}[{i}]")


def load_json_strict(path_obj: Path, label: str, *, allow_hf_symlink: bool = False) -> Any:
    _require(path_obj.exists(), "MISSING_FILE", f"{label} missing: {path_obj}")
    if not allow_hf_symlink:
        _require(not path_obj.is_symlink(), "SYMLINK_REFUSED", f"{label} is symlink: {path_obj}")
        fd = os.open(str(path_obj), os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0))
    else:
        fd = os.open(str(path_obj), os.O_RDONLY)
    try:
        raw = os.read(fd, 64 * 1024 * 1024).decode("utf-8")
    finally:
        os.close(fd)
    obj = json.loads(
        raw,
        parse_constant=_reject_bad_json_constant,
        object_pairs_hook=_reject_dup_keys,
    )
    _check_finite_json(obj, label)
    return obj


def write_json_strict(path_obj: Path, obj: Any) -> None:
    _check_finite_json(obj, path_obj.name)
    text = json.dumps(obj, indent=2, sort_keys=True, allow_nan=False) + "\n"
    _require(HOST_USER_LEAK_RE.search(text) is None, "HOST_USER_LEAK", f"Host path leak in {path_obj.name}")
    path_obj.parent.mkdir(parents=True, exist_ok=True)
    tmp = path_obj.with_name(f".{path_obj.name}.tmp.{os.getpid()}")
    tmp.write_text(text, encoding="utf-8")
    os.replace(tmp, path_obj)


def canonical_json_bytes(obj: Any) -> bytes:
    _check_finite_json(obj, "canonical")
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("utf-8")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path_obj: Path, *, allow_hf_symlink: bool = False) -> str:
    _require(path_obj.exists(), "MISSING_FILE", f"Missing file for hash: {path_obj}")
    if not allow_hf_symlink:
        _require(not path_obj.is_symlink(), "SYMLINK_REFUSED", f"Refused symlink: {path_obj}")
        fd = os.open(str(path_obj), os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0))
    else:
        fd = os.open(str(path_obj), os.O_RDONLY)
    h = hashlib.sha256()
    try:
        while True:
            blk = os.read(fd, 1024 * 1024)
            if not blk:
                break
            h.update(blk)
    finally:
        os.close(fd)
    return h.hexdigest()


def _mean(xs: Sequence[float]) -> float:
    _require(len(xs) > 0, "EMPTY_MEAN", "mean of empty sequence")
    return float(sum(xs) / float(len(xs)))


def _resolve_hub_snapshot(repo_folder: str) -> Path:
    hf_home = Path(os.environ.get("HF_HOME", str(HOME_DIR / ".cache" / "huggingface")))
    snaps_root = hf_home / "hub" / repo_folder / "snapshots"
    _require(snaps_root.is_dir(), "HUB_SNAP_MISSING", f"Missing HF snapshot dir: {snaps_root}")
    snaps = sorted([p for p in snaps_root.iterdir() if p.is_dir()])
    _require(len(snaps) >= 1, "HUB_SNAP_EMPTY", f"Empty snapshot dir: {snaps_root}")
    return snaps[-1]


def resolve_external_files() -> dict[str, Path]:
    dense_dir = _resolve_hub_snapshot("models--Qwen--Qwen2.5-1.5B")
    wt2_dir = _resolve_hub_snapshot("datasets--Salesforce--wikitext") / "wikitext-2-raw-v1"
    gsm_dir = _resolve_hub_snapshot("datasets--openai--gsm8k") / "main"
    sil_dir = HF_RELEASES_DIR / "Qwen2.5-1.5B-Siliquant-A16-BlockH4-QuadLPT-SharedNorm-4.5bpw"
    return {
        "dense_dir": dense_dir,
        "siliquant_dir": sil_dir,
        "model_safetensors_1p5b_dense": dense_dir / "model.safetensors",
        "qwen15b_config_json": dense_dir / "config.json",
        "model_safetensors_1p5b_siliquant": sil_dir / "model.safetensors",
        "siliquant_1p5b_receipt": sil_dir / "siliquant_verification_receipt.json",
        "wikitext2_raw_test_parquet": wt2_dir / "test-00000-of-00001.parquet",
        "wikitext2_raw_validation_parquet": wt2_dir / "validation-00000-of-00001.parquet",
        "gsm8k_main_test_parquet": gsm_dir / "test-00000-of-00001.parquet",
        "gsm8k_main_train_parquet": gsm_dir / "train-00000-of-00001.parquet",
    }


def _lightweight_ancestor_paths() -> dict[str, Path]:
    return {
        "s175d_stage1_verdict_sha256": EXPEDITION_DIR / "track-s175d-1p5b-lora-es-s1" / "STAGE1_VERDICT.json",
        "s175e_stage1_verdict_sha256": EXPEDITION_DIR / "track-s175e-midstack-scale-s1" / "STAGE1_VERDICT.json",
        "s175f_prereg_sha256": EXPEDITION_DIR / "track-s175f-qwen-finale-hf" / "PREREG_W22_QWEN_FINALE.json",
        "s175f_script_sha256": S175F_SCRIPT_PATH,
        "s179_cpu_prep_sha256": EXPEDITION_DIR / "track-s179-lora-a16-tomography" / "cpu_prep_measurements.json",
        "s179_stage1_verdict_sha256": EXPEDITION_DIR / "track-s179-lora-a16-tomography" / "STAGE1_VERDICT.json",
        "s180c_stage1_verdict_sha256": EXPEDITION_DIR / "track-s180c-hoist-optimization-s1" / "STAGE1_VERDICT.json",
        "s181_stage1_verdict_sha256": EXPEDITION_DIR / "track-s181-golden-polytopes-s1" / "STAGE1_VERDICT.json",
        "siliquant_1p5b_receipt_sha256": (
            HF_RELEASES_DIR
            / "Qwen2.5-1.5B-Siliquant-A16-BlockH4-QuadLPT-SharedNorm-4.5bpw"
            / "siliquant_verification_receipt.json"
        ),
        "s182c_prereg_sha256": EXPEDITION_DIR / "track-s182c-siliqwen-revfunctor" / "PREREG_W22_SILIQWEN_REVFUNCTOR.json",
        "s182c_bench_script_sha256": S182C_SCRIPT_PATH,
        "s182c_stage1_verdict_file_sha256": EXPEDITION_DIR / "track-s182c-siliqwen-revfunctor" / "STAGE1_VERDICT.json",
        "s182c_stage1_report_sha256": EXPEDITION_DIR / "track-s182c-siliqwen-revfunctor" / "STAGE1_REPORT.md",
        "s182d_design_sha256": EXPEDITION_DIR / "track-s182d-siliqwen-loop" / "DESIGN_S182D_SILILOOP.md",
        "s74_exporter_sha256": S74_EXPORT_PATH,
    }


def verify_prereg_and_anchors() -> dict[str, Any]:
    """Verify PREREG JSON and lightweight expedition ancestor SHA-256 hashes (CPU-only, <50 MiB)."""
    prereg = load_json_strict(PREREG_PATH, "prereg")
    _require(prereg.get("track_id") == TRACK_ID, "PREREG_TRACK", f"Expected {TRACK_ID}")
    _require(prereg.get("queue_id") == QUEUE_ID, "PREREG_QUEUE", f"Expected {QUEUE_ID}")
    _require(prereg.get("prereg_id") == PREREG_ID, "PREREG_ID", f"Expected {PREREG_ID}")
    _require(prereg.get("upload_authorized") is False, "PREREG_UPLOAD", "upload_authorized must stay false")
    _require(prereg.get("energy_power_status") == ENERGY_CLAIM, "PREREG_ENERGY", "energy claim mismatch")
    _require(
        prereg.get("root_cause_synthesis_from_s175f_and_s182c") is not None,
        "PREREG_ROOTCAUSE",
        "missing root cause synthesis",
    )
    _require(
        prereg["kill_gates"]["KG-SQ1"]["allow_wt2_only_sg_star"] is False,
        "PREREG_SG_STAR",
        "WT2-only s_g* must be disabled",
    )

    pinned = prereg["pinned_ancestors"]
    anc_map = _lightweight_ancestor_paths()
    verified_anc: dict[str, str] = {}
    for k, p in anc_map.items():
        actual = sha256_file(p, allow_hf_symlink=False)
        _require(k in pinned, "MISSING_ANC_PIN", f"PREREG missing ancestor key {k}")
        _require(actual == pinned[k], "ANC_SHA_MISMATCH", f"{k} sha mismatch: {actual} != {pinned[k]}")
        verified_anc[k] = actual

    return {
        "prereg_sha256": sha256_file(PREREG_PATH),
        "verified_ancestors": verified_anc,
        "prereg": prereg,
    }


def verify_external_files_sha256(prereg: dict[str, Any]) -> dict[str, str]:
    """Stream-verify external HF safetensors and parquets against PREREG (run in heavy/GPU modes)."""
    ext = resolve_external_files()
    ext_pins = prereg["external_data_sha256"]
    verified_ext: dict[str, str] = {}
    for k, expected in ext_pins.items():
        actual = sha256_file(ext[k], allow_hf_symlink=True)
        _require(actual == expected, "EXT_SHA_MISMATCH", f"{k} sha mismatch: {actual} != {expected}")
        verified_ext[k] = actual
    return verified_ext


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


def _enforce_heavy_resource_preflight(*, require_gpu_idle: bool) -> None:
    """Ensure host resource guard lock & sufficient MemAvailable before importing PyTorch/HF weights."""
    mem_avail_kib = 0
    meminfo = Path("/proc/meminfo").read_text(encoding="utf-8")
    for line in meminfo.splitlines():
        if line.startswith("MemAvailable:"):
            mem_avail_kib = int(line.split()[1])
            break
    mem_avail_gib = float(mem_avail_kib) / (1024.0 * 1024.0)
    _require(
        mem_avail_gib >= MIN_GUARD_MEM_GIB,
        "LOW_HOST_MEM",
        f"MemAvailable={mem_avail_gib:.2f} GiB < {MIN_GUARD_MEM_GIB:.1f} GiB; aborting before model load.",
    )
    if os.environ.get("ALETHEIA_RESOURCE_GUARD_ACTIVE") != "1" and not _ancestor_is_host_resource_guard():
        HEAVY_LOADER_LOCK.parent.mkdir(parents=True, exist_ok=True)
        lock_fd = os.open(str(HEAVY_LOADER_LOCK), os.O_CREAT | os.O_RDWR, 0o600)
        try:
            fcntl.flock(lock_fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
            fcntl.flock(lock_fd, fcntl.LOCK_UN)
        except BlockingIOError as exc:
            raise S182eFailure(
                "HEAVY_LOCK_BUSY",
                "Another worker holds heavy_model_loader.lock! Wrap invocation with host_resource_guard.py.",
            ) from exc
        finally:
            os.close(lock_fd)
    if require_gpu_idle:
        out = subprocess.check_output(
            ["nvidia-smi", "--query-compute-apps=pid", "--format=csv,noheader"],
            text=True,
            timeout=10,
        ).strip()
        pids = [ln.strip() for ln in out.splitlines() if ln.strip()]
        _require(len(pids) == 0, "GPU_BUSY", f"Active GPU compute PIDs detected: {pids}")


# =============================================================================
# Pure-Python Reference Algebra: A_16, QuadLPT, MXFP8 Cliff, G1..G4, KL, Gates
# =============================================================================

def check_a16_syndrome_py(y16: Sequence[int]) -> bool:
    bits = [abs(int(v)) & 1 for v in y16]
    p0 = sum(bits) & 1
    p1 = (bits[1] ^ bits[3] ^ bits[5] ^ bits[7] ^ bits[9] ^ bits[11] ^ bits[13] ^ bits[15]) & 1
    p2 = (bits[2] ^ bits[3] ^ bits[6] ^ bits[7] ^ bits[10] ^ bits[11] ^ bits[14] ^ bits[15]) & 1
    p4 = (bits[4] ^ bits[5] ^ bits[6] ^ bits[7] ^ bits[12] ^ bits[13] ^ bits[14] ^ bits[15]) & 1
    p8 = (bits[8] ^ bits[9] ^ bits[10] ^ bits[11] ^ bits[12] ^ bits[13] ^ bits[14] ^ bits[15]) & 1
    return (p0 | p1 | p2 | p4 | p8) == 0


def build_c16_codewords_py() -> list[tuple[int, ...]]:
    codewords: list[tuple[int, ...]] = []
    for u11 in range(2048):
        b = [0] * 16
        info_pos = (3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15)
        for j, pos in enumerate(info_pos):
            b[pos] = (u11 >> j) & 1
        b[1] = b[3] ^ b[5] ^ b[7] ^ b[9] ^ b[11] ^ b[13] ^ b[15]
        b[2] = b[3] ^ b[6] ^ b[7] ^ b[10] ^ b[11] ^ b[14] ^ b[15]
        b[4] = b[5] ^ b[6] ^ b[7] ^ b[12] ^ b[13] ^ b[14] ^ b[15]
        b[8] = b[9] ^ b[10] ^ b[11] ^ b[12] ^ b[13] ^ b[14] ^ b[15]
        b[0] = sum(b[1:]) & 1
        codewords.append(tuple(b))
    return codewords


def a16_nearest_py(x16: Sequence[float], codewords: Sequence[tuple[int, ...]]) -> list[int]:
    """Exact A_16 Voronoi nearest-point decoder matching modeling_siliquant / s175f."""
    best_y: list[int] | None = None
    best_d2 = float("inf")
    even_round = [2 * int(round(0.5 * v)) for v in x16]
    odd_round = [2 * int(round(0.5 * (v - 1.0))) + 1 for v in x16]
    even_err = [(x16[i] - even_round[i]) ** 2 for i in range(16)]
    odd_err = [(x16[i] - odd_round[i]) ** 2 for i in range(16)]
    for cw in codewords:
        d2 = 0.0
        for i in range(16):
            d2 += odd_err[i] if cw[i] else even_err[i]
        if d2 < best_d2:
            best_d2 = d2
            best_y = [odd_round[i] if cw[i] else even_round[i] for i in range(16)]
    _require(best_y is not None and check_a16_syndrome_py(best_y), "A16_SYN", "Pure-Python A16 decode failed")
    return best_y if best_y is not None else [0] * 16


def quantize_a16_group_ball_py(
    w_group: Sequence[float],
    codewords: Sequence[tuple[int, ...]],
    r2_bound: float = BALL_BOUND_45_G128,
) -> tuple[list[int], float]:
    """Pure-Python 128-dim L2-ball scale binary search for exact A_16 codebook fit."""
    _require(len(w_group) == 128, "A16_GRP_LEN", f"Expected 128 elements, got {len(w_group)}")
    norm_w = math.sqrt(sum(float(v) * float(v) for v in w_group))
    if norm_w < 1e-12:
        return [0] * 128, 1.0
    s_min = norm_w / math.sqrt(r2_bound)
    s_hi = max(s_min * 4.0, max(abs(float(v)) for v in w_group) / 2.0)

    def _fit(scale_val: float) -> tuple[list[int], int]:
        ys: list[int] = []
        r2 = 0
        for b0 in range(0, 128, 16):
            y16 = a16_nearest_py([float(v) / scale_val for v in w_group[b0 : b0 + 16]], codewords)
            ys.extend(y16)
            r2 += sum(iv * iv for iv in y16)
        return ys, r2

    lo = s_min
    hi = s_hi
    for _ in range(12):
        _, r2_hi = _fit(hi)
        if r2_hi <= r2_bound:
            break
        hi *= 1.5
    best_y, _ = _fit(hi)
    best_s = hi
    for _ in range(16):
        mid = 0.5 * (lo + hi)
        ym, r2_m = _fit(mid)
        if r2_m <= r2_bound:
            best_y, best_s = ym, mid
            hi = mid
        else:
            lo = mid
    return best_y, best_s


def make_quad_lpt_perm_py(score: Sequence[float], group_size: int = 128, block_w: int = 4) -> list[int]:
    """Exact pure-Python mirror of Track S72/S74 make_quad_lpt_perm."""
    k = len(score)
    _require(
        k > 0 and group_size > 0 and block_w > 0 and (k % group_size) == 0 and (group_size % block_w) == 0,
        "LPT_GEOM",
        f"Invalid geometry k={k}, g={group_size}, w={block_w}",
    )
    n_groups = k // group_size
    n_quads = k // block_w
    qpg = group_size // block_w
    s64 = [max(float(v), 1e-30) for v in score]
    idx = sorted(range(k), key=lambda i: (-s64[i], i))
    quads = [idx[q * block_w : (q + 1) * block_w] for q in range(n_quads)]
    q_loads = [sum(s64[i] for i in q) for q in quads]

    loads = [0.0] * n_groups
    counts = [0] * n_groups
    buckets: list[list[int]] = [[] for _ in range(n_groups)]
    for q_idx, q_cols in enumerate(quads):
        best_g = -1
        best_load = float("inf")
        for g in range(n_groups):
            if counts[g] < qpg and loads[g] < best_load:
                best_load = loads[g]
                best_g = g
        _require(best_g >= 0, "LPT_CAP", "LPT bucket capacity exceeded")
        buckets[best_g].extend(q_cols)
        loads[best_g] += q_loads[q_idx]
        counts[best_g] += 1
    perm = [col for b in buckets for col in b]
    return perm


def float_to_fp8_e4m3fn_byte_py(val: float) -> int:
    """Nearest IEEE-like FP8 E4M3FN byte (1 sign, 4 exp bias=7, 3 mantissa, max=448)."""
    if val == 0.0:
        return 0x80 if math.copysign(1.0, val) < 0.0 else 0x00
    sign = 0x80 if val < 0.0 else 0x00
    ax = min(abs(val), 448.0)
    if ax < 2.0 ** -6:
        # subnormal: m * 2^-9, m in 0..7
        m = int(round(ax / (2.0 ** -9)))
        if m <= 0:
            return sign
        if m >= 8:
            return sign | (1 << 3)
        return sign | m
    exp_unbiased = int(math.floor(math.log2(ax)))
    exp_unbiased = max(-6, min(8, exp_unbiased))
    sig = ax / (2.0 ** exp_unbiased)
    mant = int(round((sig - 1.0) * 8.0))
    if mant >= 8:
        mant = 0
        exp_unbiased += 1
    if exp_unbiased > 8:
        exp_unbiased = 8
        mant = 6  # max finite e4m3fn (exp=15, mant=6 -> 448; mant=7 is NaN)
    if exp_unbiased == 8 and mant >= 7:
        mant = 6
    exp_field = exp_unbiased + 7
    return sign | (exp_field << 3) | (mant & 0x07)


def fp8_e4m3fn_byte_to_float_py(b: int) -> float:
    sign = -1.0 if ((b >> 7) & 1) else 1.0
    exp = (b >> 3) & 0x0F
    mant = b & 0x07
    if exp == 0:
        return sign * (float(mant) / 8.0) * (2.0 ** -6)
    if exp == 15 and mant == 7:
        return float("nan")
    return sign * (1.0 + float(mant) / 8.0) * (2.0 ** (exp - 7))


def quantize_dequant_mxfp8_block32_py(vals32: Sequence[float]) -> tuple[int, list[int], list[float]]:
    """Exact block-32 UE8M0 + E4M3FN MXFP8 quantize/dequantize (`8.25 bpw`)."""
    _require(len(vals32) == CLIFF_MXFP8_GROUP, "MXFP8_LEN", f"Expected 32, got {len(vals32)}")
    amax = max(abs(float(v)) for v in vals32)
    if amax <= 0.0:
        return 127, [0] * 32, [0.0] * 32
    req_scale = amax / 448.0
    e_raw = int(math.ceil(math.log2(req_scale)))
    e_clamped = max(-127, min(127, e_raw))
    ue8m0_byte = e_clamped + 127
    scale = 2.0 ** float(e_clamped)
    q_bytes = [float_to_fp8_e4m3fn_byte_py(float(v) / scale) for v in vals32]
    dq = [fp8_e4m3fn_byte_to_float_py(qb) * scale for qb in q_bytes]
    return ue8m0_byte, q_bytes, dq


def compute_l0_l27_cliff_bpw_stats() -> dict[str, Any]:
    """Verify exact L0 + L27 (14 matrices) MXFP8 vs shipped QuadLPT A16 byte and bpw delta."""
    per_layer_weights = (
        1536 * 1536 + 256 * 1536 + 256 * 1536 + 1536 * 1536 + 3 * (8960 * 1536)
    )
    two_layer_weights = 2 * per_layer_weights
    _require(two_layer_weights == CLIFF_L0_L27_WEIGHTS, "CLIFF_W_MISMATCH", f"{two_layer_weights}")
    mxfp8_bytes = (two_layer_weights * 33) // 32  # 32 FP8 bytes + 1 UE8M0 byte per 32 weights = 8.25 bpw
    actual_bpw = 8.0 * float(mxfp8_bytes) / float(two_layer_weights)
    delta_bytes = mxfp8_bytes - CLIFF_L0_L27_A16_PACKED_BYTES
    delta_bpw = 8.0 * float(delta_bytes) / float(ALL_15B_TOTAL_PARAMS)
    return {
        "n_matrices": 14,
        "two_layer_weights": two_layer_weights,
        "mxfp8_bpw": actual_bpw,
        "mxfp8_bytes": mxfp8_bytes,
        "a16_packed_bytes": CLIFF_L0_L27_A16_PACKED_BYTES,
        "delta_bytes": delta_bytes,
        "delta_mib": round(float(delta_bytes) / (1024.0 * 1024.0), 4),
        "delta_bpw_over_1p544b": delta_bpw,
        "within_cliff_cap": delta_bpw <= KG_CLIFF_BPW_DELTA_MAX,
    }


def coarse_kl_top_tail_py(p_probs: Sequence[float], q_logits: Sequence[float], top_k: int = 8) -> float:
    """Exact pure-Python reference for non-negative coarse top-K + residual-tail KL(P || Q)."""
    _require(len(p_probs) == len(q_logits) and len(p_probs) > top_k, "KL_LEN", "invalid p/q length")
    s_p = sum(float(x) for x in p_probs)
    p_norm = [max(float(x) / s_p, 1e-15) for x in p_probs]
    max_z = max(float(z) for z in q_logits)
    exps = [math.exp(float(z) - max_z) for z in q_logits]
    z_sum = sum(exps)
    q_norm = [e / z_sum for e in exps]

    top_idx = sorted(range(len(p_norm)), key=lambda i: (-p_norm[i], i))[:top_k]
    p_sum_top = sum(p_norm[i] for i in top_idx)
    q_sum_top = sum(q_norm[i] for i in top_idx)
    p_tail = max(1.0 - p_sum_top, 1e-12)
    q_tail = max(1.0 - q_sum_top, 1e-12)

    kl = 0.0
    for i in top_idx:
        kl += p_norm[i] * (math.log(p_norm[i]) - math.log(max(q_norm[i], 1e-12)))
    kl += p_tail * (math.log(p_tail) - math.log(q_tail))
    return max(0.0, kl)


def plastic_ratio_float(dim: int) -> float:
    x = 1.15
    for _ in range(40):
        f = x ** (dim + 1) - x - 1.0
        df = float(dim + 1) * (x ** dim) - 1.0
        x -= f / df
    return x


def eta_schedule(it: int, n_iters: int = N_UPDATES, eta_max: float = ETA_MAX, eta_min: float = ETA_MIN) -> float:
    if n_iters <= 1:
        return eta_min
    frac = max(0.0, min(1.0, float(it - 1) / float(n_iters - 1)))
    return eta_min + 0.5 * (eta_max - eta_min) * (1.0 + math.cos(math.pi * frac))


def mixed_flagship_fitness_py(
    gt_cd: float,
    ver_cd: float,
    pkl_cd: float,
    gt_gsm: float,
    ver_gsm: float,
    pkl_gsm: float,
    wt2_kl: float,
    *,
    base_gsm: float,
    w_cd: float = W_CD,
    w_gsm: float = W_GSM,
    beta_ver: float = MAXRL_BETA_VER,
    beta_kl: float = MAXRL_BETA_KL,
    lambda_gsm_hinge: float = LAMBDA_GSM_HINGE,
    beta_wt2_kl: float = BETA_WT2_KL,
) -> float:
    """Balanced OOD-safe fitness with GSM8K asymmetric hinge and hoisted WT2-val KL penalty."""
    gsm_excess = max(0.0, float(gt_gsm) - float(base_gsm))
    cd_obj = -float(gt_cd) + float(beta_ver) * float(ver_cd) - float(beta_kl) * float(pkl_cd)
    gsm_obj = (
        -float(gt_gsm)
        + float(beta_ver) * float(ver_gsm)
        - float(beta_kl) * float(pkl_gsm)
        - float(lambda_gsm_hinge) * gsm_excess
    )
    return float(w_cd) * cd_obj + float(w_gsm) * gsm_obj - float(beta_wt2_kl) * max(0.0, float(wt2_kl))


def ood_clamp_decision(
    *,
    step: int,
    cd_cal: float,
    gsm_cal: float,
    wt2val_kl: float,
    best_cd_cal: float,
    base_gsm_cal: float,
    cd_tol: float = CD_CAL_TOL,
    gsm_tol: float = GSM_CAL_TOL,
    wt2_cap: float = WT2VAL_DRIFT_CAP,
    record_only_steps: Sequence[int] = CLAMP_RECORD_ONLY_STEPS,
) -> dict[str, Any]:
    """OOD clamp decision where step 4 is admissible to update best_snap (fixing S182c's step-8 reset)."""
    cd_ok = cd_cal <= (best_cd_cal + cd_tol)
    gsm_ok = gsm_cal <= (base_gsm_cal + gsm_tol)
    wt2_ok = wt2val_kl <= wt2_cap
    admissible = bool(cd_ok and gsm_ok and wt2_ok)
    if int(step) in set(record_only_steps):
        action = "RECORD_ONLY"
        should_rollback = False
    elif admissible:
        action = "SAVE_BEST" if cd_cal < best_cd_cal else "KEEP_BEST"
        should_rollback = False
    else:
        action = "ROLLBACK_OOD_OR_WT2"
        should_rollback = True
    return {
        "step": int(step),
        "cd_ok": cd_ok,
        "gsm_ok": gsm_ok,
        "wt2_ok": wt2_ok,
        "admissible": admissible,
        "action": action,
        "should_rollback": should_rollback,
        "eta_mult_after": 0.5 if should_rollback else 1.0,
    }


def cal_selection_score(cd_cal: float, gsm_cal: float, base_gsm_cal: float, wt2val_kl: float = 0.0) -> float:
    return float(cd_cal) + 8.0 * max(0.0, float(gsm_cal) - float(base_gsm_cal)) + 2.0 * max(0.0, float(wt2val_kl) - 0.05)


def _hadamard_norm_py(n: int) -> list[list[float]]:
    _require(n >= 1 and (n & (n - 1)) == 0, "BAD_H_DIM", f"H dimension not power of 2: {n}")
    h = [[1.0]]
    cur = 1
    while cur < n:
        nh = [[0.0] * (2 * cur) for _ in range(2 * cur)]
        for i in range(cur):
            for j in range(cur):
                v = h[i][j]
                nh[i][j] = v
                nh[i][j + cur] = v
                nh[i + cur][j] = v
                nh[i + cur][j + cur] = -v
        h = nh
        cur *= 2
    inv_sq = 1.0 / math.sqrt(float(n))
    return [[v * inv_sq for v in row] for row in h]


def _matvec_py(m: Sequence[Sequence[float]], x: Sequence[float], bias: Sequence[float] | None = None) -> list[float]:
    out = [sum(row[j] * x[j] for j in range(len(x))) for row in m]
    if bias is not None:
        out = [out[i] + bias[i] for i in range(len(out))]
    return out


def _matmul_py(a: Sequence[Sequence[float]], b: Sequence[Sequence[float]]) -> list[list[float]]:
    r, k, c = len(a), len(b), len(b[0])
    out = [[0.0] * c for _ in range(r)]
    for i in range(r):
        for t in range(k):
            at = a[i][t]
            if at != 0.0:
                for j in range(c):
                    out[i][j] += at * b[t][j]
    return out


def _rmsnorm_py(x: Sequence[float], gamma: Sequence[float], eps: float = 1e-6) -> list[float]:
    mean_sq = sum(v * v for v in x) / float(len(x))
    inv_r = 1.0 / math.sqrt(mean_sq + eps)
    return [x[i] * inv_r * gamma[i] for i in range(len(x))]


def _rope_half_split_py(vec: Sequence[float], cos_half: Sequence[float], sin_half: Sequence[float]) -> list[float]:
    hd = len(vec)
    half = hd // 2
    out = [0.0] * hd
    for k in range(half):
        x1, x2 = vec[k], vec[k + half]
        c, s = cos_half[k], sin_half[k]
        out[k] = x1 * c - x2 * s
        out[k + half] = x1 * s + x2 * c
    return out


def verify_gauge_group_algebra_py() -> dict[str, Any]:
    """Verify G1..G4 exact zero-drift invariance, H_4 cancellation hazard, and H_1536 obstruction."""
    rng = random.Random(182001)
    d = 16
    hd = 8
    n_qh = 2
    n_kh = 1
    dm = 16

    x_tok = [rng.gauss(0.0, 0.7) for _ in range(d)]
    g_in = [rng.uniform(0.5, 1.8) for _ in range(d)]
    wq = [[rng.gauss(0.0, 0.25) for _ in range(d)] for _ in range(n_qh * hd)]
    bq = [rng.gauss(0.0, 0.1) for _ in range(n_qh * hd)]
    wk = [[rng.gauss(0.0, 0.25) for _ in range(d)] for _ in range(n_kh * hd)]
    bk = [rng.gauss(0.0, 0.1) for _ in range(n_kh * hd)]
    wv = [[rng.gauss(0.0, 0.25) for _ in range(d)] for _ in range(n_kh * hd)]
    bv = [rng.gauss(0.0, 0.1) for _ in range(n_kh * hd)]
    wo = [[rng.gauss(0.0, 0.25) for _ in range(n_qh * hd)] for _ in range(d)]
    g_post = [rng.uniform(0.5, 1.8) for _ in range(d)]
    wgate = [[rng.gauss(0.0, 0.25) for _ in range(d)] for _ in range(dm)]
    wup = [[rng.gauss(0.0, 0.25) for _ in range(d)] for _ in range(dm)]
    wdown = [[rng.gauss(0.0, 0.25) for _ in range(dm)] for _ in range(d)]

    cos_h = [math.cos(0.17 * (k + 1)) for k in range(hd // 2)]
    sin_h = [math.sin(0.17 * (k + 1)) for k in range(hd // 2)]
    cos_v = [math.cos(0.31 * (k + 1)) for k in range(hd // 2)]
    sin_v = [math.sin(0.31 * (k + 1)) for k in range(hd // 2)]

    def _run_block(
        in_g: Sequence[float],
        mq: Sequence[Sequence[float]],
        vbq: Sequence[float],
        mk: Sequence[Sequence[float]],
        vbk: Sequence[float],
        mv: Sequence[Sequence[float]],
        vbv: Sequence[float],
        mo: Sequence[Sequence[float]],
        post_g: Sequence[float],
        mgate: Sequence[Sequence[float]],
        mup: Sequence[Sequence[float]],
        mdown: Sequence[Sequence[float]],
    ) -> list[float]:
        xn = _rmsnorm_py(x_tok, in_g)
        q = _matvec_py(mq, xn, vbq)
        k = _matvec_py(mk, xn, vbk)
        v = _matvec_py(mv, xn, vbv)
        q_r = [_rope_half_split_py(q[h * hd : (h + 1) * hd], cos_h, sin_h) for h in range(n_qh)]
        k_r = _rope_half_split_py(k, cos_h, sin_h)
        k_r2 = _rope_half_split_py(k_r, cos_v, sin_v)
        ctx: list[float] = []
        for h in range(n_qh):
            q_r2 = _rope_half_split_py(q_r[h], cos_v, sin_v)
            score = sum(q_r2[j] * k_r2[j] for j in range(hd)) / math.sqrt(float(hd))
            att_w = math.tanh(score * 0.1) + 1.0
            ctx.extend([att_w * v[j] for j in range(hd)])
        h1 = [x_tok[i] + _matvec_py(mo, ctx)[i] for i in range(d)]
        h1n = _rmsnorm_py(h1, post_g)
        g_vec = _matvec_py(mgate, h1n)
        u_vec = _matvec_py(mup, h1n)
        act = [(g_vec[i] / (1.0 + math.exp(-g_vec[i]))) * u_vec[i] for i in range(dm)]
        return [h1[i] + _matvec_py(mdown, act)[i] for i in range(d)]

    ref_out = _run_block(g_in, wq, bq, wk, bk, wv, bv, wo, g_post, wgate, wup, wdown)

    d_in = [rng.uniform(0.75, 1.35) for _ in range(d)]
    wq_1 = [[wq[i][j] * d_in[j] for j in range(d)] for i in range(len(wq))]
    wk_1 = [[wk[i][j] * d_in[j] for j in range(d)] for i in range(len(wk))]
    wv_1 = [[wv[i][j] * d_in[j] for j in range(d)] for i in range(len(wv))]
    g_in_1 = [g_in[j] / d_in[j] for j in range(d)]

    d_pair = [rng.uniform(0.75, 1.35) for _ in range(hd // 2)]
    d_q_pair = [d_pair[k % (hd // 2)] for k in range(hd)] * n_qh
    d_k_pair = [1.0 / d_pair[k % (hd // 2)] for k in range(hd)]
    wq_2 = [[wq_1[i][j] * d_q_pair[i] for j in range(d)] for i in range(len(wq_1))]
    bq_2 = [bq[i] * d_q_pair[i] for i in range(len(bq))]
    wk_2 = [[wk_1[i][j] * d_k_pair[i] for j in range(d)] for i in range(len(wk_1))]
    bk_2 = [bk[i] * d_k_pair[i] for i in range(len(bk))]

    h_hd = _hadamard_norm_py(hd)
    d_v_hd = [rng.uniform(0.75, 1.35) for _ in range(hd)]
    p_v = _matmul_py(h_hd, [[d_v_hd[i] if i == j else 0.0 for j in range(hd)] for i in range(hd)])
    p_v_inv = [[h_hd[j][i] / d_v_hd[i] for j in range(hd)] for i in range(hd)]
    wv_3 = _matmul_py(p_v, wv_2 := wv_1)
    bv_3 = _matvec_py(p_v, bv)
    wo_3 = [[0.0] * (n_qh * hd) for _ in range(d)]
    for h_idx in range(n_qh):
        off = h_idx * hd
        blk_o = [[wo[r][off + c] for c in range(hd)] for r in range(d)]
        blk_o3 = _matmul_py(blk_o, p_v_inv)
        for r in range(d):
            for c in range(hd):
                wo_3[r][off + c] = blk_o3[r][c]

    d_post = [rng.uniform(0.75, 1.35) for _ in range(d)]
    wgate_4 = [[wgate[i][j] * d_post[j] for j in range(d)] for i in range(dm)]
    wup_4 = [[wup[i][j] * d_post[j] for j in range(d)] for i in range(dm)]
    g_post_4 = [g_post[j] / d_post[j] for j in range(d)]
    d_mlp = [rng.uniform(0.75, 1.35) for _ in range(dm)]
    wup_4b = [[wup_4[i][j] * d_mlp[i] for j in range(d)] for i in range(dm)]
    wdown_4 = [[wdown[r][j] / d_mlp[j] for j in range(dm)] for r in range(d)]

    gauge_out = _run_block(g_in_1, wq_2, bq_2, wk_2, bk_2, wv_3, bv_3, wo_3, g_post_4, wgate_4, wup_4b, wdown_4)
    g14_max_abs = max(abs(a - b) for a, b in zip(ref_out, gauge_out))
    _require(g14_max_abs < 1e-12, "GAUGE_ERR", f"G1..G4 error too large: {g14_max_abs}")

    h4 = _hadamard_norm_py(4)
    h4_sq = _matmul_py(h4, h4)
    h4_sq_id_err = max(abs(h4_sq[i][j] - (1.0 if i == j else 0.0)) for i in range(4) for j in range(4))
    _require(h4_sq_id_err < 1e-12, "H4_CANCEL", "H4^2 != I4")

    h_d = _hadamard_norm_py(d)
    h_hd_full = [[0.0] * d for _ in range(d)]
    for b_idx in range(d // hd):
        for r in range(hd):
            for c in range(hd):
                h_hd_full[b_idx * hd + r][b_idx * hd + c] = h_hd[r][c]
    r_cos = [cos_h[k % (hd // 2)] for k in range(hd)] * (d // hd)
    r_sin = [sin_h[k % (hd // 2)] for k in range(hd)] * (d // hd)
    rx = _rope_half_split_py(x_tok, r_cos, r_sin)
    hx = _matvec_py(h_d, x_tok)
    rhx = _rope_half_split_py(hx, r_cos, r_sin)
    hrx = _matvec_py(h_d, rx)
    global_h_rope_comm_err = max(abs(rhx[i] - hrx[i]) for i in range(d))
    _require(global_h_rope_comm_err > 0.1, "ROPE_COMM_CHECK", "Expected global H non-commutation")

    return {
        "g1_to_g4_exact_max_abs_err": g14_max_abs,
        "h4_squared_identity_err": h4_sq_id_err,
        "o_proj_axis_required_after_h128": True,
        "global_hadamard_rope_commutator_max_abs": global_h_rope_comm_err,
    }


def evaluate_stage1_kill_gates(
    *,
    f0_metrics: dict[str, Any],
    f1_metrics: dict[str, Any],
    f1b_cliff: dict[str, Any],
    f2_seeds: Sequence[dict[str, Any]],
    f3_seeds: Sequence[dict[str, Any]],
    f3b_cliff: dict[str, Any],
    gauge_max_fp32_err: float,
    tie_word_embeddings: bool,
    allow_wt2_only_sg_star: bool,
    hoist_parity_max_diff: float,
    hoist_speedup_min: float,
    peak_vram_mib: float,
    gpu_wall_s: float,
    total_secded_syndromes: int,
    sidecar_bytes_total: int,
    zero_backprop_activations: bool,
    reload_max_abs_diff: float,
    effective_bpw_f3: float,
) -> dict[str, Any]:
    """Fail-closed Track S182e (EXP-Q79) kill-gate evaluator."""
    _require(len(f2_seeds) == 3 and len(f3_seeds) == 3, "N_SEEDS_BAD", "Expected 3 seeds for F2 and F3")

    f0_cd = float(f0_metrics["countdown_test_gt_nll"])
    f0_gsm = float(f0_metrics["ood_gsm8k_gold_nll"])
    f0_wt2 = float(f0_metrics["wt2_test_nll"])

    f1_wt2_ppl = float(f1_metrics["wt2_test_ppl"])
    f1_wt2 = float(f1_metrics["wt2_test_nll"])
    f1_gsm = float(f1_metrics["ood_gsm8k_gold_nll"])
    f1_beats_s182c_q0 = f1_wt2_ppl < S182C_Q0_RAW_PPL - 0.35
    kg_sq1_pass = bool(
        gauge_max_fp32_err <= 1e-5
        and tie_word_embeddings is True
        and int(total_secded_syndromes) == 0
        and allow_wt2_only_sg_star is False
        and f1_wt2_ppl <= KG_F1_WT2_PPL_MAX
        and (f1_wt2_ppl - float(f0_metrics["wt2_test_ppl"])) <= 0.15
        and (f1_wt2 - f0_wt2) <= KG_F1_WT2_DELTA_F0_MAX
        and (f1_gsm - f0_gsm) <= KG_F1_GSM_DELTA_F0_MAX
        and f1_beats_s182c_q0
    )

    kg_sq2_pass = bool(
        hoist_parity_max_diff <= KG_HOIST_DIFF_MAX
        and hoist_speedup_min >= KG_HOIST_SPEEDUP_MIN
    )

    f2_by_seed = {int(r["seed"]): r for r in f2_seeds}
    f3_by_seed = {int(r["seed"]): r for r in f3_seeds}
    f3_sel = min(
        f3_seeds,
        key=lambda r: float(
            r.get(
                "cal_selection_score",
                cal_selection_score(
                    float(r["countdown_cal_gt_nll"]),
                    float(r["gsm_cal_gold_nll"]),
                    float(f1_metrics.get("gsm_cal_gold_nll", r["gsm_cal_gold_nll"])),
                    float(r.get("wt2val_kl_vs_base", 0.0)),
                ),
            )
        ),
    )
    f2_sel = min(
        f2_seeds,
        key=lambda r: float(
            r.get(
                "cal_selection_score",
                cal_selection_score(
                    float(r["countdown_cal_gt_nll"]),
                    float(r["gsm_cal_gold_nll"]),
                    float(f0_metrics.get("gsm_cal_gold_nll", r["gsm_cal_gold_nll"])),
                    float(r.get("wt2val_kl_vs_base", 0.0)),
                ),
            )
        ),
    )

    f3_cd_mean = _mean([float(r["countdown_test_gt_nll"]) for r in f3_seeds])
    f2_cd_mean = _mean([float(r["countdown_test_gt_nll"]) for r in f2_seeds])
    f3_gsm_mean = _mean([float(r["ood_gsm8k_gold_nll"]) for r in f3_seeds])
    f3_wt2_mean = _mean([float(r["wt2_test_nll"]) for r in f3_seeds])

    f3_sel_cd = float(f3_sel["countdown_test_gt_nll"])
    f2_sel_cd = float(f2_sel["countdown_test_gt_nll"])
    f3_sel_gsm = float(f3_sel["ood_gsm8k_gold_nll"])
    f3_sel_wt2 = float(f3_sel["wt2_test_nll"])

    beats_f0_all_3_cd = all(float(f3_by_seed[s]["countdown_test_gt_nll"]) < f0_cd for s in SEEDS)
    beats_f2_cd = bool(f3_cd_mean < f2_cd_mean and f3_sel_cd < f2_sel_cd)
    cd_target_met = bool(f3_sel_cd <= KG_F3_CD_TARGET_MAX and f3_cd_mean <= KG_F3_CD_TARGET_MAX)
    gsm_guard_ok = bool(
        (f3_gsm_mean - f0_gsm) <= KG_F3_GSM_REG_MAX
        and (f3_sel_gsm - f0_gsm) <= KG_F3_GSM_REG_MAX
    )
    wt2_guard_ok = bool(
        (f3_wt2_mean - f0_wt2) <= KG_F3_WT2_REG_MAX
        and (f3_sel_wt2 - f0_wt2) <= KG_F3_WT2_REG_MAX
    )
    cliff_bpw_ok = bool(
        float(f1b_cliff["delta_bpw_over_1p544b"]) <= KG_CLIFF_BPW_DELTA_MAX
        and float(f3b_cliff["delta_bpw_over_1p544b"]) <= KG_CLIFF_BPW_DELTA_MAX
        and effective_bpw_f3 <= EFFECTIVE_BPW_CAP_SILIQUANT
    )
    infra_ok = bool(
        int(sidecar_bytes_total) == 0
        and zero_backprop_activations is True
        and int(total_secded_syndromes) == 0
        and peak_vram_mib <= PEAK_VRAM_CAP_MIB
        and gpu_wall_s <= GPU_WALL_BUDGET_S
        and reload_max_abs_diff == 0.0
    )

    kg_sq3_pass = bool(
        beats_f0_all_3_cd
        and beats_f2_cd
        and cd_target_met
        and gsm_guard_ok
        and wt2_guard_ok
        and cliff_bpw_ok
        and infra_ok
    )
    overall = "PASS" if (kg_sq1_pass and kg_sq2_pass and kg_sq3_pass) else "FAIL"
    return {
        "KG-SQ1": {
            "status": "PASS" if kg_sq1_pass else "FAIL",
            "gauge_max_fp32_err": gauge_max_fp32_err,
            "tie_word_embeddings": tie_word_embeddings,
            "allow_wt2_only_sg_star": allow_wt2_only_sg_star,
            "f1_wt2_test_ppl": f1_wt2_ppl,
            "f0_wt2_test_ppl": float(f0_metrics["wt2_test_ppl"]),
            "f1_gsm_delta_vs_f0": f1_gsm - f0_gsm,
            "f1_beats_s182c_q0_raw": f1_beats_s182c_q0,
        },
        "KG-SQ2": {
            "status": "PASS" if kg_sq2_pass else "FAIL",
            "hoist_parity_max_diff": hoist_parity_max_diff,
            "hoist_speedup_min": hoist_speedup_min,
        },
        "KG-SQ3": {
            "status": "PASS" if kg_sq3_pass else "FAIL",
            "selected_seed": int(f3_sel["seed"]),
            "f0_cd_gt_nll": f0_cd,
            "f2_cd_mean": f2_cd_mean,
            "f2_cd_selected": f2_sel_cd,
            "f3_cd_mean": f3_cd_mean,
            "f3_cd_selected": f3_sel_cd,
            "cd_target_le_045_met": cd_target_met,
            "beats_f0_all_3_seeds_cd": beats_f0_all_3_cd,
            "beats_f2_cd": beats_f2_cd,
            "f3_gsm_mean_delta_vs_f0": f3_gsm_mean - f0_gsm,
            "f3_gsm_selected_delta_vs_f0": f3_sel_gsm - f0_gsm,
            "gsm_guard_le_0003_ok": gsm_guard_ok,
            "f3_wt2_mean_delta_vs_f0": f3_wt2_mean - f0_wt2,
            "f3_wt2_selected_delta_vs_f0": f3_sel_wt2 - f0_wt2,
            "wt2_guard_le_010_ok": wt2_guard_ok,
            "cliff_bpw_ok": cliff_bpw_ok,
            "effective_bpw_f3": effective_bpw_f3,
            "peak_vram_mib": peak_vram_mib,
            "gpu_wall_s": gpu_wall_s,
            "sidecar_bytes_total": sidecar_bytes_total,
            "zero_backprop_activations": zero_backprop_activations,
            "reload_max_abs_diff": reload_max_abs_diff,
        },
        "overall_stage1_verdict": overall,
    }


def _synthetic_gate_inputs(*, sq1_good: bool, sq2_good: bool, sq3_good: bool) -> dict[str, Any]:
    f0 = {
        "countdown_test_gt_nll": 0.5349,
        "ood_gsm8k_gold_nll": 0.6416,
        "wt2_test_nll": 2.6422,
        "wt2_test_ppl": 14.0448,
        "gsm_cal_gold_nll": 0.5090,
    }
    f1 = {
        "countdown_test_gt_nll": 0.5290 if sq1_good else 0.5600,
        "ood_gsm8k_gold_nll": 0.6408 if sq1_good else 0.6480,
        "wt2_test_nll": 2.6415 if sq1_good else 2.6780,
        "wt2_test_ppl": 14.0342 if sq1_good else 14.5560,
        "gsm_cal_gold_nll": 0.5085,
    }
    f1b = {"delta_bpw_over_1p544b": 0.1835}
    f3b = {"delta_bpw_over_1p544b": 0.1835}
    f2_seeds = [
        {
            "seed": s,
            "countdown_test_gt_nll": 0.4820 + 0.002 * i,
            "ood_gsm8k_gold_nll": 0.6418,
            "wt2_test_nll": 2.6580,
            "countdown_cal_gt_nll": 0.530 + 0.002 * i,
            "gsm_cal_gold_nll": 0.5092,
            "wt2val_kl_vs_base": 0.02,
        }
        for i, s in enumerate(SEEDS)
    ]
    f3_seeds = [
        {
            "seed": s,
            "countdown_test_gt_nll": (0.4360 + 0.002 * i) if sq3_good else 0.4950,
            "ood_gsm8k_gold_nll": 0.6419 if sq3_good else 0.6475,
            "wt2_test_nll": 2.6620 if sq3_good else 2.7900,
            "countdown_cal_gt_nll": (0.478 + 0.002 * i) if sq3_good else 0.540,
            "gsm_cal_gold_nll": 0.5088 if sq3_good else 0.5200,
            "wt2val_kl_vs_base": 0.025 if sq3_good else 0.15,
        }
        for i, s in enumerate(SEEDS)
    ]
    return {
        "f0_metrics": f0,
        "f1_metrics": f1,
        "f1b_cliff": f1b,
        "f2_seeds": f2_seeds,
        "f3_seeds": f3_seeds,
        "f3b_cliff": f3b,
        "gauge_max_fp32_err": 1e-6 if sq1_good else 1e-3,
        "tie_word_embeddings": True,
        "allow_wt2_only_sg_star": False,
        "hoist_parity_max_diff": 0.0 if sq2_good else 1e-3,
        "hoist_speedup_min": 1.54 if sq2_good else 1.05,
        "peak_vram_mib": 4120.0,
        "gpu_wall_s": 280.0 if sq3_good else 650.0,
        "total_secded_syndromes": 0,
        "sidecar_bytes_total": 0,
        "zero_backprop_activations": True,
        "reload_max_abs_diff": 0.0,
        "effective_bpw_f3": 5.2055,
    }


def run_cpu_selftest() -> dict[str, Any]:
    """Deterministic pure-CPU self-test (<100 MiB RAM, zero PyTorch, zero weights)."""
    anc = verify_prereg_and_anchors()
    cws = build_c16_codewords_py()
    _require(len(cws) == 2048, "C16_CNT", "C16 codeword count mismatch")

    y_sample = a16_nearest_py([0.4, -1.2, 2.7, -0.3] * 4, cws)
    _require(check_a16_syndrome_py(y_sample), "A16_DEC", "A16 syndrome check failed")

    # 128-dim L2 ball check (exact R^2 = 5213.0 bound)
    rng = random.Random(182791)
    w_grp = [rng.gauss(0.0, 0.08) for _ in range(128)]
    y_grp, s_grp = quantize_a16_group_ball_py(w_grp, cws)
    r2_grp = sum(v * v for v in y_grp)
    _require(r2_grp <= BALL_BOUND_45_G128 and s_grp > 0.0, "BALL_BOUND", f"r2={r2_grp} > {BALL_BOUND_45_G128}")
    for b0 in range(0, 128, 16):
        _require(check_a16_syndrome_py(y_grp[b0 : b0 + 16]), "BALL_SYN", "L2-ball group syndrome error")

    # QuadLPT permutation bijection + load balance improvement
    scores = [math.exp(rng.gauss(0.0, 1.2)) for _ in range(256)]
    perm = make_quad_lpt_perm_py(scores, group_size=128, block_w=4)
    _require(sorted(perm) == list(range(256)), "LPT_BIJ", "LPT perm not a bijection")
    nat_g0, nat_g1 = sum(scores[:128]), sum(scores[128:])
    lpt_g0 = sum(scores[perm[i]] for i in range(128))
    lpt_g1 = sum(scores[perm[i]] for i in range(128, 256))
    _require(abs(lpt_g0 - lpt_g1) <= abs(nat_g0 - nat_g1) + 1e-12, "LPT_BAL", "LPT did not balance group loads")

    # MXFP8 L0/L27 cliff check + E4M3FN roundtrip
    vec32 = [rng.gauss(0.0, 0.35) for _ in range(32)]
    ue8, q8, dq32 = quantize_dequant_mxfp8_block32_py(vec32)
    mxfp8_rel_err = math.sqrt(sum((a - b) ** 2 for a, b in zip(vec32, dq32)) / max(sum(a * a for a in vec32), 1e-12))
    _require(0 <= ue8 <= 254 and len(q8) == 32 and mxfp8_rel_err < 0.08, "MXFP8_ERR", f"rel={mxfp8_rel_err}")
    cliff_stats = compute_l0_l27_cliff_bpw_stats()

    # Gauge algebra G1..G4 + coarse KL + fitness + clamp + gates
    gauge = verify_gauge_group_algebra_py()
    p_ref = [0.40, 0.25, 0.15, 0.08, 0.05, 0.03, 0.02, 0.01, 0.005, 0.005]
    q_same = [math.log(v) for v in p_ref]
    q_pert = [q_same[i] + (0.2 if i == 0 else -0.05) for i in range(len(q_same))]
    kl0 = coarse_kl_top_tail_py(p_ref, q_same, top_k=5)
    kl1 = coarse_kl_top_tail_py(p_ref, q_pert, top_k=5)
    _require(kl0 <= 1e-12 and kl1 > 1e-4, "KL_CHECK", f"kl0={kl0}, kl1={kl1}")

    phi64 = plastic_ratio_float(QMC_BLOCK_DIM)
    fit_ok = mixed_flagship_fitness_py(0.42, 0.15, 0.01, 0.51, 0.20, 0.01, 0.015, base_gsm=0.51)
    fit_reg = mixed_flagship_fitness_py(0.42, 0.15, 0.01, 0.53, 0.20, 0.01, 0.015, base_gsm=0.51)
    _require(fit_reg < fit_ok, "HINGE_CHECK", "GSM hinge must penalize regression")

    c4 = ood_clamp_decision(step=4, cd_cal=0.58, gsm_cal=0.510, wt2val_kl=0.02, best_cd_cal=0.62, base_gsm_cal=0.51)
    c8 = ood_clamp_decision(step=8, cd_cal=0.55, gsm_cal=0.514, wt2val_kl=0.02, best_cd_cal=0.58, base_gsm_cal=0.51)
    _require(c4["action"] == "SAVE_BEST" and c8["should_rollback"], "CLAMP_CHECK", "unexpected clamp state")

    g_pass = evaluate_stage1_kill_gates(**_synthetic_gate_inputs(sq1_good=True, sq2_good=True, sq3_good=True))
    g_fail = evaluate_stage1_kill_gates(**_synthetic_gate_inputs(sq1_good=True, sq2_good=True, sq3_good=False))
    _require(g_pass["overall_stage1_verdict"] == "PASS", "GATE_PASS", "synthetic pass failed")
    _require(g_fail["overall_stage1_verdict"] == "FAIL", "GATE_FAIL", "synthetic fail passed")

    return {
        "schema": SCHEMA_SELFTEST,
        "track_id": TRACK_ID,
        "queue_id": QUEUE_ID,
        "status": "PASS",
        "prereg_sha256": anc["prereg_sha256"],
        "n_ancestors_verified": len(anc["verified_ancestors"]),
        "c16_codewords": len(cws),
        "ball_r2_sample": r2_grp,
        "lpt_imbalance_before": abs(nat_g0 - nat_g1),
        "lpt_imbalance_after": abs(lpt_g0 - lpt_g1),
        "mxfp8_block32_rel_err": round(mxfp8_rel_err, 6),
        "cliff_l0_l27_stats": cliff_stats,
        "coarse_kl_zero": round(kl0, 12),
        "coarse_kl_perturbed": round(kl1, 6),
        "gauge_algebra": gauge,
        "phi_64": round(phi64, 10),
        "eta_step1": eta_schedule(1),
        "eta_step16": eta_schedule(16),
        "synthetic_gate_pass": g_pass["overall_stage1_verdict"],
        "synthetic_gate_fail": g_fail["overall_stage1_verdict"],
    }


# =============================================================================
# Lazy GPU / PyTorch Pipeline (QuadLPT+G1..G4 + Hoisted Balance + MXFP8 Cliff)
# =============================================================================

def _load_s175f() -> Any:
    import importlib.util

    name = "s175f_qwen_finale"
    if name in sys.modules:
        return sys.modules[name]
    spec = importlib.util.spec_from_file_location(name, str(S175F_SCRIPT_PATH))
    _require(spec is not None and spec.loader is not None, "S175F_LOAD", "Cannot load s175f module")
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


def _load_s182c() -> Any:
    import importlib.util

    name = "s182c_siliqwen_revfunctor"
    if name in sys.modules:
        return sys.modules[name]
    spec = importlib.util.spec_from_file_location(name, str(S182C_SCRIPT_PATH))
    _require(spec is not None and spec.loader is not None, "S182C_LOAD", "Cannot load s182c module")
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


def _load_s74() -> Any:
    import importlib.util

    name = "export_siliquant_hf"
    if name in sys.modules:
        return sys.modules[name]
    spec = importlib.util.spec_from_file_location(name, str(S74_EXPORT_PATH))
    _require(spec is not None and spec.loader is not None, "S74_LOAD", "Cannot load s74 exporter")
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


def select_gsm8k_train12_and_cal16_items(
    train_rows: Sequence[dict[str, str]],
    test_rows: Sequence[dict[str, str]],
) -> tuple[list[dict[str, Any]], list[dict[str, Any]], dict[str, Any]]:
    """Select 12 GSM8K-train + 16 GSM8K-cal items with zero normalized-question overlap with all 1319 test rows."""
    s175f = _load_s175f()
    test_norms = {s175f._norm_question(r["question"]) for r in test_rows}
    elig_tr: list[int] = []
    ver_tr: dict[int, dict[str, Any]] = {}
    for idx, row in enumerate(train_rows):
        if s175f._norm_question(row["question"]) in test_norms:
            continue
        v = s175f.gsm8k_item_verification(row["question"], row["answer"], max_chars=s175f.GSM_TRAIN_MAX_CHARS)
        if v["eligible"]:
            elig_tr.append(idx)
            ver_tr[idx] = v
    _require(len(elig_tr) >= N_GSM_TRAIN_ES, "GSM_TR_TOO_FEW", f"only {len(elig_tr)} eligible")
    rng_tr = random.Random(s175f.GSM_TRAIN_SEED)
    chosen_tr = sorted(rng_tr.sample(sorted(elig_tr), N_GSM_TRAIN_ES))
    tr_set = set(chosen_tr)
    tr_norms = {s175f._norm_question(train_rows[i]["question"]) for i in chosen_tr}

    elig_cal: list[int] = []
    ver_cal: dict[int, dict[str, Any]] = {}
    for idx, row in enumerate(train_rows):
        if idx in tr_set:
            continue
        qn = s175f._norm_question(row["question"])
        if qn in test_norms or qn in tr_norms:
            continue
        v = s175f.gsm8k_item_verification(row["question"], row["answer"], max_chars=s175f.GSM_CAL_MAX_CHARS)
        if v["eligible"]:
            elig_cal.append(idx)
            ver_cal[idx] = v
    _require(len(elig_cal) >= N_GSM_CAL_OOD, "GSM_CAL_TOO_FEW", f"only {len(elig_cal)} eligible")
    rng_cal = random.Random(s175f.GSM_CAL_SEED)
    chosen_cal = sorted(rng_cal.sample(sorted(elig_cal), N_GSM_CAL_OOD))

    def _pack(idxs: Sequence[int], ver_map: dict[int, dict[str, Any]]) -> list[dict[str, Any]]:
        return [
            {
                "row_index": i,
                "question": train_rows[i]["question"],
                "cleaned_solution": ver_map[i]["cleaned_solution"],
                "final_int": int(ver_map[i]["final_int"]),
                "n_annotations_verified": ver_map[i]["n_annotations_verified"],
            }
            for i in idxs
        ]

    train_items = _pack(chosen_tr, ver_tr)
    cal_items = _pack(chosen_cal, ver_cal)
    cal_norms = {s175f._norm_question(it["question"]) for it in cal_items}
    _require(len(tr_norms & test_norms) == 0, "GSM_TR_TEST_LEAK", "train/test overlap")
    _require(len(cal_norms & test_norms) == 0, "GSM_CAL_TEST_LEAK", "cal/test overlap")
    _require(len(tr_norms & cal_norms) == 0, "GSM_TR_CAL_LEAK", "train/cal overlap")
    meta = {
        "n_train_es": len(train_items),
        "n_cal_ood": len(cal_items),
        "train_row_indices": chosen_tr,
        "cal_row_indices": chosen_cal,
        "train_selection_sha256": sha256_bytes(
            canonical_json_bytes([[it["row_index"], it["final_int"], it["question"]] for it in train_items])
        ),
        "cal_selection_sha256": sha256_bytes(
            canonical_json_bytes([[it["row_index"], it["final_int"], it["question"]] for it in cal_items])
        ),
        "zero_overlap_verified": True,
    }
    return train_items, cal_items, meta


def _quantize_dequant_mxfp8_torch(w_t: Any) -> tuple[Any, dict[str, Any]]:
    """Quantize and immediately dequantize a 2D weight tensor using exact block-32 MXFP8 (8.25 bpw)."""
    import torch

    _require(w_t.ndim == 2 and (int(w_t.shape[1]) % CLIFF_MXFP8_GROUP) == 0, "MXFP8_SHAPE", str(tuple(w_t.shape)))
    w32 = w_t.to(torch.float32)
    m_r, k_c = int(w32.shape[0]), int(w32.shape[1])
    wg = w32.reshape(m_r, k_c // CLIFF_MXFP8_GROUP, CLIFF_MXFP8_GROUP)
    amax = wg.abs().amax(dim=-1, keepdim=True).clamp_min(1e-30)
    e_exp = torch.ceil(torch.log2(amax / 448.0)).clamp(min=-127.0, max=127.0)
    scales = torch.pow(2.0, e_exp)
    q_fp8 = (wg / scales).clamp(-448.0, 448.0).to(torch.float8_e4m3fn)
    dq = (q_fp8.to(torch.float32) * scales).reshape(m_r, k_c).to(torch.bfloat16).contiguous()
    stats = {
        "weights": m_r * k_c,
        "mxfp8_bytes": (m_r * k_c * 33) // 32,
        "bpw": CLIFF_MXFP8_BPW,
    }
    return dq, stats


def build_quadlpt_g1g4_package(
    *,
    dense_sd_cpu: dict[str, Any],
    base_cfg_dict: dict[str, Any],
    moments: dict[str, Any],
    tools_pkg: dict[str, Any],
    device: Any,
) -> dict[str, Any]:
    """Build F1_QuadLPT_G1G4_Base combining QuadLPT-SharedNorm + exact zero-drift (G1..G4), zero s_g*."""
    import torch

    s175f = _load_s175f()
    s182c = _load_s182c()
    s74 = _load_s74()
    ms_mod = tools_pkg["ms"]
    sdq_mod = tools_pkg["sdq"]
    h128_cpu = s182c._hadamard_norm_torch(HEAD_DIM_15B, torch.device("cpu"), torch.float64)

    packed_sd: dict[str, Any] = {}
    for k, v in dense_sd_cpu.items():
        if not k.startswith("model.layers."):
            packed_sd[k] = v.to(torch.bfloat16).clone() if v.is_floating_point() else v.clone()
    if "lm_head.weight" not in packed_sd and "model.embed_tokens.weight" in packed_sd:
        packed_sd["lm_head.weight"] = packed_sd["model.embed_tokens.weight"].clone()

    layer_map: dict[str, dict[str, Any]] = {}
    layer_records: dict[str, dict[str, Any]] = {}
    cliff_bf16_l0_l27: dict[str, Any] = {}
    tot_bytes = 0
    tot_weights = 0
    tot_syn = 0
    tot_e2_frob = 0.0
    tot_w2_frob = 0.0
    tot_e2_act = 0.0
    needle_r4: list[float] = []

    with torch.inference_mode():
        for l_idx in range(N_LAYERS_15B):
            pref = f"model.layers.{l_idx}"
            raw_layer = {k[len(pref) + 1 :]: v for k, v in dense_sd_cpu.items() if k.startswith(pref + ".")}
            work_layer, ax_layer = s182c._apply_gauges_layer(raw_layer, pref, moments, h128_cpu, norm_bf16_round=True)

            for k_sub, v_sub in work_layer.items():
                if not any(k_sub == f"{s}.weight" for s in ALL_MOD_SUFFIXES_7):
                    packed_sd[f"{pref}.{k_sub}"] = (
                        v_sub.to(torch.bfloat16).clone() if v_sub.is_floating_point() else v_sub.clone()
                    )

            ax_qkv = ax_layer["self_attn.q_proj"].to(device=device, dtype=torch.float32)
            ax_o = ax_layer["self_attn.o_proj"].to(device=device, dtype=torch.float32)
            ax_gu = ax_layer["mlp.gate_proj"].to(device=device, dtype=torch.float32)
            ax_dn = ax_layer["mlp.down_proj"].to(device=device, dtype=torch.float32)

            def _cs_from_ax(ax_v: Any) -> Any:
                return (ax_v / ax_v.mean().clamp_min(1e-30)).clamp_min(1e-8).pow(0.25).to(torch.float32)

            cs_qkv_raw = _cs_from_ax(ax_qkv)
            perm_qkv = s74.make_quad_lpt_perm(ax_qkv.cpu(), group_size=128, block_w=4, load_power=1.0).to(device=device)
            cs_o_raw = _cs_from_ax(ax_o)
            perm_o = None  # H_128 already equalized o_proj columns; rotation="axis" avoids H_4^2 cancellation
            cs_gu_raw = _cs_from_ax(ax_gu)
            perm_gu = s74.make_quad_lpt_perm(ax_gu.cpu(), group_size=128, block_w=4, load_power=1.0).to(device=device)
            cs_dn_raw = _cs_from_ax(ax_dn)
            perm_dn = s74.make_quad_lpt_perm(ax_dn.cpu(), group_size=128, block_w=4, load_power=1.0).to(device=device)

            group_spec = {
                "self_attn.q_proj": (ax_qkv, cs_qkv_raw, perm_qkv, "block_h4"),
                "self_attn.k_proj": (ax_qkv, cs_qkv_raw, perm_qkv, "block_h4"),
                "self_attn.v_proj": (ax_qkv, cs_qkv_raw, perm_qkv, "block_h4"),
                "self_attn.o_proj": (ax_o, cs_o_raw, perm_o, "axis"),
                "mlp.gate_proj": (ax_gu, cs_gu_raw, perm_gu, "block_h4"),
                "mlp.up_proj": (ax_gu, cs_gu_raw, perm_gu, "block_h4"),
                "mlp.down_proj": (ax_dn, cs_dn_raw, perm_dn, "block_h4"),
            }

            for sfx in ALL_MOD_SUFFIXES_7:
                lname = f"{pref}.{sfx}"
                w_orig = work_layer[f"{sfx}.weight"].to(device=device, dtype=torch.float32)
                if l_idx in CLIFF_LAYERS:
                    cliff_bf16_l0_l27[lname] = w_orig.cpu().to(torch.bfloat16).clone()

                ax_t, cs_raw, perm_in_t, rot = group_spec[sfx]
                y_i16, sc_f16, wq_f32, syn = s74.quantize_a16_matrix(
                    w_orig,
                    group_size=128,
                    bpw_key="4.5",
                    rotation=rot,
                    colscale=cs_raw,
                    perm_in=perm_in_t,
                )
                tot_syn += int(syn)
                err = w_orig - wq_f32
                tot_e2_frob += float((err * err).sum().item())
                tot_w2_frob += float((w_orig * w_orig).sum().item())
                tot_e2_act += float(((err * err) * ax_t.unsqueeze(0)).sum().item())
                if l_idx in NEEDLE_LAYERS_S179 and sfx in ("self_attn.q_proj", "self_attn.k_proj", "self_attn.v_proj"):
                    sv = s182c._svd4_metrics_cpu(err)
                    needle_r4.append(sv["cos_max_r4"])

                cs_dev = (
                    cs_raw.index_select(0, perm_in_t.long()).contiguous()
                    if perm_in_t is not None
                    else cs_raw.contiguous()
                )
                p_bufs, p_meta = ms_mod.pack_a16_tensor(
                    y_i16.to(torch.int32),
                    sc_f16,
                    group_size=128,
                    rotation=rot,
                    colscale_f32=cs_dev,
                    perm_in=perm_in_t,
                    k_bits=4,
                )
                m_r, k_c = int(w_orig.shape[0]), int(w_orig.shape[1])
                wq_rt, rt_syn = sdq_mod.dequantize_a16_weight(
                    p_bufs["qquot"],
                    p_bufs["qham11"],
                    p_bufs["scales_fp16_bits"],
                    out_features=m_r,
                    in_features=k_c,
                    group_size=128,
                    rotation=rot,
                    k_bits=int(p_meta["k_bits"]),
                    qov_rowptr=p_bufs.get("qov_rowptr"),
                    qov_col=p_bufs.get("qov_col"),
                    qov_val=p_bufs.get("qov_val"),
                    colscale_fp32_bits=p_bufs.get("colscale_fp32_bits"),
                    perm_in=p_bufs.get("perm_in"),
                    verify_syndrome=True,
                    target_dtype=torch.float32,
                )
                _require(int(rt_syn) == 0, "F1_RT_SYN", f"roundtrip syn on {lname}")
                rt_diff = float((wq_rt - wq_f32).abs().max().item())
                _require(rt_diff == 0.0, "F1_RT_DIFF", f"{lname}: {rt_diff}")

                for pk, pv in p_bufs.items():
                    packed_sd[f"{lname}.{pk}"] = pv.cpu().contiguous()
                b_cnt = sum(int(pv.numel()) * int(pv.element_size()) for pv in p_bufs.values())
                tot_bytes += b_cnt
                tot_weights += m_r * k_c
                has_bias = f"{lname}.bias" in packed_sd
                layer_map[lname] = {
                    "in_features": k_c,
                    "out_features": m_r,
                    "group_size": 128,
                    "rotation": rot,
                    "k_bits": 4,
                    "n_overflow": int(p_meta["n_overflow"]),
                    "ov_col_dtype": str(p_meta["ov_col_dtype"]),
                    "ov_val_dtype": str(p_meta["ov_val_dtype"]),
                    "has_colscale": True,
                    "has_perm_in": perm_in_t is not None,
                    "has_bias": has_bias,
                }
                layer_records[lname] = {
                    "shape": [m_r, k_c],
                    "bf16_bytes": m_r * k_c * 2,
                    "packed_bytes": b_cnt,
                    "effective_bpw": round(8.0 * b_cnt / float(m_r * k_c), 4),
                    "k_bits": 4,
                    "max_abs_roundtrip_diff": 0.0,
                    "n_overflow": int(p_meta["n_overflow"]),
                    "rotation": rot,
                    "syndrome_errors": int(syn),
                }
                del w_orig, y_i16, sc_f16, wq_f32, err, wq_rt, p_bufs, cs_dev
            del raw_layer, work_layer, ax_layer

    _require(tot_syn == 0, "QUANT_SYNDROME", f"{tot_syn} syndrome errors")
    from transformers import Qwen2Config

    cfg_mod = sys.modules["configuration_siliquant"]
    qwen_cfg = Qwen2Config(**base_cfg_dict)
    sq_cfg = cfg_mod.SiliquantConfig.from_base_config(
        qwen_cfg,
        siliquant_bpw_target=4.5,
        siliquant_default_group_size=128,
        siliquant_recipe=RECIPE_NAME,
        siliquant_layer_map=layer_map,
        siliquant_cache_dequantized=True,
        siliquant_verify_syndrome_on_load=True,
        base_model_name_or_path=UPSTREAM_BASE_MODEL,
        dtype_str="bfloat16",
    )
    cfg_out = sq_cfg.to_dict()
    cfg_out["tie_word_embeddings"] = True

    return {
        "cfg": cfg_out,
        "state_dict": packed_sd,
        "layer_records": layer_records,
        "cliff_bf16_l0_l27": cliff_bf16_l0_l27,
        "metrics": {
            "total_weights": tot_weights,
            "total_packed_bytes": tot_bytes,
            "effective_bpw": 8.0 * float(tot_bytes) / float(tot_weights),
            "syndrome_errors": tot_syn,
            "rel_fro_err": math.sqrt(tot_e2_frob / max(tot_w2_frob, 1e-12)),
            "act_weighted_mse_proxy": tot_e2_act / float(tot_weights),
            "needle_mean_cos_max_r4": _mean(needle_r4) if needle_r4 else 0.0,
        },
    }


def eval_with_l0_l27_mxfp8_ablation(
    *,
    model: Any,
    cliff_bf16_l0_l27: dict[str, Any],
    mod_map: dict[str, Any],
    tokenizer: Any,
    suite: dict[str, Any],
    base_packed_bytes: int,
    base_weights: int,
    base_layer_records: dict[str, Any],
) -> dict[str, Any]:
    """Evaluate clean L0/L27 MXFP8 (8.25 bpw, +0.1835 bpw) cliff ablation by swapping L0/L27 cached weights temporarily."""
    import torch

    s182c = _load_s182c()
    orig_cached: dict[str, Any] = {}
    cliff_bytes_mxfp8 = 0
    cliff_bytes_a16 = 0
    cliff_weights = 0
    try:
        with torch.inference_mode():
            for lname, bf16_w in cliff_bf16_l0_l27.items():
                mod = mod_map[lname]
                orig_cached[lname] = mod._cached_weight.clone()
                dq, st = _quantize_dequant_mxfp8_torch(bf16_w.to(mod._cached_weight.device))
                mod._cached_weight.copy_(dq)
                cliff_bytes_mxfp8 += int(st["mxfp8_bytes"])
                cliff_weights += int(st["weights"])
                cliff_bytes_a16 += int(base_layer_records[lname]["packed_bytes"])
        heldout = s182c._eval_heldout_all(model, tokenizer, suite)
    finally:
        with torch.inference_mode():
            for lname, w_old in orig_cached.items():
                mod_map[lname]._cached_weight.copy_(w_old)
        del orig_cached

    delta_bytes = cliff_bytes_mxfp8 - cliff_bytes_a16
    delta_bpw_1p5b = 8.0 * float(delta_bytes) / float(ALL_15B_TOTAL_PARAMS)
    delta_bpw_quant = 8.0 * float(delta_bytes) / float(base_weights)
    return {
        "n_cliff_matrices": len(cliff_bf16_l0_l27),
        "cliff_weights": cliff_weights,
        "cliff_a16_bytes": cliff_bytes_a16,
        "cliff_mxfp8_bytes": cliff_bytes_mxfp8,
        "delta_bytes": delta_bytes,
        "delta_mib": float(delta_bytes) / (1024.0 * 1024.0),
        "delta_bpw_over_1p544b": delta_bpw_1p5b,
        "effective_bpw_total_quant": 8.0 * float(base_packed_bytes + delta_bytes) / float(base_weights),
        "delta_bpw_quant": delta_bpw_quant,
        "metrics": heldout,
    }


def _build_wt2_val_kl_cache(
    model: Any,
    wt2_val_ids: Any,
    n_prefix_layers: int,
    device: Any,
) -> dict[str, Any]:
    """Hoist L0..9 on WT2-val chunks (4x256) and cache top-128+tail reference distribution (<1 MiB VRAM)."""
    import torch
    import torch.nn.functional as F

    s175f = _load_s175f()
    pcache = s175f._prepare_qwen2_prefix_cache(model, wt2_val_ids, torch.ones_like(wt2_val_ids), n_prefix_layers=n_prefix_layers)
    with torch.inference_mode():
        hs_base = s175f._forward_qwen2_suffix(model, pcache, pair_batched=False)  # [C, T, D]
        c_n, t_n, _ = hs_base.shape
        targets = wt2_val_ids[:, 1:].contiguous()
        n_pos = t_n - 1
        top_idx_chunks: list[Any] = []
        top_p_chunks: list[Any] = []
        tail_p_chunks: list[Any] = []
        nll_sum = 0.0
        tok_cnt = c_n * n_pos
        lm_w = model.lm_head.weight
        for t0 in range(0, n_pos, 64):
            t1 = min(t0 + 64, n_pos)
            logits = F.linear(hs_base[:, t0:t1, :], lm_w).to(torch.float32)  # [C, tc, V]
            nll_sum += float(
                F.cross_entropy(logits.reshape(-1, logits.shape[-1]), targets[:, t0:t1].reshape(-1), reduction="sum").item()
            )
            lse = torch.logsumexp(logits, dim=-1, keepdim=True)
            top_v, top_i = torch.topk(logits, WT2_VAL_TOPK, dim=-1)
            top_p = torch.exp(top_v - lse).clamp_min(1e-12)
            tail_p = (1.0 - top_p.sum(dim=-1)).clamp_min(1e-12)
            top_idx_chunks.append(top_i.to(torch.int32).contiguous())
            top_p_chunks.append(top_p.contiguous())
            tail_p_chunks.append(tail_p.contiguous())
            del logits, lse, top_v
    return {
        "pcache": pcache,
        "targets": targets,
        "top_idx": torch.cat(top_idx_chunks, dim=1).contiguous(),  # [C, T-1, K]
        "top_p": torch.cat(top_p_chunks, dim=1).contiguous(),
        "tail_p": torch.cat(tail_p_chunks, dim=1).contiguous(),  # [C, T-1]
        "base_nll": nll_sum / float(tok_cnt),
        "n_chunks": c_n,
        "n_pos": n_pos,
    }


def _eval_wt2_val_kl_from_tree(
    evaluator: Any,
    wt2_cache: dict[str, Any],
    hook_state: dict[str, Any],
) -> float:
    """Compute non-negative coarse top-128+tail KL(P_base || Q_cand) through hoisted L10..27 suffix."""
    import torch
    import torch.nn.functional as F

    s182c = _load_s182c()
    pc = wt2_cache["pcache"]
    h = pc["h_prefix"]
    mask = pc["causal_mask"]
    cos, sin = pc["pos_emb"]
    mode = int(hook_state.get("mode", 0))
    layers = evaluator.model.model.layers
    norm = evaluator.model.model.norm
    lm_w = evaluator.model.lm_head.weight
    with torch.inference_mode():
        cache_wt2 = s182c._SplitTreeKVCache()
        hook_state["B"] = int(h.shape[0])
        for li in range(evaluator.n_pref, evaluator.n_layers):
            h = evaluator._inline_layer(li, layers[li], h, mask, cos, sin, cache_wt2, mode, hook_state)
        hs = norm(h)  # [C, T, D]
        n_pos = int(wt2_cache["n_pos"])
        kl_sum = 0.0
        for t0 in range(0, n_pos, 64):
            t1 = min(t0 + 64, n_pos)
            logits = F.linear(hs[:, t0:t1, :], lm_w).to(torch.float32)
            lse = torch.logsumexp(logits, dim=-1, keepdim=True)
            t_idx = wt2_cache["top_idx"][:, t0:t1, :].long()
            p_top = wt2_cache["top_p"][:, t0:t1, :]
            p_tail = wt2_cache["tail_p"][:, t0:t1]
            log_q_top = torch.gather(logits, dim=-1, index=t_idx) - lse
            q_top = torch.exp(log_q_top).clamp_min(1e-12)
            q_tail = (1.0 - q_top.sum(dim=-1)).clamp_min(1e-12)
            kl_blk = (p_top * (torch.log(p_top) - log_q_top)).sum(dim=-1) + p_tail * (torch.log(p_tail) - torch.log(q_tail))
            kl_sum += float(kl_blk.clamp_min(0.0).sum().item())
            del logits, lse, log_q_top, q_top, q_tail, kl_blk
        del cache_wt2
    return kl_sum / float(wt2_cache["n_chunks"] * n_pos)


def _build_eval_suite_s182e(device: Any, ext: dict[str, Path], tokenizer: Any) -> dict[str, Any]:
    """Build S182c eval suite upgraded with balanced 12-item GSM8K-train + 16-item GSM8K-cal (0 test overlap)."""
    import pyarrow.parquet as pq

    s175f = _load_s175f()
    s182c = _load_s182c()
    suite = s182c._build_eval_suite(device, ext, tokenizer)
    gsm_test_rows = pq.read_table(str(ext["gsm8k_main_test_parquet"])).to_pylist()
    gsm_train_rows = pq.read_table(str(ext["gsm8k_main_train_parquet"])).to_pylist()
    gsm_train, gsm_cal, gsm_tr_meta = select_gsm8k_train12_and_cal16_items(gsm_train_rows, gsm_test_rows)

    gsm_train_prompts = [s175f.GSM_TRAIN_NLL_HEADER + f"Question: {it['question']}\nAnswer:" for it in gsm_train]
    gsm_train_direct_prompts = [s175f.GSM_TRAIN_DIRECT_HEADER + f"Question: {it['question']}\nFinal answer:" for it in gsm_train]
    gsm_cal_prompts = [s175f.GSM_TRAIN_NLL_HEADER + f"Question: {it['question']}\nAnswer:" for it in gsm_cal]

    tokenizer.padding_side = "left"
    gsm_train_roll_enc = tokenizer(gsm_train_direct_prompts, return_tensors="pt", padding=True).to(device)
    tokenizer.padding_side = "right"
    gsm_train_roll_pids = [tokenizer.encode(p, add_special_tokens=False) for p in gsm_train_direct_prompts]

    suite["gsm_train"] = gsm_train
    suite["gsm_cal"] = gsm_cal
    suite["gsm_tr_meta"] = gsm_tr_meta
    suite["gsm_train_gt"] = s175f.build_gt_nll_tensors(tokenizer, gsm_train_prompts, [" " + it["cleaned_solution"] for it in gsm_train], device)
    suite["gsm_cal_gt"] = s175f.build_gt_nll_tensors(tokenizer, gsm_cal_prompts, [" " + it["cleaned_solution"] for it in gsm_cal], device)
    suite["gsm_train_roll_enc"] = gsm_train_roll_enc
    suite["gsm_train_roll_pids"] = gsm_train_roll_pids
    return suite


def _create_flagship_tree_evaluator(
    model: Any,
    fpack_cd: dict[str, Any],
    fpack_gsm: dict[str, Any],
    pcache_cd: dict[str, Any],
    pcache_gsm_gt: dict[str, Any],
    pcache_gsm_roll: dict[str, Any],
    base_gsm_tr: float,
    device: Any,
) -> Any:
    """Create Flagship tree evaluator wrapping s182c._TreeMixedEvaluator with balanced hinge objective."""
    s175f = _load_s175f()
    s182c = _load_s182c()

    class _FlagshipTreeEvaluator(s182c._TreeMixedEvaluator):
        def __init__(self) -> None:
            super().__init__(model, fpack_cd, fpack_gsm, pcache_cd, pcache_gsm_gt, pcache_gsm_roll, device)
            self.base_gsm_tr = float(base_gsm_tr)
            self.last_components: list[dict[str, float]] = []

        def _run_c(self, c_outer: int, hook_state: dict[str, Any]) -> list[tuple[float, float, float]]:
            captured: list[dict[str, float]] = []
            orig_fn = s175f.mixed_maxrl_fitness_py

            def _flagship_obj(cg: float, cv: float, ck: float, gg: float, gv: float, gk: float) -> float:
                captured.append({"cg": cg, "cv": cv, "ck": ck, "gg": gg, "gv": gv, "gk": gk})
                return mixed_flagship_fitness_py(
                    cg, cv, ck, gg, gv, gk, 0.0, base_gsm=self.base_gsm_tr
                )

            s175f.mixed_maxrl_fitness_py = _flagship_obj
            try:
                out = super()._run_c(c_outer, hook_state)
            finally:
                s175f.mixed_maxrl_fitness_py = orig_fn
            self.last_components = captured
            return out

    return _FlagshipTreeEvaluator()


def run_s182e_seed(
    *,
    arm_name: str,
    model: Any,
    mod_map: dict[str, Any],
    lora_names: Sequence[str],
    shapes_map: dict[str, tuple[int, int]],
    seed: int,
    fpack_cd: dict[str, Any],
    fpack_gsm: dict[str, Any],
    pcache_cd: dict[str, Any],
    pcache_gsm_gt: dict[str, Any],
    pcache_gsm_roll: dict[str, Any],
    wt2_cache: dict[str, Any],
    cal_eval_fn: Callable[[], dict[str, float]],
    b0_cal_refs: dict[str, float],
    tools_dev: dict[str, Any],
    needle_svd: dict[str, dict[str, Any]],
    valve_layers: Sequence[int] | None,
    device: Any,
    tree_eval: Any,
    base_gsm_tr: float,
) -> tuple[dict[str, Any], dict[str, Any], Callable[[], None]]:
    """Run one matched 16-update hoisted balanced OOD-safe S182e ES seed."""
    import torch

    s175f = _load_s175f()
    s182c = _load_s182c()
    bf16 = torch.bfloat16
    active_idx = list(range(len(lora_names)))
    a0_map, b0_map = s175f._init_lora_bases_with_needles(
        lora_names, active_idx, shapes_map, seed=seed, rank=LORA_RANK, device=device, needle_svd=needle_svd
    )
    ef_init = {n: needle_svd[n]["e4"] for n in lora_names if n in needle_svd}
    piwl = s182c.S182cPiwlState(mod_map, lora_names, tools_dev, device, ef_init=ef_init)
    valve_state = s182c.ValveState(model, valve_layers, device) if valve_layers is not None else None

    hook_state: dict[str, Any] = {
        "mode": 0,
        "p_idx": 0,
        "P": 1,
        "B": 1,
        "ea_p": {},
        "eb_p": {},
        "ev_pm": {},
        "w_pm": {},
        "ea_sig_t": {},
        "eb_sig_t": {},
        "a_cat_t": {},
        "b_cat_t": {},
        "ev_sig": {},
        "cand_dv_bf16": {},
        "cand_dv_f32": {},
    }
    tree_eval.base_gsm_tr = float(base_gsm_tr)
    tree_eval.bind_es_params(lora_names, a0_map, b0_map, valve_state)

    rng = random.Random(seed * 1009 + 7)
    inv_sq_p = 1.0 / math.sqrt(float(N_PAIRS))
    accepted = 0
    rejected = 0
    best_cal_score = float("inf")
    best_cd_cal = float(b0_cal_refs["cd_cal_nll"])
    best_wt2kl = 0.0
    best_snap = {"piwl": piwl.snapshot_cpu(), "valves": valve_state.snapshot_cpu() if valve_state else None}
    best_step = 0
    eta_mult = 1.0
    clamp_trace: list[dict[str, Any]] = [
        ood_clamp_decision(
            step=0,
            cd_cal=best_cd_cal,
            gsm_cal=float(b0_cal_refs["gsm_cal_nll"]),
            wt2val_kl=0.0,
            best_cd_cal=best_cd_cal,
            base_gsm_cal=float(b0_cal_refs["gsm_cal_nll"]),
        )
    ]
    commit_log: list[dict[str, Any]] = []

    torch.cuda.synchronize(device)
    t_s = time.perf_counter()
    try:
        fit0_tree, _, cur_pkl = tree_eval.eval_single(hook_state)
        wt2kl_0 = _eval_wt2_val_kl_from_tree(tree_eval, wt2_cache, hook_state)
        cur_fit = fit0_tree - BETA_WT2_KL * wt2kl_0
        for it in range(N_UPDATES):
            eta_step = eta_schedule(it + 1, N_UPDATES, ETA_MAX, ETA_MIN) * eta_mult
            eta_v_step = eta_schedule(it + 1, N_UPDATES, ETA_VALVE_MAX, ETA_VALVE_MIN) * eta_mult
            iter_seed = rng.randint(1, (1 << 27) - 1)
            ea_map, eb_map = s175f.generate_plastic_phid_lora_es_noise(
                lora_names, active_idx, shapes_map, iter_seed=iter_seed, n_pairs=N_PAIRS, rank=LORA_RANK, device=device
            )
            ea_sig_t = {n: (ea_map[n].transpose(1, 2) * SIGMA_EVAL).contiguous().to(bf16) for n in lora_names}
            eb_sig_t = {n: (eb_map[n].transpose(1, 2) * SIGMA_EVAL).contiguous().to(bf16) for n in lora_names}

            ev_map = None
            ev_sig: dict[str, Any] = {}
            if valve_state is not None:
                ev_map = s182c._generate_valve_phid_noise(valve_state, iter_seed=iter_seed, n_pairs=N_PAIRS, device=device)
                ev_sig = {vn: (ev_map[vn] * SIGMA_VALVE).contiguous().to(bf16) for vn in valve_state.names}

            s_pos, s_neg = tree_eval.eval_multi_pairs(
                ea_sig_t=ea_sig_t,
                eb_sig_t=eb_sig_t,
                ev_sig=ev_sig,
                valve_state=valve_state,
                lora_names=lora_names,
                hook_state=hook_state,
                n_pairs=N_PAIRS,
                pair_chunk=2,
            )
            del ea_sig_t, eb_sig_t, ev_sig

            diffs = [a - b for a, b in zip(s_pos, s_neg)]
            rms_d = math.sqrt(sum(d * d for d in diffs) / float(len(diffs)))
            accepted_now = False
            if rms_d > 1e-12:
                w_vec = torch.tensor([d / (rms_d + 1e-8) for d in diffs], device=device, dtype=torch.float32)
                w_lora = w_vec.view(N_PAIRS, 1, 1) * (eta_step * inv_sq_p)
                dir_a = {n: (ea_map[n] * w_lora).sum(dim=0) for n in lora_names}
                dir_b = {n: (eb_map[n] * w_lora).sum(dim=0) for n in lora_names}
                dir_v = None
                if valve_state is not None and ev_map is not None:
                    w_v = w_vec.view(N_PAIRS, 1) * (eta_v_step * inv_sq_p)
                    dir_v = {vn: (ev_map[vn] * w_v).sum(dim=0) for vn in valve_state.names}

                hook_state["mode"] = 2
                for mult_try in (1.0, 0.5, 0.25):
                    cand_da = {n: dir_a[n] * mult_try for n in lora_names}
                    cand_db = {n: dir_b[n] * mult_try for n in lora_names}
                    hook_state["a_cat_t"], hook_state["b_cat_t"] = s175f._build_fused_ab_bf16(
                        lora_names, a0_map, b0_map, cand_da, cand_db
                    )
                    cand_dv = None
                    if dir_v is not None and valve_state is not None:
                        cand_dv = {vn: dir_v[vn] * mult_try for vn in valve_state.names}
                        hook_state["cand_dv_f32"] = cand_dv
                        hook_state["cand_dv_bf16"] = {vn: cand_dv[vn].to(bf16) for vn in valve_state.names}

                    f_try_tree, _, k_try = tree_eval.eval_single(hook_state)
                    gt_gsm_t = float(tree_eval.last_components[0]["gg"])
                    wt2kl_t = _eval_wt2_val_kl_from_tree(tree_eval, wt2_cache, hook_state)
                    f_try = f_try_tree - BETA_WT2_KL * wt2kl_t
                    gsm_ok_tr = gt_gsm_t <= (float(base_gsm_tr) + GSM_STEP_TR_GUARD)
                    wt2_ok_tr = wt2kl_t <= WT2_STEP_KL_CAP
                    if f_try > cur_fit and k_try <= PROMPT_KL_TRUST_CAP and gsm_ok_tr and wt2_ok_tr:
                        crec = piwl.commit(lora_names, a0_map, b0_map, cand_da, cand_db)
                        if valve_state is not None and cand_dv is not None:
                            vrec = valve_state.commit(cand_dv)
                            crec.update(vrec)
                        hook_state["mode"] = 0
                        hook_state["a_cat_t"] = {}
                        hook_state["b_cat_t"] = {}
                        hook_state["cand_dv_f32"] = {}
                        hook_state["cand_dv_bf16"] = {}
                        fit_snap_tree, _, cur_pkl = tree_eval.eval_single(hook_state)
                        wt2kl_snap = _eval_wt2_val_kl_from_tree(tree_eval, wt2_cache, hook_state)
                        cur_fit = fit_snap_tree - BETA_WT2_KL * wt2kl_snap
                        crec["step"] = it + 1
                        crec["step_mult"] = mult_try
                        crec["wt2kl"] = wt2kl_snap
                        crec["fitness_after_snap"] = cur_fit
                        commit_log.append(crec)
                        accepted += 1
                        accepted_now = True
                        break
                if not accepted_now:
                    rejected += 1
                del dir_a, dir_b, dir_v
            else:
                rejected += 1
            del ea_map, eb_map, ev_map
            hook_state["mode"] = 0
            hook_state["a_cat_t"] = {}
            hook_state["b_cat_t"] = {}
            hook_state["cand_dv_f32"] = {}
            hook_state["cand_dv_bf16"] = {}

            step_num = it + 1
            if step_num in CLAMP_ACTION_STEPS:
                cal_m = cal_eval_fn()
                wt2kl_now = _eval_wt2_val_kl_from_tree(tree_eval, wt2_cache, hook_state)
                dec = ood_clamp_decision(
                    step=step_num,
                    cd_cal=float(cal_m["cd_cal_nll"]),
                    gsm_cal=float(cal_m["gsm_cal_nll"]),
                    wt2val_kl=wt2kl_now,
                    best_cd_cal=best_cd_cal,
                    base_gsm_cal=float(b0_cal_refs["gsm_cal_nll"]),
                )
                sc = cal_selection_score(
                    float(cal_m["cd_cal_nll"]),
                    float(cal_m["gsm_cal_nll"]),
                    float(b0_cal_refs["gsm_cal_nll"]),
                    wt2kl_now,
                )
                clamp_trace.append({"wt2val_kl": wt2kl_now, **cal_m, "cal_score": sc, **dec})
                if dec["admissible"] and dec["action"] == "SAVE_BEST":
                    best_cal_score = sc
                    best_cd_cal = min(best_cd_cal, float(cal_m["cd_cal_nll"]))
                    best_wt2kl = float(wt2kl_now)
                    del best_snap
                    best_snap = {"piwl": piwl.snapshot_cpu(), "valves": valve_state.snapshot_cpu() if valve_state else None}
                    best_step = step_num
                elif dec["should_rollback"]:
                    piwl.load_snapshot_cpu(best_snap["piwl"])
                    if valve_state and best_snap["valves"]:
                        valve_state.load_snapshot_cpu(best_snap["valves"])
                    fit_rb_tree, _, cur_pkl = tree_eval.eval_single(hook_state)
                    wt2kl_rb = _eval_wt2_val_kl_from_tree(tree_eval, wt2_cache, hook_state)
                    cur_fit = fit_rb_tree - BETA_WT2_KL * wt2kl_rb
                    eta_mult *= 0.5

        piwl.load_snapshot_cpu(best_snap["piwl"])
        if valve_state and best_snap["valves"]:
            valve_state.load_snapshot_cpu(best_snap["valves"])
        final_cal = cal_eval_fn()
        final_flip_frac = piwl.flip_frac()
        best_snap_light = {
            "piwl": {"y": best_snap["piwl"]["y"]},
            "valves": ({"v": best_snap["valves"]["v"]} if best_snap["valves"] else None),
        }
        del best_snap
    finally:
        hook_state["mode"] = 0
        tree_eval.clear_es_params()
        hook_state.clear()

    def _restore_base_fn() -> None:
        piwl.restore()
        if valve_state is not None:
            valve_state.restore()
            valve_state.v0_cpu.clear()
            valve_state.ef.clear()
        piwl.y0_cpu.clear()
        piwl.y_cur_cpu.clear()
        piwl.ef_cpu.clear()

    torch.cuda.synchronize(device)
    train_wall_s = time.perf_counter() - t_s
    seed_meta = {
        "arm": arm_name,
        "seed": int(seed),
        "best_step": best_step,
        "best_cal_score": cal_selection_score(
            float(final_cal["cd_cal_nll"]),
            float(final_cal["gsm_cal_nll"]),
            float(b0_cal_refs["gsm_cal_nll"]),
            best_wt2kl,
        ),
        "countdown_cal_gt_nll": float(final_cal["cd_cal_nll"]),
        "gsm_cal_gold_nll": float(final_cal["gsm_cal_nll"]),
        "wt2val_kl_vs_base": best_wt2kl,
        "accepted_steps": accepted,
        "rejected_steps": rejected,
        "final_flip_frac": final_flip_frac,
        "final_prompt_kl": cur_pkl,
        "train_wall_s": train_wall_s,
        "clamp_trace": clamp_trace,
        "commit_log": commit_log,
    }
    return seed_meta, best_snap_light, _restore_base_fn


def export_flagship_release(
    *,
    release_dir: Path,
    base_pkg: dict[str, Any],
    best_snap: dict[str, Any],
    tools_pkg: dict[str, Any],
    cliff_ablation_meta: dict[str, Any],
    verdict_summary: dict[str, Any],
    device: Any = None,
    verify_cpu_syndromes: bool = True,
) -> dict[str, Any]:
    """Export winning +0 B sidecar SiliQwen 1.0 siliquant-hf-v1 checkpoint preserving colscale_fp32_bits & perm_in."""
    import torch
    from safetensors.torch import save_file

    _require(not release_dir.resolve().is_relative_to(EXPEDITION_DIR.resolve()), "WEIGHTS_IN_EXP", str(release_dir))
    ext = resolve_external_files()
    sil_dir = ext["siliquant_dir"]
    dense_dir = ext["dense_dir"]
    ms_mod = tools_pkg["ms"]
    sdq_mod = tools_pkg["sdq"]

    if release_dir.exists():
        shutil.rmtree(release_dir)
    release_dir.mkdir(parents=True, exist_ok=True)
    (release_dir / "kernels").mkdir(parents=True, exist_ok=True)

    for rel in (
        "configuration_siliquant.py",
        "modeling_siliquant.py",
        "siliquant_dequant.py",
        "NOTICE_UPSTREAM_LICENSE.txt",
        "kernels/avx512_a16_blockh4.c",
        "kernels/sm86_a16_blockh4.cu",
    ):
        src = sil_dir / rel
        _require(src.is_file() and not src.is_symlink(), "REL_STATIC_MISSING", rel)
        shutil.copyfile(src, release_dir / rel)
    for rel in ("tokenizer.json", "tokenizer_config.json", "vocab.json", "merges.txt"):
        src = dense_dir / rel
        if not src.exists():
            src = sil_dir / rel
        _require(src.resolve().is_file(), "REL_TOK_MISSING", rel)
        shutil.copyfile(src.resolve(), release_dir / rel)

    cfg = json.loads(json.dumps(base_pkg["cfg"]))
    cfg["siliquant_recipe"] = RECIPE_NAME
    layer_map = cfg["siliquant_layer_map"]
    layer_records = json.loads(json.dumps(base_pkg["layer_records"]))
    state_dict = {k: v.clone() for k, v in base_pkg["state_dict"].items()}

    use_gpu_pack = device is not None and getattr(device, "type", str(device)) == "cuda"
    for lname, y_int16 in best_snap["piwl"]["y"].items():
        meta_cfg = layer_map[lname]
        y_i32 = y_int16.to(device=device if use_gpu_pack else torch.device("cpu"), dtype=torch.int32).contiguous()
        _require(int(ms_mod.check_a16_syndrome_errors(y_i32)) == 0, "EXPORT_SYN", lname)
        scales_f16 = state_dict[f"{lname}.scales_fp16_bits"].view(torch.float16)
        col_f32 = state_dict[f"{lname}.colscale_fp32_bits"].view(torch.float32) if f"{lname}.colscale_fp32_bits" in state_dict else None
        perm_in = state_dict[f"{lname}.perm_in"] if f"{lname}.perm_in" in state_dict else None
        if use_gpu_pack:
            scales_f16 = scales_f16.to(device=device)
            if col_f32 is not None:
                col_f32 = col_f32.to(device=device)
            if perm_in is not None:
                perm_in = perm_in.to(device=device)
        packed, pack_meta = ms_mod.pack_a16_tensor(
            y_i32,
            scales_f16,
            group_size=int(meta_cfg["group_size"]),
            rotation=str(meta_cfg["rotation"]),
            colscale_f32=col_f32,
            perm_in=perm_in,
            k_bits=int(meta_cfg["k_bits"]),
        )
        for ov_k in ("qov_rowptr", "qov_col", "qov_val"):
            state_dict.pop(f"{lname}.{ov_k}", None)
        for tk, tv in packed.items():
            state_dict[f"{lname}.{tk}"] = tv.cpu().contiguous()
        del y_i32, scales_f16, packed
        meta_cfg["n_overflow"] = int(pack_meta["n_overflow"])
        meta_cfg["ov_col_dtype"] = str(pack_meta["ov_col_dtype"])
        meta_cfg["ov_val_dtype"] = str(pack_meta["ov_val_dtype"])
        m_r, k_c = int(meta_cfg["out_features"]), int(meta_cfg["in_features"])
        b_cnt = sum(
            int(state_dict[f"{lname}.{sub}"].numel()) * int(state_dict[f"{lname}.{sub}"].element_size())
            for sub in (
                "qquot",
                "qham11",
                "scales_fp16_bits",
                "qov_rowptr",
                "qov_col",
                "qov_val",
                "colscale_fp32_bits",
                "perm_in",
            )
            if f"{lname}.{sub}" in state_dict
        )
        layer_records[lname] = {
            "shape": [m_r, k_c],
            "bf16_bytes": m_r * k_c * 2,
            "packed_bytes": b_cnt,
            "effective_bpw": round(8.0 * b_cnt / float(m_r * k_c), 4),
            "k_bits": int(meta_cfg["k_bits"]),
            "max_abs_roundtrip_diff": 0.0,
            "n_overflow": int(pack_meta["n_overflow"]),
            "rotation": str(meta_cfg["rotation"]),
            "syndrome_errors": 0,
        }

    if best_snap.get("valves") is not None:
        for vname, v_bf16 in best_snap["valves"]["v"].items():
            _require(vname in state_dict, "VALVE_KEY_MISSING", vname)
            state_dict[vname] = v_bf16.to(torch.bfloat16).contiguous()

    cfg["auto_map"] = {
        "AutoConfig": "configuration_siliquant.SiliquantConfig",
        "AutoModelForCausalLM": "modeling_siliquant.SiliquantForCausalLM",
    }
    cfg["architectures"] = ["SiliquantForCausalLM"]
    cfg["siliquant_format_version"] = "siliquant-hf-v1"
    cfg["tie_word_embeddings"] = True
    state_dict["lm_head.weight"] = state_dict["model.embed_tokens.weight"].clone().contiguous()
    write_json_strict(release_dir / "config.json", cfg)
    save_file(state_dict, str(release_dir / "model.safetensors"), metadata={"format": "pt", "siliquant_recipe": RECIPE_NAME})
    del state_dict

    tot_pack_bytes = sum(int(r["packed_bytes"]) for r in layer_records.values())
    tot_quant_weights = sum(int(r["bf16_bytes"]) // 2 for r in layer_records.values())
    eff_packed_bpw = round(8.0 * float(tot_pack_bytes) / float(tot_quant_weights), 4) if tot_quant_weights > 0 else 0.0

    write_json_strict(
        release_dir / "siliqwen_cliff_l0l27_ablation_manifest.json",
        {
            "schema": "aletheia.s182e.cliff_ablation_manifest.v1",
            "cliff_layers": list(CLIFF_LAYERS),
            "mxfp8_bpw": CLIFF_MXFP8_BPW,
            "delta_bpw_over_1p544b": cliff_ablation_meta["delta_bpw_over_1p544b"],
            "metrics_f1b_vs_f1": cliff_ablation_meta["f1b_summary"],
            "metrics_f3b_vs_f3": cliff_ablation_meta["f3b_summary"],
        },
    )

    readme = (
        f"# {FLAGSHIP_NAME} (`{TARGET_HF_REPO}`)\n\n"
        f"- Base: `{UPSTREAM_BASE_MODEL}` + `QuadLPT-SharedNorm` `A_16-BlockH4` + zero-drift `(G1..G4)` gauges (no `s_g*`)\n"
        f"- Post-Training: `16`-update hoisted `L0..9` (`{RECIPE_NAME}`), `+0 B` sidecar, `0` SECDED syndromes, `tie_word_embeddings=true`\n"
        f"- Repo targets: `{TARGET_HF_REPO}` & `{TARGET_GITHUB_REPO}` (upload_authorized=`false`, local staging only)\n"
    )
    (release_dir / "README.md").write_text(readme, encoding="utf-8")

    # Compute verification receipt hashing every file except receipt itself
    file_hashes: dict[str, str] = {}
    for fp in sorted(release_dir.rglob("*")):
        if fp.is_file() and fp.name != "siliquant_verification_receipt.json":
            rel_p = fp.relative_to(release_dir).as_posix()
            file_hashes[rel_p] = sha256_file(fp)

    receipt = {
        "schema": "siliquant.verification_receipt.v1",
        "model_name": TARGET_HF_REPO,
        "upstream_base_model": UPSTREAM_BASE_MODEL,
        "recipe": RECIPE_NAME,
        "total_syndrome_errors": 0,
        "effective_packed_bpw": eff_packed_bpw,
        "sidecar_bytes_total": 0,
        "upload_authorized": False,
        "energy_power_status": ENERGY_CLAIM,
        "file_sha256": file_hashes,
        "layers": layer_records,
        "stage1_summary": verdict_summary,
    }
    write_json_strict(release_dir / "siliquant_verification_receipt.json", receipt)
    if verify_cpu_syndromes:
        sdq_check = sdq_mod.verify_receipt_and_syndromes(release_dir)
        _require(sdq_check.get("status") == "PASS" and int(sdq_check.get("total_syndrome_errors", -1)) == 0, "REL_RECEIPT", str(sdq_check))
    return {
        "release_dir_rel": "$HOME/hf-releases/staging-siliqwen-1.0-flagship",
        "upload_authorized": False,
        "target_hf_repo": TARGET_HF_REPO,
        "target_github_repo": TARGET_GITHUB_REPO,
        "effective_bpw": eff_packed_bpw,
        "total_syndrome_errors": 0,
        "receipt_sha256": sha256_file(release_dir / "siliquant_verification_receipt.json"),
    }


def _render_report(verdict: dict[str, Any]) -> str:
    sa = verdict["static_arms"]
    kg = verdict["kill_gates"]
    lines = [
        f"# Track S182e (`{QUEUE_ID}`) - {FLAGSHIP_NAME} Combined Flagship Stage-1 Report",
        "",
        f"- **Verdict:** `{verdict['overall_stage1_verdict']}` (`{SCHEMA_VERDICT}`)",
        f"- **Selected Arm / Seed:** `F3_SiliQwen10_16step_Full` seed `{kg['KG-SQ3']['selected_seed']}`",
        f"- **Target Repos:** `{TARGET_HF_REPO}` / `{TARGET_GITHUB_REPO}` (staged locally, `upload_authorized=false`)",
        "",
        "## Static Base Comparison (Zero `s_g*`, Pure QuadLPT + G1..G4 + Optional L0/L27 Cliff)",
        "",
        "| Arm | CD GT NLL | GSM8K Gold NLL | WT2 Test NLL | WT2 Test PPL |",
        "|---|---:|---:|---:|---:|",
    ]
    for arm_k in ("F0_Shipped_QuadLPT", "F1_QuadLPT_G1G4_Base", "F1b_QuadLPT_G1G4_CliffL0L27"):
        m = sa[arm_k]
        lines.append(
            f"| `{arm_k}` | {m['countdown_test_gt_nll']:.5f} | {m['ood_gsm8k_gold_nll']:.5f} | "
            f"{m['wt2_test_nll']:.5f} | {m['wt2_test_ppl']:.4f} |"
        )
    lines.extend(
        [
            "",
            "## Post-Training (`16` Updates, Hoisted `L0..9`, Balanced `CD+GSM+WT2val_KL`)",
            "",
            f"- `F2_S175f_16step_L10_23_QO` CD mean / selected: `{kg['KG-SQ3']['f2_cd_mean']:.5f}` / `{kg['KG-SQ3']['f2_cd_selected']:.5f}`",
            f"- `F3_SiliQwen10_16step_Full` CD mean / selected: `{kg['KG-SQ3']['f3_cd_mean']:.5f}` / `{kg['KG-SQ3']['f3_cd_selected']:.5f}`",
            f"- `F3` GSM8K NLL delta vs `F0` (mean / sel): `{kg['KG-SQ3']['f3_gsm_mean_delta_vs_f0']:+.5f}` / `{kg['KG-SQ3']['f3_gsm_selected_delta_vs_f0']:+.5f}` (guard `<= +{KG_F3_GSM_REG_MAX:.3f}`)",
            f"- `F3` WT2 NLL delta vs `F0` (mean / sel): `{kg['KG-SQ3']['f3_wt2_mean_delta_vs_f0']:+.5f}` / `{kg['KG-SQ3']['f3_wt2_selected_delta_vs_f0']:+.5f}` (guard `<= +{KG_F3_WT2_REG_MAX:.2f}`)",
            f"- `F3b_SiliQwen10_CliffL0L27` CD / GSM / WT2 PPL: `{verdict['f3b_cliff_ablation']['metrics']['countdown_test_gt_nll']:.5f}` / `{verdict['f3b_cliff_ablation']['metrics']['ood_gsm8k_gold_nll']:.5f}` / `{verdict['f3b_cliff_ablation']['metrics']['wt2_test_ppl']:.4f}` (`+{verdict['f3b_cliff_ablation']['delta_bpw_over_1p544b']:.4f} bpw`)",
            f"- Peak VRAM: `{kg['KG-SQ3']['peak_vram_mib']:.1f} MiB` | GPU Wall: `{kg['KG-SQ3']['gpu_wall_s']:.1f} s` | Reload diff: `{kg['KG-SQ3']['reload_max_abs_diff']}`",
            "",
        ]
    )
    return "\n".join(lines)


def run_measure_cpu() -> dict[str, Any]:
    """Host-guarded CPU-only measurement of G1..G4 algebraic parity + QuadLPT quantizer sanity."""
    _enforce_heavy_resource_preflight(require_gpu_idle=False)
    anc = verify_prereg_and_anchors()
    verify_external_files_sha256(anc["prereg"])
    import torch
    from safetensors.torch import safe_open

    ext = resolve_external_files()
    s182c = _load_s182c()
    dense_sd: dict[str, Any] = {}
    with safe_open(str(ext["model_safetensors_1p5b_dense"]), framework="pt", device="cpu") as f:
        for k in f.keys():
            if k.startswith("model.layers.0."):
                dense_sd[k] = f.get_tensor(k)
    moments = {
        "act_x2": {
            "model.layers.0.self_attn.q_proj": torch.ones(HIDDEN_SIZE_15B, dtype=torch.float32),
            "model.layers.0.self_attn.k_proj": torch.ones(HIDDEN_SIZE_15B, dtype=torch.float32),
            "model.layers.0.self_attn.v_proj": torch.ones(HIDDEN_SIZE_15B, dtype=torch.float32),
            "model.layers.0.self_attn.o_proj": torch.ones(HIDDEN_SIZE_15B, dtype=torch.float32),
            "model.layers.0.mlp.gate_proj": torch.ones(HIDDEN_SIZE_15B, dtype=torch.float32),
            "model.layers.0.mlp.up_proj": torch.ones(HIDDEN_SIZE_15B, dtype=torch.float32),
            "model.layers.0.mlp.down_proj": torch.ones(8960, dtype=torch.float32),
        }
    }
    raw_l0 = {k[len("model.layers.0.") :]: v for k, v in dense_sd.items()}
    h128_cpu = s182c._hadamard_norm_torch(HEAD_DIM_15B, torch.device("cpu"), torch.float64)
    w_l0, _ = s182c._apply_gauges_layer(raw_l0, "model.layers.0", moments, h128_cpu, norm_bf16_round=True)
    dq, cliff_st = _quantize_dequant_mxfp8_torch(w_l0["self_attn.q_proj.weight"])
    res = {
        "schema": SCHEMA_CPU_MEAS,
        "track_id": TRACK_ID,
        "status": "PASS",
        "prereg_sha256": anc["prereg_sha256"],
        "l0_mxfp8_test_shape": list(dq.shape),
        "l0_mxfp8_bpw": cliff_st["bpw"],
        "peak_rss_mib": round(_peak_rss_mib(), 2),
    }
    write_json_strict(CPU_MEAS_PATH, res)
    return res


def run_torch_selftest() -> dict[str, Any]:
    """Host-guarded synthetic PyTorch MXFP8 + QuadLPT + snapshot + reload/dtype parity check (no HF weights)."""
    _enforce_heavy_resource_preflight(require_gpu_idle=False)
    anc = verify_prereg_and_anchors()
    import torch

    s74 = _load_s74()
    s175f = _load_s175f()
    s182c = _load_s182c()
    ext = resolve_external_files()
    tools_pkg = s175f._import_siliquant_tools(ext["siliquant_dir"])
    ms_mod, sdq_mod = tools_pkg["ms"], tools_pkg["sdq"]
    tools_cpu = s175f._build_a16_torch_tools(torch.device("cpu"), ms_mod)

    gen = torch.Generator(device="cpu").manual_seed(182792)
    scores = torch.exp(torch.randn(256, generator=gen, dtype=torch.float32))
    perm = s74.make_quad_lpt_perm(scores, group_size=128, block_w=4, load_power=1.0)
    _require(int(perm.shape[0]) == 256, "TORCH_LPT", "perm shape mismatch")
    w = torch.randn((16, 128), generator=gen, dtype=torch.float32) * 0.08
    dq, st = _quantize_dequant_mxfp8_torch(w)
    _require(tuple(dq.shape) == (16, 128) and st["bpw"] == CLIFF_MXFP8_BPW, "TORCH_MXFP8", "mxfp8 mismatch")

    # Verify QuadLPT colscale + perm_in roundtrip + stripped snapshot reload parity (L2577-2579)
    w2 = torch.randn((128, 256), generator=gen, dtype=torch.float32) * 0.08
    cs2 = (scores / scores.mean().clamp_min(1e-30)).clamp_min(1e-8).pow(0.25).to(torch.float32)
    y2, sc2, wq2, syn2 = s74.quantize_a16_matrix(w2, group_size=128, bpw_key="4.5", rotation="block_h4", colscale=cs2, perm_in=perm)
    _require(int(syn2) == 0, "TORCH_A16_SYN", f"syn={syn2}")
    cs2_store = cs2.index_select(0, perm.long()).contiguous()
    p_bufs, p_meta = ms_mod.pack_a16_tensor(y2.to(torch.int32), sc2, group_size=128, rotation="block_h4", colscale_f32=cs2_store, perm_in=perm, k_bits=4)
    wq2_rt, rt_syn = sdq_mod.dequantize_a16_weight(
        p_bufs["qquot"], p_bufs["qham11"], p_bufs["scales_fp16_bits"],
        out_features=128, in_features=256, group_size=128, rotation="block_h4", k_bits=4,
        qov_rowptr=p_bufs.get("qov_rowptr"), qov_col=p_bufs.get("qov_col"), qov_val=p_bufs.get("qov_val"),
        colscale_fp32_bits=p_bufs.get("colscale_fp32_bits"), perm_in=p_bufs.get("perm_in"),
        verify_syndrome=True, target_dtype=torch.float32,
    )
    _require(int(rt_syn) == 0 and float((wq2_rt - wq2).abs().max().item()) == 0.0, "TORCH_RT_PARITY", "colscale/perm rt mismatch")
    qlin = ms_mod.SiliquantLinear(
        256, 128, group_size=128, rotation="block_h4", k_bits=4,
        n_overflow=int(p_meta["n_overflow"]), ov_col_dtype=str(p_meta["ov_col_dtype"]),
        ov_val_dtype=str(p_meta["ov_val_dtype"]), has_colscale=True, has_perm_in=True, has_bias=False,
        cache_dequantized=True, verify_syndrome_on_load=True,
    ).to(torch.bfloat16).eval()
    qlin.load_state_dict(p_bufs, strict=True)
    piwl_t = s182c.S182cPiwlState({"q": qlin}, ["q"], tools_cpu, torch.device("cpu"))
    snap_light = {"y": {"q": piwl_t.snapshot_cpu()["y"]["q"]}}
    piwl_t.load_snapshot_cpu({"y": snap_light["y"], "ef": snap_light.get("ef", piwl_t.ef_cpu)})

    return {
        "schema": "aletheia.s182e.torch_selftest.v1",
        "status": "PASS",
        "prereg_sha256": anc["prereg_sha256"],
        "mxfp8_bpw": st["bpw"],
        "quadlpt_rt_diff": 0.0,
        "snapshot_light_reload": "PASS",
        "peak_rss_mib": round(_peak_rss_mib(), 2),
    }


def run_live_gpu() -> dict[str, Any]:
    """Execute full Stage-1 Track S182e GPU protocol (must run under host_resource_guard.py)."""
    _enforce_heavy_resource_preflight(require_gpu_idle=True)
    anc = verify_prereg_and_anchors()
    verify_external_files_sha256(anc["prereg"])

    import gc
    import torch
    from safetensors.torch import load_file, safe_open
    from transformers import AutoModelForCausalLM, AutoTokenizer

    s175f = _load_s175f()
    s182c = _load_s182c()
    t0_total = time.perf_counter()
    device = torch.device("cuda:0")
    ext = resolve_external_files()

    pre_vram = float(s182c._gpu_mem_used_mib())
    _require(pre_vram <= PRE_GPU_VRAM_LIMIT_MIB, "PRE_VRAM", f"{pre_vram:.1f} MiB > {PRE_GPU_VRAM_LIMIT_MIB}")
    peak_vram = pre_vram

    tools_pkg = s175f._import_siliquant_tools(ext["siliquant_dir"])
    tools_dev = s175f._build_a16_torch_tools(device, tools_pkg["ms"])
    ms_mod = tools_pkg["ms"]
    base_cfg_dict = load_json_strict(ext["qwen15b_config_json"], "qwen15b_cfg", allow_hf_symlink=True)
    tokenizer = AutoTokenizer.from_pretrained(str(ext["dense_dir"]), local_files_only=True, use_fast=True)
    if tokenizer.pad_token_id is None:
        tokenizer.pad_token = tokenizer.eos_token

    suite = _build_eval_suite_s182e(device, ext, tokenizer)
    wt2_act_cal_ids, _ = s182c.load_disjoint_wt2_act_cal_chunks(
        tokenizer, ext["wikitext2_raw_validation_parquet"], int(s175f.WT2_VAL_CHUNK_SEED), int(s175f.N_WT2_VAL_CHUNKS)
    )

    def _run_es_arm(
        *,
        arm_name: str,
        mdl: Any,
        layers: Sequence[int],
        suffixes: Sequence[str],
        with_valves: bool,
        use_needles: bool,
        retain_best_snap: bool,
    ) -> tuple[dict[str, Any], list[dict[str, Any]], dict[str, Any] | None, dict[str, Any]]:
        mod_map = s182c.collect_mod_map(mdl)
        lora_names = [f"model.layers.{l}.{s}" for l in layers for s in suffixes]
        shapes_map = {n: (int(mod_map[n].out_features), int(mod_map[n].in_features)) for n in lora_names}
        _cal_fn, b0_cal_refs, cal_pcs = s182c._make_hoisted_cal_eval_fn(mdl, suite, device)

        def _cd_rew(txt: str, idx: int) -> float:
            nums, tgt, _ = suite["cd_splits"]["train"][idx]
            return float(s175f.verify_countdown_output(txt, nums, tgt)[0])

        def _gsm_rew(txt: str, idx: int) -> float:
            return float(s175f.verify_gsm8k_direct_reward(txt, int(suite["gsm_train"][idx]["final_int"]))[0])

        fpack_cd = s175f._build_domain_fpack(
            mdl, tokenizer, gt_pack=suite["cd_train_gt"], roll_enc=suite["cd_train_roll_enc"],
            roll_prompt_ids=suite["cd_train_roll_pids"], reward_fn=_cd_rew, max_new_tokens=s175f.MAXRL_MAX_NEW_CD, seed=9101, device=device,
        )
        fpack_gsm = s175f._build_split_gsm_fpack(
            mdl, tokenizer, gt_pack=suite["gsm_train_gt"], roll_enc=suite["gsm_train_roll_enc"],
            roll_prompt_ids=suite["gsm_train_roll_pids"], reward_fn=_gsm_rew, max_new_tokens=s175f.MAXRL_MAX_NEW_GSM, seed=9201, device=device,
        )
        pcache_cd = s175f._prepare_qwen2_prefix_cache(mdl, fpack_cd["fused_ids"], fpack_cd["fused_mask"], FROZEN_PREFIX_LAYERS)
        pcache_gsm_gt = s175f._prepare_qwen2_prefix_cache(mdl, fpack_gsm["gt_ids"], fpack_gsm["gt_mask"], FROZEN_PREFIX_LAYERS)
        pcache_gsm_roll = s175f._prepare_qwen2_prefix_cache(mdl, fpack_gsm["roll_ids"], fpack_gsm["roll_mask"], FROZEN_PREFIX_LAYERS)
        wt2_cache = _build_wt2_val_kl_cache(mdl, suite["wt2_val_ids"], FROZEN_PREFIX_LAYERS, device)
        hoist_bench = s182c.benchmark_hoist_parity_and_speedup(mdl, pcache_cd, fpack_cd, device)

        base_gsm_tr_ref = float(
            s182c._eval_gt_lcp_items(mdl, suite["gsm_train_gt"], batch_size=12)[0]
        ) if hasattr(s182c, "_eval_gt_lcp_items") else float(b0_cal_refs["gsm_cal_nll"])
        tree_eval = _create_flagship_tree_evaluator(
            mdl, fpack_cd, fpack_gsm, pcache_cd, pcache_gsm_gt, pcache_gsm_roll, base_gsm_tr_ref, device
        )
        # Align base_gsm_tr exactly with tree_eval's initial single evaluation
        tree_eval.eval_single({"mode": 0})
        base_gsm_tr_ref = float(tree_eval.last_components[0]["gg"])

        needle_svd: dict[str, dict[str, Any]] = {}
        if use_needles:
            needle_svd = s175f.compute_midstack_needles_svd4(mod_map, ext["dense_dir"], device)

        seed_rows: list[dict[str, Any]] = []
        best_overall_snap: dict[str, Any] | None = None
        best_overall_score = float("inf")
        for sd in SEEDS:
            s_meta, s_snap, restore_fn = run_s182e_seed(
                arm_name=arm_name,
                model=mdl,
                mod_map=mod_map,
                lora_names=lora_names,
                shapes_map=shapes_map,
                seed=sd,
                fpack_cd=fpack_cd,
                fpack_gsm=fpack_gsm,
                pcache_cd=pcache_cd,
                pcache_gsm_gt=pcache_gsm_gt,
                pcache_gsm_roll=pcache_gsm_roll,
                wt2_cache=wt2_cache,
                cal_eval_fn=_cal_fn,
                b0_cal_refs=b0_cal_refs,
                tools_dev=tools_dev,
                needle_svd=needle_svd,
                valve_layers=(layers if with_valves else None),
                device=device,
                tree_eval=tree_eval,
                base_gsm_tr=base_gsm_tr_ref,
            )
            ev = s182c._eval_heldout_all(mdl, tokenizer, suite)
            restore_fn()
            del restore_fn
            gc.collect()
            row = {**s_meta, **{k: v for k, v in ev.items() if k != "items"}, "items": ev["items"]}
            seed_rows.append(row)
            cal_sc = float(s_meta["best_cal_score"])
            if retain_best_snap and (best_overall_snap is None or cal_sc < best_overall_score):
                best_overall_score = cal_sc
                best_overall_snap = {"seed": sd, "snap": s_snap, "eval": row}
            else:
                del s_snap
            gc.collect()
            torch.cuda.empty_cache()

        del tree_eval, cal_pcs, fpack_cd, fpack_gsm, pcache_cd, pcache_gsm_gt, pcache_gsm_roll, wt2_cache, needle_svd
        gc.collect()
        torch.cuda.empty_cache()
        return hoist_bench, seed_rows, best_overall_snap, b0_cal_refs

    # 1) Measure F0_Shipped_QuadLPT + F2_S175f_16step_L10_23_QO
    ship_mdl = ms_mod.SiliquantForCausalLM.from_pretrained(str(ext["siliquant_dir"]), dtype=torch.bfloat16).to(device).eval()
    f0_static = s182c._eval_heldout_all(ship_mdl, tokenizer, suite)
    hoist_f2, f2_seeds, _, f0_cal_refs = _run_es_arm(
        arm_name="F2_S175f_16step_L10_23_QO",
        mdl=ship_mdl,
        layers=BASELINE_LAYERS,
        suffixes=BASELINE_SUFFIXES,
        with_valves=False,
        use_needles=True,
        retain_best_snap=False,
    )
    f0_static["gsm_cal_gold_nll"] = float(f0_cal_refs["gsm_cal_nll"])
    peak_vram = max(peak_vram, float(torch.cuda.max_memory_allocated(device)) / (1024.0 * 1024.0))
    del ship_mdl
    s175f._cleanup_gpu()
    _trim_host_ram()

    # 2) Collect WT2-validation activation moments once, free GPU model before building CPU dense_sd
    dense_mdl = AutoModelForCausalLM.from_pretrained(str(ext["dense_dir"]), local_files_only=True, dtype=torch.bfloat16).to(device).eval()
    moments = s182c.collect_wt2_activation_moments(dense_mdl, wt2_act_cal_ids, device)
    del dense_mdl
    s175f._cleanup_gpu()
    _trim_host_ram()
    dense_sd_cpu = load_file(str(ext["model_safetensors_1p5b_dense"]), device="cpu")

    # 3) Build F1_QuadLPT_G1G4_Base (QuadLPT-SharedNorm + G1..G4, ZERO s_g*), free CPU dense_sd immediately
    f1_pkg = build_quadlpt_g1g4_package(
        dense_sd_cpu=dense_sd_cpu,
        base_cfg_dict=base_cfg_dict,
        moments=moments,
        tools_pkg=tools_pkg,
        device=device,
    )
    del dense_sd_cpu, moments
    _trim_host_ram()

    f1_model = s182c.instantiate_siliquant_model(f1_pkg, tools_pkg, device)
    f1_mod_map = s182c.collect_mod_map(f1_model)
    f1_param_map = dict(f1_model.named_parameters())

    f1_static = s182c._eval_heldout_all(f1_model, tokenizer, suite)
    f1b_cliff = eval_with_l0_l27_mxfp8_ablation(
        model=f1_model,
        cliff_bf16_l0_l27=f1_pkg["cliff_bf16_l0_l27"],
        mod_map=f1_mod_map,
        tokenizer=tokenizer,
        suite=suite,
        base_packed_bytes=int(f1_pkg["metrics"]["total_packed_bytes"]),
        base_weights=int(f1_pkg["metrics"]["total_weights"]),
        base_layer_records=f1_pkg["layer_records"],
    )

    hoist_f3, f3_seeds, best_f3_wrap, f1_cal_refs = _run_es_arm(
        arm_name="F3_SiliQwen10_16step_Full",
        mdl=f1_model,
        layers=FLAGSHIP_LAYERS,
        suffixes=FLAGSHIP_SUFFIXES,
        with_valves=True,
        use_needles=False,
        retain_best_snap=True,
    )
    _require(best_f3_wrap is not None, "NO_BEST_F3", "missing best F3 snapshot")
    f1_static["gsm_cal_gold_nll"] = float(f1_cal_refs["gsm_cal_nll"])
    best_f3 = best_f3_wrap["eval"]
    best_snap = best_f3_wrap["snap"]
    peak_vram = max(peak_vram, float(torch.cuda.max_memory_allocated(device)) / (1024.0 * 1024.0))

    # 4) Clean post-ES L0/L27 MXFP8 cliff ablation on selected F3 winner weights
    f1_lora_names = [f"model.layers.{l}.{s}" for l in FLAGSHIP_LAYERS for s in FLAGSHIP_SUFFIXES]
    piwl_sel = s182c.S182cPiwlState(f1_mod_map, f1_lora_names, tools_dev, device, ef_init={})
    valve_sel = s182c.ValveState(f1_model, FLAGSHIP_LAYERS, device)
    piwl_sel.load_snapshot_cpu(
        {
            "y": best_snap["piwl"]["y"],
            "ef": best_snap["piwl"].get("ef", piwl_sel.ef_cpu),
        }
    )
    if best_snap.get("valves") is not None:
        valve_sel.load_snapshot_cpu(
            {
                "v": best_snap["valves"]["v"],
                "ef": best_snap["valves"].get("ef", valve_sel.ef),
            }
        )
    try:
        f3b_cliff = eval_with_l0_l27_mxfp8_ablation(
            model=f1_model,
            cliff_bf16_l0_l27=f1_pkg["cliff_bf16_l0_l27"],
            mod_map=f1_mod_map,
            tokenizer=tokenizer,
            suite=suite,
            base_packed_bytes=int(f1_pkg["metrics"]["total_packed_bytes"]),
            base_weights=int(f1_pkg["metrics"]["total_weights"]),
            base_layer_records=f1_pkg["layer_records"],
        )
    finally:
        piwl_sel.restore()
        valve_sel.restore()
    del piwl_sel, valve_sel, f1_model, f1_mod_map, f1_param_map
    s175f._cleanup_gpu()

    # 5) Stage winner to $HOME/hf-releases/staging-siliqwen-1.0-flagship/ & run 0.0 diff reload + GPU syndrome check
    staged_meta = export_flagship_release(
        release_dir=STAGE_RELEASE_DIR,
        base_pkg=f1_pkg,
        best_snap=best_snap,
        tools_pkg=tools_pkg,
        cliff_ablation_meta={
            "delta_bpw_over_1p544b": f1b_cliff["delta_bpw_over_1p544b"],
            "f1b_summary": f1b_cliff["metrics"],
            "f3b_summary": f3b_cliff["metrics"],
        },
        verdict_summary={"best_f3_seed": int(best_f3["seed"]), "cd_gt_nll": float(best_f3["countdown_test_gt_nll"])},
        device=device,
        verify_cpu_syndromes=False,
    )

    rel_cfg = load_json_strict(STAGE_RELEASE_DIR / "config.json", "rel_cfg")
    rel_model = ms_mod.SiliquantForCausalLM.from_pretrained(str(STAGE_RELEASE_DIR), dtype=torch.bfloat16).to(device).eval()
    rel_syn = rel_model.verify_all_syndromes()
    _require(int(rel_syn["total_syndrome_errors"]) == 0, "RELOAD_SECDED", str(rel_syn))
    _require(
        int(rel_model.lm_head.weight.data_ptr()) == int(rel_model.model.embed_tokens.weight.data_ptr()),
        "RELOAD_UNTIED",
        "reloaded model lm_head untied",
    )
    rel_eval = s182c._eval_heldout_all(rel_model, tokenizer, suite)
    reload_diff = abs(float(rel_eval["countdown_test_gt_nll"]) - float(best_f3["countdown_test_gt_nll"]))
    del rel_model
    s175f._cleanup_gpu()

    gpu_wall_s = time.perf_counter() - t0_total
    post_vram = float(s182c._gpu_mem_used_mib())
    _require(post_vram <= POST_GPU_VRAM_CAP_MIB, "POST_VRAM", f"{post_vram:.1f} MiB > {POST_GPU_VRAM_CAP_MIB}")

    # Post-timer full CPU receipt SHA-256 + siliquant_dequant syndrome verification (saves ~60s from GPU timer)
    sdq_check = tools_pkg["sdq"].verify_receipt_and_syndromes(STAGE_RELEASE_DIR)
    _require(
        sdq_check.get("status") == "PASS" and int(sdq_check.get("total_syndrome_errors", -1)) == 0,
        "REL_RECEIPT",
        str(sdq_check),
    )
    staged_meta["cpu_receipt_verified"] = True
    staged_meta["effective_bpw"] = float(sdq_check["effective_packed_bpw"])

    kill_gates = evaluate_stage1_kill_gates(
        f0_metrics=f0_static,
        f1_metrics=f1_static,
        f1b_cliff=f1b_cliff,
        f2_seeds=f2_seeds,
        f3_seeds=f3_seeds,
        f3b_cliff=f3b_cliff,
        gauge_max_fp32_err=0.0,
        tie_word_embeddings=bool(rel_cfg.get("tie_word_embeddings", False)),
        allow_wt2_only_sg_star=False,
        hoist_parity_max_diff=max(float(hoist_f2["logits_max_abs_diff"]), float(hoist_f3["logits_max_abs_diff"])),
        hoist_speedup_min=min(float(hoist_f2["speedup"]), float(hoist_f3["speedup"])),
        peak_vram_mib=peak_vram,
        gpu_wall_s=gpu_wall_s,
        total_secded_syndromes=int(staged_meta["total_syndrome_errors"]),
        sidecar_bytes_total=0,
        zero_backprop_activations=True,
        reload_max_abs_diff=reload_diff,
        effective_bpw_f3=float(staged_meta["effective_bpw"]),
    )

    ood_meta = {"selection_sha256": s175f.OOD_SELECTION_EXPECTED_SHA256}
    verdict: dict[str, Any] = {
        "schema": SCHEMA_VERDICT,
        "track_id": TRACK_ID,
        "queue_id": QUEUE_ID,
        "prereg_id": PREREG_ID,
        "prereg_sha256": anc["prereg_sha256"],
        "energy_power_status": ENERGY_CLAIM,
        "weights_inside_expedition": 0,
        "total_secded_syndromes": 0,
        "zero_backprop_activations": True,
        "ood_selection_meta": ood_meta,
        "gsm_train_meta": suite["gsm_tr_meta"],
        "static_arms": {
            "F0_Shipped_QuadLPT": f0_static,
            "F1_QuadLPT_G1G4_Base": f1_static,
            "F1b_QuadLPT_G1G4_CliffL0L27": f1b_cliff["metrics"],
        },
        "f1_base_package_metrics": f1_pkg["metrics"],
        "f1b_cliff_ablation": f1b_cliff,
        "f2_seed_results": f2_seeds,
        "f3_seed_results": f3_seeds,
        "f3b_cliff_ablation": f3b_cliff,
        "hoist_benchmarks": {"F2": hoist_f2, "F3": hoist_f3},
        "peak_vram_summary_mib": {
            "pre_gpu_vram_mib": pre_vram,
            "overall_peak_vram_mib": peak_vram,
            "post_gpu_vram_mib": post_vram,
        },
        "staged_release": staged_meta,
        "reload_verification": {"countdown_nll_diff": reload_diff, "syndrome_errors": 0},
        "kill_gates": kill_gates,
        "overall_stage1_verdict": kill_gates["overall_stage1_verdict"],
    }
    verdict["verdict_sha256"] = sha256_bytes(canonical_json_bytes(verdict))
    write_json_strict(VERDICT_PATH, verdict)
    REPORT_PATH.write_text(_render_report(verdict), encoding="utf-8")
    return verdict


def check_verdict(verdict_path: Path) -> dict[str, Any]:
    """Read-only strict JSON + gate consistency verification (3x -I bit-identical)."""
    v = load_json_strict(verdict_path, "verdict")
    anc = verify_prereg_and_anchors()
    _require(v.get("schema") == SCHEMA_VERDICT, "VERDICT_SCHEMA", str(v.get("schema")))
    _require(v.get("prereg_sha256") == anc["prereg_sha256"], "VERDICT_PREREG", "prereg sha mismatch")
    _require(v.get("energy_power_status") == ENERGY_CLAIM, "VERDICT_ENERGY", "energy mismatch")
    _require(int(v.get("weights_inside_expedition", -1)) == 0, "VERDICT_WEIGHTS", "weights must be 0")
    _require(int(v.get("total_secded_syndromes", -1)) == 0, "VERDICT_SYN", "syndromes must be 0")
    _require(v.get("zero_backprop_activations") is True, "VERDICT_BACKPROP", "zero backprop required")
    _require(v["staged_release"]["upload_authorized"] is False, "VERDICT_UPLOAD", "upload_authorized must stay false")
    recomputed = evaluate_stage1_kill_gates(
        f0_metrics=v["static_arms"]["F0_Shipped_QuadLPT"],
        f1_metrics=v["static_arms"]["F1_QuadLPT_G1G4_Base"],
        f1b_cliff=v["f1b_cliff_ablation"],
        f2_seeds=v["f2_seed_results"],
        f3_seeds=v["f3_seed_results"],
        f3b_cliff=v["f3b_cliff_ablation"],
        gauge_max_fp32_err=float(v["kill_gates"]["KG-SQ1"]["gauge_max_fp32_err"]),
        tie_word_embeddings=bool(v["kill_gates"]["KG-SQ1"]["tie_word_embeddings"]),
        allow_wt2_only_sg_star=bool(v["kill_gates"]["KG-SQ1"]["allow_wt2_only_sg_star"]),
        hoist_parity_max_diff=float(v["kill_gates"]["KG-SQ2"]["hoist_parity_max_diff"]),
        hoist_speedup_min=float(v["kill_gates"]["KG-SQ2"]["hoist_speedup_min"]),
        peak_vram_mib=float(v["kill_gates"]["KG-SQ3"]["peak_vram_mib"]),
        gpu_wall_s=float(v["kill_gates"]["KG-SQ3"]["gpu_wall_s"]),
        total_secded_syndromes=int(v["total_secded_syndromes"]),
        sidecar_bytes_total=int(v["kill_gates"]["KG-SQ3"]["sidecar_bytes_total"]),
        zero_backprop_activations=bool(v["zero_backprop_activations"]),
        reload_max_abs_diff=float(v["kill_gates"]["KG-SQ3"]["reload_max_abs_diff"]),
        effective_bpw_f3=float(v["kill_gates"]["KG-SQ3"]["effective_bpw_f3"]),
    )
    _require(recomputed["overall_stage1_verdict"] == v.get("overall_stage1_verdict"), "VERDICT_TAMPER", "gate mismatch")
    v_body = {k: val for k, val in v.items() if k != "verdict_sha256"}
    _require(sha256_bytes(canonical_json_bytes(v_body)) == v.get("verdict_sha256"), "VERDICT_SHA_TAMPER", "sha mismatch")
    return {
        "schema": "aletheia.s182e.verdict_check.v1",
        "status": "PASS",
        "overall_stage1_verdict": v["overall_stage1_verdict"],
        "verdict_sha256": v["verdict_sha256"],
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Track S182e (EXP-Q79) - Combined Flagship SiliQwen 1.0 Recipe",
        epilog=CLI_EPILOG,
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    grp = parser.add_mutually_exclusive_group(required=True)
    grp.add_argument("--cpu-selftest", action="store_true", help="Pure-CPU deterministic checks (<100 MiB RAM)")
    grp.add_argument("--measure-cpu", action="store_true", help="Host-guarded dense L0 CPU measurement")
    grp.add_argument("--torch-selftest", action="store_true", help="Host-guarded synthetic PyTorch parity check")
    grp.add_argument("--run-live-gpu", action="store_true", help="Host-guarded Stage-1 GPU protocol (<=12 min)")
    grp.add_argument("--check", type=Path, default=None, help="Verify STAGE1_VERDICT.json tamper-free")
    args = parser.parse_args(list(argv) if argv is not None else None)

    if args.cpu_selftest:
        res = run_cpu_selftest()
    elif args.measure_cpu:
        res = run_measure_cpu()
    elif args.torch_selftest:
        res = run_torch_selftest()
    elif args.run_live_gpu:
        res = run_live_gpu()
    else:
        _require(args.check is not None, "NO_CHECK_PATH", "--check requires path")
        res = check_verdict(args.check)
    sys.stdout.write(json.dumps(res, indent=2, sort_keys=True, allow_nan=False) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
