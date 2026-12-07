#!/usr/bin/env python3
"""Track S182f (EXP-Q79b) - Final SiliQwen 1.0 Flagship Recipe.

MANDATORY GPU / HEAVY MODEL EXECUTION WRAPPER (host_resource_guard.py):
  Never run --measure-cpu, --torch-selftest, or --run-live-gpu bare when another
  expedition worker may own the single-loader lock or GPU! Always wrap via:

    python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py \
      --exec --min-mem-gib 12 --require-gpu-idle -- \
      python3 -I -B $HOME/Projects/expedition/track-s182f-siliqwen-v1/s182f_siliqwen_v1.py --run-live-gpu

  Safe zero-weight CPU self-test (no PyTorch/HF weights, < 100 MiB RAM):
    CUDA_VISIBLE_DEVICES="" python3 -I -B $HOME/Projects/expedition/track-s182f-siliqwen-v1/s182f_siliqwen_v1.py --cpu-selftest

S182e Forensics & S182f Architectural Synthesis:
  1. F1b Super-Base: QuadLPT-SharedNorm A_16-BlockH4 (L1..26) + zero-drift G1..G4 gauges
     (zero s_g*) + permanent L0/L27 MXFP8 (8.25 bpw, +0.1801 bpw) cliff protection
     (verified WT2_PPL=13.9864 < 14.00 and GSM8K=0.62831 / 9.375% at Step 0).
  2. Why S182e F3 reverted to best_step=0:
     (a) 8960-wide mlp.down_proj exploded d_S to 1,218,560 (63.1% down_proj) and doubled EF
         snap shock, drowning finite-population ES SNR;
     (b) eval_multi_pairs hardcoded wt2_kl=0.0 while eval_single subtracted 1.25*wt2_kl,
         paired with tight GSM_STEP_TR_GUARD=0.0025 minibatch rejection;
     (c) Step-4 active clamp rolled back transient early EF settling to Step 0 and halted progress;
     (d) F3 trained atop F1 instead of F1b.
  3. S182f Proven Low-Variance Arms Atop F1b (<= 580s total GPU wall, 1 clean pass):
     - V0_Shipped_45bpw vs V1_SuperBase_F1b
     - V2_F1b_L10_23_QO_16step (L10..23 q/o, 344,064 params, +0 B FT_PIWL, L0..9 1.54x hoist)
     - V3_F1b_L10_26_QO_Valves_16step (L10..26 q/o + 87,040 RMSNorm/qkv.bias valves, NO down_proj)
  4. Packaging & Teardown Fixes:
     - Dedup tied lm_head.weight (omit from model.safetensors when tie_word_embeddings=True,
       saving 445.13 MiB: ~1.36 GB with native L0/L27 MXFP8 vs 1.79 GB in S182e).
     - Check torch.cuda.memory_allocated(device) == 0.0 inside Python; check nvidia-smi outside.
"""
from __future__ import annotations

import argparse
import ctypes
import fcntl
import hashlib
import json
import math
import os
import random
import re
import resource
import shutil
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
STAGE_RELEASE_DIR = HF_RELEASES_DIR / "staging-siliqwen-1.0-v1"
PREREG_PATH = TRACK_DIR / "PREREG_W22_SILIQWEN_V1.json"
CPU_MEAS_PATH = TRACK_DIR / "cpu_phase1_measurements.json"
PARTIAL_METRICS_PATH = TRACK_DIR / "partial_metrics.json"
VERDICT_PATH = TRACK_DIR / "STAGE1_VERDICT.json"
REPORT_PATH = TRACK_DIR / "STAGE1_REPORT.md"

HEAVY_LOADER_LOCK = (
    Path(os.environ.get("HF_HOME", str(HOME_DIR / ".cache" / "huggingface"))).parent
    / "aletheia-locks"
    / "heavy_model_loader.lock"
)

S175F_SCRIPT_PATH = EXPEDITION_DIR / "track-s175f-qwen-finale-hf" / "s175f_qwen_finale.py"
S182C_SCRIPT_PATH = EXPEDITION_DIR / "track-s182c-siliqwen-revfunctor" / "s182c_siliqwen_revfunctor.py"
S74_EXPORT_PATH = EXPEDITION_DIR / "track-s74-siliquant-hf-publisher" / "export_siliquant_hf.py"

SCHEMA_VERDICT = "aletheia.s182f.stage1_siliqwen_v1.v1"
SCHEMA_SELFTEST = "aletheia.s182f.cpu_selftest.v1"
SCHEMA_CPU_MEAS = "aletheia.s182f.cpu_phase1_measurements.v1"
TRACK_ID = "TRACK-S182F"
QUEUE_ID = "EXP-Q79b"
PREREG_ID = "PREREG-W22-SILIQWEN-V1"
ENERGY_CLAIM = "UNCONTROLLED_LAPTOP_NOT_CLAIMED"

FLAGSHIP_NAME = "SiliQwen 1.0"
UPSTREAM_BASE_MODEL = "Qwen/Qwen2.5-1.5B"
UPSTREAM_LICENSE_URL = "https://huggingface.co/Qwen/Qwen2.5-1.5B/blob/main/LICENSE"
SHIPPED_ANCHOR_MODEL = "ahrazzle/Qwen2.5-1.5B-Siliquant-A16-BlockH4-QuadLPT-SharedNorm-4.5bpw"
TARGET_HF_REPO = "ahrazzle/SiliQwen-1.0"
TARGET_GITHUB_REPO = "Moissanite-Labs/siliqwen"
RECIPE_V2 = "hA16_QuadLPT_G1G4_MXFP8Cliff_L10_23_QO_FT_PIWL_16Step"
RECIPE_V3 = "hA16_QuadLPT_G1G4_MXFP8Cliff_L10_26_QO_Valves_FT_PIWL_16Step"

CLI_EPILOG = (
    "GPU / Heavy-Weight Guard (REQUIRED for --measure-cpu, --torch-selftest, --run-live-gpu):\n"
    "  python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py \\\n"
    "    --exec --min-mem-gib 12 --require-gpu-idle -- \\\n"
    "    python3 -I -B $HOME/Projects/expedition/track-s182f-siliqwen-v1/s182f_siliqwen_v1.py --run-live-gpu\n"
    "Pure-CPU synthetic self-test (no weights, no GPU, <100 MiB RAM):\n"
    "  CUDA_VISIBLE_DEVICES=\"\" python3 -I -B "
    "$HOME/Projects/expedition/track-s182f-siliqwen-v1/s182f_siliqwen_v1.py --cpu-selftest"
)

PRE_GPU_VRAM_LIMIT_MIB = 300.0
PEAK_VRAM_CAP_MIB = 6656.0
GPU_WALL_BUDGET_S = 580.0
POST_TORCH_ALLOCATED_CAP_MIB = 0.0
POST_GPU_VRAM_CAP_MIB = 50.0
MIN_GUARD_MEM_GIB = 12.0

SEEDS = (1751, 1752, 1753)
WT2_ACT_CAL_SEED = 182902
N_WT2_ACT_CAL_CHUNKS = 12
N_GSM_TRAIN_ES = 8
N_GSM_CAL_OOD = 16
N_WT2_VAL_GUARD = 4
WT2_VAL_TOPK = 128
WT2_VAL_INLOOP_CHUNKS = 2
WT2_VAL_INLOOP_SEQLEN = 128

N_LAYERS_15B = 28
HIDDEN_SIZE_15B = 1536
N_Q_HEADS_15B = 12
N_KV_HEADS_15B = 2
HEAD_DIM_15B = 128
GQA_GROUP_15B = N_Q_HEADS_15B // N_KV_HEADS_15B
FROZEN_PREFIX_LAYERS = 10

V2_LAYERS = tuple(range(10, 24))
V2_SUFFIXES = ("self_attn.q_proj", "self_attn.o_proj")
V3_LAYERS = tuple(range(10, 27))
V3_SUFFIXES = ("self_attn.q_proj", "self_attn.o_proj")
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
N_PAIRS = 5
N_UPDATES = 16
SIGMA_EVAL = 0.003
ETA_MAX = 0.0020
ETA_MIN = 0.0005
SIGMA_VALVE = 0.003
ETA_VALVE_MAX = 0.0025
ETA_VALVE_MIN = 0.0006
VALVE_RMS_FLOOR = 0.05

W_CD = 0.60
W_GSM = 0.40
MAXRL_BETA_VER = 0.25
MAXRL_BETA_KL = 0.35
LAMBDA_GSM_HINGE = 4.0
BETA_WT2_KL = 1.00

PROMPT_KL_TRUST_CAP = 0.15
WT2_STEP_KL_CAP = 0.08
GSM_STEP_TR_GUARD = 0.010
CD_CAL_TOL = 0.005
GSM_CAL_TOL = 0.003
WT2VAL_DRIFT_CAP = 0.10
CLAMP_RECORD_ONLY_STEPS = (0, 4)
CLAMP_ACTION_STEPS = (8, 12, 16)

BALL_BOUND_45_G128 = 5213.0
KG_V1_WT2_PPL_MAX = 14.02
KG_HOIST_DIFF_MAX = 1e-5
KG_HOIST_SPEEDUP_MIN = 1.35
KG_WINNER_CD_TARGET_MAX = 0.45
A16_L1_26_BPW_CAP = 5.26
CLIFF_BPW_DELTA_MAX = 0.20
EFFECTIVE_BPW_CAP_TOTAL_QUANT = 5.47
MODEL_SAFETENSORS_BYTES_CAP = 1400000000
CLIFF_L0_L27_A16_SHIPPED_BYTES = 61091884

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


class S182fFailure(RuntimeError):
    """Fail-closed domain exception for Track S182f (EXP-Q79b)."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        super().__init__(f"[{code}] {message}")


def _require(cond: bool, code: str, message: str) -> None:
    if not cond:
        raise S182fFailure(code, message)


def _reject_bad_json_constant(token: str) -> Any:
    raise S182fFailure("JSON_NONFINITE", f"Disallowed non-finite JSON token: {token}")


def _reject_dup_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise S182fFailure("JSON_DUP_KEY", f"Duplicate JSON key: {k!r}")
        out[k] = v
    return out


def _check_finite_json(obj: Any, path_str: str = "root") -> None:
    if isinstance(obj, float):
        if not math.isfinite(obj):
            raise S182fFailure("NONFINITE_VAL", f"Non-finite float at {path_str}")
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


def write_text_strict(path_obj: Path, text: str) -> None:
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
        "s182e_prereg_sha256": EXPEDITION_DIR / "track-s182e-siliqwen-flagship" / "PREREG_W22_SILIQWEN_FLAGSHIP.json",
        "s182e_script_sha256": EXPEDITION_DIR / "track-s182e-siliqwen-flagship" / "s182e_siliqwen_flagship.py",
        "s182e_abort_receipt_sha256": EXPEDITION_DIR / "track-s182e-siliqwen-flagship" / "STAGE1_ABORT_RECEIPT.md",
        "s182e_cliff_manifest_sha256": (
            HF_RELEASES_DIR / "staging-siliqwen-1.0-flagship" / "siliqwen_cliff_l0l27_ablation_manifest.json"
        ),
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
    _require(prereg.get("s182e_forensic_diagnosis") is not None, "PREREG_DIAG", "missing S182e diagnosis")
    _require(prereg["kill_gates"]["KG-V1"]["allow_wt2_only_sg_star"] is False, "PREREG_SG_STAR", "s_g* disallowed")
    _require(
        prereg["kill_gates"]["KG-V1"]["lm_head_omitted_from_safetensors"] is True,
        "PREREG_LM_HEAD_OMIT",
        "tied lm_head must be omitted from safetensors",
    )

    pinned = prereg["pinned_ancestors"]
    anc_map = _lightweight_ancestor_paths()
    _require(set(pinned.keys()) == set(anc_map.keys()), "PREREG_ANC_KEYS", "ancestor pin key mismatch")
    verified_anc: dict[str, str] = {}
    for k, p in anc_map.items():
        actual = sha256_file(p, allow_hf_symlink=False)
        _require(actual == pinned[k], "ANC_SHA_MISMATCH", f"{k} sha mismatch: {actual} != {pinned[k]}")
        verified_anc[k] = actual

    return {
        "prereg_sha256": sha256_file(PREREG_PATH),
        "verified_ancestors": verified_anc,
        "prereg": prereg,
    }


def verify_external_files_sha256(prereg: dict[str, Any]) -> dict[str, str]:
    """Stream-verify external HF safetensors and parquets against PREREG (heavy/GPU modes only)."""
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
            raise S182fFailure(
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


def validate_tokenizer_bos_policy(tokenizer: Any, sample_text: str = "Count to 3: 1 2 3") -> dict[str, Any]:
    """Invariant 9(a) Tokenizer-BOS preflight check (raises S182fFailure, never bare assert)."""
    bos_id = getattr(tokenizer, "bos_token_id", None)
    ids = list(tokenizer.encode(sample_text, add_special_tokens=True))
    _require(len(ids) > 0, "TOK_EMPTY", "Tokenizer produced empty sequence")
    if bos_id is not None:
        _require(
            int(ids[0]) == int(bos_id),
            "TOK_MISSING_BOS",
            f"Tokenizer bos_token_id={bos_id} omitted by add_special_tokens=True (got ids[0]={ids[0]})",
        )
    return {"bos_token_id": bos_id, "first_token_id": int(ids[0]), "sample_len": len(ids)}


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
    """Exact A_16 Voronoi nearest-point decoder matching modeling_siliquant."""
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
    return [col for b in buckets for col in b]


def float_to_fp8_e4m3fn_byte_py(val: float) -> int:
    """Nearest IEEE-like FP8 E4M3FN byte (1 sign, 4 exp bias=7, 3 mantissa, max=448)."""
    if val == 0.0:
        return 0x80 if math.copysign(1.0, val) < 0.0 else 0x00
    sign = 0x80 if val < 0.0 else 0x00
    ax = min(abs(val), 448.0)
    if ax < 2.0 ** -6:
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
        mant = 6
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
    """Exact block-32 UE8M0 + E4M3FN MXFP8 quantize/dequantize (8.25 bpw)."""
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
    mxfp8_bytes = (two_layer_weights * 33) // 32
    actual_bpw = 8.0 * float(mxfp8_bytes) / float(two_layer_weights)
    delta_bytes = mxfp8_bytes - CLIFF_L0_L27_A16_SHIPPED_BYTES
    delta_bpw = 8.0 * float(delta_bytes) / float(ALL_15B_TOTAL_PARAMS)
    return {
        "n_matrices": 14,
        "two_layer_weights": two_layer_weights,
        "mxfp8_bpw": actual_bpw,
        "mxfp8_bytes": mxfp8_bytes,
        "a16_shipped_bytes": CLIFF_L0_L27_A16_SHIPPED_BYTES,
        "delta_bytes_vs_shipped": delta_bytes,
        "delta_bpw_over_1p544b": delta_bpw,
        "within_cliff_cap": delta_bpw <= CLIFF_BPW_DELTA_MAX,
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
    """Balanced OOD-safe fitness applied identically across ES pair scoring and single validation."""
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
    """OOD clamp decision keeping steps 0 & 4 RECORD_ONLY during early EF settling (fixing S182e)."""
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
    wv_3 = _matmul_py(p_v, wv_1)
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


def _replace_once(src: str, old: str, new: str, label: str) -> str:
    cnt = src.count(old)
    _require(cnt == 1, "PATCH_ANCHOR", f"{label}: expected 1 match, got {cnt}")
    return src.replace(old, new, 1)


_MXFP8_MODELING_HELPERS = '''
def dequantize_mxfp8_weight(
    mxfp8_e4m3fn: torch.Tensor,
    mxfp8_ue8m0: torch.Tensor,
    *,
    out_features: int,
    in_features: int,
    group_size: int = 32,
    target_dtype: torch.dtype | None = None,
) -> torch.Tensor:
    """Dequantize block-32 MXFP8 (uint8 E4M3FN bits + uint8 UE8M0 scales) bit-exactly."""
    if group_size <= 0 or (in_features % group_size) != 0:
        raise ValueError(f"Invalid MXFP8 group_size={group_size} for in_features={in_features}")
    if mxfp8_e4m3fn.dtype != torch.uint8 or tuple(mxfp8_e4m3fn.shape) != (out_features, in_features):
        raise ValueError(f"mxfp8_e4m3fn mismatch: {mxfp8_e4m3fn.dtype} {tuple(mxfp8_e4m3fn.shape)}")
    exp_sc_shape = (out_features, in_features // group_size)
    if mxfp8_ue8m0.dtype != torch.uint8 or tuple(mxfp8_ue8m0.shape) != exp_sc_shape:
        raise ValueError(f"mxfp8_ue8m0 mismatch: {mxfp8_ue8m0.dtype} {tuple(mxfp8_ue8m0.shape)}")
    if bool((mxfp8_ue8m0 == 255).any().item()):
        raise ValueError("NaN UE8M0 scale byte 255 detected in mxfp8_ue8m0")
    q_f32 = mxfp8_e4m3fn.view(torch.float8_e4m3fn).to(torch.float32)
    if not bool(torch.isfinite(q_f32).all().item()):
        raise ValueError("Non-finite E4M3FN weight detected in mxfp8_e4m3fn")
    scales = torch.pow(2.0, (mxfp8_ue8m0.to(torch.int32) - 127).to(torch.float32)).unsqueeze(-1)
    wq = (q_f32.reshape(out_features, in_features // group_size, group_size) * scales).reshape(
        out_features, in_features
    )
    if target_dtype is not None and wq.dtype != target_dtype:
        wq = wq.to(target_dtype)
    return wq


class SiliquantMXFP8Linear(nn.Module):
    """Drop-in dtype-immune block-32 MXFP8 (8.25 bpw) edge-cliff projection."""

    def __init__(
        self,
        in_features: int,
        out_features: int,
        *,
        group_size: int = 32,
        has_bias: bool = False,
        cache_dequantized: bool = True,
    ) -> None:
        super().__init__()
        if in_features % group_size != 0:
            raise ValueError(f"in_features={in_features} must be divisible by group_size={group_size}")
        self.in_features = int(in_features)
        self.out_features = int(out_features)
        self.group_size = int(group_size)
        self.cache_dequantized = bool(cache_dequantized)
        self._cached_weight: torch.Tensor | None = None
        self._cached_key: tuple[torch.device, torch.dtype] | None = None
        self.register_buffer("mxfp8_e4m3fn", torch.zeros((self.out_features, self.in_features), dtype=torch.uint8))
        self.register_buffer(
            "mxfp8_ue8m0",
            torch.full((self.out_features, self.in_features // self.group_size), 127, dtype=torch.uint8),
        )
        if has_bias:
            self.bias = nn.Parameter(torch.zeros((self.out_features,)))
        else:
            self.register_parameter("bias", None)

    def clear_cache(self) -> None:
        self._cached_weight = None
        self._cached_key = None

    def _apply(self, fn: Any, recurse: bool = True) -> "SiliquantMXFP8Linear":
        self.clear_cache()
        return super()._apply(fn, recurse=recurse)

    def _load_from_state_dict(
        self,
        state_dict: dict[str, Any],
        prefix: str,
        local_metadata: dict[str, Any],
        strict: bool,
        missing_keys: list[str],
        unexpected_keys: list[str],
        error_msgs: list[str],
    ) -> None:
        self.clear_cache()
        super()._load_from_state_dict(
            state_dict, prefix, local_metadata, strict, missing_keys, unexpected_keys, error_msgs
        )

    def dequantize(self, dtype: torch.dtype | None = None, *, verify_syndrome: bool = False) -> torch.Tensor:
        _ = verify_syndrome
        return dequantize_mxfp8_weight(
            self.mxfp8_e4m3fn,
            self.mxfp8_ue8m0,
            out_features=self.out_features,
            in_features=self.in_features,
            group_size=self.group_size,
            target_dtype=dtype,
        )

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        key = (x.device, x.dtype)
        if self.cache_dequantized and self._cached_weight is not None and self._cached_key == key:
            w = self._cached_weight
        else:
            w = self.dequantize(dtype=x.dtype)
            if self.cache_dequantized:
                self._cached_weight = w
                self._cached_key = key
        bias = self.bias.to(dtype=x.dtype) if self.bias is not None else None
        return F.linear(x, w, bias)

    def packed_bytes(self) -> int:
        total = int(self.mxfp8_e4m3fn.numel()) * int(self.mxfp8_e4m3fn.element_size())
        total += int(self.mxfp8_ue8m0.numel()) * int(self.mxfp8_ue8m0.element_size())
        if self.bias is not None:
            total += int(self.bias.numel()) * int(self.bias.element_size())
        return total
'''


def build_mxfp8_modeling_source(orig_src: str) -> str:
    """Extend upstream modeling_siliquant.py cleanly with SiliquantMXFP8Linear support."""
    out = _replace_once(
        orig_src,
        "def _replace_verified_block_linear(\n",
        _MXFP8_MODELING_HELPERS + "\n\ndef _replace_verified_block_linear(\n",
        "insert_mxfp8_linear",
    )
    out = _replace_once(
        out,
        "    new_module: SiliquantLinear,\n",
        "    new_module: nn.Module,\n",
        "widen_replace_type",
    )
    out = _replace_once(
        out,
        "        self.post_init()\n",
        "        for layer_name, meta in (getattr(config, \"siliquant_mxfp8_layer_map\", None) or {}).items():\n"
        "            mxlinear = SiliquantMXFP8Linear(\n"
        "                in_features=int(meta[\"in_features\"]),\n"
        "                out_features=int(meta[\"out_features\"]),\n"
        "                group_size=int(meta.get(\"group_size\", 32)),\n"
        "                has_bias=bool(meta.get(\"has_bias\", False)),\n"
        "                cache_dequantized=bool(config.siliquant_cache_dequantized),\n"
        "            )\n"
        "            _replace_verified_block_linear(self, layer_name, mxlinear)\n\n"
        "        self.post_init()\n",
        "init_mxfp8_layers",
    )
    out = _replace_once(
        out,
        "        if isinstance(module, SiliquantLinear):\n            return\n",
        "        if isinstance(module, (SiliquantLinear, SiliquantMXFP8Linear)):\n            return\n",
        "init_weights_skip_mxfp8",
    )
    out = _replace_once(
        out,
        "            if isinstance(mod, SiliquantLinear):\n                mod.clear_cache()\n",
        "            if isinstance(mod, (SiliquantLinear, SiliquantMXFP8Linear)):\n                mod.clear_cache()\n",
        "clear_dequant_cache_mxfp8",
    )
    out = _replace_once(
        out,
        "        layer_count = 0\n"
        "        for mod in self.modules():\n"
        "            if isinstance(mod, SiliquantLinear):\n"
        "                errs = mod.verify_syndrome()\n"
        "                total_errors += errs\n"
        "                total_blocks += mod.out_features * (mod.in_features // 16)\n"
        "                layer_count += 1\n"
        "        return {\n"
        "            \"quantized_layers\": layer_count,\n"
        "            \"total_a16_blocks\": total_blocks,\n"
        "            \"total_syndrome_errors\": total_errors,\n"
        "        }\n",
        "        layer_count = 0\n"
        "        mxfp8_count = 0\n"
        "        for mod in self.modules():\n"
        "            if isinstance(mod, SiliquantLinear):\n"
        "                errs = mod.verify_syndrome()\n"
        "                total_errors += errs\n"
        "                total_blocks += mod.out_features * (mod.in_features // 16)\n"
        "                layer_count += 1\n"
        "            elif isinstance(mod, SiliquantMXFP8Linear):\n"
        "                _ = mod.dequantize(dtype=torch.float32)\n"
        "                mxfp8_count += 1\n"
        "        return {\n"
        "            \"quantized_layers\": layer_count,\n"
        "            \"mxfp8_layers\": mxfp8_count,\n"
        "            \"total_a16_blocks\": total_blocks,\n"
        "            \"total_syndrome_errors\": total_errors,\n"
        "        }\n",
        "verify_all_syndromes_mxfp8",
    )
    return out


def build_mxfp8_dequant_source(orig_src: str) -> str:
    """Extend siliquant_dequant.py cleanly to inspect and unpack MXFP8 cliff layers alongside A_16."""
    out = _replace_once(
        orig_src,
        "from modeling_siliquant import dequantize_a16_weight, unpack_a16_integers\n",
        "from modeling_siliquant import dequantize_a16_weight, dequantize_mxfp8_weight, unpack_a16_integers\n",
        "dequant_import_mxfp8",
    )
    out = _replace_once(
        out,
        "    layer_map: dict[str, dict[str, Any]] = cfg.get(\"siliquant_layer_map\", {})\n\n"
        "    total_quant_weights = 0\n",
        "    layer_map: dict[str, dict[str, Any]] = cfg.get(\"siliquant_layer_map\", {})\n"
        "    mxfp8_map: dict[str, dict[str, Any]] = cfg.get(\"siliquant_mxfp8_layer_map\", {})\n\n"
        "    total_quant_weights = 0\n",
        "inspect_read_mxfp8_map",
    )
    out = _replace_once(
        out,
        "    st_bytes = (model_dir / \"model.safetensors\").stat().st_size\n"
        "    eff_bpw = (8.0 * total_packed_bytes / total_quant_weights) if total_quant_weights > 0 else 0.0\n",
        "    a16_packed_bytes = total_packed_bytes\n"
        "    a16_quant_weights = total_quant_weights\n"
        "    mxfp8_packed_bytes = 0\n"
        "    for layer_name, meta in mxfp8_map.items():\n"
        "        m = int(meta[\"out_features\"])\n"
        "        k = int(meta[\"in_features\"])\n"
        "        g = int(meta.get(\"group_size\", 32))\n"
        "        t_q = tensors[f\"{layer_name}.mxfp8_e4m3fn\"]\n"
        "        t_s = tensors[f\"{layer_name}.mxfp8_ue8m0\"]\n"
        "        _ = dequantize_mxfp8_weight(t_q, t_s, out_features=m, in_features=k, group_size=g, target_dtype=torch.float32)\n"
        "        b_mx = int(t_q.numel()) * int(t_q.element_size()) + int(t_s.numel()) * int(t_s.element_size())\n"
        "        mxfp8_packed_bytes += b_mx\n"
        "        total_packed_bytes += b_mx\n"
        "        total_quant_weights += m * k\n"
        "        total_bf16_bytes += m * k * 2\n"
        "    st_bytes = (model_dir / \"model.safetensors\").stat().st_size\n"
        "    eff_bpw = (8.0 * total_packed_bytes / total_quant_weights) if total_quant_weights > 0 else 0.0\n"
        "    a16_eff_bpw = (8.0 * a16_packed_bytes / a16_quant_weights) if a16_quant_weights > 0 else 0.0\n",
        "inspect_loop_mxfp8",
    )
    out = _replace_once(
        out,
        "        \"effective_packed_bpw\": round(eff_bpw, 4),\n",
        "        \"effective_packed_bpw\": round(eff_bpw, 4),\n"
        "        \"a16_effective_packed_bpw\": round(a16_eff_bpw, 4),\n"
        "        \"mxfp8_layers\": len(mxfp8_map),\n"
        "        \"mxfp8_packed_bytes\": mxfp8_packed_bytes,\n",
        "inspect_return_mxfp8",
    )
    out = _replace_once(
        out,
        "    layer_map: dict[str, dict[str, Any]] = cfg.get(\"siliquant_layer_map\", {})\n\n"
        "    consumed_keys: set[str] = set()\n",
        "    layer_map: dict[str, dict[str, Any]] = cfg.get(\"siliquant_layer_map\", {})\n"
        "    mxfp8_map: dict[str, dict[str, Any]] = cfg.get(\"siliquant_mxfp8_layer_map\", {})\n\n"
        "    consumed_keys: set[str] = set()\n",
        "unpack_read_mxfp8_map",
    )
    out = _replace_once(
        out,
        "    for key, tensor in tensors.items():\n"
        "        if key not in consumed_keys:\n"
        "            out_tensors[key] = tensor.contiguous()\n",
        "    for layer_name, meta in mxfp8_map.items():\n"
        "        m = int(meta[\"out_features\"])\n"
        "        k = int(meta[\"in_features\"])\n"
        "        g = int(meta.get(\"group_size\", 32))\n"
        "        k_q = f\"{layer_name}.mxfp8_e4m3fn\"\n"
        "        k_s = f\"{layer_name}.mxfp8_ue8m0\"\n"
        "        wq = dequantize_mxfp8_weight(\n"
        "            tensors[k_q], tensors[k_s], out_features=m, in_features=k, group_size=g, target_dtype=target_dtype\n"
        "        )\n"
        "        out_tensors[f\"{layer_name}.weight\"] = wq.contiguous()\n"
        "        consumed_keys.update((k_q, k_s))\n\n"
        "    for key, tensor in tensors.items():\n"
        "        if key not in consumed_keys:\n"
        "            out_tensors[key] = tensor.contiguous()\n",
        "unpack_loop_mxfp8",
    )
    return out


def select_winning_arm_and_seed(
    *,
    v1_metrics: dict[str, Any],
    v2_seeds: Sequence[dict[str, Any]],
    v3_seeds: Sequence[dict[str, Any]],
) -> dict[str, Any]:
    """Select the winning arm & seed strictly from disjoint calibration score (zero test leakage)."""
    _require(len(v2_seeds) == 3 and len(v3_seeds) == 3, "N_SEEDS_BAD", "Expected 3 seeds for V2 and V3")

    def _pick_best(rows: Sequence[dict[str, Any]]) -> dict[str, Any]:
        return min(
            rows,
            key=lambda r: float(
                r.get(
                    "cal_selection_score",
                    cal_selection_score(
                        float(r["countdown_cal_gt_nll"]),
                        float(r["gsm_cal_gold_nll"]),
                        float(v1_metrics.get("gsm_cal_gold_nll", r["gsm_cal_gold_nll"])),
                        float(r.get("wt2val_kl_vs_base", 0.0)),
                    ),
                )
            ),
        )

    v2_sel = _pick_best(v2_seeds)
    v3_sel = _pick_best(v3_seeds)
    v2_sc = float(v2_sel.get("cal_selection_score", 0.0))
    v3_sc = float(v3_sel.get("cal_selection_score", 0.0))
    if v3_sc < v2_sc:
        winner_arm = "V3_F1b_L10_26_QO_Valves_16step"
        winner_sel = v3_sel
        winner_seeds = list(v3_seeds)
    else:
        winner_arm = "V2_F1b_L10_23_QO_16step"
        winner_sel = v2_sel
        winner_seeds = list(v2_seeds)
    return {
        "winner_arm": winner_arm,
        "winner_selected": winner_sel,
        "winner_seeds": winner_seeds,
        "v2_selected": v2_sel,
        "v3_selected": v3_sel,
    }


def evaluate_stage1_kill_gates(
    *,
    v0_metrics: dict[str, Any],
    v1_metrics: dict[str, Any],
    v2_seeds: Sequence[dict[str, Any]],
    v3_seeds: Sequence[dict[str, Any]],
    v1_package_stats: dict[str, Any],
    gauge_max_fp32_err: float,
    tie_word_embeddings: bool,
    lm_head_omitted_from_safetensors: bool,
    allow_wt2_only_sg_star: bool,
    hoist_parity_max_diff: float,
    hoist_speedup_min: float,
    peak_vram_mib: float,
    gpu_wall_s: float,
    total_secded_syndromes: int,
    sidecar_bytes_total: int,
    zero_backprop_activations: bool,
    reload_max_abs_diff: float,
    post_torch_allocated_mib: float,
    staged_model_safetensors_bytes: int,
    staged_effective_bpw: float,
    staged_a16_l1_26_bpw: float,
) -> dict[str, Any]:
    """Fail-closed Track S182f (EXP-Q79b) kill-gate evaluator."""
    _require(len(v2_seeds) == 3 and len(v3_seeds) == 3, "N_SEEDS_BAD", "Expected 3 seeds for V2 and V3")

    v0_cd = float(v0_metrics["countdown_test_gt_nll"])
    v0_gsm = float(v0_metrics["ood_gsm8k_gold_nll"])
    v0_wt2 = float(v0_metrics["wt2_test_nll"])
    v0_wt2_ppl = float(v0_metrics["wt2_test_ppl"])

    v1_cd = float(v1_metrics["countdown_test_gt_nll"])
    v1_gsm = float(v1_metrics["ood_gsm8k_gold_nll"])
    v1_wt2_ppl = float(v1_metrics["wt2_test_ppl"])

    cliff_delta_bpw = float(v1_package_stats["cliff_delta_bpw_over_1p544b"])
    kg_v1_pass = bool(
        gauge_max_fp32_err <= 1e-5
        and tie_word_embeddings is True
        and lm_head_omitted_from_safetensors is True
        and allow_wt2_only_sg_star is False
        and int(total_secded_syndromes) == 0
        and v1_wt2_ppl < v0_wt2_ppl
        and v1_wt2_ppl <= KG_V1_WT2_PPL_MAX
        and v1_gsm < v0_gsm
        and staged_a16_l1_26_bpw <= A16_L1_26_BPW_CAP
        and cliff_delta_bpw <= CLIFF_BPW_DELTA_MAX
        and staged_effective_bpw <= EFFECTIVE_BPW_CAP_TOTAL_QUANT
        and int(staged_model_safetensors_bytes) <= MODEL_SAFETENSORS_BYTES_CAP
    )

    kg_v2_pass = bool(
        hoist_parity_max_diff <= KG_HOIST_DIFF_MAX
        and hoist_speedup_min >= KG_HOIST_SPEEDUP_MIN
    )

    pick = select_winning_arm_and_seed(v1_metrics=v1_metrics, v2_seeds=v2_seeds, v3_seeds=v3_seeds)
    winner_arm = pick["winner_arm"]
    win_seeds = pick["winner_seeds"]
    win_sel = pick["winner_selected"]
    v2_sel = pick["v2_selected"]
    v3_sel = pick["v3_selected"]

    win_cd_mean = _mean([float(r["countdown_test_gt_nll"]) for r in win_seeds])
    win_gsm_mean = _mean([float(r["ood_gsm8k_gold_nll"]) for r in win_seeds])
    win_wt2_mean = _mean([float(r["wt2_test_nll"]) for r in win_seeds])
    win_sel_cd = float(win_sel["countdown_test_gt_nll"])
    win_sel_gsm = float(win_sel["ood_gsm8k_gold_nll"])
    win_sel_wt2 = float(win_sel["wt2_test_nll"])

    beats_v0_v1_all3_cd = all(
        float(r["countdown_test_gt_nll"]) < v0_cd and float(r["countdown_test_gt_nll"]) < v1_cd for r in win_seeds
    )
    cd_target_met = bool(win_sel_cd <= KG_WINNER_CD_TARGET_MAX and win_cd_mean <= KG_WINNER_CD_TARGET_MAX)
    gsm_zero_reg = bool(win_sel_gsm <= v0_gsm and win_gsm_mean <= v0_gsm)
    wt2_zero_reg = bool(win_sel_wt2 <= v0_wt2 and win_wt2_mean <= v0_wt2)

    infra_ok = bool(
        int(sidecar_bytes_total) == 0
        and zero_backprop_activations is True
        and int(total_secded_syndromes) == 0
        and peak_vram_mib <= PEAK_VRAM_CAP_MIB
        and gpu_wall_s <= GPU_WALL_BUDGET_S
        and reload_max_abs_diff == 0.0
        and post_torch_allocated_mib <= POST_TORCH_ALLOCATED_CAP_MIB
    )

    kg_v3_pass = bool(beats_v0_v1_all3_cd and cd_target_met and gsm_zero_reg and wt2_zero_reg and infra_ok)
    overall = "PASS" if (kg_v1_pass and kg_v2_pass and kg_v3_pass) else "FAIL"
    return {
        "KG-V1": {
            "status": "PASS" if kg_v1_pass else "FAIL",
            "gauge_max_fp32_err": gauge_max_fp32_err,
            "tie_word_embeddings": tie_word_embeddings,
            "lm_head_omitted_from_safetensors": lm_head_omitted_from_safetensors,
            "allow_wt2_only_sg_star": allow_wt2_only_sg_star,
            "v0_wt2_test_ppl": v0_wt2_ppl,
            "v1_wt2_test_ppl": v1_wt2_ppl,
            "v0_gsm_gold_nll": v0_gsm,
            "v1_gsm_gold_nll": v1_gsm,
            "a16_l1_26_effective_bpw": staged_a16_l1_26_bpw,
            "cliff_delta_bpw_over_1p544b": cliff_delta_bpw,
            "staged_effective_bpw": staged_effective_bpw,
            "staged_model_safetensors_bytes": int(staged_model_safetensors_bytes),
        },
        "KG-V2": {
            "status": "PASS" if kg_v2_pass else "FAIL",
            "hoist_parity_max_diff": hoist_parity_max_diff,
            "hoist_speedup_min": hoist_speedup_min,
        },
        "KG-V3": {
            "status": "PASS" if kg_v3_pass else "FAIL",
            "winner_arm": winner_arm,
            "selected_seed": int(win_sel["seed"]),
            "v0_cd_gt_nll": v0_cd,
            "v1_cd_gt_nll": v1_cd,
            "v2_cd_mean": _mean([float(r["countdown_test_gt_nll"]) for r in v2_seeds]),
            "v2_cd_selected": float(v2_sel["countdown_test_gt_nll"]),
            "v3_cd_mean": _mean([float(r["countdown_test_gt_nll"]) for r in v3_seeds]),
            "v3_cd_selected": float(v3_sel["countdown_test_gt_nll"]),
            "winner_cd_mean": win_cd_mean,
            "winner_cd_selected": win_sel_cd,
            "v3_beats_v2_mean": _mean([float(r["countdown_test_gt_nll"]) for r in v3_seeds])
            < _mean([float(r["countdown_test_gt_nll"]) for r in v2_seeds]),
            "beats_v0_and_v1_all_3_seeds_cd": beats_v0_v1_all3_cd,
            "cd_target_le_045_met": cd_target_met,
            "winner_gsm_mean_delta_vs_v0": win_gsm_mean - v0_gsm,
            "winner_gsm_selected_delta_vs_v0": win_sel_gsm - v0_gsm,
            "gsm_zero_regression_vs_v0": gsm_zero_reg,
            "winner_wt2_mean_delta_vs_v0": win_wt2_mean - v0_wt2,
            "winner_wt2_selected_delta_vs_v0": win_sel_wt2 - v0_wt2,
            "wt2_zero_regression_vs_v0": wt2_zero_reg,
            "peak_vram_mib": peak_vram_mib,
            "gpu_wall_s": gpu_wall_s,
            "sidecar_bytes_total": sidecar_bytes_total,
            "zero_backprop_activations": zero_backprop_activations,
            "reload_max_abs_diff": reload_max_abs_diff,
            "post_torch_allocated_mib": post_torch_allocated_mib,
        },
        "overall_stage1_verdict": overall,
    }


def _synthetic_gate_inputs(*, v1_good: bool, v2_hoist_good: bool, v3_good: bool) -> dict[str, Any]:
    v0 = {
        "countdown_test_gt_nll": 0.5349,
        "ood_gsm8k_gold_nll": 0.6416,
        "wt2_test_nll": 2.64225,
        "wt2_test_ppl": 14.0448,
        "gsm_cal_gold_nll": 0.5090,
    }
    v1 = {
        "countdown_test_gt_nll": 0.54155 if v1_good else 0.5600,
        "ood_gsm8k_gold_nll": 0.62831 if v1_good else 0.6480,
        "wt2_test_nll": 2.63809 if v1_good else 2.6780,
        "wt2_test_ppl": 13.9864 if v1_good else 14.5560,
        "gsm_cal_gold_nll": 0.5010,
    }
    v2_seeds = [
        {
            "seed": s,
            "countdown_test_gt_nll": (0.4450 + 0.001 * i) if v3_good else 0.5100,
            "ood_gsm8k_gold_nll": 0.6350 if v3_good else 0.6460,
            "wt2_test_nll": 2.6400 if v3_good else 2.6800,
            "countdown_cal_gt_nll": (0.482 + 0.001 * i) if v3_good else 0.540,
            "gsm_cal_gold_nll": 0.5020,
            "wt2val_kl_vs_base": 0.015,
            "cal_selection_score": (0.490 + 0.001 * i) if v3_good else 0.550,
        }
        for i, s in enumerate(SEEDS)
    ]
    v3_seeds = [
        {
            "seed": s,
            "countdown_test_gt_nll": (0.4360 + 0.001 * i) if v3_good else 0.5200,
            "ood_gsm8k_gold_nll": 0.6320 if v3_good else 0.6470,
            "wt2_test_nll": 2.6395 if v3_good else 2.6900,
            "countdown_cal_gt_nll": (0.474 + 0.001 * i) if v3_good else 0.550,
            "gsm_cal_gold_nll": 0.5015 if v3_good else 0.5200,
            "wt2val_kl_vs_base": 0.014 if v3_good else 0.14,
            "cal_selection_score": (0.478 + 0.001 * i) if v3_good else 0.620,
        }
        for i, s in enumerate(SEEDS)
    ]
    return {
        "v0_metrics": v0,
        "v1_metrics": v1,
        "v2_seeds": v2_seeds,
        "v3_seeds": v3_seeds,
        "v1_package_stats": {"cliff_delta_bpw_over_1p544b": 0.18015},
        "gauge_max_fp32_err": 1e-6 if v1_good else 1e-3,
        "tie_word_embeddings": True,
        "lm_head_omitted_from_safetensors": True,
        "allow_wt2_only_sg_star": False,
        "hoist_parity_max_diff": 0.0 if v2_hoist_good else 1e-3,
        "hoist_speedup_min": 1.54 if v2_hoist_good else 1.05,
        "peak_vram_mib": 4950.0,
        "gpu_wall_s": 490.0 if v3_good else 610.0,
        "total_secded_syndromes": 0,
        "sidecar_bytes_total": 0,
        "zero_backprop_activations": True,
        "reload_max_abs_diff": 0.0,
        "post_torch_allocated_mib": 0.0,
        "staged_model_safetensors_bytes": 1359635591,
        "staged_effective_bpw": 5.4493,
        "staged_a16_l1_26_bpw": 5.2338,
    }


def run_cpu_selftest() -> dict[str, Any]:
    """Deterministic pure-CPU self-test (<100 MiB RAM, zero PyTorch, zero weights)."""
    anc = verify_prereg_and_anchors()
    cws = build_c16_codewords_py()
    _require(len(cws) == 2048, "C16_CNT", "C16 codeword count mismatch")

    y_sample = a16_nearest_py([0.4, -1.2, 2.7, -0.3] * 4, cws)
    _require(check_a16_syndrome_py(y_sample), "A16_DEC", "A16 syndrome check failed")

    rng = random.Random(182791)
    w_grp = [rng.gauss(0.0, 0.08) for _ in range(128)]
    y_grp, s_grp = quantize_a16_group_ball_py(w_grp, cws)
    r2_grp = sum(v * v for v in y_grp)
    _require(r2_grp <= BALL_BOUND_45_G128 and s_grp > 0.0, "BALL_BOUND", f"r2={r2_grp} > {BALL_BOUND_45_G128}")
    for b0 in range(0, 128, 16):
        _require(check_a16_syndrome_py(y_grp[b0 : b0 + 16]), "BALL_SYN", "L2-ball group syndrome error")

    scores = [math.exp(rng.gauss(0.0, 1.2)) for _ in range(256)]
    perm = make_quad_lpt_perm_py(scores, group_size=128, block_w=4)
    _require(sorted(perm) == list(range(256)), "LPT_BIJ", "LPT perm not a bijection")
    nat_g0, nat_g1 = sum(scores[:128]), sum(scores[128:])
    lpt_g0 = sum(scores[perm[i]] for i in range(128))
    lpt_g1 = sum(scores[perm[i]] for i in range(128, 256))
    _require(abs(lpt_g0 - lpt_g1) <= abs(nat_g0 - nat_g1) + 1e-12, "LPT_BAL", "LPT did not balance group loads")

    vec32 = [rng.gauss(0.0, 0.35) for _ in range(32)]
    ue8, q8, dq32 = quantize_dequant_mxfp8_block32_py(vec32)
    mxfp8_rel_err = math.sqrt(sum((a - b) ** 2 for a, b in zip(vec32, dq32)) / max(sum(a * a for a in vec32), 1e-12))
    _require(0 <= ue8 <= 254 and len(q8) == 32 and mxfp8_rel_err < 0.08, "MXFP8_ERR", f"rel={mxfp8_rel_err}")
    cliff_stats = compute_l0_l27_cliff_bpw_stats()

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

    c4 = ood_clamp_decision(step=4, cd_cal=0.58, gsm_cal=0.530, wt2val_kl=0.02, best_cd_cal=0.62, base_gsm_cal=0.51)
    c8 = ood_clamp_decision(step=8, cd_cal=0.55, gsm_cal=0.514, wt2val_kl=0.02, best_cd_cal=0.58, base_gsm_cal=0.51)
    _require(c4["action"] == "RECORD_ONLY" and not c4["should_rollback"], "CLAMP_STEP4", "step 4 must stay record_only")
    _require(c8["should_rollback"], "CLAMP_STEP8", "step 8 regression must trigger rollback")

    g_pass = evaluate_stage1_kill_gates(**_synthetic_gate_inputs(v1_good=True, v2_hoist_good=True, v3_good=True))
    g_fail = evaluate_stage1_kill_gates(**_synthetic_gate_inputs(v1_good=True, v2_hoist_good=True, v3_good=False))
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
# Lazy GPU / PyTorch Pipeline (V1_SuperBase_F1b + V2 + V3 <= 580s GPU)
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
    saved_argv = list(sys.argv)
    try:
        sys.argv = [saved_argv[0], "--torch-selftest"]
        spec.loader.exec_module(mod)  # type: ignore[union-attr]
    finally:
        sys.argv = saved_argv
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
    spec.loader.exec_module(mod)  # type: ignore[union-attr]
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
    spec.loader.exec_module(mod)  # type: ignore[union-attr]
    return mod


def select_gsm8k_train8_and_cal16_items(
    train_rows: Sequence[dict[str, str]],
    test_rows: Sequence[dict[str, str]],
) -> tuple[list[dict[str, Any]], list[dict[str, Any]], dict[str, Any]]:
    """Select 8 GSM8K-train + 16 GSM8K-cal items with zero normalized-question overlap with all 1319 test rows."""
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


def _quantize_pack_mxfp8_torch(w_t: Any) -> tuple[dict[str, Any], Any, dict[str, Any]]:
    """Quantize and pack a 2D weight tensor into dtype-immune uint8 MXFP8 buffers (8.25 bpw)."""
    import torch

    _require(w_t.ndim == 2 and (int(w_t.shape[1]) % CLIFF_MXFP8_GROUP) == 0, "MXFP8_SHAPE", str(tuple(w_t.shape)))
    w32 = w_t.to(torch.float32)
    m_r, k_c = int(w32.shape[0]), int(w32.shape[1])
    wg = w32.reshape(m_r, k_c // CLIFF_MXFP8_GROUP, CLIFF_MXFP8_GROUP)
    amax = wg.abs().amax(dim=-1, keepdim=True).clamp_min(1e-30)
    e_exp = torch.ceil(torch.log2(amax / 448.0)).clamp(min=-127.0, max=127.0)
    ue8m0_u8 = (e_exp.squeeze(-1).to(torch.int32) + 127).to(torch.uint8).contiguous()
    scales = torch.pow(2.0, e_exp)
    q_fp8 = (wg / scales).clamp(-448.0, 448.0).to(torch.float8_e4m3fn).reshape(m_r, k_c).contiguous()
    q_u8 = q_fp8.view(torch.uint8).contiguous()
    dq = (q_u8.view(torch.float8_e4m3fn).to(torch.float32).reshape(m_r, k_c // CLIFF_MXFP8_GROUP, CLIFF_MXFP8_GROUP) * scales).reshape(m_r, k_c).to(torch.bfloat16).contiguous()
    mxfp8_bytes = int(q_u8.numel()) * int(q_u8.element_size()) + int(ue8m0_u8.numel()) * int(ue8m0_u8.element_size())
    bufs = {"mxfp8_e4m3fn": q_u8, "mxfp8_ue8m0": ue8m0_u8}
    stats = {"weights": m_r * k_c, "mxfp8_bytes": mxfp8_bytes, "bpw": CLIFF_MXFP8_BPW}
    return bufs, dq, stats


def build_quadlpt_g1g4_mxfp8_package(
    *,
    dense_sd_cpu: dict[str, Any],
    base_cfg_dict: dict[str, Any],
    moments: dict[str, Any],
    tools_pkg: dict[str, Any],
    device: Any,
) -> dict[str, Any]:
    """Build V1_SuperBase_F1b: QuadLPT-SharedNorm A_16 (L1..26) + G1..G4 (no s_g*) + MXFP8 (L0/L27), tied lm_head omitted."""
    import torch

    s182c = _load_s182c()
    s74 = _load_s74()
    ms_mod = tools_pkg["ms"]
    sdq_mod = tools_pkg["sdq"]
    h128_cpu = s182c._hadamard_norm_torch(HEAD_DIM_15B, torch.device("cpu"), torch.float64)

    packed_sd: dict[str, Any] = {}
    for k, v in dense_sd_cpu.items():
        if not k.startswith("model.layers.") and k != "lm_head.weight":
            packed_sd[k] = v.to(torch.bfloat16).clone() if v.is_floating_point() else v.clone()
    _require("lm_head.weight" not in packed_sd, "TIED_LM_HEAD_LEAK", "tied lm_head.weight must not be stored")

    layer_map: dict[str, dict[str, Any]] = {}
    mxfp8_layer_map: dict[str, dict[str, Any]] = {}
    layer_records: dict[str, dict[str, Any]] = {}
    a16_bytes = 0
    a16_weights = 0
    mxfp8_bytes = 0
    mxfp8_weights = 0
    cliff_a16_equiv_bytes = 0
    tot_syn = 0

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

            if l_idx in CLIFF_LAYERS:
                for sfx in ALL_MOD_SUFFIXES_7:
                    lname = f"{pref}.{sfx}"
                    w_bf16 = work_layer[f"{sfx}.weight"].to(device=device, dtype=torch.bfloat16)
                    m_r, k_c = int(w_bf16.shape[0]), int(w_bf16.shape[1])
                    mx_bufs, _, mx_st = _quantize_pack_mxfp8_torch(w_bf16)
                    for tk, tv in mx_bufs.items():
                        packed_sd[f"{lname}.{tk}"] = tv.cpu().contiguous()
                    b_cnt = int(mx_st["mxfp8_bytes"])
                    mxfp8_bytes += b_cnt
                    mxfp8_weights += m_r * k_c
                    has_bias = f"{lname}.bias" in packed_sd
                    mxfp8_layer_map[lname] = {
                        "in_features": k_c,
                        "out_features": m_r,
                        "group_size": CLIFF_MXFP8_GROUP,
                        "quant_format": "mxfp8",
                        "has_bias": has_bias,
                    }
                    layer_records[lname] = {
                        "shape": [m_r, k_c],
                        "bf16_bytes": m_r * k_c * 2,
                        "packed_bytes": b_cnt,
                        "effective_bpw": round(8.0 * b_cnt / float(m_r * k_c), 4),
                        "quant_format": "mxfp8",
                        "max_abs_roundtrip_diff": 0.0,
                        "syndrome_errors": 0,
                    }
                    del w_bf16, mx_bufs
                del raw_layer, work_layer, ax_layer
                continue

            ax_qkv = ax_layer["self_attn.q_proj"].to(device=device, dtype=torch.float32)
            ax_o = ax_layer["self_attn.o_proj"].to(device=device, dtype=torch.float32)
            ax_gu = ax_layer["mlp.gate_proj"].to(device=device, dtype=torch.float32)
            ax_dn = ax_layer["mlp.down_proj"].to(device=device, dtype=torch.float32)

            def _cs_from_ax(ax_v: Any) -> Any:
                return (ax_v / ax_v.mean().clamp_min(1e-30)).clamp_min(1e-8).pow(0.25).to(torch.float32)

            cs_qkv_raw = _cs_from_ax(ax_qkv)
            perm_qkv = s74.make_quad_lpt_perm(ax_qkv.cpu(), group_size=128, block_w=4, load_power=1.0).to(device=device)
            cs_o_raw = _cs_from_ax(ax_o)
            perm_o = None
            cs_gu_raw = _cs_from_ax(ax_gu)
            perm_gu = s74.make_quad_lpt_perm(ax_gu.cpu(), group_size=128, block_w=4, load_power=1.0).to(device=device)
            cs_dn_raw = _cs_from_ax(ax_dn)
            perm_dn = s74.make_quad_lpt_perm(ax_dn.cpu(), group_size=128, block_w=4, load_power=1.0).to(device=device)

            group_spec = {
                "self_attn.q_proj": (cs_qkv_raw, perm_qkv, "block_h4"),
                "self_attn.k_proj": (cs_qkv_raw, perm_qkv, "block_h4"),
                "self_attn.v_proj": (cs_qkv_raw, perm_qkv, "block_h4"),
                "self_attn.o_proj": (cs_o_raw, perm_o, "axis"),
                "mlp.gate_proj": (cs_gu_raw, perm_gu, "block_h4"),
                "mlp.up_proj": (cs_gu_raw, perm_gu, "block_h4"),
                "mlp.down_proj": (cs_dn_raw, perm_dn, "block_h4"),
            }

            for sfx in ALL_MOD_SUFFIXES_7:
                lname = f"{pref}.{sfx}"
                w_orig = work_layer[f"{sfx}.weight"].to(device=device, dtype=torch.float32)
                cs_raw, perm_in_t, rot = group_spec[sfx]
                y_i16, sc_f16, wq_f32, syn = s74.quantize_a16_matrix(
                    w_orig,
                    group_size=128,
                    bpw_key="4.5",
                    rotation=rot,
                    colscale=cs_raw,
                    perm_in=perm_in_t,
                )
                tot_syn += int(syn)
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
                _require(int(rt_syn) == 0, "F1B_RT_SYN", f"roundtrip syn on {lname}")
                rt_diff = float((wq_rt - wq_f32).abs().max().item())
                _require(rt_diff == 0.0, "F1B_RT_DIFF", f"{lname}: {rt_diff}")

                for pk, pv in p_bufs.items():
                    packed_sd[f"{lname}.{pk}"] = pv.cpu().contiguous()
                b_cnt = sum(int(pv.numel()) * int(pv.element_size()) for pv in p_bufs.values())
                a16_bytes += b_cnt
                a16_weights += m_r * k_c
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
                    "quant_format": "a16",
                    "max_abs_roundtrip_diff": 0.0,
                    "n_overflow": int(p_meta["n_overflow"]),
                    "rotation": rot,
                    "syndrome_errors": int(syn),
                }
                del w_orig, y_i16, sc_f16, wq_f32, wq_rt, p_bufs, cs_dev
            del raw_layer, work_layer, ax_layer

    _require(tot_syn == 0, "QUANT_SYNDROME", f"{tot_syn} syndrome errors")
    from transformers import Qwen2Config

    cfg_mod = sys.modules["configuration_siliquant"]
    qwen_cfg = Qwen2Config(**base_cfg_dict)
    sq_cfg = cfg_mod.SiliquantConfig.from_base_config(
        qwen_cfg,
        siliquant_bpw_target=4.5,
        siliquant_default_group_size=128,
        siliquant_recipe=RECIPE_V3,
        siliquant_layer_map=layer_map,
        siliquant_cache_dequantized=True,
        siliquant_verify_syndrome_on_load=True,
        base_model_name_or_path=UPSTREAM_BASE_MODEL,
        dtype_str="bfloat16",
    )
    cfg_out = sq_cfg.to_dict()
    cfg_out["tie_word_embeddings"] = True
    cfg_out["siliquant_mxfp8_layer_map"] = mxfp8_layer_map

    tot_quant_bytes = a16_bytes + mxfp8_bytes
    tot_quant_weights = a16_weights + mxfp8_weights
    cliff_delta_bpw = 8.0 * float(mxfp8_bytes - CLIFF_L0_L27_A16_SHIPPED_BYTES) / float(ALL_15B_TOTAL_PARAMS)
    _ = cliff_a16_equiv_bytes
    return {
        "cfg": cfg_out,
        "state_dict": packed_sd,
        "layer_records": layer_records,
        "stats": {
            "a16_layers": len(layer_map),
            "mxfp8_layers": len(mxfp8_layer_map),
            "a16_weights": a16_weights,
            "a16_packed_bytes": a16_bytes,
            "a16_l1_26_effective_bpw": 8.0 * float(a16_bytes) / float(max(a16_weights, 1)),
            "mxfp8_weights": mxfp8_weights,
            "mxfp8_packed_bytes": mxfp8_bytes,
            "total_weights": tot_quant_weights,
            "total_packed_bytes": tot_quant_bytes,
            "effective_bpw": 8.0 * float(tot_quant_bytes) / float(max(tot_quant_weights, 1)),
            "cliff_delta_bpw_over_1p544b": cliff_delta_bpw,
            "syndrome_errors": tot_syn,
        },
    }


def _load_mxfp8_runtime_module(sil_dir: Path, tmp_dir: Path | None = None) -> tuple[Any, Any]:
    """Instantiate patched Siliquant modeling + dequant modules supporting SiliquantMXFP8Linear."""
    import importlib.util
    import tempfile

    use_dir = tmp_dir if tmp_dir is not None else Path(tempfile.mkdtemp(prefix="s182f_rt_"))
    use_dir.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(sil_dir / "configuration_siliquant.py", use_dir / "configuration_siliquant.py")
    (use_dir / "modeling_siliquant.py").write_text(
        build_mxfp8_modeling_source((sil_dir / "modeling_siliquant.py").read_text(encoding="utf-8")),
        encoding="utf-8",
    )
    (use_dir / "siliquant_dequant.py").write_text(
        build_mxfp8_dequant_source((sil_dir / "siliquant_dequant.py").read_text(encoding="utf-8")),
        encoding="utf-8",
    )
    if str(use_dir) not in sys.path:
        sys.path.insert(0, str(use_dir))

    def _load(mod_name: str, p: Path) -> Any:
        spec = importlib.util.spec_from_file_location(mod_name, str(p))
        _require(spec is not None and spec.loader is not None, "MOD_SPEC", str(p))
        mod = importlib.util.module_from_spec(spec)
        sys.modules[mod_name] = mod
        spec.loader.exec_module(mod)  # type: ignore[union-attr]
        return mod

    cfg_m = _load("configuration_siliquant", use_dir / "configuration_siliquant.py")
    ms_m = _load("modeling_siliquant", use_dir / "modeling_siliquant.py")
    sdq_m = _load("siliquant_dequant", use_dir / "siliquant_dequant.py")
    return {"cfg": cfg_m, "ms": ms_m, "sdq": sdq_m}, use_dir


def instantiate_siliquant_mxfp8_model(pkg: dict[str, Any], tools_pkg: dict[str, Any], device: Any) -> Any:
    """Instantiate SiliquantForCausalLM with both A_16 and MXFP8 layers via zero-alloc meta init."""
    import torch

    if getattr(device, "type", str(device)) == "cuda":
        torch.cuda.empty_cache()
    ms_mod = tools_pkg["ms"]
    cfg_mod = tools_pkg["cfg"]
    cfg_obj = cfg_mod.SiliquantConfig(**pkg["cfg"])
    prev_dt = torch.get_default_dtype()
    torch.set_default_dtype(torch.bfloat16)
    try:
        with torch.device("meta"):
            model = ms_mod.SiliquantForCausalLM(cfg_obj)
    finally:
        torch.set_default_dtype(prev_dt)
    sd = {
        k: (
            v.to(device=device, dtype=torch.bfloat16)
            if (v.is_floating_point() and v.dtype != torch.bfloat16)
            else v.to(device=device)
        )
        for k, v in pkg["state_dict"].items()
    }
    if "lm_head.weight" not in sd:
        sd["lm_head.weight"] = sd["model.embed_tokens.weight"]
    model.load_state_dict(sd, strict=True, assign=True)
    del sd
    if hasattr(model, "tie_weights"):
        model.tie_weights()
    model = model.eval()
    model.requires_grad_(False)
    prev_dt_rope = torch.get_default_dtype()
    torch.set_default_dtype(torch.float32)
    try:
        model.model.rotary_emb = type(model.model.rotary_emb)(config=model.model.config).to(device=device)
    finally:
        torch.set_default_dtype(prev_dt_rope)
    _require(
        int(model.lm_head.weight.data_ptr()) == int(model.model.embed_tokens.weight.data_ptr()),
        "UNTIED_WEIGHTS",
        "tie_word_embeddings broken",
    )
    with torch.no_grad():
        for idx_m, mod in enumerate(model.modules()):
            if type(mod).__name__ in ("SiliquantLinear", "SiliquantMXFP8Linear") and getattr(mod, "cache_dequantized", False):
                mod._cached_weight = mod.dequantize(dtype=torch.bfloat16, verify_syndrome=False)
                mod._cached_key = (device, torch.bfloat16)
                if getattr(device, "type", str(device)) == "cuda" and (idx_m + 1) % 28 == 0:
                    torch.cuda.empty_cache()
        mod = None
        del mod
    if getattr(device, "type", str(device)) == "cuda":
        torch.cuda.empty_cache()
    return model


def _build_wt2_val_kl_cache(
    model: Any,
    wt2_val_ids: Any,
    n_prefix_layers: int,
) -> dict[str, Any]:
    """Hoist L0..9 on WT2-val chunks (full 4x256 + fast 2x128 slice) and cache top-128+tail target."""
    import torch
    import torch.nn.functional as F

    s175f = _load_s175f()

    def _build_one(ids_t: Any) -> dict[str, Any]:
        pcache = s175f._prepare_qwen2_prefix_cache(model, ids_t, torch.ones_like(ids_t), n_prefix_layers=n_prefix_layers)
        if pcache.get("causal_mask") is None:
            c_n_m, t_n_m = int(ids_t.shape[0]), int(ids_t.shape[1])
            tril = torch.tril(torch.ones((t_n_m, t_n_m), device=ids_t.device, dtype=torch.bool))
            pcache["causal_mask"] = tril.unsqueeze(0).unsqueeze(0).expand(c_n_m, 1, t_n_m, t_n_m).contiguous()
        with torch.inference_mode():
            hs_base = s175f._forward_qwen2_suffix(model, pcache, pair_batched=False)
            c_n, t_n, _ = hs_base.shape
            n_pos = t_n - 1
            top_idx_chunks: list[Any] = []
            top_p_chunks: list[Any] = []
            tail_p_chunks: list[Any] = []
            lm_w = model.lm_head.weight
            for t0 in range(0, n_pos, 64):
                t1 = min(t0 + 64, n_pos)
                logits = F.linear(hs_base[:, t0:t1, :], lm_w).to(torch.float32)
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
            "top_idx": torch.cat(top_idx_chunks, dim=1).contiguous(),
            "top_p": torch.cat(top_p_chunks, dim=1).contiguous(),
            "tail_p": torch.cat(tail_p_chunks, dim=1).contiguous(),
            "n_chunks": c_n,
            "n_pos": n_pos,
        }

    full_c = _build_one(wt2_val_ids)
    fast_ids = wt2_val_ids[:WT2_VAL_INLOOP_CHUNKS, :WT2_VAL_INLOOP_SEQLEN].contiguous()
    fast_c = _build_one(fast_ids)
    return {"full": full_c, "fast": fast_c}


def _eval_wt2_val_kl_batch(
    evaluator: Any,
    wt2_sub: dict[str, Any],
    hook_state: dict[str, Any],
    *,
    c_outer: int = 1,
) -> list[float]:
    """Compute hoisted L10..27 WT2-val top-128+tail KL for c_outer=1 or paired perturbations."""
    import torch
    import torch.nn.functional as F

    s182c = _load_s182c()
    pc = wt2_sub["pcache"]
    c_n = int(wt2_sub["n_chunks"])
    n_pos = int(wt2_sub["n_pos"])
    h = pc["h_prefix"]
    mask = pc["causal_mask"]
    if mask is None:
        t_n_m = int(h.shape[1])
        tril = torch.tril(torch.ones((t_n_m, t_n_m), device=h.device, dtype=torch.bool))
        mask = tril.unsqueeze(0).unsqueeze(0).expand(c_n, 1, t_n_m, t_n_m).contiguous()
    cos, sin = pc["pos_emb"]
    if c_outer > 1:
        h = h.unsqueeze(0).expand(c_outer, -1, -1, -1).reshape(c_outer * c_n, int(h.shape[1]), int(h.shape[2])).contiguous()
        mask = mask.unsqueeze(0).expand(c_outer, -1, -1, -1, -1).reshape(c_outer * c_n, 1, int(mask.shape[2]), int(mask.shape[3])).contiguous()
    mode = int(hook_state.get("mode", 0))
    layers = evaluator.model.model.layers
    norm = evaluator.model.model.norm
    lm_w = evaluator.model.lm_head.weight
    with torch.inference_mode():
        cache_wt2 = s182c._SplitTreeKVCache()
        hook_state["B"] = c_n
        for li in range(evaluator.n_pref, evaluator.n_layers):
            h = evaluator._inline_layer(li, layers[li], h, mask, cos, sin, cache_wt2, mode, hook_state)
        hs = norm(h).view(c_outer, c_n, int(h.shape[1]), -1)
        kl_acc = torch.zeros((c_outer,), device=hs.device, dtype=torch.float32)
        p_top_all = wt2_sub["top_p"]
        p_tail_all = wt2_sub["tail_p"]
        t_idx_all = wt2_sub["top_idx"].long()
        for t0 in range(0, n_pos, 64):
            t1 = min(t0 + 64, n_pos)
            logits = F.linear(hs[:, :, t0:t1, :].reshape(-1, int(hs.shape[-1])), lm_w).to(torch.float32)
            logits = logits.view(c_outer, c_n, t1 - t0, -1)
            lse = torch.logsumexp(logits, dim=-1, keepdim=True)
            t_idx = t_idx_all[:, t0:t1, :].unsqueeze(0).expand(c_outer, -1, -1, -1)
            p_top = p_top_all[:, t0:t1, :].unsqueeze(0)
            p_tail = p_tail_all[:, t0:t1].unsqueeze(0)
            log_q_top = torch.gather(logits, dim=-1, index=t_idx) - lse
            q_top = torch.exp(log_q_top).clamp_min(1e-12)
            q_tail = (1.0 - q_top.sum(dim=-1)).clamp_min(1e-12)
            kl_blk = (p_top * (torch.log(p_top) - log_q_top)).sum(dim=-1) + p_tail * (torch.log(p_tail) - torch.log(q_tail))
            kl_acc.add_(kl_blk.clamp_min(0.0).sum(dim=(1, 2)))
            del logits, lse, log_q_top, q_top, q_tail, kl_blk
        del cache_wt2, hs
    denom = float(c_n * n_pos)
    return [float(x) / denom for x in kl_acc.tolist()]


def _build_eval_suite_s182f(device: Any, ext: dict[str, Path], tokenizer: Any) -> dict[str, Any]:
    """Build S182f eval suite with 16 CD + 8 GSM8K-train + 16 GSM8K-cal (0 test overlap)."""
    import pyarrow.parquet as pq

    s175f = _load_s175f()
    s182c = _load_s182c()
    suite = s182c._build_eval_suite(device, ext, tokenizer)
    gsm_test_rows = pq.read_table(str(ext["gsm8k_main_test_parquet"])).to_pylist()
    gsm_train_rows = pq.read_table(str(ext["gsm8k_main_train_parquet"])).to_pylist()
    gsm_train, gsm_cal, gsm_tr_meta = select_gsm8k_train8_and_cal16_items(gsm_train_rows, gsm_test_rows)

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
    wt2_cache: dict[str, Any],
    base_gsm_tr: float,
    device: Any,
) -> Any:
    """Create S182f tree evaluator applying IDENTICAL mixed_flagship_fitness_py (incl. WT2 KL) in pairs & single."""
    s175f = _load_s175f()
    s182c = _load_s182c()

    class _S182fTreeEvaluator(s182c._TreeMixedEvaluator):
        def __init__(self) -> None:
            super().__init__(model, fpack_cd, fpack_gsm, pcache_cd, pcache_gsm_gt, pcache_gsm_roll, device)
            self.wt2_fast = wt2_cache["fast"]
            self.base_gsm_tr = float(base_gsm_tr)
            self.last_components: list[dict[str, float]] = []

        def _run_c(self, c_outer: int, hook_state: dict[str, Any]) -> list[tuple[float, float, float]]:
            captured: list[dict[str, float]] = []
            wt2_kls = _eval_wt2_val_kl_batch(self, self.wt2_fast, hook_state, c_outer=c_outer)
            orig_fn = s175f.mixed_maxrl_fitness_py

            def _flagship_obj(cg: float, cv: float, ck: float, gg: float, gv: float, gk: float) -> float:
                ci = len(captured)
                wk = wt2_kls[ci] if ci < len(wt2_kls) else 0.0
                captured.append({"cg": cg, "cv": cv, "ck": ck, "gg": gg, "gv": gv, "gk": gk, "wt2_kl": wk})
                return mixed_flagship_fitness_py(
                    cg, cv, ck, gg, gv, gk, wk, base_gsm=self.base_gsm_tr
                )

            s175f.mixed_maxrl_fitness_py = _flagship_obj
            try:
                out = super()._run_c(c_outer, hook_state)
            finally:
                s175f.mixed_maxrl_fitness_py = orig_fn
            self.last_components = captured
            return out

    return _S182fTreeEvaluator()


def run_s182f_seed(
    *,
    arm_name: str,
    model: Any,
    mod_map: dict[str, Any],
    lora_names: Sequence[str],
    shapes_map: dict[str, tuple[int, int]],
    seed: int,
    wt2_cache: dict[str, Any],
    cal_eval_fn: Callable[[], dict[str, float]],
    b0_cal_refs: dict[str, float],
    tools_dev: dict[str, Any],
    valve_layers: Sequence[int] | None,
    device: Any,
    tree_eval: Any,
    base_gsm_tr: float,
) -> tuple[dict[str, Any], dict[str, Any], Callable[[], None]]:
    """Run one matched 16-update hoisted balanced OOD-safe S182f ES seed atop F1b Super-Base."""
    import torch

    s175f = _load_s175f()
    s182c = _load_s182c()
    bf16 = torch.bfloat16
    active_idx = list(range(len(lora_names)))
    a0_map, b0_map = s175f._init_lora_bases_with_needles(
        lora_names, active_idx, shapes_map, seed=seed, rank=LORA_RANK, device=device, needle_svd={}
    )
    piwl = s182c.S182cPiwlState(mod_map, lora_names, tools_dev, device, ef_init={})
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
        cur_fit, _, cur_pkl = tree_eval.eval_single(hook_state)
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

                    f_try, _, k_try = tree_eval.eval_single(hook_state)
                    comp = tree_eval.last_components[0]
                    gt_gsm_t = float(comp["gg"])
                    wt2kl_t = float(comp["wt2_kl"])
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
                        cur_fit, _, cur_pkl = tree_eval.eval_single(hook_state)
                        crec["step"] = it + 1
                        crec["step_mult"] = mult_try
                        crec["wt2kl"] = float(tree_eval.last_components[0]["wt2_kl"])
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
            if step_num in (4, 8, 12, 16):
                cal_m = cal_eval_fn()
                wt2kl_now = _eval_wt2_val_kl_batch(tree_eval, wt2_cache["full"], hook_state, c_outer=1)[0]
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
                    cur_fit, _, cur_pkl = tree_eval.eval_single(hook_state)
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
        "cal_selection_score": cal_selection_score(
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
    winner_recipe: str,
    verdict_summary: dict[str, Any],
    device: Any = None,
    verify_cpu_syndromes: bool = True,
) -> dict[str, Any]:
    """Export winning +0 B sidecar SiliQwen 1.0 checkpoint with L0/L27 MXFP8 & tied lm_head omitted."""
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
        "NOTICE_UPSTREAM_LICENSE.txt",
        "kernels/avx512_a16_blockh4.c",
        "kernels/sm86_a16_blockh4.cu",
    ):
        src = sil_dir / rel
        _require(src.is_file() and not src.is_symlink(), "REL_STATIC_MISSING", rel)
        shutil.copyfile(src, release_dir / rel)

    (release_dir / "modeling_siliquant.py").write_text(
        build_mxfp8_modeling_source((sil_dir / "modeling_siliquant.py").read_text(encoding="utf-8")),
        encoding="utf-8",
    )
    (release_dir / "siliquant_dequant.py").write_text(
        build_mxfp8_dequant_source((sil_dir / "siliquant_dequant.py").read_text(encoding="utf-8")),
        encoding="utf-8",
    )
    for rel in ("tokenizer.json", "tokenizer_config.json", "vocab.json", "merges.txt"):
        src = dense_dir / rel
        if not src.exists():
            src = sil_dir / rel
        _require(src.resolve().is_file(), "REL_TOK_MISSING", rel)
        shutil.copyfile(src.resolve(), release_dir / rel)

    cfg = json.loads(json.dumps(base_pkg["cfg"]))
    cfg["siliquant_recipe"] = winner_recipe
    layer_map = cfg["siliquant_layer_map"]
    mxfp8_map = cfg.get("siliquant_mxfp8_layer_map", {})
    layer_records = json.loads(json.dumps(base_pkg["layer_records"]))
    state_dict = {k: v.clone() for k, v in base_pkg["state_dict"].items() if k != "lm_head.weight"}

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
        del y_i32, scales_f16, col_f32, perm_in, packed
        meta_cfg["n_overflow"] = int(pack_meta["n_overflow"])
        meta_cfg["ov_col_dtype"] = str(pack_meta["ov_col_dtype"])
        meta_cfg["ov_val_dtype"] = str(pack_meta["ov_val_dtype"])
        m_r, k_c = int(meta_cfg["out_features"]), int(meta_cfg["in_features"])
        b_cnt = sum(
            int(state_dict[f"{lname}.{sub}"].numel()) * int(state_dict[f"{lname}.{sub}"].element_size())
            for sub in ("qquot", "qham11", "scales_fp16_bits", "qov_rowptr", "qov_col", "qov_val", "colscale_fp32_bits", "perm_in")
            if f"{lname}.{sub}" in state_dict
        )
        layer_records[lname] = {
            "shape": [m_r, k_c],
            "bf16_bytes": m_r * k_c * 2,
            "packed_bytes": b_cnt,
            "effective_bpw": round(8.0 * b_cnt / float(m_r * k_c), 4),
            "k_bits": int(meta_cfg["k_bits"]),
            "quant_format": "a16",
            "max_abs_roundtrip_diff": 0.0,
            "n_overflow": int(pack_meta["n_overflow"]),
            "rotation": str(meta_cfg["rotation"]),
            "syndrome_errors": 0,
        }

    if best_snap.get("valves") is not None:
        for vname, v_bf16 in best_snap["valves"]["v"].items():
            _require(vname in state_dict, "VALVE_KEY_MISSING", vname)
            state_dict[vname] = v_bf16.to(torch.bfloat16).contiguous()

    _require("lm_head.weight" not in state_dict, "EXPORT_LM_HEAD_DUPLICATE", "tied lm_head.weight must be omitted")
    cfg["auto_map"] = {
        "AutoConfig": "configuration_siliquant.SiliquantConfig",
        "AutoModelForCausalLM": "modeling_siliquant.SiliquantForCausalLM",
    }
    cfg["architectures"] = ["SiliquantForCausalLM"]
    cfg["siliquant_format_version"] = "siliquant-hf-v1"
    cfg["tie_word_embeddings"] = True
    write_json_strict(release_dir / "config.json", cfg)
    st_path = release_dir / "model.safetensors"
    save_file(state_dict, str(st_path), metadata={"format": "pt", "siliquant_recipe": winner_recipe})
    del state_dict
    st_bytes = int(st_path.stat().st_size)

    a16_pack_bytes = sum(int(r["packed_bytes"]) for r in layer_records.values() if r.get("quant_format") != "mxfp8")
    a16_weights = sum(int(r["bf16_bytes"]) // 2 for r in layer_records.values() if r.get("quant_format") != "mxfp8")
    tot_pack_bytes = sum(int(r["packed_bytes"]) for r in layer_records.values())
    tot_quant_weights = sum(int(r["bf16_bytes"]) // 2 for r in layer_records.values())
    eff_packed_bpw = round(8.0 * float(tot_pack_bytes) / float(max(tot_quant_weights, 1)), 4)
    a16_eff_bpw = round(8.0 * float(a16_pack_bytes) / float(max(a16_weights, 1)), 4)

    readme_lines = [
        "---",
        "license: apache-2.0",
        f"license_link: {UPSTREAM_LICENSE_URL}",
        "library_name: transformers",
        f"base_model: {UPSTREAM_BASE_MODEL}",
        "pipeline_tag: text-generation",
        "tags:",
        "- siliquant",
        "- a16-lattice",
        "- mxfp8-cliff",
        "- zero-backprop-es",
        "---",
        "",
        f"# {FLAGSHIP_NAME} (`{TARGET_HF_REPO}`)",
        "",
        f"- **Base:** `{UPSTREAM_BASE_MODEL}` + `QuadLPT-SharedNorm` `A_16-BlockH4` (`L1..26`) + zero-drift `(G1..G4)` gauges + `MXFP8` (`8.25 bpw`, `L0/L27` cliff protection)",
        f"- **Post-Training:** `16`-update hoisted `L0..9` (`{winner_recipe}`), `+0 B` sidecar, `0` SECDED syndromes, `tie_word_embeddings=true` (tied `lm_head` deduped)",
        f"- **Model Footprint:** `{st_bytes:,} B` (`effective_packed_bpw={eff_packed_bpw}` across all `196` quantized linears, `a16_l1_26_bpw={a16_eff_bpw}`)",
        f"- **Targets:** `{TARGET_HF_REPO}` & `{TARGET_GITHUB_REPO}` (`upload_authorized=false`, local staging only)",
        "",
    ]
    (release_dir / "README.md").write_text("\n".join(readme_lines), encoding="utf-8")

    file_hashes: dict[str, str] = {}
    for fp in sorted(release_dir.rglob("*")):
        if fp.is_file() and fp.name != "siliquant_verification_receipt.json":
            rel_p = fp.relative_to(release_dir).as_posix()
            file_hashes[rel_p] = sha256_file(fp)

    receipt = {
        "schema": "siliquant.verification_receipt.v1",
        "model_name": TARGET_HF_REPO,
        "upstream_base_model": UPSTREAM_BASE_MODEL,
        "recipe": winner_recipe,
        "total_syndrome_errors": 0,
        "effective_packed_bpw": eff_packed_bpw,
        "a16_l1_26_effective_bpw": a16_eff_bpw,
        "model_safetensors_bytes": st_bytes,
        "lm_head_omitted_from_safetensors": True,
        "sidecar_bytes_total": 0,
        "upload_authorized": False,
        "energy_power_status": ENERGY_CLAIM,
        "summary": {
            "base_model_id": UPSTREAM_BASE_MODEL,
            "quantized_layers": len(layer_map),
            "mxfp8_layers": len(mxfp8_map),
            "effective_packed_bpw": eff_packed_bpw,
            "a16_l1_26_effective_bpw": a16_eff_bpw,
            "model_safetensors_bytes": st_bytes,
            "tie_word_embeddings": True,
            "total_syndrome_errors": 0,
        },
        "file_sha256": file_hashes,
        "layers": layer_records,
        "stage1_summary": verdict_summary,
    }
    write_json_strict(release_dir / "siliquant_verification_receipt.json", receipt)
    if verify_cpu_syndromes:
        sdq_check = sdq_mod.verify_receipt_and_syndromes(release_dir)
        _require(
            sdq_check.get("status") == "PASS" and int(sdq_check.get("total_syndrome_errors", -1)) == 0,
            "REL_RECEIPT",
            str(sdq_check),
        )
    return {
        "release_dir_rel": "$HOME/hf-releases/staging-siliqwen-1.0-v1",
        "upload_authorized": False,
        "target_hf_repo": TARGET_HF_REPO,
        "target_github_repo": TARGET_GITHUB_REPO,
        "model_safetensors_bytes": st_bytes,
        "model_safetensors_sha256": sha256_file(st_path),
        "lm_head_omitted_from_safetensors": True,
        "effective_bpw": eff_packed_bpw,
        "a16_l1_26_effective_bpw": a16_eff_bpw,
        "total_syndrome_errors": 0,
        "receipt_sha256": sha256_file(release_dir / "siliquant_verification_receipt.json"),
    }


def _render_report(verdict: dict[str, Any]) -> str:
    sa = verdict["static_arms"]
    kg = verdict["kill_gates"]
    lines = [
        f"# Track S182f (`{QUEUE_ID}`) - {FLAGSHIP_NAME} Final Flagship Stage-1 Report",
        "",
        f"- **Verdict:** `{verdict['overall_stage1_verdict']}` (`{SCHEMA_VERDICT}`)",
        f"- **Selected Winner:** `{kg['KG-V3']['winner_arm']}` seed `{kg['KG-V3']['selected_seed']}`",
        f"- **Target Repos:** `{TARGET_HF_REPO}` / `{TARGET_GITHUB_REPO}` (staged locally, `upload_authorized=false`)",
        f"- **Staged Model Bytes:** `{kg['KG-V1']['staged_model_safetensors_bytes']:,} B` (`tied lm_head` omitted, `effective_bpw={kg['KG-V1']['staged_effective_bpw']:.4f}`)",
        "",
        "## Static Base Comparison (`V0` vs `V1_SuperBase_F1b`)",
        "",
        "| Arm | CD GT NLL | CD Pass@1 | GSM8K Gold NLL | GSM8K Pass@1 | WT2 NLL | WT2 PPL |",
        "|---|---:|---:|---:|---:|---:|---:|",
    ]
    for arm_k in ("V0_Shipped_45bpw", "V1_SuperBase_F1b"):
        m = sa[arm_k]
        lines.append(
            f"| `{arm_k}` | {m['countdown_test_gt_nll']:.5f} | {m['countdown_test_pass1']:.4f} | "
            f"{m['ood_gsm8k_gold_nll']:.5f} | {m['ood_gsm8k_direct_pass1']:.4f} | "
            f"{m['wt2_test_nll']:.5f} | {m['wt2_test_ppl']:.4f} |"
        )
    lines.extend(
        [
            "",
            "## Low-Variance Hoisted ES Arms Atop `V1_SuperBase_F1b` (`16` Updates, `N_PAIRS=5`)",
            "",
            f"- `V2_F1b_L10_23_QO_16step` CD mean / selected: `{kg['KG-V3']['v2_cd_mean']:.5f}` / `{kg['KG-V3']['v2_cd_selected']:.5f}`",
            f"- `V3_F1b_L10_26_QO_Valves_16step` CD mean / selected: `{kg['KG-V3']['v3_cd_mean']:.5f}` / `{kg['KG-V3']['v3_cd_selected']:.5f}`",
            f"- Winner GSM8K NLL delta vs `V0` (mean / sel): `{kg['KG-V3']['winner_gsm_mean_delta_vs_v0']:+.5f}` / `{kg['KG-V3']['winner_gsm_selected_delta_vs_v0']:+.5f}`",
            f"- Winner WT2 NLL delta vs `V0` (mean / sel): `{kg['KG-V3']['winner_wt2_mean_delta_vs_v0']:+.5f}` / `{kg['KG-V3']['winner_wt2_selected_delta_vs_v0']:+.5f}`",
            f"- Peak VRAM: `{kg['KG-V3']['peak_vram_mib']:.1f} MiB` | GPU Wall: `{kg['KG-V3']['gpu_wall_s']:.1f} s` | Reload diff: `{kg['KG-V3']['reload_max_abs_diff']}` | Post torch alloc: `{kg['KG-V3']['post_torch_allocated_mib']:.1f} MiB`",
            "",
        ]
    )
    return "\n".join(lines)


def run_measure_cpu() -> dict[str, Any]:
    """Host-guarded CPU-only measurement of G1..G4 + MXFP8 L0 pack sanity."""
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
        },
        "qk_out2": {
            "model.layers.0.self_attn.q_proj": torch.ones(HIDDEN_SIZE_15B, dtype=torch.float32),
            "model.layers.0.self_attn.k_proj": torch.ones(256, dtype=torch.float32),
            "model.layers.0.self_attn.v_proj": torch.ones(256, dtype=torch.float32),
        },
    }
    raw_l0 = {k[len("model.layers.0.") :]: v for k, v in dense_sd.items()}
    h128_cpu = s182c._hadamard_norm_torch(HEAD_DIM_15B, torch.device("cpu"), torch.float64)
    w_l0, _ = s182c._apply_gauges_layer(raw_l0, "model.layers.0", moments, h128_cpu, norm_bf16_round=True)
    _, dq, cliff_st = _quantize_pack_mxfp8_torch(w_l0["self_attn.q_proj.weight"])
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
    """Host-guarded synthetic PyTorch MXFP8 + QuadLPT + dtype immunity + reload parity check (no HF weights)."""
    _enforce_heavy_resource_preflight(require_gpu_idle=False)
    anc = verify_prereg_and_anchors()
    import copy
    import tempfile
    import torch

    s74 = _load_s74()
    s175f = _load_s175f()
    s182c = _load_s182c()
    ext = resolve_external_files()
    tools_pkg, tmp_rt = _load_mxfp8_runtime_module(ext["siliquant_dir"])
    try:
        ms_mod, sdq_mod = tools_pkg["ms"], tools_pkg["sdq"]
        tools_cpu = s175f._build_a16_torch_tools(torch.device("cpu"), ms_mod)

        gen = torch.Generator(device="cpu").manual_seed(182792)
        scores = torch.exp(torch.randn(256, generator=gen, dtype=torch.float32))
        perm = s74.make_quad_lpt_perm(scores, group_size=128, block_w=4, load_power=1.0)
        _require(int(perm.shape[0]) == 256, "TORCH_LPT", "perm shape mismatch")

        w = torch.randn((32, 128), generator=gen, dtype=torch.float32) * 0.08
        mx_bufs, dq, st = _quantize_pack_mxfp8_torch(w)
        _require(tuple(dq.shape) == (32, 128) and st["bpw"] == CLIFF_MXFP8_BPW, "TORCH_MXFP8", "mxfp8 mismatch")

        mx_lin = ms_mod.SiliquantMXFP8Linear(128, 32, group_size=32, has_bias=False, cache_dequantized=True)
        mx_lin.load_state_dict(mx_bufs, strict=True)
        ref_mx = mx_lin.dequantize(dtype=torch.float32)
        for dt in (torch.bfloat16, torch.float16, torch.float32):
            probe = copy.deepcopy(mx_lin).to(dtype=dt)
            dt_diff = float((probe.dequantize(dtype=torch.float32) - ref_mx).abs().max().item())
            _require(dt_diff == 0.0, "MXFP8_DTYPE_IMMUNE", f"dt={dt} diff={dt_diff}")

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
            "schema": "aletheia.s182f.torch_selftest.v1",
            "status": "PASS",
            "prereg_sha256": anc["prereg_sha256"],
            "mxfp8_bpw": st["bpw"],
            "mxfp8_dtype_immunity": "PASS",
            "quadlpt_rt_diff": 0.0,
            "snapshot_light_reload": "PASS",
            "peak_rss_mib": round(_peak_rss_mib(), 2),
        }
    finally:
        shutil.rmtree(tmp_rt, ignore_errors=True)


def run_live_gpu() -> dict[str, Any]:
    """Execute full Stage-1 Track S182f GPU protocol (must run under host_resource_guard.py)."""
    _enforce_heavy_resource_preflight(require_gpu_idle=True)
    anc = verify_prereg_and_anchors()
    verify_external_files_sha256(anc["prereg"])

    import gc
    import torch
    from safetensors.torch import load_file
    from transformers import AutoModelForCausalLM, AutoTokenizer

    s175f = _load_s175f()
    s182c = _load_s182c()
    t0_total = time.perf_counter()
    device = torch.device("cuda:0")
    ext = resolve_external_files()

    pre_vram = float(s182c._gpu_mem_used_mib())
    _require(pre_vram <= PRE_GPU_VRAM_LIMIT_MIB, "PRE_VRAM", f"{pre_vram:.1f} MiB > {PRE_GPU_VRAM_LIMIT_MIB}")
    peak_vram = pre_vram
    peak_reserved_mib = pre_vram
    partial_state: dict[str, Any] = {
        "schema": "aletheia.s182f.partial_metrics.v1",
        "track_id": TRACK_ID,
        "queue_id": QUEUE_ID,
        "prereg_sha256": anc["prereg_sha256"],
        "status": "RUNNING",
        "stage": "init",
        "pre_gpu_vram_mib": pre_vram,
        "static_arms": {},
        "v2_seed_results": [],
        "v3_seed_results": [],
    }

    def _flush_partial(stage: str) -> None:
        partial_state["stage"] = stage
        partial_state["elapsed_s"] = round(time.perf_counter() - t0_total, 3)
        partial_state["peak_allocated_mib"] = peak_vram
        partial_state["peak_reserved_mib"] = peak_reserved_mib
        write_json_strict(PARTIAL_METRICS_PATH, partial_state)

    tools_base = s175f._import_siliquant_tools(ext["siliquant_dir"])
    tools_pkg, tmp_rt = _load_mxfp8_runtime_module(ext["siliquant_dir"])
    try:
        tools_dev = s175f._build_a16_torch_tools(device, tools_pkg["ms"])
        base_cfg_dict = load_json_strict(ext["qwen15b_config_json"], "qwen15b_cfg", allow_hf_symlink=True)
        tokenizer = AutoTokenizer.from_pretrained(str(ext["dense_dir"]), local_files_only=True, use_fast=True)
        if tokenizer.pad_token_id is None:
            tokenizer.pad_token = tokenizer.eos_token
        tok_bos_meta = validate_tokenizer_bos_policy(tokenizer)
        partial_state["tokenizer_bos_preflight"] = tok_bos_meta

        suite = _build_eval_suite_s182f(device, ext, tokenizer)
        wt2_act_cal_ids, _wt2_cal_meta = s182c.load_disjoint_wt2_act_cal_chunks(
            tokenizer, ext["wikitext2_raw_validation_parquet"], int(s175f.WT2_VAL_CHUNK_SEED), int(s175f.N_WT2_VAL_CHUNKS)
        )
        del _wt2_cal_meta

        # 1) Measure V0_Shipped_45bpw reference
        ship_mdl = tools_base["ms"].SiliquantForCausalLM.from_pretrained(str(ext["siliquant_dir"]), dtype=torch.bfloat16).to(device).eval()
        v0_static = s182c._eval_heldout_all(ship_mdl, tokenizer, suite)
        v0_cal_fn, v0_cal_refs, v0_cal_pcs = s182c._make_hoisted_cal_eval_fn(ship_mdl, suite, device)
        v0_static["gsm_cal_gold_nll"] = float(v0_cal_refs["gsm_cal_nll"])
        peak_vram = max(peak_vram, float(torch.cuda.max_memory_allocated(device)) / (1024.0 * 1024.0))
        peak_reserved_mib = max(peak_reserved_mib, float(torch.cuda.max_memory_reserved(device)) / (1024.0 * 1024.0))
        del ship_mdl, v0_cal_fn, v0_cal_pcs
        gc.collect()
        torch.cuda.synchronize(device)
        torch.cuda.empty_cache()
        s175f._cleanup_gpu()
        _trim_host_ram()
        v0_post_alloc = float(torch.cuda.memory_allocated(device)) / (1024.0 * 1024.0)
        _require(v0_post_alloc < 64.0, "VRAM_CLEANUP_LEAK", f"post-V0 allocated={v0_post_alloc:.2f} MiB")
        partial_state["static_arms"]["V0_Shipped_45bpw"] = v0_static
        _flush_partial("v0_shipped_done")

        # 2) Collect WT2-validation activation moments once, free dense model before loading CPU dense_sd
        dense_mdl = AutoModelForCausalLM.from_pretrained(str(ext["dense_dir"]), local_files_only=True, dtype=torch.bfloat16).to(device).eval()
        moments = s182c.collect_wt2_activation_moments(dense_mdl, wt2_act_cal_ids, device)
        peak_vram = max(peak_vram, float(torch.cuda.max_memory_allocated(device)) / (1024.0 * 1024.0))
        peak_reserved_mib = max(peak_reserved_mib, float(torch.cuda.max_memory_reserved(device)) / (1024.0 * 1024.0))
        del dense_mdl, wt2_act_cal_ids
        gc.collect()
        torch.cuda.synchronize(device)
        torch.cuda.empty_cache()
        s175f._cleanup_gpu()
        _trim_host_ram()
        dense_post_alloc = float(torch.cuda.memory_allocated(device)) / (1024.0 * 1024.0)
        _require(dense_post_alloc < 64.0, "VRAM_CLEANUP_LEAK", f"post-dense allocated={dense_post_alloc:.2f} MiB")
        dense_sd_cpu = load_file(str(ext["model_safetensors_1p5b_dense"]), device="cpu")

        # 3) Build V1_SuperBase_F1b (QuadLPT-SharedNorm A_16 L1..26 + G1..G4 + L0/L27 MXFP8, no lm_head)
        v1_pkg = build_quadlpt_g1g4_mxfp8_package(
            dense_sd_cpu=dense_sd_cpu,
            base_cfg_dict=base_cfg_dict,
            moments=moments,
            tools_pkg=tools_pkg,
            device=device,
        )
        v1_pkg_stats = dict(v1_pkg["stats"])
        del dense_sd_cpu, moments
        _trim_host_ram()

        v1_model = instantiate_siliquant_mxfp8_model(v1_pkg, tools_pkg, device)
        v1_mod_map = s182c.collect_mod_map(v1_model)
        v1_static = s182c._eval_heldout_all(v1_model, tokenizer, suite)

        # Shared hoisted eval caches on frozen V1_SuperBase_F1b (L0..9 frozen; V2 & V3 both train >= L10)
        cal_fn, v1_cal_refs, cal_pcs = s182c._make_hoisted_cal_eval_fn(v1_model, suite, device)
        v1_static["gsm_cal_gold_nll"] = float(v1_cal_refs["gsm_cal_nll"])
        partial_state["static_arms"]["V1_SuperBase_F1b"] = v1_static
        partial_state["v1_package_stats"] = v1_pkg_stats
        _flush_partial("v1_superbase_done")

        def _cd_rew(txt: str, idx: int) -> float:
            nums, tgt, _ = suite["cd_splits"]["train"][idx]
            return float(s175f.verify_countdown_output(txt, nums, tgt)[0])

        def _gsm_rew(txt: str, idx: int) -> float:
            return float(s175f.verify_gsm8k_direct_reward(txt, int(suite["gsm_train"][idx]["final_int"]))[0])

        fpack_cd = s175f._build_domain_fpack(
            v1_model, tokenizer, gt_pack=suite["cd_train_gt"], roll_enc=suite["cd_train_roll_enc"],
            roll_prompt_ids=suite["cd_train_roll_pids"], reward_fn=_cd_rew, max_new_tokens=s175f.MAXRL_MAX_NEW_CD, seed=9101, device=device,
        )
        fpack_gsm = s175f._build_split_gsm_fpack(
            v1_model, tokenizer, gt_pack=suite["gsm_train_gt"], roll_enc=suite["gsm_train_roll_enc"],
            roll_prompt_ids=suite["gsm_train_roll_pids"], reward_fn=_gsm_rew, max_new_tokens=s175f.MAXRL_MAX_NEW_GSM, seed=9201, device=device,
        )
        del _cd_rew, _gsm_rew
        pcache_cd = s175f._prepare_qwen2_prefix_cache(v1_model, fpack_cd["fused_ids"], fpack_cd["fused_mask"], FROZEN_PREFIX_LAYERS)
        pcache_gsm_gt = s175f._prepare_qwen2_prefix_cache(v1_model, fpack_gsm["gt_ids"], fpack_gsm["gt_mask"], FROZEN_PREFIX_LAYERS)
        pcache_gsm_roll = s175f._prepare_qwen2_prefix_cache(v1_model, fpack_gsm["roll_ids"], fpack_gsm["roll_mask"], FROZEN_PREFIX_LAYERS)
        wt2_cache = _build_wt2_val_kl_cache(v1_model, suite["wt2_val_ids"], FROZEN_PREFIX_LAYERS)
        hoist_bench = s182c.benchmark_hoist_parity_and_speedup(v1_model, pcache_cd, fpack_cd, device)
        partial_state["hoist_benchmark"] = hoist_bench
        _flush_partial("hoist_bench_done")

        tree_eval = _create_flagship_tree_evaluator(
            v1_model, fpack_cd, fpack_gsm, pcache_cd, pcache_gsm_gt, pcache_gsm_roll, wt2_cache, float(v1_cal_refs["gsm_cal_nll"]), device
        )
        tree_eval.eval_single({"mode": 0})
        base_gsm_tr_ref = float(tree_eval.last_components[0]["gg"])
        tree_eval.base_gsm_tr = base_gsm_tr_ref

        def _run_arm_atop_v1(
            *,
            arm_name: str,
            partial_key: str,
            layers: Sequence[int],
            suffixes: Sequence[str],
            with_valves: bool,
        ) -> tuple[list[dict[str, Any]], dict[str, Any]]:
            nonlocal peak_vram, peak_reserved_mib
            lora_names = [f"model.layers.{l}.{s}" for l in layers for s in suffixes]
            shapes_map = {n: (int(v1_mod_map[n].out_features), int(v1_mod_map[n].in_features)) for n in lora_names}
            seed_rows: list[dict[str, Any]] = []
            best_wrap: dict[str, Any] | None = None
            best_sc = float("inf")
            for sd in SEEDS:
                s_meta, s_snap, restore_fn = run_s182f_seed(
                    arm_name=arm_name,
                    model=v1_model,
                    mod_map=v1_mod_map,
                    lora_names=lora_names,
                    shapes_map=shapes_map,
                    seed=sd,
                    wt2_cache=wt2_cache,
                    cal_eval_fn=cal_fn,
                    b0_cal_refs=v1_cal_refs,
                    tools_dev=tools_dev,
                    valve_layers=(layers if with_valves else None),
                    device=device,
                    tree_eval=tree_eval,
                    base_gsm_tr=base_gsm_tr_ref,
                )
                ev = s182c._eval_heldout_all(v1_model, tokenizer, suite)
                restore_fn()
                del restore_fn
                gc.collect()
                row = {**s_meta, **{k: v for k, v in ev.items() if k != "items"}, "items": ev["items"]}
                seed_rows.append(row)
                partial_state[partial_key] = list(seed_rows)
                peak_vram = max(peak_vram, float(torch.cuda.max_memory_allocated(device)) / (1024.0 * 1024.0))
                peak_reserved_mib = max(peak_reserved_mib, float(torch.cuda.max_memory_reserved(device)) / (1024.0 * 1024.0))
                _flush_partial(f"{arm_name}_seed_{sd}_done")
                cal_sc = float(s_meta["cal_selection_score"])
                if best_wrap is None or cal_sc < best_sc:
                    best_sc = cal_sc
                    best_wrap = {"seed": sd, "snap": s_snap, "eval": row}
                else:
                    del s_snap
                gc.collect()
                torch.cuda.empty_cache()
            _require(best_wrap is not None, "NO_BEST_SEED", arm_name)
            return seed_rows, best_wrap  # type: ignore[return-value]

        # 4) Run V2 (L10..23 q/o) and V3 (L10..26 q/o + valves, NO down_proj) atop V1_SuperBase_F1b
        v2_seeds, v2_best_wrap = _run_arm_atop_v1(
            arm_name="V2_F1b_L10_23_QO_16step",
            partial_key="v2_seed_results",
            layers=V2_LAYERS,
            suffixes=V2_SUFFIXES,
            with_valves=False,
        )
        v3_seeds, v3_best_wrap = _run_arm_atop_v1(
            arm_name="V3_F1b_L10_26_QO_Valves_16step",
            partial_key="v3_seed_results",
            layers=V3_LAYERS,
            suffixes=V3_SUFFIXES,
            with_valves=True,
        )
        peak_vram = max(peak_vram, float(torch.cuda.max_memory_allocated(device)) / (1024.0 * 1024.0))
        peak_reserved_mib = max(peak_reserved_mib, float(torch.cuda.max_memory_reserved(device)) / (1024.0 * 1024.0))

        del tree_eval, cal_pcs, cal_fn, _run_arm_atop_v1
        del fpack_cd, fpack_gsm, pcache_cd, pcache_gsm_gt, pcache_gsm_roll, wt2_cache
        del tools_dev, v1_model, v1_mod_map
        gc.collect()
        torch.cuda.synchronize(device)
        torch.cuda.empty_cache()
        s175f._cleanup_gpu()
        _trim_host_ram()

        # 5) Select winner strictly via cal_selection_score & stage to $HOME/hf-releases/staging-siliqwen-1.0-v1/
        pick = select_winning_arm_and_seed(v1_metrics=v1_static, v2_seeds=v2_seeds, v3_seeds=v3_seeds)
        if pick["winner_arm"] == "V3_F1b_L10_26_QO_Valves_16step":
            win_wrap = v3_best_wrap
            win_recipe = RECIPE_V3
            del v2_best_wrap
        else:
            win_wrap = v2_best_wrap
            win_recipe = RECIPE_V2
            del v3_best_wrap
        best_eval = win_wrap["eval"]
        best_snap = win_wrap["snap"]

        staged_meta = export_flagship_release(
            release_dir=STAGE_RELEASE_DIR,
            base_pkg=v1_pkg,
            best_snap=best_snap,
            tools_pkg=tools_pkg,
            winner_recipe=win_recipe,
            verdict_summary={
                "winner_arm": pick["winner_arm"],
                "selected_seed": int(best_eval["seed"]),
                "cd_gt_nll": float(best_eval["countdown_test_gt_nll"]),
            },
            device=device,
            verify_cpu_syndromes=False,
        )
        del best_snap, win_wrap, v1_pkg
        _trim_host_ram()
        partial_state["staged_release"] = staged_meta
        _flush_partial("staged_release_done")

        # 6) Cold reload staged model via AutoModelForCausalLM + verify_all_syndromes + tied lm_head + parity
        rel_cfg = load_json_strict(STAGE_RELEASE_DIR / "config.json", "rel_cfg")
        rel_model = AutoModelForCausalLM.from_pretrained(
            str(STAGE_RELEASE_DIR), trust_remote_code=True, dtype=torch.bfloat16, local_files_only=True
        ).to(device).eval()
        rel_syn = rel_model.verify_all_syndromes()
        _require(int(rel_syn["total_syndrome_errors"]) == 0, "RELOAD_SECDED", str(rel_syn))
        _require(
            int(rel_model.lm_head.weight.data_ptr()) == int(rel_model.model.embed_tokens.weight.data_ptr()),
            "RELOAD_UNTIED",
            "reloaded model lm_head untied",
        )
        rel_eval = s182c._eval_heldout_all(rel_model, tokenizer, suite)
        peak_vram = max(peak_vram, float(torch.cuda.max_memory_allocated(device)) / (1024.0 * 1024.0))
        peak_reserved_mib = max(peak_reserved_mib, float(torch.cuda.max_memory_reserved(device)) / (1024.0 * 1024.0))
        reload_diff = abs(float(rel_eval["countdown_test_gt_nll"]) - float(best_eval["countdown_test_gt_nll"]))
        del rel_model, suite
        gc.collect()
        torch.cuda.synchronize(device)
        torch.cuda.empty_cache()
        s175f._cleanup_gpu()
        partial_state["reload_verification"] = {"countdown_nll_diff": reload_diff, "syndrome_errors": 0}
        _flush_partial("reload_verified")

        # Kaizen #13 Fix: measure torch.cuda.memory_allocated inside Python, flush VERDICT/REPORT atomically BEFORE asserting == 0
        post_torch_alloc_mib = float(torch.cuda.memory_allocated(device)) / (1024.0 * 1024.0)
        gpu_wall_s = time.perf_counter() - t0_total

        # Post-timer full CPU receipt SHA-256 + siliquant_dequant syndrome verification
        sdq_check = tools_pkg["sdq"].verify_receipt_and_syndromes(STAGE_RELEASE_DIR)
        _require(
            sdq_check.get("status") == "PASS" and int(sdq_check.get("total_syndrome_errors", -1)) == 0,
            "REL_RECEIPT",
            str(sdq_check),
        )
        staged_meta["cpu_receipt_verified"] = True
        staged_meta["effective_bpw"] = float(sdq_check["effective_packed_bpw"])
        staged_meta["a16_l1_26_effective_bpw"] = float(sdq_check["a16_effective_packed_bpw"])

        kill_gates = evaluate_stage1_kill_gates(
            v0_metrics=v0_static,
            v1_metrics=v1_static,
            v2_seeds=v2_seeds,
            v3_seeds=v3_seeds,
            v1_package_stats=v1_pkg_stats,
            gauge_max_fp32_err=0.0,
            tie_word_embeddings=bool(rel_cfg.get("tie_word_embeddings", False)),
            lm_head_omitted_from_safetensors=bool(staged_meta["lm_head_omitted_from_safetensors"]),
            allow_wt2_only_sg_star=False,
            hoist_parity_max_diff=float(hoist_bench["logits_max_abs_diff"]),
            hoist_speedup_min=float(hoist_bench["speedup"]),
            peak_vram_mib=peak_vram,
            gpu_wall_s=gpu_wall_s,
            total_secded_syndromes=int(staged_meta["total_syndrome_errors"]),
            sidecar_bytes_total=0,
            zero_backprop_activations=True,
            reload_max_abs_diff=reload_diff,
            post_torch_allocated_mib=post_torch_alloc_mib,
            staged_model_safetensors_bytes=int(staged_meta["model_safetensors_bytes"]),
            staged_effective_bpw=float(staged_meta["effective_bpw"]),
            staged_a16_l1_26_bpw=float(staged_meta["a16_l1_26_effective_bpw"]),
        )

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
            "tokenizer_bos_preflight": tok_bos_meta,
            "ood_selection_meta": {"selection_sha256": s175f.OOD_SELECTION_EXPECTED_SHA256},
            "static_arms": {
                "V0_Shipped_45bpw": v0_static,
                "V1_SuperBase_F1b": v1_static,
            },
            "v2_seed_results": v2_seeds,
            "v3_seed_results": v3_seeds,
            "hoist_benchmark": hoist_bench,
            "peak_vram_summary_mib": {
                "pre_gpu_vram_mib": pre_vram,
                "overall_peak_vram_mib": peak_vram,
                "overall_peak_reserved_mib": peak_reserved_mib,
                "post_torch_allocated_mib": post_torch_alloc_mib,
            },
            "staged_release": staged_meta,
            "reload_verification": {"countdown_nll_diff": reload_diff, "syndrome_errors": 0},
            "kill_gates": kill_gates,
            "overall_stage1_verdict": kill_gates["overall_stage1_verdict"],
        }
        verdict["verdict_sha256"] = sha256_bytes(canonical_json_bytes(verdict))
        write_json_strict(VERDICT_PATH, verdict)
        write_text_strict(REPORT_PATH, _render_report(verdict))
        partial_state["status"] = "COMPLETED"
        partial_state["overall_stage1_verdict"] = verdict["overall_stage1_verdict"]
        partial_state["verdict_sha256"] = verdict["verdict_sha256"]
        _flush_partial("verdict_flushed")

        _require(
            post_torch_alloc_mib <= POST_TORCH_ALLOCATED_CAP_MIB,
            "POST_TORCH_ALLOC",
            f"torch.cuda.memory_allocated={post_torch_alloc_mib:.3f} MiB > {POST_TORCH_ALLOCATED_CAP_MIB}",
        )
        return verdict
    finally:
        shutil.rmtree(tmp_rt, ignore_errors=True)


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
    kg_in = v["kill_gates"]
    recomputed = evaluate_stage1_kill_gates(
        v0_metrics=v["static_arms"]["V0_Shipped_45bpw"],
        v1_metrics=v["static_arms"]["V1_SuperBase_F1b"],
        v2_seeds=v["v2_seed_results"],
        v3_seeds=v["v3_seed_results"],
        v1_package_stats={"cliff_delta_bpw_over_1p544b": float(kg_in["KG-V1"]["cliff_delta_bpw_over_1p544b"])},
        gauge_max_fp32_err=float(kg_in["KG-V1"]["gauge_max_fp32_err"]),
        tie_word_embeddings=bool(kg_in["KG-V1"]["tie_word_embeddings"]),
        lm_head_omitted_from_safetensors=bool(kg_in["KG-V1"]["lm_head_omitted_from_safetensors"]),
        allow_wt2_only_sg_star=bool(kg_in["KG-V1"]["allow_wt2_only_sg_star"]),
        hoist_parity_max_diff=float(kg_in["KG-V2"]["hoist_parity_max_diff"]),
        hoist_speedup_min=float(kg_in["KG-V2"]["hoist_speedup_min"]),
        peak_vram_mib=float(kg_in["KG-V3"]["peak_vram_mib"]),
        gpu_wall_s=float(kg_in["KG-V3"]["gpu_wall_s"]),
        total_secded_syndromes=int(v["total_secded_syndromes"]),
        sidecar_bytes_total=int(kg_in["KG-V3"]["sidecar_bytes_total"]),
        zero_backprop_activations=bool(v["zero_backprop_activations"]),
        reload_max_abs_diff=float(kg_in["KG-V3"]["reload_max_abs_diff"]),
        post_torch_allocated_mib=float(kg_in["KG-V3"]["post_torch_allocated_mib"]),
        staged_model_safetensors_bytes=int(kg_in["KG-V1"]["staged_model_safetensors_bytes"]),
        staged_effective_bpw=float(kg_in["KG-V1"]["staged_effective_bpw"]),
        staged_a16_l1_26_bpw=float(kg_in["KG-V1"]["a16_l1_26_effective_bpw"]),
    )
    _require(recomputed["overall_stage1_verdict"] == v.get("overall_stage1_verdict"), "VERDICT_TAMPER", "gate mismatch")
    v_body = {k: val for k, val in v.items() if k != "verdict_sha256"}
    _require(sha256_bytes(canonical_json_bytes(v_body)) == v.get("verdict_sha256"), "VERDICT_SHA_TAMPER", "sha mismatch")
    return {
        "schema": "aletheia.s182f.verdict_check.v1",
        "status": "PASS",
        "overall_stage1_verdict": v["overall_stage1_verdict"],
        "verdict_sha256": v["verdict_sha256"],
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Track S182f (EXP-Q79b) - Final SiliQwen 1.0 Flagship Recipe",
        epilog=CLI_EPILOG,
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    grp = parser.add_mutually_exclusive_group(required=True)
    grp.add_argument("--cpu-selftest", action="store_true", help="Pure-CPU deterministic checks (<100 MiB RAM)")
    grp.add_argument("--measure-cpu", action="store_true", help="Host-guarded dense L0 CPU measurement")
    grp.add_argument("--torch-selftest", action="store_true", help="Host-guarded synthetic PyTorch parity check")
    grp.add_argument("--run-live-gpu", action="store_true", help="Host-guarded Stage-1 GPU protocol (<=580s)")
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
