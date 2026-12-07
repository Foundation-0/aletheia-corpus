#!/usr/bin/env python3
"""Track S182g (EXP-Q79c) - SiliQwen 1.0 Final 48-Step Hoisted Convergence Push.

MANDATORY GPU / HEAVY MODEL EXECUTION WRAPPER (host_resource_guard.py):
  Never run --torch-selftest, --micro-budget, or --run-live-gpu bare! Always wrap via:

    PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True python3 -I -B \
      $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py \
      --exec --min-mem-gib 12 --require-gpu-idle -- \
      python3 -I -B $HOME/Projects/expedition/track-s182g-siliqwen-push/s182g_siliqwen_push.py --run-live-gpu

  Safe zero-weight CPU self-test (no PyTorch/HF weights, < 100 MiB RAM):
    CUDA_VISIBLE_DEVICES="" python3 -I -B $HOME/Projects/expedition/track-s182g-siliqwen-push/s182g_siliqwen_push.py --cpu-selftest

Key S182g Synthesis (Inheriting S182f F1b Super-Base + Gauge-Covariant LoRA Scaling):
  1. F1b Super-Base: QuadLPT-SharedNorm A_16-BlockH4 (L1..26, 182 linears) + zero-drift G1..G4
     gauges (zero s_g*) + L0/L27 block-32 MXFP8 (8.25 bpw, 14 linears), tied lm_head omitted.
  2. Gauge-Covariant LoRA-ES + FT_PIWL Fix: In F1b, G1..G4 scales L10..26 q_proj/o_proj weights
     and A_16 lattice scales_g up by 5.40x..10.85x (mean 6.27x). Scaling per-matrix LORA_SCALE by
     g_n = clamp(mean(scales_g[n]) / 0.0035, 1.0, 10.0) across mode=4, mode=2, and PIWL.commit
     restores exact un-gauged step sensitivity without BF16 underflow or quadratic dB*dA blowup.
  3. Focused 48-Step Trajectory Across 2 Seeds (1753, 1751): Held-out 128-CD + 64-GSM8K + WT2
     evaluated at steps 0, 16, 32, 48; checkpoint/seed selection strictly via disjoint cal score.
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
STAGE_RELEASE_DIR = HF_RELEASES_DIR / "staging-siliqwen-1.0-final"
PRIOR_STAGE_V1_DIR = HF_RELEASES_DIR / "staging-siliqwen-1.0-v1"
PREREG_PATH = TRACK_DIR / "PREREG_W22_SILIQWEN_PUSH.json"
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
S182F_SCRIPT_PATH = EXPEDITION_DIR / "track-s182f-siliqwen-v1" / "s182f_siliqwen_v1.py"
S74_EXPORT_PATH = EXPEDITION_DIR / "track-s74-siliquant-hf-publisher" / "export_siliquant_hf.py"

SCHEMA_VERDICT = "aletheia.s182g.stage1_siliqwen_push.v1"
SCHEMA_SELFTEST = "aletheia.s182g.cpu_selftest.v1"
SCHEMA_TORCH_SELFTEST = "aletheia.s182g.torch_selftest.v1"
SCHEMA_MICRO_BUDGET = "aletheia.s182g.micro_budget.v1"
TRACK_ID = "TRACK-S182G"
QUEUE_ID = "EXP-Q79c"
PREREG_ID = "PREREG-W22-SILIQWEN-PUSH"
ENERGY_CLAIM = "UNCONTROLLED_LAPTOP_NOT_CLAIMED"

FLAGSHIP_NAME = "SiliQwen 1.0"
UPSTREAM_BASE_MODEL = "Qwen/Qwen2.5-1.5B"
UPSTREAM_LICENSE_URL = "https://huggingface.co/Qwen/Qwen2.5-1.5B/blob/main/LICENSE"
SHIPPED_ANCHOR_MODEL = "ahrazzle/Qwen2.5-1.5B-Siliquant-A16-BlockH4-QuadLPT-SharedNorm-4.5bpw"
TARGET_HF_REPO = "ahrazzle/SiliQwen-1.0"
TARGET_GITHUB_REPO = "Moissanite-Labs/siliqwen"
ARM_PUSH_NAME = "S182g_F1b_L10_26_QO_Valves_48step"
RECIPE_PUSH = "hA16_QuadLPT_G1G4_MXFP8Cliff_L10_26_QO_Valves_GaugeCov_FT_PIWL_48Step"

CLI_EPILOG = (
    "GPU / Heavy-Weight Guard (REQUIRED for --torch-selftest, --micro-budget, --run-live-gpu):\n"
    "  PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True python3 -I -B \\\n"
    "    $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py \\\n"
    "    --exec --min-mem-gib 12 --require-gpu-idle -- \\\n"
    "    python3 -I -B $HOME/Projects/expedition/track-s182g-siliqwen-push/s182g_siliqwen_push.py --run-live-gpu\n"
    "Pure-CPU synthetic self-test (no weights, no GPU, <100 MiB RAM):\n"
    "  CUDA_VISIBLE_DEVICES=\"\" python3 -I -B "
    "$HOME/Projects/expedition/track-s182g-siliqwen-push/s182g_siliqwen_push.py --cpu-selftest"
)

PRE_GPU_VRAM_LIMIT_MIB = 300.0
PEAK_VRAM_CAP_MIB = 6144.0
GPU_WALL_BUDGET_S = 600.0
POST_TORCH_ALLOCATED_CAP_MIB = 0.0
POST_GPU_VRAM_CAP_MIB = 50.0
MIN_GUARD_MEM_GIB = 12.0

SEEDS = (1753, 1751)
FROZEN_PREFIX_LAYERS = 10
TRAIN_LAYERS = tuple(range(10, 27))
TRAIN_SUFFIXES = ("self_attn.q_proj", "self_attn.o_proj")
EVAL_TRAJ_STEPS = (0, 16, 32, 48)

LORA_RANK = 4
LORA_SCALE = 1.0 / math.sqrt(2.0 * float(LORA_RANK))
QMC_BLOCK_DIM = 64
N_PAIRS = 4
N_UPDATES = 48
SCALE_REF_LATTICE = 0.0035
GAUGE_LORA_MULT_MIN = 1.0
GAUGE_LORA_MULT_MAX = 10.0

SIGMA_EVAL = 0.003
ETA_MAX = 0.0012
ETA_MIN = 0.00025
SIGMA_VALVE = 0.003
ETA_VALVE_MAX = 0.0015
ETA_VALVE_MIN = 0.0003
VALVE_RMS_FLOOR = 0.05

W_CD = 0.62
W_GSM = 0.38
MAXRL_BETA_VER = 0.30
MAXRL_BETA_KL = 0.35
LAMBDA_GSM_HINGE = 4.0
BETA_WT2_KL = 1.50
LAMBDA_WT2_HINGE = 4.0
WT2_KL_HINGE_KNEE = 0.008

PROMPT_KL_TRUST_CAP = 0.15
WT2_STEP_KL_CAP = 0.025
GSM_STEP_TR_GUARD = 0.008
CD_CAL_TOL = 0.005
GSM_CAL_TOL = 0.0025
WT2VAL_KL_CAP = 0.025
WT2VAL_DRIFT_CAP = 0.0055
CLAMP_RECORD_ONLY_STEPS = (0, 4)
CLAMP_ACTION_STEPS = (8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48)

KG_V1_WT2_PPL_MAX = 14.02
KG_HOIST_DIFF_MAX = 1e-5
KG_HOIST_SPEEDUP_MIN = 1.35
KG_CD_NLL_MAX = 0.49
KG_CD_PASS1_MIN = 0.09375
KG_GSM_NLL_MAX = 0.630
KG_GSM_PASS1_MIN = 0.09375
KG_WT2_PPL_MAX = 14.02
A16_L1_26_BPW_CAP = 5.26
CLIFF_BPW_DELTA_MAX = 0.20
EFFECTIVE_BPW_CAP_TOTAL_QUANT = 5.47
MODEL_SAFETENSORS_BYTES_CAP = 1400000000

HOST_USER_LEAK_RE = re.compile(r"/(?:Users|home)/[A-Za-z0-9_.-]+")


class S182gFailure(RuntimeError):
    """Fail-closed domain exception for Track S182g (EXP-Q79c)."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        super().__init__(f"[{code}] {message}")


def _require(cond: bool, code: str, message: str) -> None:
    if not cond:
        raise S182gFailure(code, message)


def _reject_bad_json_constant(token: str) -> Any:
    raise S182gFailure("JSON_NONFINITE", f"Disallowed non-finite JSON token: {token}")


def _reject_dup_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise S182gFailure("JSON_DUP_KEY", f"Duplicate JSON key: {k!r}")
        out[k] = v
    return out


def _check_finite_json(obj: Any, path_str: str = "root") -> None:
    if isinstance(obj, float):
        if not math.isfinite(obj):
            raise S182gFailure("NONFINITE_VAL", f"Non-finite float at {path_str}")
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
        "s182f_prereg_sha256": EXPEDITION_DIR / "track-s182f-siliqwen-v1" / "PREREG_W22_SILIQWEN_V1.json",
        "s182f_script_sha256": S182F_SCRIPT_PATH,
        "s182f_test_sha256": EXPEDITION_DIR / "track-s182f-siliqwen-v1" / "test_s182f_stage1.py",
        "s182f_stage1_verdict_sha256": EXPEDITION_DIR / "track-s182f-siliqwen-v1" / "STAGE1_VERDICT.json",
        "s182f_stage1_report_sha256": EXPEDITION_DIR / "track-s182f-siliqwen-v1" / "STAGE1_REPORT.md",
        "s182f_staging_v1_receipt_sha256": PRIOR_STAGE_V1_DIR / "siliquant_verification_receipt.json",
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
    _require(tuple(prereg["hyperparameters"]["seeds"]) == SEEDS, "PREREG_SEEDS", "seeds mismatch")
    _require(int(prereg["hyperparameters"]["n_updates"]) == N_UPDATES, "PREREG_N_UPDATES", "n_updates mismatch")
    _require(prereg["kill_gates"]["KG-P1"]["allow_wt2_only_sg_star"] is False, "PREREG_SG_STAR", "s_g* disallowed")
    _require(
        prereg["kill_gates"]["KG-P1"]["lm_head_omitted_from_safetensors"] is True,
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
            raise S182gFailure(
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
    """Invariant 9(a) Tokenizer-BOS preflight check (raises S182gFailure, never bare assert)."""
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
# Pure-Python Math: Gauge-Covariant Scaling, Cosine Schedule, Fitness, Gates
# =============================================================================

def compute_gauge_lora_multiplier_py(mean_scale_g: float) -> float:
    """Compute exact lattice-step G1..G4 gauge multiplier g_n = clamp(mean_scale_g / 0.0035, 1.0, 10.0)."""
    _require(math.isfinite(mean_scale_g) and mean_scale_g > 0.0, "BAD_SCALE_G", f"mean_scale_g={mean_scale_g}")
    raw = float(mean_scale_g) / SCALE_REF_LATTICE
    return max(GAUGE_LORA_MULT_MIN, min(GAUGE_LORA_MULT_MAX, raw))


def eta_schedule(it: int, n_iters: int = N_UPDATES, eta_max: float = ETA_MAX, eta_min: float = ETA_MIN) -> float:
    if n_iters <= 1:
        return float(eta_min)
    frac = max(0.0, min(1.0, float(it - 1) / float(n_iters - 1)))
    return float(eta_min) + 0.5 * (float(eta_max) - float(eta_min)) * (1.0 + math.cos(math.pi * frac))


def mixed_push_fitness_py(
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
    lambda_wt2_hinge: float = LAMBDA_WT2_HINGE,
    wt2_hinge_knee: float = WT2_KL_HINGE_KNEE,
) -> float:
    """OOD-safe 3-domain fitness preserving GSM8K & WT2 PPL <= 14.02 while pushing Countdown."""
    gsm_excess = max(0.0, float(gt_gsm) - float(base_gsm))
    wt2_pos = max(0.0, float(wt2_kl))
    wt2_excess = max(0.0, wt2_pos - float(wt2_hinge_knee))
    cd_obj = -float(gt_cd) + float(beta_ver) * float(ver_cd) - float(beta_kl) * float(pkl_cd)
    gsm_obj = (
        -float(gt_gsm)
        + float(beta_ver) * float(ver_gsm)
        - float(beta_kl) * float(pkl_gsm)
        - float(lambda_gsm_hinge) * gsm_excess
    )
    return (
        float(w_cd) * cd_obj
        + float(w_gsm) * gsm_obj
        - float(beta_wt2_kl) * wt2_pos
        - float(lambda_wt2_hinge) * wt2_excess
    )


def cal_selection_score(
    cd_cal: float,
    gsm_cal: float,
    base_gsm_cal: float,
    wt2val_kl: float = 0.0,
    wt2val_drift: float = 0.0,
) -> float:
    """Disjoint calibration score (zero test-set leakage) enforcing GSM8K and WT2 preservation."""
    return (
        float(cd_cal)
        + 8.0 * max(0.0, float(gsm_cal) - float(base_gsm_cal))
        + 8.0 * max(0.0, float(wt2val_drift) - 0.0025)
        + 4.0 * max(0.0, float(wt2val_kl) - 0.015)
    )


def ood_clamp_decision(
    *,
    step: int,
    cd_cal: float,
    gsm_cal: float,
    wt2val_kl: float,
    wt2val_drift: float,
    best_cd_cal: float,
    best_cal_score: float,
    base_gsm_cal: float,
    cd_tol: float = CD_CAL_TOL,
    gsm_tol: float = GSM_CAL_TOL,
    wt2_kl_cap: float = WT2VAL_KL_CAP,
    wt2_drift_cap: float = WT2VAL_DRIFT_CAP,
    record_only_steps: Sequence[int] = CLAMP_RECORD_ONLY_STEPS,
) -> dict[str, Any]:
    """OOD clamp decision keeping steps 0 & 4 RECORD_ONLY and guarding WT2 <= 14.02 & GSM8K <= 0.630."""
    cd_ok = cd_cal <= (best_cd_cal + cd_tol)
    gsm_ok = gsm_cal <= (base_gsm_cal + gsm_tol)
    wt2_ok = (wt2val_kl <= wt2_kl_cap) and (wt2val_drift <= wt2_drift_cap)
    admissible = bool(cd_ok and gsm_ok and wt2_ok)
    sc = cal_selection_score(cd_cal, gsm_cal, base_gsm_cal, wt2val_kl, wt2val_drift)
    if int(step) in set(record_only_steps):
        action = "RECORD_ONLY"
        should_rollback = False
    elif admissible:
        action = "SAVE_BEST" if sc < best_cal_score else "KEEP_BEST"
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
        "cal_score": sc,
        "action": action,
        "should_rollback": should_rollback,
        "eta_mult_after": 0.5 if should_rollback else 1.0,
    }


def select_winning_seed_from_cal(
    *,
    v1_metrics: dict[str, Any],
    push_seeds: Sequence[dict[str, Any]],
) -> dict[str, Any]:
    """Select the winning seed strictly from disjoint calibration score (zero test leakage)."""
    _require(len(push_seeds) == len(SEEDS), "N_SEEDS_BAD", f"Expected {len(SEEDS)} seeds, got {len(push_seeds)}")
    best = min(
        push_seeds,
        key=lambda r: float(
            r.get(
                "cal_selection_score",
                cal_selection_score(
                    float(r["countdown_cal_gt_nll"]),
                    float(r["gsm_cal_gold_nll"]),
                    float(v1_metrics.get("gsm_cal_gold_nll", r["gsm_cal_gold_nll"])),
                    float(r.get("wt2val_kl_vs_base", 0.0)),
                    float(r.get("wt2val_drift_vs_base", 0.0)),
                ),
            )
        ),
    )
    return {"winner_arm": ARM_PUSH_NAME, "winner_selected": best, "winner_seeds": list(push_seeds)}


def evaluate_stage1_kill_gates(
    *,
    v0_metrics: dict[str, Any],
    v1_metrics: dict[str, Any],
    push_seeds: Sequence[dict[str, Any]],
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
    """Fail-closed Track S182g (EXP-Q79c) kill-gate evaluator."""
    _require(len(push_seeds) == len(SEEDS), "N_SEEDS_BAD", f"Expected {len(SEEDS)} seeds")

    v0_cd = float(v0_metrics["countdown_test_gt_nll"])
    v0_cd_pass = float(v0_metrics["countdown_test_pass1"])
    v0_gsm = float(v0_metrics["ood_gsm8k_gold_nll"])
    v0_gsm_pass = float(v0_metrics["ood_gsm8k_direct_pass1"])
    v0_wt2 = float(v0_metrics["wt2_test_nll"])
    v0_wt2_ppl = float(v0_metrics["wt2_test_ppl"])

    v1_cd = float(v1_metrics["countdown_test_gt_nll"])
    v1_gsm = float(v1_metrics["ood_gsm8k_gold_nll"])
    v1_wt2_ppl = float(v1_metrics["wt2_test_ppl"])

    cliff_delta_bpw = float(v1_package_stats["cliff_delta_bpw_over_1p544b"])
    kg_p1_pass = bool(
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

    kg_p2_pass = bool(
        hoist_parity_max_diff <= KG_HOIST_DIFF_MAX
        and hoist_speedup_min >= KG_HOIST_SPEEDUP_MIN
    )

    pick = select_winning_seed_from_cal(v1_metrics=v1_metrics, push_seeds=push_seeds)
    win_sel = pick["winner_selected"]

    cd_mean = _mean([float(r["countdown_test_gt_nll"]) for r in push_seeds])
    cd_pass_mean = _mean([float(r["countdown_test_pass1"]) for r in push_seeds])
    gsm_mean = _mean([float(r["ood_gsm8k_gold_nll"]) for r in push_seeds])
    gsm_pass_mean = _mean([float(r["ood_gsm8k_direct_pass1"]) for r in push_seeds])
    wt2_mean = _mean([float(r["wt2_test_nll"]) for r in push_seeds])
    wt2_ppl_mean = _mean([float(r["wt2_test_ppl"]) for r in push_seeds])

    sel_cd = float(win_sel["countdown_test_gt_nll"])
    sel_cd_pass = float(win_sel["countdown_test_pass1"])
    sel_gsm = float(win_sel["ood_gsm8k_gold_nll"])
    sel_gsm_pass = float(win_sel["ood_gsm8k_direct_pass1"])
    sel_wt2 = float(win_sel["wt2_test_nll"])
    sel_wt2_ppl = float(win_sel["wt2_test_ppl"])

    beats_v0_v1_all_cd = all(
        float(r["countdown_test_gt_nll"]) < v0_cd and float(r["countdown_test_gt_nll"]) < v1_cd for r in push_seeds
    )
    cd_nll_ok = bool(sel_cd <= KG_CD_NLL_MAX and cd_mean <= KG_CD_NLL_MAX)
    cd_pass_ok = bool(sel_cd_pass >= KG_CD_PASS1_MIN and cd_pass_mean >= KG_CD_PASS1_MIN and sel_cd_pass > v0_cd_pass)
    gsm_nll_ok = bool(sel_gsm <= KG_GSM_NLL_MAX and gsm_mean <= KG_GSM_NLL_MAX and sel_gsm < v0_gsm)
    gsm_pass_ok = bool(sel_gsm_pass >= KG_GSM_PASS1_MIN and gsm_pass_mean >= KG_GSM_PASS1_MIN and sel_gsm_pass > v0_gsm_pass)
    wt2_ppl_ok = bool(sel_wt2_ppl <= KG_WT2_PPL_MAX and wt2_ppl_mean <= KG_WT2_PPL_MAX and sel_wt2 < v0_wt2)

    infra_ok = bool(
        int(sidecar_bytes_total) == 0
        and zero_backprop_activations is True
        and int(total_secded_syndromes) == 0
        and peak_vram_mib < PEAK_VRAM_CAP_MIB
        and gpu_wall_s <= GPU_WALL_BUDGET_S
        and reload_max_abs_diff == 0.0
        and post_torch_allocated_mib <= POST_TORCH_ALLOCATED_CAP_MIB
    )

    kg_p3_pass = bool(
        beats_v0_v1_all_cd
        and cd_nll_ok
        and cd_pass_ok
        and gsm_nll_ok
        and gsm_pass_ok
        and wt2_ppl_ok
        and infra_ok
    )
    if kg_p1_pass and kg_p2_pass and kg_p3_pass:
        overall = "PROMOTE_TO_STAGE2"
    elif kg_p1_pass and kg_p2_pass and beats_v0_v1_all_cd and infra_ok:
        overall = "PARTIAL_PROMOTE_SELECTIVE"
    else:
        overall = "KILL_FALSIFIED"

    return {
        "KG-P1": {
            "status": "PASS" if kg_p1_pass else "FAIL",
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
        "KG-P2": {
            "status": "PASS" if kg_p2_pass else "FAIL",
            "hoist_parity_max_diff": hoist_parity_max_diff,
            "hoist_speedup_min": hoist_speedup_min,
        },
        "KG-P3": {
            "status": "PASS" if kg_p3_pass else "FAIL",
            "winner_arm": ARM_PUSH_NAME,
            "selected_seed": int(win_sel["seed"]),
            "selected_best_step": int(win_sel["best_step"]),
            "v0_cd_gt_nll": v0_cd,
            "v0_cd_pass1": v0_cd_pass,
            "v1_cd_gt_nll": v1_cd,
            "push_cd_mean": cd_mean,
            "push_cd_selected": sel_cd,
            "push_cd_pass1_mean": cd_pass_mean,
            "push_cd_pass1_selected": sel_cd_pass,
            "push_gsm_mean": gsm_mean,
            "push_gsm_selected": sel_gsm,
            "push_gsm_pass1_mean": gsm_pass_mean,
            "push_gsm_pass1_selected": sel_gsm_pass,
            "push_wt2_mean": wt2_mean,
            "push_wt2_selected": sel_wt2,
            "push_wt2_ppl_mean": wt2_ppl_mean,
            "push_wt2_ppl_selected": sel_wt2_ppl,
            "beats_v0_and_v1_all_seeds_cd_nll": beats_v0_v1_all_cd,
            "cd_nll_le_049_ok": cd_nll_ok,
            "cd_pass1_ge_938_ok": cd_pass_ok,
            "gsm_nll_le_0630_ok": gsm_nll_ok,
            "gsm_pass1_ge_938_ok": gsm_pass_ok,
            "wt2_ppl_le_1402_ok": wt2_ppl_ok,
            "infra_ok": infra_ok,
            "peak_vram_mib": peak_vram_mib,
            "gpu_wall_s": gpu_wall_s,
            "sidecar_bytes_total": sidecar_bytes_total,
            "zero_backprop_activations": zero_backprop_activations,
            "reload_max_abs_diff": reload_max_abs_diff,
            "post_torch_allocated_mib": post_torch_allocated_mib,
        },
        "overall_stage1_verdict": overall,
    }


def _synthetic_gate_inputs(*, p1_good: bool, p2_hoist_good: bool, p3_good: bool) -> dict[str, Any]:
    v0 = {
        "countdown_test_gt_nll": 0.53489,
        "countdown_test_pass1": 0.0703125,
        "ood_gsm8k_gold_nll": 0.64160,
        "ood_gsm8k_direct_pass1": 0.078125,
        "wt2_test_nll": 2.64225,
        "wt2_test_ppl": 14.0448,
        "gsm_cal_gold_nll": 0.5173,
    }
    v1 = {
        "countdown_test_gt_nll": 0.54155 if p1_good else 0.5600,
        "countdown_test_pass1": 0.0625,
        "ood_gsm8k_gold_nll": 0.62831 if p1_good else 0.6480,
        "ood_gsm8k_direct_pass1": 0.09375,
        "wt2_test_nll": 2.63809 if p1_good else 2.6780,
        "wt2_test_ppl": 13.9864 if p1_good else 14.5560,
        "gsm_cal_gold_nll": 0.5018,
    }
    push_seeds = [
        {
            "seed": s,
            "best_step": 48 if p3_good else 16,
            "countdown_test_gt_nll": (0.4550 + 0.002 * i) if p3_good else 0.5250,
            "countdown_test_pass1": (0.109375 + 0.0078125 * i) if p3_good else 0.0625,
            "ood_gsm8k_gold_nll": 0.6250 if p3_good else 0.6450,
            "ood_gsm8k_direct_pass1": 0.09375 if p3_good else 0.078125,
            "wt2_test_nll": 2.6385 if p3_good else 2.6700,
            "wt2_test_ppl": 13.9922 if p3_good else 14.4400,
            "countdown_cal_gt_nll": (0.505 + 0.002 * i) if p3_good else 0.610,
            "gsm_cal_gold_nll": 0.5005 if p3_good else 0.5200,
            "wt2val_kl_vs_base": 0.009 if p3_good else 0.090,
            "wt2val_drift_vs_base": 0.0015 if p3_good else 0.030,
            "cal_selection_score": (0.505 + 0.002 * i) if p3_good else 0.720,
        }
        for i, s in enumerate(SEEDS)
    ]
    return {
        "v0_metrics": v0,
        "v1_metrics": v1,
        "push_seeds": push_seeds,
        "v1_package_stats": {"cliff_delta_bpw_over_1p544b": 0.18355},
        "gauge_max_fp32_err": 0.0 if p1_good else 1e-3,
        "tie_word_embeddings": True,
        "lm_head_omitted_from_safetensors": True,
        "allow_wt2_only_sg_star": False,
        "hoist_parity_max_diff": 0.0 if p2_hoist_good else 1e-3,
        "hoist_speedup_min": 1.56 if p2_hoist_good else 1.10,
        "peak_vram_mib": 4850.0,
        "gpu_wall_s": 505.0 if p3_good else 610.0,
        "total_secded_syndromes": 0,
        "sidecar_bytes_total": 0,
        "zero_backprop_activations": True,
        "reload_max_abs_diff": 0.0,
        "post_torch_allocated_mib": 0.0,
        "staged_model_safetensors_bytes": 1359683413,
        "staged_effective_bpw": 5.4494,
        "staged_a16_l1_26_bpw": 5.2339,
    }


def run_cpu_selftest() -> dict[str, Any]:
    """Deterministic pure-CPU self-test (<100 MiB RAM, zero PyTorch, zero weights)."""
    anc = verify_prereg_and_anchors()
    g_v0 = compute_gauge_lora_multiplier_py(0.0035)
    g_q10 = compute_gauge_lora_multiplier_py(0.020635)
    g_o26 = compute_gauge_lora_multiplier_py(0.04303)
    _require(abs(g_v0 - 1.0) < 1e-9, "GAUGE_V0", f"expected 1.0, got {g_v0}")
    _require(5.8 < g_q10 < 6.0, "GAUGE_Q10", f"expected ~5.89, got {g_q10}")
    _require(g_o26 == 10.0, "GAUGE_O26_CAP", f"expected clamp 10.0, got {g_o26}")

    etas = [eta_schedule(i + 1, N_UPDATES, ETA_MAX, ETA_MIN) for i in range(N_UPDATES)]
    _require(abs(etas[0] - ETA_MAX) < 1e-12 and abs(etas[-1] - ETA_MIN) < 1e-12, "ETA_ENDS", "eta endpoints bad")
    _require(all(etas[i] >= etas[i + 1] - 1e-15 for i in range(len(etas) - 1)), "ETA_MONO", "eta not monotone")

    f_base = mixed_push_fitness_py(0.45, 0.20, 0.01, 0.50, 0.20, 0.01, 0.005, base_gsm=0.50)
    f_gsm_bad = mixed_push_fitness_py(0.45, 0.20, 0.01, 0.52, 0.20, 0.01, 0.005, base_gsm=0.50)
    f_wt2_bad = mixed_push_fitness_py(0.45, 0.20, 0.01, 0.50, 0.20, 0.01, 0.020, base_gsm=0.50)
    _require(f_gsm_bad < f_base and f_wt2_bad < f_base, "FIT_PEN", "GSM/WT2 hinge failed")

    d4 = ood_clamp_decision(
        step=4, cd_cal=0.58, gsm_cal=0.52, wt2val_kl=0.01, wt2val_drift=0.002,
        best_cd_cal=0.62, best_cal_score=0.62, base_gsm_cal=0.50,
    )
    _require(d4["action"] == "RECORD_ONLY" and not d4["should_rollback"], "CLAMP_4", "step 4 must be record_only")

    d16_wt2_bad = ood_clamp_decision(
        step=16, cd_cal=0.50, gsm_cal=0.50, wt2val_kl=0.015, wt2val_drift=0.008,
        best_cd_cal=0.55, best_cal_score=0.55, base_gsm_cal=0.50,
    )
    _require(d16_wt2_bad["should_rollback"], "CLAMP_WT2_DRIFT", "wt2 drift > 0.0055 must rollback")

    g_pass = evaluate_stage1_kill_gates(**_synthetic_gate_inputs(p1_good=True, p2_hoist_good=True, p3_good=True))
    g_fail = evaluate_stage1_kill_gates(**_synthetic_gate_inputs(p1_good=True, p2_hoist_good=True, p3_good=False))
    _require(g_pass["overall_stage1_verdict"] == "PROMOTE_TO_STAGE2", "GATE_PASS", str(g_pass))
    _require(g_fail["overall_stage1_verdict"] == "KILL_FALSIFIED", "GATE_FAIL", str(g_fail))

    return {
        "schema": SCHEMA_SELFTEST,
        "track_id": TRACK_ID,
        "queue_id": QUEUE_ID,
        "status": "PASS",
        "prereg_sha256": anc["prereg_sha256"],
        "n_ancestors_verified": len(anc["verified_ancestors"]),
        "gauge_mult_q10": round(g_q10, 4),
        "gauge_mult_o26": g_o26,
        "eta_sum_48": round(sum(etas), 6),
        "synthetic_pass": g_pass["overall_stage1_verdict"],
        "synthetic_fail": g_fail["overall_stage1_verdict"],
    }


# =============================================================================
# Lazy PyTorch / Siliquant / Gauge-Covariant Hoisted ES Engine
# =============================================================================

def _load_mod(name: str, path_obj: Path, *, fake_argv: Sequence[str] | None = None) -> Any:
    import importlib.util

    if name in sys.modules:
        return sys.modules[name]
    spec = importlib.util.spec_from_file_location(name, str(path_obj))
    _require(spec is not None and spec.loader is not None, "MOD_LOAD", f"Cannot load {name}: {path_obj}")
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    saved = list(sys.argv)
    try:
        if fake_argv is not None:
            sys.argv = [saved[0], *fake_argv]
        spec.loader.exec_module(mod)  # type: ignore[union-attr]
    finally:
        sys.argv = saved
    return mod


def _load_s175f() -> Any:
    return _load_mod("s175f_qwen_finale", S175F_SCRIPT_PATH, fake_argv=["--torch-selftest"])


def _load_s182c() -> Any:
    return _load_mod("s182c_siliqwen_revfunctor", S182C_SCRIPT_PATH)


def _load_s182f() -> Any:
    return _load_mod("s182f_siliqwen_v1", S182F_SCRIPT_PATH)


def _load_s74() -> Any:
    return _load_mod("export_siliquant_hf", S74_EXPORT_PATH)


def compute_model_gauge_scales(mod_map: dict[str, Any], lora_names: Sequence[str]) -> dict[str, float]:
    """Compute exact per-matrix G1..G4 lattice-step multiplier g_n from live A_16 scales_fp16_bits."""
    import torch

    out: dict[str, float] = {}
    for n in lora_names:
        sc = mod_map[n].scales_fp16_bits.view(torch.float16).float()
        out[n] = compute_gauge_lora_multiplier_py(float(sc.mean().item()))
    return out


def _apply_lora_inline_scaled(
    x: Any,
    out: Any,
    lname: str,
    a0_t: Any,
    b0_t: Any,
    alpha_scale: float,
    mode: int,
    hook_state: dict[str, Any],
) -> None:
    import torch

    if mode == 4:
        p_cur = hook_state["P"]
        b_cur = hook_state["B"]
        t_cur = int(out.shape[1])
        xr = x.reshape(p_cur, 2 * b_cur * t_cur, -1)
        ea_p = hook_state["ea_p"][lname]
        eb_p = hook_state["eb_p"][lname]
        ze = torch.bmm(xr, ea_p)
        t1 = torch.bmm(xr @ a0_t, eb_p) + ze @ b0_t
        t1.view(p_cur, 2, b_cur * t_cur, -1)[:, 1].neg_()
        t1.add_(torch.bmm(ze, eb_p))
        out.add_(t1.view_as(out), alpha=float(alpha_scale))
    elif mode == 2:
        delta = (x @ hook_state["a_cat_t"][lname]) @ hook_state["b_cat_t"][lname]
        out.add_(delta, alpha=float(alpha_scale))


def _create_push_tree_evaluator(
    model: Any,
    fpack_cd: dict[str, Any],
    fpack_gsm: dict[str, Any],
    pcache_cd: dict[str, Any],
    pcache_gsm_gt: dict[str, Any],
    pcache_gsm_roll: dict[str, Any],
    wt2_cache: dict[str, Any],
    lora_scales: dict[str, float],
    base_gsm_tr: float,
    device: Any,
) -> Any:
    """Create S182g tree evaluator applying exact gauge-covariant alpha_n and mixed_push_fitness_py."""
    import torch
    import torch.nn.functional as F
    from transformers.models.qwen2.modeling_qwen2 import apply_rotary_pos_emb

    s175f = _load_s175f()
    s182c = _load_s182c()
    s182f = _load_s182f()

    class _S182gTreeEvaluator(s182c._TreeMixedEvaluator):
        def __init__(self) -> None:
            super().__init__(model, fpack_cd, fpack_gsm, pcache_cd, pcache_gsm_gt, pcache_gsm_roll, device)
            self.wt2_fast = wt2_cache["fast"]
            self.lora_scales = dict(lora_scales)
            self.base_gsm_tr = float(base_gsm_tr)
            self.last_components: list[dict[str, float]] = []

        def _inline_layer(
            self,
            li: int,
            ly: Any,
            h: Any,
            mask: Any,
            cos: Any,
            sin: Any,
            cache: Any,
            mode: int,
            hook_state: dict[str, Any],
        ) -> Any:
            cfg = self._es_cfg[li] if self._es_cfg is not None else None
            has_inv = cfg is not None and cfg["has_in_nv"]
            hn = s182c._apply_norm_inline(h, ly.input_layernorm, cfg["in_nv"] if cfg else "", has_inv, mode, hook_state)
            sa = ly.self_attn
            bsz, qlen, _ = hn.shape
            q = F.linear(hn, sa.q_proj._cached_weight, sa.q_proj.bias)
            k = F.linear(hn, sa.k_proj._cached_weight, sa.k_proj.bias)
            v = F.linear(hn, sa.v_proj._cached_weight, sa.v_proj.bias)
            if mode != 0 and cfg is not None:
                if cfg["has_ql"]:
                    _apply_lora_inline_scaled(
                        hn, q, cfg["qn"], cfg["q_a0t"], cfg["q_b0t"], self.lora_scales[cfg["qn"]], mode, hook_state
                    )
                if cfg["has_qbv"]:
                    s182c._apply_bias_valve_inline(q, cfg["qbv"], mode, hook_state)
                if cfg["has_kbv"]:
                    s182c._apply_bias_valve_inline(k, cfg["kbv"], mode, hook_state)
                if cfg["has_vbv"]:
                    s182c._apply_bias_valve_inline(v, cfg["vbv"], mode, hook_state)
            q = q.view(bsz, qlen, self.n_q_heads, self.head_dim).transpose(1, 2)
            k = k.view(bsz, qlen, self.n_kv_heads, self.head_dim).transpose(1, 2)
            v = v.view(bsz, qlen, self.n_kv_heads, self.head_dim).transpose(1, 2)
            q, k = apply_rotary_pos_emb(q, k, cos, sin)
            k_full, v_full = cache.update(k, v, li)
            ao = F.scaled_dot_product_attention(q, k_full, v_full, attn_mask=mask, enable_gqa=True)
            ao = ao.transpose(1, 2).contiguous().view(bsz, qlen, -1)
            o_out = F.linear(ao, sa.o_proj._cached_weight, sa.o_proj.bias)
            if mode != 0 and cfg is not None and cfg["has_ol"]:
                _apply_lora_inline_scaled(
                    ao, o_out, cfg["on"], cfg["o_a0t"], cfg["o_b0t"], self.lora_scales[cfg["on"]], mode, hook_state
                )
            h = h + o_out

            has_pnv = cfg is not None and cfg["has_post_nv"]
            hn2 = s182c._apply_norm_inline(
                h, ly.post_attention_layernorm, cfg["post_nv"] if cfg else "", has_pnv, mode, hook_state
            )
            mp = ly.mlp
            m_mid = F.silu(F.linear(hn2, mp.gate_proj._cached_weight, mp.gate_proj.bias)) * F.linear(
                hn2, mp.up_proj._cached_weight, mp.up_proj.bias
            )
            d_out = F.linear(m_mid, mp.down_proj._cached_weight, mp.down_proj.bias)
            if mode != 0 and cfg is not None and cfg["has_dl"]:
                _apply_lora_inline_scaled(
                    m_mid, d_out, cfg["dn"], cfg["d_a0t"], cfg["d_b0t"], self.lora_scales[cfg["dn"]], mode, hook_state
                )
            return h + d_out

        def _run_c(self, c_outer: int, hook_state: dict[str, Any]) -> list[tuple[float, float, float]]:
            captured: list[dict[str, float]] = []
            wt2_kls = s182f._eval_wt2_val_kl_batch(self, self.wt2_fast, hook_state, c_outer=c_outer)
            orig_fn = s175f.mixed_maxrl_fitness_py

            def _push_obj(cg: float, cv: float, ck: float, gg: float, gv: float, gk: float) -> float:
                ci = len(captured)
                wk = wt2_kls[ci] if ci < len(wt2_kls) else 0.0
                captured.append({"cg": cg, "cv": cv, "ck": ck, "gg": gg, "gv": gv, "gk": gk, "wt2_kl": wk})
                return mixed_push_fitness_py(cg, cv, ck, gg, gv, gk, wk, base_gsm=self.base_gsm_tr)

            s175f.mixed_maxrl_fitness_py = _push_obj
            try:
                out = super()._run_c(c_outer, hook_state)
            finally:
                s175f.mixed_maxrl_fitness_py = orig_fn
            self.last_components = captured
            return out

    return _S182gTreeEvaluator()


def _create_scaled_piwl_state(
    mod_map: dict[str, Any],
    lora_names: Sequence[str],
    lora_scales: dict[str, float],
    tools_dev: dict[str, Any],
    device: Any,
) -> Any:
    """Instantiate FT_PIWL discrete state using exact per-matrix gauge-covariant lora_scales[n]."""
    import torch

    s175f = _load_s175f()
    s182c = _load_s182c()

    class _S182gPiwlState(s182c.S182cPiwlState):
        def __init__(self) -> None:
            super().__init__(mod_map, lora_names, tools_dev, device, ef_init={})
            self.lora_scales = dict(lora_scales)

        def commit(
            self,
            names: Sequence[str],
            a0: dict[str, Any],
            b0: dict[str, Any],
            da: dict[str, Any],
            db: dict[str, Any],
        ) -> dict[str, Any]:
            h4 = self.tools["h4"]
            acc_dw2 = torch.zeros((), device=self.device, dtype=torch.float64)
            move2 = torch.zeros((), device=self.device, dtype=torch.float64)
            ef2 = torch.zeros((), device=self.device, dtype=torch.float64)
            flips = torch.zeros((), device=self.device, dtype=torch.int64)
            syn_bad = torch.zeros((), device=self.device, dtype=torch.int64)
            tot = 0
            name_list = list(names)
            with torch.no_grad():
                if self.is_cuda and self._s_h2d is not None and self._s_d2h is not None and len(name_list) > 0:
                    s_h2d = self._s_h2d
                    s_d2h = self._s_d2h
                    cur_stream = torch.cuda.current_stream(self.device)
                    pref: dict[int, tuple[Any, Any, Any]] = {}
                    d2h_inflight: list[tuple[Any, Any, Any]] = []

                    def _prefetch(idx_p: int) -> None:
                        nm = name_list[idx_p]
                        ev_h = torch.cuda.Event()
                        with torch.cuda.stream(s_h2d):
                            yd = self.y_cur_cpu[nm].to(device=self.device, non_blocking=True)
                            efd = self.ef_cpu[nm].to(device=self.device, non_blocking=True)
                            ev_h.record(s_h2d)
                        pref[idx_p] = (yd, efd, ev_h)

                    _prefetch(0)
                    for idx_n, n in enumerate(name_list):
                        if idx_n + 1 < len(name_list):
                            _prefetch(idx_n + 1)
                        yd16, ef_dev, ev_h = pref.pop(idx_n)
                        cur_stream.wait_event(ev_h)
                        y_dev = yd16.to(torch.int32)
                        del yd16
                        meta = self.meta[n]
                        dw = float(self.lora_scales[n]) * (db[n] @ (a0[n] + da[n]) + b0[n] @ da[n])
                        w_cur = s175f.y_to_w(y_dev, meta, h4)
                        target = w_cur + dw + ef_dev
                        x_rows = s175f.w_to_x(target, meta, h4).reshape(-1, 16)
                        y_rows = y_dev.reshape(-1, 16)
                        idx = ((x_rows - y_rows.float()).abs().amax(dim=1) >= 0.499).nonzero(as_tuple=True)[0]
                        y_new16 = None
                        if int(idx.numel()) > 0:
                            y_sub = s175f.a16_nearest_torch(x_rows[idx], self.tools)
                            bits = (y_sub & 1).to(torch.int32)
                            p0 = bits.sum(dim=1) & 1
                            s0 = bits[:, 1::2].sum(dim=1) & 1
                            s1 = (bits[:, 2::4].sum(dim=1) + bits[:, 3::4].sum(dim=1)) & 1
                            s2 = (bits[:, 4:8].sum(dim=1) + bits[:, 12:16].sum(dim=1)) & 1
                            s3 = bits[:, 8:16].sum(dim=1) & 1
                            syn_bad.add_(((p0 | s0 | s1 | s2 | s3) != 0).sum())
                            y_new_rows = y_rows.clone()
                            y_new_rows[idx] = y_sub
                            y_new32 = y_new_rows.reshape(meta["m"], meta["k"])
                            w_new = s175f.y_to_w(y_new32, meta, h4)
                            ef_new = target - w_new
                            mv = w_new - w_cur
                            move2.add_((mv * mv).sum(dtype=torch.float64))
                            flips.add_((y_new32 != y_dev).sum())
                            y_new16 = y_new32.to(torch.int16)
                            mod = self.mod_map[n]
                            mod._cached_weight = w_new.to(torch.bfloat16)
                            mod._cached_key = (self.device, torch.bfloat16)
                        else:
                            ef_new = dw + ef_dev
                        acc_dw2.add_((dw * dw).sum(dtype=torch.float64))
                        ef2.add_((ef_new * ef_new).sum(dtype=torch.float64))
                        tot += int(y_dev.numel())
                        ev_c = torch.cuda.Event()
                        ev_c.record(cur_stream)
                        with torch.cuda.stream(s_d2h):
                            s_d2h.wait_event(ev_c)
                            if y_new16 is not None:
                                self.y_cur_cpu[n].copy_(y_new16, non_blocking=True)
                            self.ef_cpu[n].copy_(ef_new, non_blocking=True)
                            ev_d = torch.cuda.Event()
                            ev_d.record(s_d2h)
                            d2h_inflight.append((ev_d, y_new16, ef_new))
                        if len(d2h_inflight) > 2:
                            old_ev, _, _ = d2h_inflight.pop(0)
                            old_ev.synchronize()
                        del dw, y_dev, w_cur, ef_dev, target, x_rows, y_rows, idx
                    s_d2h.synchronize()
                    d2h_inflight.clear()
                else:
                    for n in name_list:
                        meta = self.meta[n]
                        dw = float(self.lora_scales[n]) * (db[n] @ (a0[n] + da[n]) + b0[n] @ da[n])
                        y_cpu = self.y_cur_cpu[n]
                        ef_cpu = self.ef_cpu[n]
                        y_dev = y_cpu.to(device=self.device, dtype=torch.int32)
                        ef_dev = ef_cpu.to(device=self.device, dtype=torch.float32)
                        w_cur = s175f.y_to_w(y_dev, meta, h4)
                        target = w_cur + dw + ef_dev
                        x_rows = s175f.w_to_x(target, meta, h4).reshape(-1, 16)
                        y_rows = y_dev.reshape(-1, 16)
                        idx = ((x_rows - y_rows.float()).abs().amax(dim=1) >= 0.499).nonzero(as_tuple=True)[0]
                        if int(idx.numel()) > 0:
                            y_sub = s175f.a16_nearest_torch(x_rows[idx], self.tools)
                            bits = (y_sub & 1).to(torch.int32)
                            p0 = bits.sum(dim=1) & 1
                            s0 = bits[:, 1::2].sum(dim=1) & 1
                            s1 = (bits[:, 2::4].sum(dim=1) + bits[:, 3::4].sum(dim=1)) & 1
                            s2 = (bits[:, 4:8].sum(dim=1) + bits[:, 12:16].sum(dim=1)) & 1
                            s3 = bits[:, 8:16].sum(dim=1) & 1
                            syn_bad.add_(((p0 | s0 | s1 | s2 | s3) != 0).sum())
                            y_new_rows = y_rows.clone()
                            y_new_rows[idx] = y_sub
                            y_new32 = y_new_rows.reshape(meta["m"], meta["k"])
                            w_new = s175f.y_to_w(y_new32, meta, h4)
                            ef_new = target - w_new
                            mv = w_new - w_cur
                            move2.add_((mv * mv).sum(dtype=torch.float64))
                            flips.add_((y_new32 != y_dev).sum())
                            y_cpu.copy_(y_new32.to(torch.int16))
                            mod = self.mod_map[n]
                            mod._cached_weight = w_new.to(torch.bfloat16)
                            mod._cached_key = (self.device, torch.bfloat16)
                        else:
                            ef_new = dw + ef_dev
                        ef_cpu.copy_(ef_new)
                        acc_dw2.add_((dw * dw).sum(dtype=torch.float64))
                        ef2.add_((ef_new * ef_new).sum(dtype=torch.float64))
                        tot += int(y_dev.numel())
                        del dw, y_dev, w_cur, ef_dev, target, x_rows, y_rows, idx, ef_new
            if self.is_cuda:
                torch.cuda.synchronize(self.device)
            syn = int(syn_bad.item())
            _require(syn == 0, "PIWL_SYNDROME", f"{syn} committed blocks violate SECDED")
            return {
                "accepted_dw_fro": math.sqrt(float(acc_dw2.item())),
                "snapped_move_fro": math.sqrt(float(move2.item())),
                "ef_residual_fro": math.sqrt(float(ef2.item())),
                "step_int_flip_frac": int(flips.item()) / float(max(tot, 1)),
                "committed_syndrome_errors": syn,
            }

    return _S182gPiwlState()


def run_s182g_seed(
    *,
    model: Any,
    tokenizer: Any,
    suite: dict[str, Any],
    mod_map: dict[str, Any],
    lora_names: Sequence[str],
    lora_scales: dict[str, float],
    shapes_map: dict[str, tuple[int, int]],
    seed: int,
    n_updates: int,
    wt2_cache: dict[str, Any],
    cal_eval_fn: Callable[[], dict[str, float]],
    b0_cal_refs: dict[str, float],
    v1_static: dict[str, Any],
    tools_dev: dict[str, Any],
    device: Any,
    tree_eval: Any,
    base_gsm_tr: float,
    on_traj_flush: Callable[[int, dict[str, Any]], None] | None = None,
) -> tuple[dict[str, Any], dict[str, Any], Callable[[], None]]:
    """Run one 48-step gauge-covariant hoisted convergence push seed atop V1_SuperBase_F1b."""
    import gc
    import torch

    s175f = _load_s175f()
    s182c = _load_s182c()
    s182f = _load_s182f()
    bf16 = torch.bfloat16
    active_idx = list(range(len(lora_names)))
    a0_map, b0_map = s175f._init_lora_bases_with_needles(
        lora_names, active_idx, shapes_map, seed=seed, rank=LORA_RANK, device=device, needle_svd={}
    )
    piwl = _create_scaled_piwl_state(mod_map, lora_names, lora_scales, tools_dev, device)
    valve_state = s182c.ValveState(model, TRAIN_LAYERS, device)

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
    best_cd_cal = float(b0_cal_refs["cd_cal_nll"])
    base_gsm_cal = float(b0_cal_refs["gsm_cal_nll"])
    best_cal_score = cal_selection_score(best_cd_cal, base_gsm_cal, base_gsm_cal, 0.0, 0.0)
    best_wt2kl = 0.0
    best_wt2drift = 0.0
    best_snap = {"piwl": piwl.snapshot_cpu(), "valves": valve_state.snapshot_cpu()}
    best_step = 0
    eta_mult = 1.0
    clamp_trace: list[dict[str, Any]] = [
        ood_clamp_decision(
            step=0,
            cd_cal=best_cd_cal,
            gsm_cal=base_gsm_cal,
            wt2val_kl=0.0,
            wt2val_drift=0.0,
            best_cd_cal=best_cd_cal,
            best_cal_score=best_cal_score,
            base_gsm_cal=base_gsm_cal,
        )
    ]
    step_trajectories: dict[str, dict[str, Any]] = {
        "0": {
            "step": 0,
            "countdown_test_gt_nll": float(v1_static["countdown_test_gt_nll"]),
            "countdown_test_pass1": float(v1_static["countdown_test_pass1"]),
            "ood_gsm8k_gold_nll": float(v1_static["ood_gsm8k_gold_nll"]),
            "ood_gsm8k_direct_pass1": float(v1_static["ood_gsm8k_direct_pass1"]),
            "wt2_test_nll": float(v1_static["wt2_test_nll"]),
            "wt2_test_ppl": float(v1_static["wt2_test_ppl"]),
            "cd_cal_nll": best_cd_cal,
            "gsm_cal_nll": base_gsm_cal,
            "wt2val_kl": 0.0,
            "wt2val_drift": 0.0,
            "best_step_so_far": 0,
        }
    }
    step_eval_cache: dict[int, dict[str, Any]] = {0: dict(v1_static)}
    commit_log: list[dict[str, Any]] = []

    torch.cuda.synchronize(device)
    t_s = time.perf_counter()
    try:
        cur_fit, _, cur_pkl = tree_eval.eval_single(hook_state)
        for it in range(n_updates):
            eta_step = eta_schedule(it + 1, n_updates, ETA_MAX, ETA_MIN) * eta_mult
            eta_v_step = eta_schedule(it + 1, n_updates, ETA_VALVE_MAX, ETA_VALVE_MIN) * eta_mult
            iter_seed = rng.randint(1, (1 << 27) - 1)
            ea_map, eb_map = s175f.generate_plastic_phid_lora_es_noise(
                lora_names, active_idx, shapes_map, iter_seed=iter_seed, n_pairs=N_PAIRS, rank=LORA_RANK, device=device
            )
            ea_sig_t = {n: (ea_map[n].transpose(1, 2) * SIGMA_EVAL).contiguous().to(bf16) for n in lora_names}
            eb_sig_t = {n: (eb_map[n].transpose(1, 2) * SIGMA_EVAL).contiguous().to(bf16) for n in lora_names}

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
            if rms_d > 1e-12:
                w_vec = torch.tensor([d / (rms_d + 1e-8) for d in diffs], device=device, dtype=torch.float32)
                w_lora = w_vec.view(N_PAIRS, 1, 1) * (eta_step * inv_sq_p)
                dir_a = {n: (ea_map[n] * w_lora).sum(dim=0) for n in lora_names}
                dir_b = {n: (eb_map[n] * w_lora).sum(dim=0) for n in lora_names}
                w_v = w_vec.view(N_PAIRS, 1) * (eta_v_step * inv_sq_p)
                dir_v = {vn: (ev_map[vn] * w_v).sum(dim=0) for vn in valve_state.names}

                hook_state["mode"] = 2
                accepted_now = False
                for mult_try in (1.0, 0.5, 0.25):
                    cand_da = {n: dir_a[n] * mult_try for n in lora_names}
                    cand_db = {n: dir_b[n] * mult_try for n in lora_names}
                    hook_state["a_cat_t"], hook_state["b_cat_t"] = s175f._build_fused_ab_bf16(
                        lora_names, a0_map, b0_map, cand_da, cand_db
                    )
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
            if step_num % 4 == 0:
                cal_m = cal_eval_fn()
                wt2kl_now = s182f._eval_wt2_val_kl_batch(tree_eval, wt2_cache["full"], hook_state, c_outer=1)[0]
                dec = ood_clamp_decision(
                    step=step_num,
                    cd_cal=float(cal_m["cd_cal_nll"]),
                    gsm_cal=float(cal_m["gsm_cal_nll"]),
                    wt2val_kl=wt2kl_now,
                    wt2val_drift=float(cal_m["wt2val_drift"]),
                    best_cd_cal=best_cd_cal,
                    best_cal_score=best_cal_score,
                    base_gsm_cal=base_gsm_cal,
                )
                clamp_trace.append({"wt2val_kl": wt2kl_now, **cal_m, **dec})
                if dec["admissible"] and dec["action"] == "SAVE_BEST":
                    best_cal_score = float(dec["cal_score"])
                    best_cd_cal = min(best_cd_cal, float(cal_m["cd_cal_nll"]))
                    best_wt2kl = float(wt2kl_now)
                    best_wt2drift = float(cal_m["wt2val_drift"])
                    del best_snap
                    best_snap = {"piwl": piwl.snapshot_cpu(), "valves": valve_state.snapshot_cpu()}
                    best_step = step_num
                elif dec["should_rollback"]:
                    piwl.load_snapshot_cpu(best_snap["piwl"])
                    valve_state.load_snapshot_cpu(best_snap["valves"])
                    cur_fit, _, cur_pkl = tree_eval.eval_single(hook_state)
                    eta_mult = max(0.25, eta_mult * 0.5)

                if step_num in (16, 32, 48):
                    ev_step = s182c._eval_heldout_all(model, tokenizer, suite)
                    if not dec["should_rollback"]:
                        step_eval_cache[step_num] = ev_step
                    traj_row = {
                        "step": step_num,
                        "countdown_test_gt_nll": float(ev_step["countdown_test_gt_nll"]),
                        "countdown_test_pass1": float(ev_step["countdown_test_pass1"]),
                        "ood_gsm8k_gold_nll": float(ev_step["ood_gsm8k_gold_nll"]),
                        "ood_gsm8k_direct_pass1": float(ev_step["ood_gsm8k_direct_pass1"]),
                        "wt2_test_nll": float(ev_step["wt2_test_nll"]),
                        "wt2_test_ppl": float(ev_step["wt2_test_ppl"]),
                        "eval_wall_s": float(ev_step["eval_wall_s"]),
                        "cd_cal_nll": float(cal_m["cd_cal_nll"]),
                        "gsm_cal_nll": float(cal_m["gsm_cal_nll"]),
                        "wt2val_kl": float(wt2kl_now),
                        "wt2val_drift": float(cal_m["wt2val_drift"]),
                        "rolled_back_at_step": bool(dec["should_rollback"]),
                        "best_step_so_far": best_step,
                    }
                    step_trajectories[str(step_num)] = traj_row
                    if on_traj_flush is not None:
                        on_traj_flush(step_num, traj_row)
                    gc.collect()

        piwl.load_snapshot_cpu(best_snap["piwl"])
        valve_state.load_snapshot_cpu(best_snap["valves"])
        final_cal = cal_eval_fn()
        final_flip_frac = piwl.flip_frac()
        if best_step in step_eval_cache:
            final_eval = step_eval_cache[best_step]
        else:
            final_eval = s182c._eval_heldout_all(model, tokenizer, suite)
        best_snap_light = {
            "piwl": {"y": best_snap["piwl"]["y"]},
            "valves": {"v": best_snap["valves"]["v"]},
        }
        del best_snap
    finally:
        hook_state["mode"] = 0
        tree_eval.clear_es_params()
        hook_state.clear()

    def _restore_base_fn() -> None:
        piwl.restore()
        valve_state.restore()
        valve_state.v0_cpu.clear()
        valve_state.ef.clear()
        piwl.y0_cpu.clear()
        piwl.y_cur_cpu.clear()
        piwl.ef_cpu.clear()

    torch.cuda.synchronize(device)
    train_wall_s = time.perf_counter() - t_s
    seed_meta = {
        "arm": ARM_PUSH_NAME,
        "seed": int(seed),
        "best_step": best_step,
        "cal_selection_score": cal_selection_score(
            float(final_cal["cd_cal_nll"]),
            float(final_cal["gsm_cal_nll"]),
            base_gsm_cal,
            best_wt2kl,
            best_wt2drift,
        ),
        "countdown_cal_gt_nll": float(final_cal["cd_cal_nll"]),
        "gsm_cal_gold_nll": float(final_cal["gsm_cal_nll"]),
        "wt2val_kl_vs_base": best_wt2kl,
        "wt2val_drift_vs_base": best_wt2drift,
        "accepted_steps": accepted,
        "rejected_steps": rejected,
        "final_flip_frac": final_flip_frac,
        "final_prompt_kl": cur_pkl,
        "train_wall_s": train_wall_s,
        "step_trajectories": step_trajectories,
        "clamp_trace": clamp_trace,
        "commit_log": commit_log,
        **{k: v for k, v in final_eval.items() if k != "items"},
        "items": final_eval["items"],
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
    verify_cpu_syndromes: bool = False,
) -> dict[str, Any]:
    """Export winning +0 B sidecar SiliQwen 1.0 checkpoint with L0/L27 MXFP8 & tied lm_head omitted."""
    import torch
    from safetensors.torch import save_file

    s182f = _load_s182f()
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
        txt = src.read_text(encoding="utf-8").replace("\r\n", "\n")
        (release_dir / rel).write_text(txt, encoding="utf-8")

    (release_dir / "modeling_siliquant.py").write_text(
        s182f.build_mxfp8_modeling_source((sil_dir / "modeling_siliquant.py").read_text(encoding="utf-8")),
        encoding="utf-8",
    )
    (release_dir / "siliquant_dequant.py").write_text(
        s182f.build_mxfp8_dequant_source((sil_dir / "siliquant_dequant.py").read_text(encoding="utf-8")),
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
        col_f32 = (
            state_dict[f"{lname}.colscale_fp32_bits"].view(torch.float32)
            if f"{lname}.colscale_fp32_bits" in state_dict
            else None
        )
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
            "quant_format": "a16",
            "max_abs_roundtrip_diff": 0.0,
            "n_overflow": int(pack_meta["n_overflow"]),
            "rotation": str(meta_cfg["rotation"]),
            "syndrome_errors": 0,
        }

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
        f"- **Post-Training:** `48`-update gauge-covariant hoisted `L0..9` (`{winner_recipe}`), `+0 B` sidecar, `0` SECDED syndromes, `tie_word_embeddings=true` (tied `lm_head` deduped)",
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
        "release_dir_rel": "$HOME/hf-releases/staging-siliqwen-1.0-final",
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
    cmp_v1 = verdict["vs_s182f_v1_comparison"]
    lines = [
        f"# Track S182g (`{QUEUE_ID}`) - {FLAGSHIP_NAME} Final 48-Step Hoisted Convergence Push",
        "",
        f"- **Verdict:** `{verdict['overall_stage1_verdict']}` (`{SCHEMA_VERDICT}`)",
        f"- **Selected Flagship:** `{kg['KG-P3']['winner_arm']}` seed `{kg['KG-P3']['selected_seed']}` (`best_step={kg['KG-P3']['selected_best_step']}`)",
        f"- **Target Repos:** `{TARGET_HF_REPO}` / `{TARGET_GITHUB_REPO}` (staged locally at `$HOME/hf-releases/staging-siliqwen-1.0-final/`, `upload_authorized=false`)",
        f"- **Staged Model Bytes:** `{kg['KG-P1']['staged_model_safetensors_bytes']:,} B` (`tied lm_head` omitted, `effective_bpw={kg['KG-P1']['staged_effective_bpw']:.4f}`)",
        "",
        "## Matched Cross-Artifact Comparison",
        "",
        "| Artifact | CD GT NLL | CD Pass@1 | GSM8K Gold NLL | GSM8K Pass@1 | WT2 NLL | WT2 PPL |",
        "|---|---:|---:|---:|---:|---:|---:|",
    ]
    for label, m in [
        ("`V0_Shipped_45bpw`", sa["V0_Shipped_45bpw"]),
        ("`V1_SuperBase_F1b`", sa["V1_SuperBase_F1b"]),
        ("`S182f_staging_v1` (`1753`, `16` steps)", cmp_v1["s182f_staging_v1"]),
        (
            f"`S182g_final` (`{kg['KG-P3']['selected_seed']}`, step `{kg['KG-P3']['selected_best_step']}`)",
            cmp_v1["s182g_staging_final"],
        ),
    ]:
        lines.append(
            f"| {label} | {m['countdown_test_gt_nll']:.5f} | {m['countdown_test_pass1']:.4f} | "
            f"{m['ood_gsm8k_gold_nll']:.5f} | {m['ood_gsm8k_direct_pass1']:.4f} | "
            f"{m['wt2_test_nll']:.5f} | {m['wt2_test_ppl']:.4f} |"
        )
    lines.extend(
        [
            "",
            "## Step `0 / 16 / 32 / 48` Held-Out Trajectories (`2` Seeds: `1753, 1751`)",
            "",
            "| Seed | Step | CD GT NLL | CD Pass@1 | GSM8K NLL | GSM8K Pass@1 | WT2 NLL | WT2 PPL |",
            "|---:|---:|---:|---:|---:|---:|---:|---:|",
        ]
    )
    for r in verdict["push_seed_results"]:
        for sk in ("0", "16", "32", "48"):
            tr = r["step_trajectories"][sk]
            lines.append(
                f"| `{r['seed']}` | `{sk}` | {tr['countdown_test_gt_nll']:.5f} | {tr['countdown_test_pass1']:.4f} | "
                f"{tr['ood_gsm8k_gold_nll']:.5f} | {tr['ood_gsm8k_direct_pass1']:.4f} | "
                f"{tr['wt2_test_nll']:.5f} | {tr['wt2_test_ppl']:.4f} |"
            )
    lines.extend(
        [
            "",
            f"- **Peak VRAM:** `{kg['KG-P3']['peak_vram_mib']:.1f} MiB` (`< 6144.0 MiB`) | **GPU Wall:** `{kg['KG-P3']['gpu_wall_s']:.1f} s` (`<= 600.0 s`) | **Reload diff:** `{kg['KG-P3']['reload_max_abs_diff']}` | **Post torch alloc:** `{kg['KG-P3']['post_torch_allocated_mib']:.1f} MiB`",
            "",
        ]
    )
    return "\n".join(lines)


def run_torch_selftest() -> dict[str, Any]:
    """Host-guarded Invariant 9(c) PyTorch selftest: save/reload, rotary fp32, BF16 prod hoist parity, 1-chunk base NLL+decode."""
    _enforce_heavy_resource_preflight(require_gpu_idle=True)
    anc = verify_prereg_and_anchors()
    import copy
    import gc
    import tempfile
    import torch
    from safetensors.torch import load_file, save_file
    from transformers import AutoModelForCausalLM, AutoTokenizer

    s74 = _load_s74()
    s175f = _load_s175f()
    s182f = _load_s182f()
    ext = resolve_external_files()
    tools_pkg, tmp_rt = s182f._load_mxfp8_runtime_module(ext["siliquant_dir"])
    device = torch.device("cuda:0" if torch.cuda.is_available() else "cpu")
    try:
        ms_mod, sdq_mod = tools_pkg["ms"], tools_pkg["sdq"]
        gen = torch.Generator(device="cpu").manual_seed(182793)

        # 1. 1-shard save/reload parity + MXFP8 dtype immunity
        w_mx = torch.randn((32, 128), generator=gen, dtype=torch.float32) * 0.08
        mx_bufs, _, st = s182f._quantize_pack_mxfp8_torch(w_mx)
        mx_lin = ms_mod.SiliquantMXFP8Linear(128, 32, group_size=32, has_bias=False, cache_dequantized=True)
        mx_lin.load_state_dict(mx_bufs, strict=True)
        ref_mx = mx_lin.dequantize(dtype=torch.float32)
        for dt in (torch.bfloat16, torch.float16, torch.float32):
            probe = copy.deepcopy(mx_lin).to(dtype=dt)
            _require(float((probe.dequantize(dtype=torch.float32) - ref_mx).abs().max().item()) == 0.0, "MX_DT", str(dt))
        with tempfile.TemporaryDirectory() as td:
            shard_p = Path(td) / "shard.safetensors"
            save_file(mx_bufs, str(shard_p))
            reloaded = load_file(str(shard_p), device="cpu")
            for k, v in mx_bufs.items():
                _require(torch.equal(v, reloaded[k]), "SHARD_RELOAD", k)

        # 2. Exact scaled LoRA mode=4/mode=2/PIWL parity check
        scores = torch.exp(torch.randn(256, generator=gen, dtype=torch.float32))
        perm = s74.make_quad_lpt_perm(scores, group_size=128, block_w=4, load_power=1.0)
        cs = (scores / scores.mean().clamp_min(1e-30)).clamp_min(1e-8).pow(0.25).to(torch.float32)
        w2 = torch.randn((128, 256), generator=gen, dtype=torch.float32) * 0.45
        y2, sc2, wq2, syn2 = s74.quantize_a16_matrix(w2, group_size=128, bpw_key="4.5", rotation="block_h4", colscale=cs, perm_in=perm)
        _require(int(syn2) == 0, "TORCH_A16_SYN", str(syn2))
        cs_store = cs.index_select(0, perm.long()).contiguous()
        p_bufs, p_meta = ms_mod.pack_a16_tensor(y2.to(torch.int32), sc2, group_size=128, rotation="block_h4", colscale_f32=cs_store, perm_in=perm, k_bits=4)
        g_mult = compute_gauge_lora_multiplier_py(float(sc2.float().mean().item()))
        _require(g_mult > 2.0, "GAUGE_MULT_TEST", f"g_mult={g_mult}")
        wq2_rt, rt_syn = sdq_mod.dequantize_a16_weight(
            p_bufs["qquot"], p_bufs["qham11"], p_bufs["scales_fp16_bits"],
            out_features=128, in_features=256, group_size=128, rotation="block_h4", k_bits=4,
            qov_rowptr=p_bufs.get("qov_rowptr"), qov_col=p_bufs.get("qov_col"), qov_val=p_bufs.get("qov_val"),
            colscale_fp32_bits=p_bufs.get("colscale_fp32_bits"), perm_in=p_bufs.get("perm_in"),
            verify_syndrome=True, target_dtype=torch.float32,
        )
        _require(int(rt_syn) == 0 and float((wq2_rt - wq2).abs().max().item()) == 0.0, "RT_PARITY", "mismatch")

        # 3. Unquantized dense base-model: rotary fp32 invariance + production BF16 hoist parity + 1-chunk WT2 NLL + greedy decode
        tokenizer = AutoTokenizer.from_pretrained(str(ext["dense_dir"]), local_files_only=True, use_fast=True)
        if tokenizer.pad_token_id is None:
            tokenizer.pad_token = tokenizer.eos_token
        tok_bos = validate_tokenizer_bos_policy(tokenizer)
        dense_mdl = AutoModelForCausalLM.from_pretrained(str(ext["dense_dir"]), local_files_only=True, dtype=torch.bfloat16).to(device).eval()
        _require(dense_mdl.model.rotary_emb.inv_freq.dtype == torch.float32, "ROPE_DTYPE", str(dense_mdl.model.rotary_emb.inv_freq.dtype))
        _require(dense_mdl.model.layers[0].input_layernorm.weight.dtype == torch.bfloat16, "NORM_DTYPE", "expected bf16")

        # Production-dtype BF16 hoist parity at B=4 across L0..9 prefix / L10..27 suffix
        probe_ids = tokenizer(["Count to 5: 1 2", "The capital of France is", "2 + 3 =", "Hello world"], return_tensors="pt", padding=True).to(device)
        with torch.inference_mode():
            hs_full = dense_mdl.model(input_ids=probe_ids["input_ids"], attention_mask=probe_ids["attention_mask"], use_cache=False).last_hidden_state
            pc_test = s175f._prepare_qwen2_prefix_cache(dense_mdl, probe_ids["input_ids"], probe_ids["attention_mask"], FROZEN_PREFIX_LAYERS)
            hs_hoist = s175f._forward_qwen2_suffix(dense_mdl, pc_test, pair_batched=False)
            hoist_diff = float((hs_full - hs_hoist).abs().max().item())
        _require(hoist_diff <= KG_HOIST_DIFF_MAX, "PROD_HOIST_PARITY", f"hoist_diff={hoist_diff}")

        # 1-chunk WT2 test NLL + greedy decode sanity anchor
        wt2_1 = s175f.load_wikitext2_chunks(tokenizer, device, ext["wikitext2_raw_test_parquet"], 1, s175f.WT2_CHUNK_SEED)
        wt2_1_nll, wt2_1_ppl, _ = s175f.eval_wikitext2_nll_chunks(dense_mdl, wt2_1)
        _require(1.5 <= wt2_1_nll <= 4.0, "BASE_WT2_SANITY", f"1-chunk WT2 NLL={wt2_1_nll}")
        g_in = tokenizer("Question: If 3 + 4 = 7, what is 7 * 2? Final answer:", return_tensors="pt").to(device)
        with torch.inference_mode():
            g_out = dense_mdl.generate(**g_in, max_new_tokens=8, do_sample=False)
        g_txt = tokenizer.decode(g_out[0, int(g_in["input_ids"].shape[1]):], skip_special_tokens=True).strip()
        _require(len(g_txt) > 0, "BASE_DECODE_EMPTY", "empty greedy decode")

        del dense_mdl, probe_ids, hs_full, pc_test, hs_hoist, wt2_1, g_in, g_out
        gc.collect()
        if torch.cuda.is_available():
            torch.cuda.synchronize(device)
            torch.cuda.empty_cache()
        post_alloc = float(torch.cuda.memory_allocated(device)) / (1024.0 * 1024.0) if torch.cuda.is_available() else 0.0
        _require(post_alloc == 0.0, "SELFTEST_ALLOC_LEAK", f"post_alloc={post_alloc}")

        return {
            "schema": SCHEMA_TORCH_SELFTEST,
            "status": "PASS",
            "prereg_sha256": anc["prereg_sha256"],
            "mxfp8_bpw": st["bpw"],
            "quadlpt_rt_diff": 0.0,
            "gauge_mult_sample": round(g_mult, 4),
            "tokenizer_bos_preflight": tok_bos,
            "prod_bf16_hoist_diff": hoist_diff,
            "dense_wt2_1chunk_nll": round(wt2_1_nll, 5),
            "dense_wt2_1chunk_ppl": round(wt2_1_ppl, 4),
            "dense_greedy_sample": g_txt,
            "post_torch_allocated_mib": post_alloc,
            "peak_rss_mib": round(_peak_rss_mib(), 2),
        }
    finally:
        shutil.rmtree(tmp_rt, ignore_errors=True)


def run_micro_budget() -> dict[str, Any]:
    """Host-guarded Invariant 9(d) 1-step wall-clock & VRAM micro-budget projection (< 30s)."""
    _enforce_heavy_resource_preflight(require_gpu_idle=True)
    anc = verify_prereg_and_anchors()
    import gc
    import torch
    from safetensors.torch import load_file
    from transformers import AutoModelForCausalLM, AutoTokenizer

    s175f = _load_s175f()
    s182c = _load_s182c()
    s182f = _load_s182f()
    device = torch.device("cuda:0")
    ext = resolve_external_files()

    pre_vram = float(s182c._gpu_mem_used_mib())
    _require(pre_vram <= PRE_GPU_VRAM_LIMIT_MIB, "PRE_VRAM", f"{pre_vram:.1f} MiB > {PRE_GPU_VRAM_LIMIT_MIB}")
    tools_pkg, tmp_rt = s182f._load_mxfp8_runtime_module(ext["siliquant_dir"])
    try:
        t0 = time.perf_counter()
        tools_dev = s175f._build_a16_torch_tools(device, tools_pkg["ms"])
        base_cfg_dict = load_json_strict(ext["qwen15b_config_json"], "qwen15b_cfg", allow_hf_symlink=True)
        tokenizer = AutoTokenizer.from_pretrained(str(ext["dense_dir"]), local_files_only=True, use_fast=True)
        if tokenizer.pad_token_id is None:
            tokenizer.pad_token = tokenizer.eos_token
        suite = s182f._build_eval_suite_s182f(device, ext, tokenizer)
        wt2_act_cal_ids, _ = s182c.load_disjoint_wt2_act_cal_chunks(
            tokenizer, ext["wikitext2_raw_validation_parquet"], int(s175f.WT2_VAL_CHUNK_SEED), int(s175f.N_WT2_VAL_CHUNKS)
        )
        dense_mdl = AutoModelForCausalLM.from_pretrained(str(ext["dense_dir"]), local_files_only=True, dtype=torch.bfloat16).to(device).eval()
        moments = s182c.collect_wt2_activation_moments(dense_mdl, wt2_act_cal_ids, device)
        del dense_mdl, wt2_act_cal_ids
        gc.collect()
        torch.cuda.empty_cache()
        dense_sd_cpu = load_file(str(ext["model_safetensors_1p5b_dense"]), device="cpu")
        v1_pkg = s182f.build_quadlpt_g1g4_mxfp8_package(
            dense_sd_cpu=dense_sd_cpu, base_cfg_dict=base_cfg_dict, moments=moments, tools_pkg=tools_pkg, device=device
        )
        del dense_sd_cpu, moments
        _trim_host_ram()

        v1_model = s182f.instantiate_siliquant_mxfp8_model(v1_pkg, tools_pkg, device)
        del v1_pkg
        v1_mod_map = s182c.collect_mod_map(v1_model)
        t_eval0 = time.perf_counter()
        v1_static = s182c._eval_heldout_all(v1_model, tokenizer, suite)
        eval_s = time.perf_counter() - t_eval0
        cal_fn, v1_cal_refs, cal_pcs = s182c._make_hoisted_cal_eval_fn(v1_model, suite, device)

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
        pcache_cd = s175f._prepare_qwen2_prefix_cache(v1_model, fpack_cd["fused_ids"], fpack_cd["fused_mask"], FROZEN_PREFIX_LAYERS)
        pcache_gsm_gt = s175f._prepare_qwen2_prefix_cache(v1_model, fpack_gsm["gt_ids"], fpack_gsm["gt_mask"], FROZEN_PREFIX_LAYERS)
        pcache_gsm_roll = s175f._prepare_qwen2_prefix_cache(v1_model, fpack_gsm["roll_ids"], fpack_gsm["roll_mask"], FROZEN_PREFIX_LAYERS)
        wt2_cache = s182f._build_wt2_val_kl_cache(v1_model, suite["wt2_val_ids"], FROZEN_PREFIX_LAYERS)

        lora_names = [f"model.layers.{l}.{s}" for l in TRAIN_LAYERS for s in TRAIN_SUFFIXES]
        shapes_map = {n: (int(v1_mod_map[n].out_features), int(v1_mod_map[n].in_features)) for n in lora_names}
        lora_scales = {n: LORA_SCALE * compute_gauge_lora_multiplier_py(float(v1_mod_map[n].scales_fp16_bits.view(torch.float16).float().mean().item())) for n in lora_names}
        tree_eval = _create_push_tree_evaluator(
            v1_model, fpack_cd, fpack_gsm, pcache_cd, pcache_gsm_gt, pcache_gsm_roll, wt2_cache, lora_scales, float(v1_cal_refs["gsm_cal_nll"]), device
        )
        tree_eval.eval_single({"mode": 0})
        base_gsm_tr_ref = float(tree_eval.last_components[0]["gg"])
        setup_s = time.perf_counter() - t0

        t_step0 = time.perf_counter()
        s_meta, s_snap, restore_fn = run_s182g_seed(
            model=v1_model,
            tokenizer=tokenizer,
            suite=suite,
            mod_map=v1_mod_map,
            lora_names=lora_names,
            lora_scales=lora_scales,
            shapes_map=shapes_map,
            seed=1753,
            n_updates=2,
            wt2_cache=wt2_cache,
            cal_eval_fn=cal_fn,
            b0_cal_refs=v1_cal_refs,
            v1_static=v1_static,
            tools_dev=tools_dev,
            device=device,
            tree_eval=tree_eval,
            base_gsm_tr=base_gsm_tr_ref,
        )
        two_step_s = time.perf_counter() - t_step0
        step_s = two_step_s / 2.0
        restore_fn()
        del restore_fn, s_snap

        peak_alloc_mib = float(torch.cuda.max_memory_allocated(device)) / (1024.0 * 1024.0)
        peak_resv_mib = float(torch.cuda.max_memory_reserved(device)) / (1024.0 * 1024.0)

        del tree_eval, cal_pcs, cal_fn, fpack_cd, fpack_gsm, pcache_cd, pcache_gsm_gt, pcache_gsm_roll, wt2_cache
        del tools_dev, v1_model, v1_mod_map, suite
        gc.collect()
        torch.cuda.synchronize(device)
        torch.cuda.empty_cache()
        s175f._cleanup_gpu()
        post_alloc_mib = float(torch.cuda.memory_allocated(device)) / (1024.0 * 1024.0)

        planned_steps = len(SEEDS) * N_UPDATES
        projected_wall_s = setup_s + 40.0 + step_s * planned_steps + 6.0 * eval_s
        summary = {
            "schema": SCHEMA_MICRO_BUDGET,
            "status": "PASS" if (peak_alloc_mib < PEAK_VRAM_CAP_MIB and peak_resv_mib < PEAK_VRAM_CAP_MIB and projected_wall_s <= GPU_WALL_BUDGET_S and post_alloc_mib == 0.0) else "FAIL",
            "prereg_sha256": anc["prereg_sha256"],
            "n_pairs": N_PAIRS,
            "setup_s": round(setup_s, 2),
            "eval_s": round(eval_s, 2),
            "two_step_s": round(two_step_s, 3),
            "avg_step_s": round(step_s, 3),
            "planned_steps": planned_steps,
            "projected_full_wall_s": round(projected_wall_s, 1),
            "wall_budget_s": GPU_WALL_BUDGET_S,
            "peak_allocated_mib": round(peak_alloc_mib, 2),
            "peak_reserved_mib": round(peak_resv_mib, 2),
            "vram_cap_mib": PEAK_VRAM_CAP_MIB,
            "step1_commit": s_meta["commit_log"][0] if len(s_meta["commit_log"]) > 0 else None,
            "step2_commit": s_meta["commit_log"][1] if len(s_meta["commit_log"]) > 1 else None,
            "post_torch_allocated_mib": post_alloc_mib,
        }
        sys.stderr.write("MICRO_BUDGET_DIAGNOSTIC=" + json.dumps(summary, sort_keys=True) + "\n")
        _require(peak_alloc_mib < PEAK_VRAM_CAP_MIB and peak_resv_mib < PEAK_VRAM_CAP_MIB, "MICRO_VRAM", f"alloc={peak_alloc_mib:.1f}, resv={peak_resv_mib:.1f}")
        _require(projected_wall_s <= GPU_WALL_BUDGET_S, "MICRO_WALL", f"projected={projected_wall_s:.1f}s > {GPU_WALL_BUDGET_S}")
        _require(post_alloc_mib == 0.0, "MICRO_ALLOC_LEAK", f"post_alloc={post_alloc_mib}")
        return summary
    finally:
        shutil.rmtree(tmp_rt, ignore_errors=True)


def run_live_gpu() -> dict[str, Any]:
    """Execute full Stage-1 Track S182g GPU protocol (EXACTLY 1 clean pass under host_resource_guard.py)."""
    _enforce_heavy_resource_preflight(require_gpu_idle=True)
    anc = verify_prereg_and_anchors()
    verify_external_files_sha256(anc["prereg"])

    import gc
    import torch
    from safetensors.torch import load_file
    from transformers import AutoModelForCausalLM, AutoTokenizer

    s175f = _load_s175f()
    s182c = _load_s182c()
    s182f = _load_s182f()
    t0_total = time.perf_counter()
    device = torch.device("cuda:0")
    ext = resolve_external_files()

    pre_vram = float(s182c._gpu_mem_used_mib())
    _require(pre_vram <= PRE_GPU_VRAM_LIMIT_MIB, "PRE_VRAM", f"{pre_vram:.1f} MiB > {PRE_GPU_VRAM_LIMIT_MIB}")
    peak_vram = pre_vram
    peak_reserved_mib = pre_vram
    partial_state: dict[str, Any] = {
        "schema": "aletheia.s182g.partial_metrics.v1",
        "track_id": TRACK_ID,
        "queue_id": QUEUE_ID,
        "prereg_sha256": anc["prereg_sha256"],
        "status": "RUNNING",
        "stage": "init",
        "pre_gpu_vram_mib": pre_vram,
        "static_arms": {},
        "push_seed_results": [],
        "live_trajectories": {},
    }

    def _flush_partial(stage: str) -> None:
        partial_state["stage"] = stage
        partial_state["elapsed_s"] = round(time.perf_counter() - t0_total, 3)
        partial_state["peak_allocated_mib"] = peak_vram
        partial_state["peak_reserved_mib"] = peak_reserved_mib
        write_json_strict(PARTIAL_METRICS_PATH, partial_state)

    tools_base = s175f._import_siliquant_tools(ext["siliquant_dir"])
    tools_pkg, tmp_rt = s182f._load_mxfp8_runtime_module(ext["siliquant_dir"])
    try:
        tools_dev = s175f._build_a16_torch_tools(device, tools_pkg["ms"])
        base_cfg_dict = load_json_strict(ext["qwen15b_config_json"], "qwen15b_cfg", allow_hf_symlink=True)
        tokenizer = AutoTokenizer.from_pretrained(str(ext["dense_dir"]), local_files_only=True, use_fast=True)
        if tokenizer.pad_token_id is None:
            tokenizer.pad_token = tokenizer.eos_token
        tok_bos_meta = validate_tokenizer_bos_policy(tokenizer)
        partial_state["tokenizer_bos_preflight"] = tok_bos_meta

        suite = s182f._build_eval_suite_s182f(device, ext, tokenizer)
        wt2_act_cal_ids, _ = s182c.load_disjoint_wt2_act_cal_chunks(
            tokenizer, ext["wikitext2_raw_validation_parquet"], int(s175f.WT2_VAL_CHUNK_SEED), int(s175f.N_WT2_VAL_CHUNKS)
        )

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
        partial_state["static_arms"]["V0_Shipped_45bpw"] = {k: v for k, v in v0_static.items() if k != "items"}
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

        # 3) Build V1_SuperBase_F1b
        v1_pkg = s182f.build_quadlpt_g1g4_mxfp8_package(
            dense_sd_cpu=dense_sd_cpu, base_cfg_dict=base_cfg_dict, moments=moments, tools_pkg=tools_pkg, device=device
        )
        v1_pkg_stats = dict(v1_pkg["stats"])
        del dense_sd_cpu, moments
        _trim_host_ram()

        v1_model = s182f.instantiate_siliquant_mxfp8_model(v1_pkg, tools_pkg, device)
        v1_mod_map = s182c.collect_mod_map(v1_model)
        v1_static = s182c._eval_heldout_all(v1_model, tokenizer, suite)
        cal_fn, v1_cal_refs, cal_pcs = s182c._make_hoisted_cal_eval_fn(v1_model, suite, device)
        v1_static["gsm_cal_gold_nll"] = float(v1_cal_refs["gsm_cal_nll"])
        partial_state["static_arms"]["V1_SuperBase_F1b"] = {k: v for k, v in v1_static.items() if k != "items"}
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
        wt2_cache = s182f._build_wt2_val_kl_cache(v1_model, suite["wt2_val_ids"], FROZEN_PREFIX_LAYERS)
        hoist_bench = s182c.benchmark_hoist_parity_and_speedup(v1_model, pcache_cd, fpack_cd, device)
        partial_state["hoist_benchmark"] = hoist_bench
        _flush_partial("hoist_bench_done")

        lora_names = [f"model.layers.{l}.{s}" for l in TRAIN_LAYERS for s in TRAIN_SUFFIXES]
        shapes_map = {n: (int(v1_mod_map[n].out_features), int(v1_mod_map[n].in_features)) for n in lora_names}
        gauge_mults = {
            n: compute_gauge_lora_multiplier_py(float(v1_mod_map[n].scales_fp16_bits.view(torch.float16).float().mean().item()))
            for n in lora_names
        }
        lora_scales = {n: LORA_SCALE * gauge_mults[n] for n in lora_names}
        partial_state["gauge_lora_mults"] = gauge_mults

        tree_eval = _create_push_tree_evaluator(
            v1_model, fpack_cd, fpack_gsm, pcache_cd, pcache_gsm_gt, pcache_gsm_roll, wt2_cache, lora_scales, float(v1_cal_refs["gsm_cal_nll"]), device
        )
        tree_eval.eval_single({"mode": 0})
        base_gsm_tr_ref = float(tree_eval.last_components[0]["gg"])
        tree_eval.base_gsm_tr = base_gsm_tr_ref

        # 4) Run 48-step gauge-covariant push across seeds (1753, 1751)
        push_seeds: list[dict[str, Any]] = []
        best_wrap: dict[str, Any] | None = None
        best_sc = float("inf")
        for sd in SEEDS:
            partial_state["live_trajectories"][str(sd)] = {}

            def _on_traj(step_num: int, traj_row: dict[str, Any], _sd: int = sd) -> None:
                partial_state["live_trajectories"][str(_sd)][str(step_num)] = traj_row
                _flush_partial(f"seed_{_sd}_step_{step_num}")

            s_meta, s_snap, restore_fn = run_s182g_seed(
                model=v1_model,
                tokenizer=tokenizer,
                suite=suite,
                mod_map=v1_mod_map,
                lora_names=lora_names,
                lora_scales=lora_scales,
                shapes_map=shapes_map,
                seed=sd,
                n_updates=N_UPDATES,
                wt2_cache=wt2_cache,
                cal_eval_fn=cal_fn,
                b0_cal_refs=v1_cal_refs,
                v1_static=v1_static,
                tools_dev=tools_dev,
                device=device,
                tree_eval=tree_eval,
                base_gsm_tr=base_gsm_tr_ref,
                on_traj_flush=_on_traj,
            )
            restore_fn()
            del restore_fn
            gc.collect()
            push_seeds.append(s_meta)
            partial_state["push_seed_results"] = [
                {k: v for k, v in r.items() if k not in ("items", "commit_log")} for r in push_seeds
            ]
            peak_vram = max(peak_vram, float(torch.cuda.max_memory_allocated(device)) / (1024.0 * 1024.0))
            peak_reserved_mib = max(peak_reserved_mib, float(torch.cuda.max_memory_reserved(device)) / (1024.0 * 1024.0))
            _flush_partial(f"seed_{sd}_done")
            cal_sc = float(s_meta["cal_selection_score"])
            if best_wrap is None or cal_sc < best_sc:
                best_sc = cal_sc
                best_wrap = {"seed": sd, "snap": s_snap, "eval": s_meta}
            else:
                del s_snap
            gc.collect()
            torch.cuda.empty_cache()

        _require(best_wrap is not None, "NO_BEST_SEED", "no best seed selected")
        peak_vram = max(peak_vram, float(torch.cuda.max_memory_allocated(device)) / (1024.0 * 1024.0))
        peak_reserved_mib = max(peak_reserved_mib, float(torch.cuda.max_memory_reserved(device)) / (1024.0 * 1024.0))

        del tree_eval, cal_pcs, cal_fn
        del fpack_cd, fpack_gsm, pcache_cd, pcache_gsm_gt, pcache_gsm_roll, wt2_cache
        del tools_dev, v1_model, v1_mod_map
        gc.collect()
        torch.cuda.synchronize(device)
        torch.cuda.empty_cache()
        s175f._cleanup_gpu()
        _trim_host_ram()

        # 5) Export winning checkpoint to $HOME/hf-releases/staging-siliqwen-1.0-final/
        best_eval = best_wrap["eval"]
        best_snap = best_wrap["snap"]
        staged_meta = export_flagship_release(
            release_dir=STAGE_RELEASE_DIR,
            base_pkg=v1_pkg,
            best_snap=best_snap,
            tools_pkg=tools_pkg,
            winner_recipe=RECIPE_PUSH,
            verdict_summary={
                "winner_arm": ARM_PUSH_NAME,
                "selected_seed": int(best_eval["seed"]),
                "best_step": int(best_eval["best_step"]),
                "cd_gt_nll": float(best_eval["countdown_test_gt_nll"]),
                "cd_pass1": float(best_eval["countdown_test_pass1"]),
                "gsm_gold_nll": float(best_eval["ood_gsm8k_gold_nll"]),
                "gsm_pass1": float(best_eval["ood_gsm8k_direct_pass1"]),
                "wt2_test_ppl": float(best_eval["wt2_test_ppl"]),
            },
            device=device,
            verify_cpu_syndromes=False,
        )
        del best_snap, best_wrap, v1_pkg
        _trim_host_ram()
        partial_state["staged_release"] = staged_meta
        _flush_partial("staged_release_done")

        # 6) Cold reload verification (0 SECDED, tied lm_head, 0.0 reload diff)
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

        post_torch_alloc_mib = float(torch.cuda.memory_allocated(device)) / (1024.0 * 1024.0)
        gpu_wall_s = time.perf_counter() - t0_total

        sdq_check = tools_pkg["sdq"].verify_receipt_and_syndromes(STAGE_RELEASE_DIR)
        _require(
            sdq_check.get("status") == "PASS" and int(sdq_check.get("total_syndrome_errors", -1)) == 0,
            "REL_RECEIPT",
            str(sdq_check),
        )
        staged_meta["cpu_receipt_verified"] = True
        staged_meta["effective_bpw"] = float(sdq_check["effective_packed_bpw"])
        staged_meta["a16_l1_26_effective_bpw"] = float(sdq_check["a16_effective_packed_bpw"])

        # Compare honestly against S182f staging-siliqwen-1.0-v1
        s182f_v_doc = load_json_strict(EXPEDITION_DIR / "track-s182f-siliqwen-v1" / "STAGE1_VERDICT.json", "s182f_verdict")
        s182f_sel = next(
            r for r in s182f_v_doc["v3_seed_results"] if int(r["seed"]) == int(s182f_v_doc["kill_gates"]["KG-V3"]["selected_seed"])
        )
        s182f_v1_summary = {
            "seed": int(s182f_sel["seed"]),
            "best_step": int(s182f_sel["best_step"]),
            "countdown_test_gt_nll": float(s182f_sel["countdown_test_gt_nll"]),
            "countdown_test_pass1": float(s182f_sel["countdown_test_pass1"]),
            "ood_gsm8k_gold_nll": float(s182f_sel["ood_gsm8k_gold_nll"]),
            "ood_gsm8k_direct_pass1": float(s182f_sel["ood_gsm8k_direct_pass1"]),
            "wt2_test_nll": float(s182f_sel["wt2_test_nll"]),
            "wt2_test_ppl": float(s182f_sel["wt2_test_ppl"]),
            "model_safetensors_bytes": int(s182f_v_doc["staged_release"]["model_safetensors_bytes"]),
        }
        s182g_final_summary = {
            "seed": int(best_eval["seed"]),
            "best_step": int(best_eval["best_step"]),
            "countdown_test_gt_nll": float(best_eval["countdown_test_gt_nll"]),
            "countdown_test_pass1": float(best_eval["countdown_test_pass1"]),
            "ood_gsm8k_gold_nll": float(best_eval["ood_gsm8k_gold_nll"]),
            "ood_gsm8k_direct_pass1": float(best_eval["ood_gsm8k_direct_pass1"]),
            "wt2_test_nll": float(best_eval["wt2_test_nll"]),
            "wt2_test_ppl": float(best_eval["wt2_test_ppl"]),
            "model_safetensors_bytes": int(staged_meta["model_safetensors_bytes"]),
        }
        vs_v1_cmp = {
            "s182f_staging_v1": s182f_v1_summary,
            "s182g_staging_final": s182g_final_summary,
            "delta_cd_nll": s182g_final_summary["countdown_test_gt_nll"] - s182f_v1_summary["countdown_test_gt_nll"],
            "delta_cd_pass1": s182g_final_summary["countdown_test_pass1"] - s182f_v1_summary["countdown_test_pass1"],
            "delta_gsm_nll": s182g_final_summary["ood_gsm8k_gold_nll"] - s182f_v1_summary["ood_gsm8k_gold_nll"],
            "delta_gsm_pass1": s182g_final_summary["ood_gsm8k_direct_pass1"] - s182f_v1_summary["ood_gsm8k_direct_pass1"],
            "delta_wt2_ppl": s182g_final_summary["wt2_test_ppl"] - s182f_v1_summary["wt2_test_ppl"],
            "recommended_best_artifact": (
                "staging-siliqwen-1.0-final"
                if (
                    s182g_final_summary["countdown_test_gt_nll"] < s182f_v1_summary["countdown_test_gt_nll"]
                    and s182g_final_summary["countdown_test_pass1"] >= s182f_v1_summary["countdown_test_pass1"]
                    and s182g_final_summary["ood_gsm8k_gold_nll"] <= KG_GSM_NLL_MAX
                    and s182g_final_summary["wt2_test_ppl"] <= KG_WT2_PPL_MAX
                )
                else "compare_tradeoff_see_metrics"
            ),
        }

        kill_gates = evaluate_stage1_kill_gates(
            v0_metrics=v0_static,
            v1_metrics=v1_static,
            push_seeds=push_seeds,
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
            "gauge_lora_mults": gauge_mults,
            "static_arms": {
                "V0_Shipped_45bpw": v0_static,
                "V1_SuperBase_F1b": v1_static,
            },
            "push_seed_results": push_seeds,
            "hoist_benchmark": hoist_bench,
            "peak_vram_summary_mib": {
                "pre_gpu_vram_mib": pre_vram,
                "overall_peak_vram_mib": peak_vram,
                "overall_peak_reserved_mib": peak_reserved_mib,
                "post_torch_allocated_mib": post_torch_alloc_mib,
            },
            "staged_release": staged_meta,
            "vs_s182f_v1_comparison": vs_v1_cmp,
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
        push_seeds=v["push_seed_results"],
        v1_package_stats={"cliff_delta_bpw_over_1p544b": float(kg_in["KG-P1"]["cliff_delta_bpw_over_1p544b"])},
        gauge_max_fp32_err=float(kg_in["KG-P1"]["gauge_max_fp32_err"]),
        tie_word_embeddings=bool(kg_in["KG-P1"]["tie_word_embeddings"]),
        lm_head_omitted_from_safetensors=bool(kg_in["KG-P1"]["lm_head_omitted_from_safetensors"]),
        allow_wt2_only_sg_star=bool(kg_in["KG-P1"]["allow_wt2_only_sg_star"]),
        hoist_parity_max_diff=float(kg_in["KG-P2"]["hoist_parity_max_diff"]),
        hoist_speedup_min=float(kg_in["KG-P2"]["hoist_speedup_min"]),
        peak_vram_mib=float(kg_in["KG-P3"]["peak_vram_mib"]),
        gpu_wall_s=float(kg_in["KG-P3"]["gpu_wall_s"]),
        total_secded_syndromes=int(v["total_secded_syndromes"]),
        sidecar_bytes_total=int(kg_in["KG-P3"]["sidecar_bytes_total"]),
        zero_backprop_activations=bool(v["zero_backprop_activations"]),
        reload_max_abs_diff=float(kg_in["KG-P3"]["reload_max_abs_diff"]),
        post_torch_allocated_mib=float(kg_in["KG-P3"]["post_torch_allocated_mib"]),
        staged_model_safetensors_bytes=int(kg_in["KG-P1"]["staged_model_safetensors_bytes"]),
        staged_effective_bpw=float(kg_in["KG-P1"]["staged_effective_bpw"]),
        staged_a16_l1_26_bpw=float(kg_in["KG-P1"]["a16_l1_26_effective_bpw"]),
    )
    _require(recomputed["overall_stage1_verdict"] == v.get("overall_stage1_verdict"), "VERDICT_TAMPER", "gate mismatch")
    v_body = {k: val for k, val in v.items() if k != "verdict_sha256"}
    _require(sha256_bytes(canonical_json_bytes(v_body)) == v.get("verdict_sha256"), "VERDICT_SHA_TAMPER", "sha mismatch")
    return {
        "schema": "aletheia.s182g.verdict_check.v1",
        "status": "PASS",
        "overall_stage1_verdict": v["overall_stage1_verdict"],
        "verdict_sha256": v["verdict_sha256"],
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Track S182g (EXP-Q79c) - SiliQwen 1.0 Final 48-Step Hoisted Convergence Push",
        epilog=CLI_EPILOG,
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    grp = parser.add_mutually_exclusive_group(required=True)
    grp.add_argument("--cpu-selftest", action="store_true", help="Pure-CPU deterministic checks (<100 MiB RAM)")
    grp.add_argument("--torch-selftest", action="store_true", help="Host-guarded PyTorch/hoist/1-chunk base parity check")
    grp.add_argument("--micro-budget", action="store_true", help="Host-guarded 1-step wall-clock & VRAM micro-budget check")
    grp.add_argument("--run-live-gpu", action="store_true", help="Host-guarded Stage-1 48-step GPU protocol (<=600s)")
    grp.add_argument("--check", type=Path, default=None, help="Verify STAGE1_VERDICT.json tamper-free")
    args = parser.parse_args(list(argv) if argv is not None else None)

    if args.cpu_selftest:
        res = run_cpu_selftest()
    elif args.torch_selftest:
        res = run_torch_selftest()
    elif args.micro_budget:
        res = run_micro_budget()
    elif args.run_live_gpu:
        res = run_live_gpu()
    else:
        _require(args.check is not None, "NO_CHECK_PATH", "--check requires path")
        res = check_verdict(args.check)
    sys.stdout.write(json.dumps(res, indent=2, sort_keys=True, allow_nan=False) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
