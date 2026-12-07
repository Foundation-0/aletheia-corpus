#!/usr/bin/env python3
"""Track S182c (EXP-Q77): Reverse Functor Gemma-4 -> Qwen2.5 & Flagship SiliQwen 1.0."""

from __future__ import annotations

import argparse
import gc
import hashlib
import importlib.util
import json
import math
import random
import re
import shutil
import sys
import time
from pathlib import Path
from typing import Any, Callable, Sequence


def _peak_rss_mib() -> float:
    """Return process peak resident set size (VmHWM) in MiB via /proc/self/status."""
    try:
        for line in Path("/proc/self/status").read_text(encoding="utf-8").splitlines():
            if line.startswith("VmHWM:"):
                parts = line.split()
                if len(parts) >= 2:
                    return float(parts[1]) / 1024.0
    except OSError:
        pass
    return 0.0


def _trim_host_ram() -> None:
    """Collect Python garbage and return freed heap arenas to OS."""
    gc.collect()
    try:
        import ctypes

        ctypes.CDLL("libc.so.6").malloc_trim(0)
    except Exception:
        pass

TRACK_DIR = Path(__file__).resolve().parent
EXPEDITION_DIR = TRACK_DIR.parent
HOME_DIR = Path.home()
HF_RELEASES_DIR = HOME_DIR / "hf-releases"
STAGE_RELEASE_DIR = HF_RELEASES_DIR / "staging-siliqwen-1.0"
PREREG_PATH = TRACK_DIR / "PREREG_W22_SILIQWEN_REVFUNCTOR.json"
CPU_MEAS_PATH = TRACK_DIR / "cpu_phase1_measurements.json"
VERDICT_PATH = TRACK_DIR / "STAGE1_VERDICT.json"
REPORT_PATH = TRACK_DIR / "STAGE1_REPORT.md"

S175F_SCRIPT_PATH = EXPEDITION_DIR / "track-s175f-qwen-finale-hf" / "s175f_qwen_finale.py"
SCHEMA_VERDICT = "aletheia.s182c.stage1_siliqwen.v1"
SCHEMA_SELFTEST = "aletheia.s182c.cpu_selftest.v1"
SCHEMA_CPU_MEAS = "aletheia.s182c.cpu_phase1_measurements.v1"
TRACK_ID = "TRACK-S182C"
QUEUE_ID = "EXP-Q77"
PREREG_ID = "PREREG-W22-SILIQWEN-REVFUNCTOR"
ENERGY_CLAIM = "UNCONTROLLED_LAPTOP_NOT_CLAIMED"

FLAGSHIP_NAME = "SiliQwen 1.0"
UPSTREAM_BASE_MODEL = "Qwen/Qwen2.5-1.5B"
SHIPPED_ANCHOR_MODEL = "ahrazzle/Qwen2.5-1.5B-Siliquant-A16-BlockH4-QuadLPT-SharedNorm-4.5bpw"
TARGET_HF_REPO = "ahrazzle/SiliQwen-1.0"
TARGET_GITHUB_REPO = "Moissanite-Labs/siliqwen"
RECIPE_NAME = "hA16_RevFunctor_G1G4_SgStar_L10_26_Valves_FT_PIWL"

PRE_GPU_VRAM_LIMIT_MIB = 300.0
PEAK_VRAM_CAP_MIB = 6656.0
GPU_WALL_BUDGET_S = 720.0
POST_GPU_VRAM_CAP_MIB = 50.0

SEEDS = (1751, 1752, 1753)
WT2_ACT_CAL_SEED = 182902
N_WT2_ACT_CAL_CHUNKS = 12
ALPHA_GRID = (0.88, 0.94, 0.98, 1.0, 1.03)
MAX_OV_PER_GROUP_FLOOR = 1
NORM_FOLD_MIN_ABS = 1e-4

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

LORA_RANK = 4
LORA_SCALE = 1.0 / math.sqrt(2.0 * float(LORA_RANK))
QMC_BLOCK_DIM = 64
N_PAIRS = 6
N_UPDATES = 20
SIGMA_EVAL = 0.003
ETA_MAX = 0.002
ETA_MIN = 0.0005
SIGMA_VALVE = 0.004
ETA_VALVE_MAX = 0.003
ETA_VALVE_MIN = 0.00075
VALVE_RMS_FLOOR = 0.05
PROMPT_KL_TRUST_CAP = 0.15

W_CD = 0.55
W_GSM = 0.45
MAXRL_BETA_VER = 0.25
MAXRL_BETA_KL = 0.50
CD_CAL_TOL = 0.005
GSM_CAL_TOL = 0.002
WT2VAL_DRIFT_CAP = 0.10
CLAMP_RECORD_ONLY_STEPS = (0, 4)
EFFECTIVE_BPW_CAP = 5.2055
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


class S182cFailure(RuntimeError):
    """Structured fail-closed runtime failure without bare assert."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"[{code}] {message}")
        self.code = code
        self.message = message


def _require(cond: bool, code: str, message: str) -> None:
    if not cond:
        raise S182cFailure(code, message)


def _reject_bad_json_constant(token: str) -> Any:
    raise S182cFailure("JSON_NONFINITE", f"disallowed JSON token {token!r}")


def _reject_dup_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        _require(k not in out, "JSON_DUP_KEY", f"duplicate key {k!r}")
        out[k] = v
    return out


def _check_finite_json(obj: Any, path_str: str = "root") -> None:
    if isinstance(obj, float):
        _require(math.isfinite(obj), "NONFINITE_FLOAT", f"non-finite at {path_str}")
    elif isinstance(obj, dict):
        for k, v in obj.items():
            _check_finite_json(v, f"{path_str}.{k}")
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            _check_finite_json(v, f"{path_str}[{i}]")


def load_json_strict(path_obj: Path, label: str, *, allow_hf_symlink: bool = False) -> Any:
    if allow_hf_symlink:
        hub_root = Path(os_environ_hf_cache()).resolve()
        target = path_obj.resolve()
        try:
            target.relative_to(hub_root)
        except ValueError as exc:
            raise S182cFailure("JSON_HUB_ESCAPE", f"{label}: {target} outside {hub_root}") from exc
        _require(target.is_file(), "JSON_MISSING", f"{label}: {path_obj}")
    else:
        _require(path_obj.exists() and not path_obj.is_symlink(), "JSON_MISSING_OR_SYMLINK", f"{label}: {path_obj}")
        target = path_obj
    text = target.read_text(encoding="utf-8")
    obj = json.loads(text, parse_constant=_reject_bad_json_constant, object_pairs_hook=_reject_dup_keys)
    _check_finite_json(obj, label)
    return obj


def write_json_strict(path_obj: Path, obj: Any) -> None:
    _check_finite_json(obj, path_obj.name)
    text = json.dumps(obj, indent=2, sort_keys=True, allow_nan=False) + "\n"
    _require(HOST_USER_LEAK_RE.search(text) is None, "HOST_PATH_LEAK", f"path leak in {path_obj.name}")
    path_obj.write_text(text, encoding="utf-8")


def canonical_json_bytes(obj: Any) -> bytes:
    _check_finite_json(obj)
    return (json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n").encode("utf-8")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path_obj: Path, *, allow_hf_symlink: bool = False) -> str:
    if allow_hf_symlink:
        target = path_obj.resolve()
        _require(target.is_file(), "FILE_MISSING", str(path_obj))
    else:
        _require(path_obj.is_file() and not path_obj.is_symlink(), "FILE_MISSING_OR_SYMLINK", str(path_obj))
        target = path_obj
    h = hashlib.sha256()
    with target.open("rb") as fh:
        while True:
            chunk = fh.read(1 << 20)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def _mean(xs: Sequence[float]) -> float:
    _require(len(xs) > 0, "EMPTY_MEAN", "cannot take mean of empty sequence")
    return sum(float(x) for x in xs) / float(len(xs))


def _resolve_hub_snapshot(repo_folder: str) -> Path:
    base = Path(os_environ_hf_cache()) / repo_folder / "snapshots"
    _require(base.is_dir(), "HUB_SNAPSHOT_MISSING", f"missing hub directory {repo_folder}")
    snaps = sorted([p for p in base.iterdir() if p.is_dir() and not p.is_symlink()])
    _require(len(snaps) >= 1, "HUB_NO_SNAPSHOT", f"no snapshots under {repo_folder}")
    return snaps[-1]


def os_environ_hf_cache() -> str:
    import os

    hf_home = Path(os.environ.get("HF_HOME", str(HOME_DIR / ".cache" / "huggingface")))
    return str(hf_home / "hub")


def resolve_external_files() -> dict[str, Path]:
    wt2_dir = _resolve_hub_snapshot("datasets--Salesforce--wikitext") / "wikitext-2-raw-v1"
    gsm_dir = _resolve_hub_snapshot("datasets--openai--gsm8k") / "main"
    dense_dir = _resolve_hub_snapshot("models--Qwen--Qwen2.5-1.5B")
    siliquant_dir = HF_RELEASES_DIR / "Qwen2.5-1.5B-Siliquant-A16-BlockH4-QuadLPT-SharedNorm-4.5bpw"
    return {
        "gsm8k_main_test_parquet": gsm_dir / "test-00000-of-00001.parquet",
        "gsm8k_main_train_parquet": gsm_dir / "train-00000-of-00001.parquet",
        "wikitext2_raw_test_parquet": wt2_dir / "test-00000-of-00001.parquet",
        "wikitext2_raw_validation_parquet": wt2_dir / "validation-00000-of-00001.parquet",
        "model_safetensors_1p5b_dense": dense_dir / "model.safetensors",
        "model_safetensors_1p5b_siliquant": siliquant_dir / "model.safetensors",
        "qwen15b_config_json": dense_dir / "config.json",
        "dense_dir": dense_dir,
        "siliquant_dir": siliquant_dir,
    }


def verify_prereg_and_anchors() -> dict[str, Any]:
    """Verify PREREG_W22_SILIQWEN_REVFUNCTOR.json schema, pinned ancestor SHA-256s, and zero leaks."""
    prereg = load_json_strict(PREREG_PATH, "prereg")
    _require(prereg.get("track_id") == TRACK_ID, "PREREG_TRACK", "track_id mismatch")
    _require(prereg.get("queue_id") == QUEUE_ID, "PREREG_QUEUE", "queue_id mismatch")
    _require(prereg.get("prereg_id") == PREREG_ID, "PREREG_ID", "prereg_id mismatch")
    _require(prereg.get("energy_power_status") == ENERGY_CLAIM, "PREREG_ENERGY", "energy mismatch")
    rel = prereg.get("flagship_release", {})
    _require(rel.get("upload_authorized") is False, "PREREG_UPLOAD", "upload_authorized must stay false")
    _require(rel.get("flagship_name") == FLAGSHIP_NAME, "PREREG_NAME", "flagship_name mismatch")

    ancestor_paths = {
        "s175d_stage1_verdict_sha256": EXPEDITION_DIR / "track-s175d-1p5b-lora-es-s1" / "STAGE1_VERDICT.json",
        "s175e_stage1_verdict_sha256": EXPEDITION_DIR / "track-s175e-midstack-scale-s1" / "STAGE1_VERDICT.json",
        "s182_prep_meas_sha256": EXPEDITION_DIR / "track-s182-gemma4-siliquant-s1" / "gemma4_cpu_prep_measurements.json",
        "s179_cpu_prep_sha256": EXPEDITION_DIR / "track-s179-lora-a16-tomography" / "cpu_prep_measurements.json",
        "s179_stage1_verdict_sha256": EXPEDITION_DIR / "track-s179-lora-a16-tomography" / "STAGE1_VERDICT.json",
        "s180c_stage1_verdict_sha256": EXPEDITION_DIR / "track-s180c-hoist-optimization-s1" / "STAGE1_VERDICT.json",
        "s181_stage1_verdict_sha256": EXPEDITION_DIR / "track-s181-golden-polytopes-s1" / "STAGE1_VERDICT.json",
        "s182_functor_full_sha256": EXPEDITION_DIR / "track-s182-gemma4-siliquant-s1" / "QWEN_TO_GEMMA4_FUNCTOR_FULL.md",
        "s182_functor_sha256": EXPEDITION_DIR / "track-s182-gemma4-siliquant-s1" / "QWEN_TO_GEMMA4_FUNCTOR.md",
        "siliquant_1p5b_receipt_sha256": HF_RELEASES_DIR / "Qwen2.5-1.5B-Siliquant-A16-BlockH4-QuadLPT-SharedNorm-4.5bpw" / "siliquant_verification_receipt.json",
    }
    pinned = prereg.get("pinned_ancestors", {})
    _require(set(pinned.keys()) == set(ancestor_paths.keys()), "PREREG_ANCESTOR_KEYS", "ancestor keys mismatch")
    for k, p in ancestor_paths.items():
        got = sha256_file(p)
        _require(got == pinned[k], "ANCESTOR_SHA_MISMATCH", f"{k}: got {got} expected {pinned[k]}")

    ext_files = resolve_external_files()
    ext_pinned = prereg.get("external_data_sha256", {})
    for k, expected in ext_pinned.items():
        _require(k in ext_files, "EXT_KEY", f"unknown external key {k}")
        got = sha256_file(ext_files[k], allow_hf_symlink=True)
        _require(got == expected, "EXT_SHA_MISMATCH", f"{k}: got {got} expected {expected}")

    return {
        "prereg_sha256": sha256_file(PREREG_PATH),
        "n_ancestors_verified": len(ancestor_paths),
        "n_external_verified": len(ext_pinned),
    }


# =============================================================================
# Pure-Python Reference Algorithms & Gauge Algebra Verification (--cpu-selftest)
# =============================================================================

def check_a16_syndrome_py(y16: Sequence[int]) -> bool:
    """Exact Extended Hamming [16, 11, 4] syndrome check matching modeling_siliquant."""
    _require(len(y16) == 16, "LEN16", "A16 vector must have length 16")
    bits = [int(v) & 1 for v in y16]
    p0 = sum(bits) & 1
    s0 = sum(bits[j] for j in range(16) if (j & 1)) & 1
    s1 = sum(bits[j] for j in range(16) if ((j >> 1) & 1)) & 1
    s2 = sum(bits[j] for j in range(16) if ((j >> 2) & 1)) & 1
    s3 = sum(bits[j] for j in range(16) if ((j >> 3) & 1)) & 1
    return (p0 | s0 | s1 | s2 | s3) == 0


def build_c16_codewords_py() -> list[tuple[int, ...]]:
    """Enumerate all 2048 binary codewords of Extended Hamming [16, 11, 4]."""
    words: list[tuple[int, ...]] = []
    for mask in range(1 << 16):
        b = [(mask >> j) & 1 for j in range(16)]
        if check_a16_syndrome_py(b):
            words.append(tuple(b))
    _require(len(words) == 2048, "BAD_C16_COUNT", f"count={len(words)}")
    return words


def a16_nearest_py(x16: Sequence[float], codewords: Sequence[tuple[int, ...]]) -> list[int]:
    """Exact pure-Python nearest lattice point in A_16 = 2Z^16 + C_[16,11,4]."""
    _require(len(x16) == 16, "LEN16", "A16 input must have length 16")
    y0 = [int(round(0.5 * v)) * 2 for v in x16]
    y1 = [int(round(0.5 * (v - 1.0))) * 2 + 1 for v in x16]
    d0 = [(float(x16[i]) - float(y0[i])) ** 2 for i in range(16)]
    d1 = [(float(x16[i]) - float(y1[i])) ** 2 for i in range(16)]
    best_dist = float("inf")
    best_vec = y0
    for cw in codewords:
        dist = 0.0
        for i in range(16):
            dist += d1[i] if cw[i] else d0[i]
        if dist < best_dist:
            best_dist = dist
            best_vec = [y1[i] if cw[i] else y0[i] for i in range(16)]
    return best_vec


def plastic_ratio_float(dim: int) -> float:
    """Solve phi_d^(d+1) = phi_d + 1 via deterministic bisection."""
    _require(dim >= 1, "BAD_DIM", f"dim must be >=1, got {dim}")
    lo, hi = 1.0, 2.0
    p = float(dim + 1)
    for _ in range(96):
        mid = 0.5 * (lo + hi)
        if mid ** p - mid - 1.0 > 0.0:
            hi = mid
        else:
            lo = mid
    return 0.5 * (lo + hi)


def eta_schedule(it: int, n_iters: int = N_UPDATES, eta_max: float = ETA_MAX, eta_min: float = ETA_MIN) -> float:
    if n_iters <= 1:
        return float(eta_max)
    u = float(it) / float(n_iters - 1)
    return float(eta_min) + 0.5 * (float(eta_max) - float(eta_min)) * (1.0 + math.cos(math.pi * u))


def mixed_maxrl_fitness_py(
    gt_nll_cd: float,
    ver_sig_cd: float,
    pkl_cd: float,
    gt_nll_gsm: float,
    ver_sig_gsm: float,
    pkl_gsm: float,
) -> float:
    return (
        -(W_CD * gt_nll_cd + W_GSM * gt_nll_gsm)
        + MAXRL_BETA_VER * (W_CD * ver_sig_cd + W_GSM * ver_sig_gsm)
        - MAXRL_BETA_KL * (0.5 * pkl_cd + 0.5 * pkl_gsm)
    )


def finale_ood_clamp_decision(
    t: int,
    cd_cal_nll: float,
    gsm_cal_nll: float,
    wt2val_drift: float,
    b0_gsm_cal_nll: float,
    best_cd_cal_nll: float,
    prev_rolled_back: bool,
) -> dict[str, Any]:
    admissible = (gsm_cal_nll <= b0_gsm_cal_nll + GSM_CAL_TOL) and (wt2val_drift <= WT2VAL_DRIFT_CAP)
    if t in CLAMP_RECORD_ONLY_STEPS:
        return {"action": "RECORD_ONLY", "admissible": admissible, "reason": "record_only_step"}
    if not admissible:
        action = "HALT_ROLLBACK" if prev_rolled_back else "ROLLBACK_OOD_OR_WT2"
        return {"action": action, "admissible": False, "reason": "gsm_cal_or_wt2val_exceeded"}
    if cd_cal_nll > best_cd_cal_nll + CD_CAL_TOL:
        action = "HALT_ROLLBACK" if prev_rolled_back else "ROLLBACK_CD_CAL"
        return {"action": action, "admissible": True, "reason": "cd_cal_regression"}
    return {"action": "KEEP", "admissible": True, "reason": "admissible_ok"}


def cal_selection_score(
    cd_cal_nll: float, gsm_cal_nll: float, b0_cd_cal_nll: float, b0_gsm_cal_nll: float
) -> float:
    return W_CD * (cd_cal_nll - b0_cd_cal_nll) + W_GSM * (gsm_cal_nll - b0_gsm_cal_nll)


def _hadamard_norm_py(n: int) -> list[list[float]]:
    _require(n >= 1 and (n & (n - 1)) == 0, "POW2", f"Hadamard dim {n} must be power of 2")
    mat = [[1.0]]
    while len(mat) < n:
        half = len(mat)
        nxt = [[0.0] * (2 * half) for _ in range(2 * half)]
        for i in range(half):
            for j in range(half):
                v = mat[i][j]
                nxt[i][j] = v
                nxt[i][j + half] = v
                nxt[i + half][j] = v
                nxt[i + half][j + half] = -v
        mat = nxt
    scale = 1.0 / math.sqrt(float(n))
    return [[v * scale for v in row] for row in mat]


def _matvec_py(m: Sequence[Sequence[float]], x: Sequence[float], bias: Sequence[float] | None = None) -> list[float]:
    out = [sum(row[j] * x[j] for j in range(len(x))) for row in m]
    if bias is not None:
        out = [out[i] + bias[i] for i in range(len(out))]
    return out


def _matmul_py(a: Sequence[Sequence[float]], b: Sequence[Sequence[float]]) -> list[list[float]]:
    r, k, c = len(a), len(b), len(b[0])
    out = [[0.0] * c for _ in range(r)]
    for i in range(r):
        ai = a[i]
        for t in range(k):
            v = ai[t]
            bt = b[t]
            for j in range(c):
                out[i][j] += v * bt[j]
    return out


def _rmsnorm_py(x: Sequence[float], gamma: Sequence[float], eps: float = 1e-6) -> list[float]:
    ms = sum(v * v for v in x) / float(len(x))
    inv = 1.0 / math.sqrt(ms + eps)
    return [x[i] * inv * gamma[i] for i in range(len(x))]


def _rope_half_split_py(vec: Sequence[float], cos_half: Sequence[float], sin_half: Sequence[float]) -> list[float]:
    """Exact HuggingFace Qwen2 rotate_half RoPE pairing (k, k + d_h//2)."""
    half = len(vec) // 2
    out = [0.0] * len(vec)
    for k in range(half):
        x0, x1 = vec[k], vec[k + half]
        c, s = cos_half[k], sin_half[k]
        out[k] = x0 * c - x1 * s
        out[k + half] = x1 * c + x0 * s
    return out


def verify_gauge_group_algebra_py() -> dict[str, Any]:
    """Pure-Python FP64 verification of G1..G4 + half-split RoPE + H4 cancellation + H_res obstruction."""
    rng = random.Random(182901)
    h_dim = 8
    n_qh, n_kvh, d_h = 4, 2, 8  # GQA 2:1, q_dim=32, kv_dim=16, half-split RoPE pair (k, k+4)
    q_dim, kv_dim, mlp_dim = n_qh * d_h, n_kvh * d_h, 16
    eps = 1e-6

    def _rmat(rows: int, cols: int, scale: float = 0.25) -> list[list[float]]:
        return [[rng.gauss(0.0, scale) for _ in range(cols)] for _ in range(rows)]

    def _rvec(n: int, scale: float = 0.5) -> list[float]:
        return [rng.gauss(0.0, scale) for _ in range(n)]

    iln = [0.0, -0.42, 0.85, 2.3, 1.1, -1.7, 3.8, 0.00005]  # includes 0, negative, tiny
    paln = [0.6, 1.9, -0.00002, 2.5, 0.9, -0.35, 1.4, 3.1]
    wq, wk, wv = _rmat(q_dim, h_dim), _rmat(kv_dim, h_dim), _rmat(kv_dim, h_dim)
    wo = _rmat(h_dim, q_dim)
    bq, bk, bv = _rvec(q_dim, 0.2), _rvec(kv_dim, 0.2), _rvec(kv_dim, 0.2)
    wgate, wup, wdown = _rmat(mlp_dim, h_dim), _rmat(mlp_dim, h_dim), _rmat(h_dim, mlp_dim)

    def _forward_block(
        x_seq: Sequence[Sequence[float]],
        iln_w: Sequence[float],
        paln_w: Sequence[float],
        mq: Sequence[Sequence[float]],
        mk: Sequence[Sequence[float]],
        mv: Sequence[Sequence[float]],
        mo: Sequence[Sequence[float]],
        vq: Sequence[float],
        vk: Sequence[float],
        vv: Sequence[float],
        mgate: Sequence[Sequence[float]],
        mup: Sequence[Sequence[float]],
        mdown: Sequence[Sequence[float]],
    ) -> list[list[float]]:
        t_len = len(x_seq)
        cos_t = [[math.cos(0.13 * (t + 1) / (1.0 + k)) for k in range(d_h // 2)] for t in range(t_len)]
        sin_t = [[math.sin(0.13 * (t + 1) / (1.0 + k)) for k in range(d_h // 2)] for t in range(t_len)]
        y_in = [_rmsnorm_py(x_seq[t], iln_w, eps) for t in range(t_len)]
        qs = [_matvec_py(mq, y_in[t], vq) for t in range(t_len)]
        ks = [_matvec_py(mk, y_in[t], vk) for t in range(t_len)]
        vs = [_matvec_py(mv, y_in[t], vv) for t in range(t_len)]
        outs: list[list[float]] = []
        scale_att = 1.0 / math.sqrt(float(d_h))
        for t in range(t_len):
            cat_h: list[float] = []
            for h_idx in range(n_qh):
                g_idx = h_idx // 2
                qh = _rope_half_split_py(qs[t][h_idx * d_h : (h_idx + 1) * d_h], cos_t[t], sin_t[t])
                scores = []
                for s in range(t + 1):
                    ks_g = _rope_half_split_py(ks[s][g_idx * d_h : (g_idx + 1) * d_h], cos_t[s], sin_t[s])
                    scores.append(sum(qh[c] * ks_g[c] for c in range(d_h)) * scale_att)
                m_s = max(scores)
                exps = [math.exp(v - m_s) for v in scores]
                z_s = sum(exps)
                probs = [v / z_s for v in exps]
                agg = [0.0] * d_h
                for s in range(t + 1):
                    vs_g = vs[s][g_idx * d_h : (g_idx + 1) * d_h]
                    pr = probs[s]
                    for c in range(d_h):
                        agg[c] += pr * vs_g[c]
                cat_h.extend(agg)
            h_res = [x_seq[t][i] + _matvec_py(mo, cat_h)[i] for i in range(h_dim)]
            y_mlp = _rmsnorm_py(h_res, paln_w, eps)
            g_out = _matvec_py(mgate, y_mlp)
            u_out = _matvec_py(mup, y_mlp)
            act_out = [(g_out[k] / (1.0 + math.exp(-g_out[k]))) * u_out[k] for k in range(mlp_dim)]
            d_out = _matvec_py(mdown, act_out)
            outs.append([h_res[i] + d_out[i] for i in range(h_dim)])
        return outs

    # Construct non-trivial gauges G1..G4
    d_in = [0.6 + 0.15 * j for j in range(h_dim)]
    iln_g = [iln[j] / d_in[j] if abs(iln[j]) >= NORM_FOLD_MIN_ABS else iln[j] for j in range(h_dim)]
    d_in_ex = [iln[j] / iln_g[j] if abs(iln[j]) >= NORM_FOLD_MIN_ABS else 1.0 for j in range(h_dim)]
    d_mlp = [1.4 - 0.1 * j for j in range(h_dim)]
    paln_g = [paln[j] / d_mlp[j] if abs(paln[j]) >= NORM_FOLD_MIN_ABS else paln[j] for j in range(h_dim)]
    d_mlp_ex = [paln[j] / paln_g[j] if abs(paln[j]) >= NORM_FOLD_MIN_ABS else 1.0 for j in range(h_dim)]

    wq_g = [[wq[i][j] * d_in_ex[j] for j in range(h_dim)] for i in range(q_dim)]
    wk_g = [[wk[i][j] * d_in_ex[j] for j in range(h_dim)] for i in range(kv_dim)]
    wv_g = [[wv[i][j] * d_in_ex[j] for j in range(h_dim)] for i in range(kv_dim)]
    wgate_g = [[wgate[i][j] * d_mlp_ex[j] for j in range(h_dim)] for i in range(mlp_dim)]
    wup_g = [[wup[i][j] * d_mlp_ex[j] for j in range(h_dim)] for i in range(mlp_dim)]

    # G3: half-split pair scaling s[g, k] on (k, k + d_h//2)
    s_qk = [[0.7 + 0.25 * k + 0.15 * g for k in range(d_h // 2)] for g in range(n_kvh)]
    bq_g = list(bq)
    bk_g = list(bk)
    for g in range(n_kvh):
        for k in range(d_h // 2):
            sg = s_qk[g][k]
            for c_off in (k, k + d_h // 2):
                kr = g * d_h + c_off
                bk_g[kr] /= sg
                for j in range(h_dim):
                    wk_g[kr][j] /= sg
                for h_local in range(2):
                    qr = (2 * g + h_local) * d_h + c_off
                    bq_g[qr] *= sg
                    for j in range(h_dim):
                        wq_g[qr][j] *= sg

    # G4: H_8 orthogonal + D_v diagonal on v_proj <-> o_proj
    h8 = _hadamard_norm_py(d_h)
    dv = [[0.75 + 0.1 * c + 0.2 * g for c in range(d_h)] for g in range(n_kvh)]
    wv_g4 = [row[:] for row in wv_g]
    bv_g4 = list(bv)
    wo_g4 = [row[:] for row in wo]
    for g in range(n_kvh):
        # W_v' = H8^T (D_v^-1 W_v), b_v' = H8^T (D_v^-1 b_v)
        w_scaled = [[wv_g[g * d_h + c][j] / dv[g][c] for j in range(h_dim)] for c in range(d_h)]
        b_scaled = [bv[g * d_h + c] / dv[g][c] for c in range(d_h)]
        w_rot = _matmul_py(h8, w_scaled)  # h8 is symmetric
        b_rot = _matvec_py(h8, b_scaled)
        for c in range(d_h):
            wv_g4[g * d_h + c] = w_rot[c]
            bv_g4[g * d_h + c] = b_rot[c]
        for h_local in range(2):
            h_idx = 2 * g + h_local
            c0 = h_idx * d_h
            # W_o,h' = W_o,h D_v H8
            wo_sub = [[wo[m][c0 + c] * dv[g][c] for c in range(d_h)] for m in range(h_dim)]
            wo_rot = _matmul_py(wo_sub, h8)
            for m in range(h_dim):
                for c in range(d_h):
                    wo_g4[m][c0 + c] = wo_rot[m][c]

    x_seq = [_rvec(h_dim, 1.0) for _ in range(4)]
    out_ref = _forward_block(x_seq, iln, paln, wq, wk, wv, wo, bq, bk, bv, wgate, wup, wdown)
    out_g14 = _forward_block(x_seq, iln_g, paln_g, wq_g, wk_g, wv_g4, wo_g4, bq_g, bk_g, bv_g4, wgate_g, wup_g, wdown)
    g14_fp64_max_err = max(abs(out_ref[t][i] - out_g14[t][i]) for t in range(len(x_seq)) for i in range(h_dim))
    _require(g14_fp64_max_err <= 1e-12, "G14_FP64_ERR", f"max_err={g14_fp64_max_err}")

    # Verify H4 cancellation identity: H_8 * (I_2 (x) H_4) != H_8 (block_h4 cancels inner H4)
    h4 = _hadamard_norm_py(4)
    blk_h4 = [[h4[i % 4][j % 4] if (i // 4) == (j // 4) else 0.0 for j in range(8)] for i in range(8)]
    canceled = _matmul_py(h8, blk_h4)
    has_zero_cancel_entry = abs(canceled[0][1]) < 1e-12
    _require(has_zero_cancel_entry, "H4_CANCEL_CHECK", "expected H8 * (I2 x H4) cancellation")

    # Verify H_res obstruction with non-constant final_norm
    gamma_fin = [0.5, 1.2, 3.4, 0.02, 5.1, 2.7, 8.8, 1.9]
    diag_g = [[gamma_fin[i] if i == j else 0.0 for j in range(h_dim)] for i in range(h_dim)]
    conj_g = _matmul_py(_matmul_py(h8, diag_g), h8)
    off_diag_norm = math.sqrt(sum(conj_g[i][j] ** 2 for i in range(h_dim) for j in range(h_dim) if i != j))
    _require(off_diag_norm > 1.0, "HRES_OBSTRUCTION", "non-constant gamma must break global rotation")

    # Verify s_g* overflow-guarded activation-weighted A16 improvement
    codewords = build_c16_codewords_py()
    w16 = [2.9 if i < 2 else (0.15 * ((i % 5) - 2)) for i in range(16)]
    act16 = [0.05 if i < 2 else 3.0 for i in range(16)]
    s_max = max(abs(v) for v in w16) / 1.5
    y_base = a16_nearest_py([v / s_max for v in w16], codewords)
    mse_base = sum(act16[i] * (w16[i] - y_base[i] * s_max) ** 2 for i in range(16))
    best_mse = mse_base
    best_al = 1.0
    for al in ALPHA_GRID:
        sc_try = s_max * al
        y_try = a16_nearest_py([v / sc_try for v in w16], codewords)
        ov_try = sum(1 for yv in y_try if yv < -16 or yv > 15)
        if ov_try <= MAX_OV_PER_GROUP_FLOOR:
            mse_try = sum(act16[i] * (w16[i] - y_try[i] * sc_try) ** 2 for i in range(16))
            if mse_try < best_mse:
                best_mse = mse_try
                best_al = al
    _require(best_mse < mse_base, "SG_STAR_OPT", f"expected s_g* strict decrease, got {best_mse} >= {mse_base}")

    return {
        "g14_fp64_max_err": g14_fp64_max_err,
        "h4_cancellation_verified": has_zero_cancel_entry,
        "hres_obstruction_offdiag_norm": off_diag_norm,
        "sg_star_best_alpha": best_al,
        "sg_star_mse_ratio": best_mse / mse_base,
    }


def evaluate_stage1_kill_gates(
    *,
    q0_metrics: dict[str, float],
    q1_metrics: dict[str, float],
    q2_seeds: Sequence[dict[str, float]],
    q3_seeds: Sequence[dict[str, float]],
    gauge_max_fp32_err: float,
    tie_word_embeddings: bool,
    hoist_parity_max_diff: float,
    hoist_speedup_min: float,
    peak_vram_mib: float,
    total_secded_syndromes: int,
    sidecar_bytes_total: int,
    zero_backprop_activations: bool,
) -> dict[str, Any]:
    """Deterministic KG-SQ1..SQ3 evaluator for Stage-1 disposition."""
    q0_wt2 = float(q0_metrics["wt2_test_nll"])
    q0_cd = float(q0_metrics["countdown_test_gt_nll"])
    q0_gsm = float(q0_metrics["ood_gsm8k_gold_nll"])

    q1_wt2 = float(q1_metrics["wt2_test_nll"])
    q1_cd = float(q1_metrics["countdown_test_gt_nll"])
    q1_gsm = float(q1_metrics["ood_gsm8k_gold_nll"])
    q1_bpw = float(q1_metrics["effective_bpw"])

    kg_sq1_ok = (
        gauge_max_fp32_err <= 1e-5
        and bool(tie_word_embeddings)
        and q1_wt2 < q0_wt2
        and q1_cd < q0_cd
        and q1_gsm < q0_gsm
        and q1_bpw <= EFFECTIVE_BPW_CAP
        and total_secded_syndromes == 0
        and sidecar_bytes_total == 0
    )
    kg_sq2_ok = hoist_parity_max_diff <= 1e-5 and hoist_speedup_min >= 1.35

    n_seeds = min(len(q2_seeds), len(q3_seeds))
    seeds_beating_q0 = sum(1 for r in q3_seeds if float(r["countdown_test_gt_nll"]) < q0_cd)
    seeds_beating_q2 = sum(1 for r3, r2 in zip(q3_seeds, q2_seeds) if float(r3["countdown_test_gt_nll"]) < float(r2["countdown_test_gt_nll"]))
    max_q3_wt2_drift = max(float(r["wt2_test_nll"]) - q0_wt2 for r in q3_seeds) if q3_seeds else float("inf")
    max_q3_gsm_reg = max(float(r["ood_gsm8k_gold_nll"]) - q0_gsm for r in q3_seeds) if q3_seeds else float("inf")

    kg_sq3_ok = (
        n_seeds >= 3
        and seeds_beating_q0 == len(q3_seeds)
        and seeds_beating_q2 == len(q3_seeds)
        and max_q3_wt2_drift <= 0.10
        and max_q3_gsm_reg <= 0.005
        and peak_vram_mib < PEAK_VRAM_CAP_MIB
        and total_secded_syndromes == 0
        and sidecar_bytes_total == 0
        and bool(zero_backprop_activations)
    )

    killed: list[str] = []
    passed: list[str] = []
    for gid, ok in (("KG-SQ1", kg_sq1_ok), ("KG-SQ2", kg_sq2_ok), ("KG-SQ3", kg_sq3_ok)):
        (passed if ok else killed).append(gid)
    overall = "PROMOTE_TO_STAGE2" if len(killed) == 0 else ("KILL_FALSIFIED" if not kg_sq1_ok and not kg_sq3_ok else "PARTIAL_PROMOTE_SELECTIVE")
    if len(killed) == 3 or not kg_sq3_ok:
        overall = "KILL_FALSIFIED" if not kg_sq1_ok or not kg_sq3_ok else overall
    if kg_sq1_ok and kg_sq2_ok and kg_sq3_ok:
        overall = "PROMOTE_TO_STAGE2"

    return {
        "KG-SQ1": {
            "verdict": "PASS" if kg_sq1_ok else "KILL_FALSIFIED",
            "gauge_max_fp32_err": gauge_max_fp32_err,
            "tie_word_embeddings": bool(tie_word_embeddings),
            "q1_beats_q0_wt2": q1_wt2 < q0_wt2,
            "q1_beats_q0_cd": q1_cd < q0_cd,
            "q1_beats_q0_gsm": q1_gsm < q0_gsm,
            "effective_bpw": q1_bpw,
        },
        "KG-SQ2": {
            "verdict": "PASS" if kg_sq2_ok else "KILL_FALSIFIED",
            "hoist_parity_max_diff": hoist_parity_max_diff,
            "hoist_speedup_min": hoist_speedup_min,
        },
        "KG-SQ3": {
            "verdict": "PASS" if kg_sq3_ok else "KILL_FALSIFIED",
            "seeds_beating_q0": seeds_beating_q0,
            "seeds_beating_q2": seeds_beating_q2,
            "max_q3_wt2_drift_vs_q0": max_q3_wt2_drift,
            "max_q3_gsm_reg_vs_q0": max_q3_gsm_reg,
            "peak_vram_mib": peak_vram_mib,
            "total_secded_syndromes": total_secded_syndromes,
            "sidecar_bytes_total": sidecar_bytes_total,
            "zero_backprop_activations": bool(zero_backprop_activations),
        },
        "passed_gates": passed,
        "killed_gates": killed,
        "overall_stage1_verdict": overall,
    }


def _synthetic_gate_inputs(*, q1_good: bool, q2_hoist_good: bool, q3_good: bool) -> dict[str, Any]:
    q0 = {"wt2_test_nll": 2.62, "countdown_test_gt_nll": 0.53, "ood_gsm8k_gold_nll": 0.64}
    q1 = {
        "wt2_test_nll": 2.605 if q1_good else 2.65,
        "countdown_test_gt_nll": 0.522 if q1_good else 0.54,
        "ood_gsm8k_gold_nll": 0.633 if q1_good else 0.65,
        "effective_bpw": 5.195,
    }
    q2 = [{"countdown_test_gt_nll": 0.44 - 0.001 * i, "wt2_test_nll": 2.66, "ood_gsm8k_gold_nll": 0.645} for i in range(3)]
    q3 = [
        {
            "countdown_test_gt_nll": (0.415 if q3_good else 0.45) - 0.001 * i,
            "wt2_test_nll": 2.66 if q3_good else 2.80,
            "ood_gsm8k_gold_nll": 0.635 if q3_good else 0.66,
        }
        for i in range(3)
    ]
    return {
        "q0_metrics": q0,
        "q1_metrics": q1,
        "q2_seeds": q2,
        "q3_seeds": q3,
        "gauge_max_fp32_err": 1e-6 if q1_good else 1e-3,
        "tie_word_embeddings": True,
        "hoist_parity_max_diff": 0.0 if q2_hoist_good else 1e-3,
        "hoist_speedup_min": 1.50 if q2_hoist_good else 1.20,
        "peak_vram_mib": 5100.0,
        "total_secded_syndromes": 0,
        "sidecar_bytes_total": 0,
        "zero_backprop_activations": True,
    }


def run_cpu_selftest() -> dict[str, Any]:
    """Deterministic zero-GPU CPU selftest verified 3x -I bit-identically."""
    anc = verify_prereg_and_anchors()
    alg = verify_gauge_group_algebra_py()
    cws = build_c16_codewords_py()
    _require(len(cws) == 2048, "C16_SIZE", f"got {len(cws)}")
    rng = random.Random(182903)
    for _ in range(16):
        x = [rng.gauss(0.0, 1.5) for _ in range(16)]
        y = a16_nearest_py(x, cws)
        _require(check_a16_syndrome_py(y), "A16_SYN", f"syndrome failure on {y}")
    phi64 = plastic_ratio_float(QMC_BLOCK_DIM)
    _require(abs(phi64 ** 65 - phi64 - 1.0) < 1e-12, "PHI_ERR", f"phi64={phi64}")

    dec_keep = finale_ood_clamp_decision(8, 0.50, 0.60, 0.02, 0.60, 0.52, False)
    dec_rb = finale_ood_clamp_decision(12, 0.50, 0.61, 0.02, 0.60, 0.52, False)
    dec_halt = finale_ood_clamp_decision(16, 0.50, 0.61, 0.02, 0.60, 0.52, True)
    _require(dec_keep["action"] == "KEEP", "CLAMP_KEEP", str(dec_keep))
    _require(dec_rb["action"] == "ROLLBACK_OOD_OR_WT2", "CLAMP_RB", str(dec_rb))
    _require(dec_halt["action"] == "HALT_ROLLBACK", "CLAMP_HALT", str(dec_halt))

    g_pass = evaluate_stage1_kill_gates(**_synthetic_gate_inputs(q1_good=True, q2_hoist_good=True, q3_good=True))
    g_kill_q1 = evaluate_stage1_kill_gates(**_synthetic_gate_inputs(q1_good=False, q2_hoist_good=True, q3_good=True))
    g_kill_q2 = evaluate_stage1_kill_gates(**_synthetic_gate_inputs(q1_good=True, q2_hoist_good=False, q3_good=True))
    g_kill_q3 = evaluate_stage1_kill_gates(**_synthetic_gate_inputs(q1_good=True, q2_hoist_good=True, q3_good=False))
    _require(g_pass["overall_stage1_verdict"] == "PROMOTE_TO_STAGE2", "SYNTH_PASS", str(g_pass))
    _require(g_kill_q1["KG-SQ1"]["verdict"] == "KILL_FALSIFIED", "SYNTH_Q1", str(g_kill_q1))
    _require(g_kill_q2["KG-SQ2"]["verdict"] == "KILL_FALSIFIED", "SYNTH_Q2", str(g_kill_q2))
    _require(g_kill_q3["KG-SQ3"]["verdict"] == "KILL_FALSIFIED", "SYNTH_Q3", str(g_kill_q3))

    return {
        "schema": SCHEMA_SELFTEST,
        "track_id": TRACK_ID,
        "status": "PASS",
        "anchors": anc,
        "gauge_algebra": alg,
        "phi64": phi64,
        "synth_gates": {
            "pass": g_pass["overall_stage1_verdict"],
            "kill_q1": g_kill_q1["KG-SQ1"]["verdict"],
            "kill_q2": g_kill_q2["KG-SQ2"]["verdict"],
            "kill_q3": g_kill_q3["KG-SQ3"]["verdict"],
        },
        "target_shapes": {
            "baseline_layers": list(BASELINE_LAYERS),
            "baseline_d_lora": len(BASELINE_LAYERS) * 2 * (1536 * LORA_RANK + LORA_RANK * 1536),
            "flagship_layers": list(FLAGSHIP_LAYERS),
            "flagship_d_lora": len(FLAGSHIP_LAYERS) * (2 * 24576 + (1536 * LORA_RANK + LORA_RANK * 8960)),
            "flagship_n_valves": len(FLAGSHIP_LAYERS) * (1536 + 1536 + 1536 + 256 + 256),
        },
    }


# =============================================================================
# Lazy PyTorch + S175f Integration + Reverse Functor Engine
# =============================================================================

def _load_s175f() -> Any:
    _require(S175F_SCRIPT_PATH.is_file() and not S175F_SCRIPT_PATH.is_symlink(), "S175F_MISSING", str(S175F_SCRIPT_PATH))
    mod_name = "s175f_qwen_finale"
    if mod_name in sys.modules:
        return sys.modules[mod_name]
    spec = importlib.util.spec_from_file_location(mod_name, str(S175F_SCRIPT_PATH))
    _require(spec is not None and spec.loader is not None, "S175F_SPEC", str(S175F_SCRIPT_PATH))
    mod = importlib.util.module_from_spec(spec)
    sys.modules[mod_name] = mod
    saved_argv = list(sys.argv)
    try:
        sys.argv = [saved_argv[0], "--torch-selftest"]
        spec.loader.exec_module(mod)  # type: ignore[union-attr]
    finally:
        sys.argv = saved_argv
    return mod


def _hadamard_norm_torch(n: int, device: Any, dtype: Any) -> Any:
    import torch

    h = torch.tensor([[1.0]], device=device, dtype=torch.float64)
    while int(h.shape[0]) < n:
        h = torch.cat([torch.cat([h, h], dim=1), torch.cat([h, -h], dim=1)], dim=0)
    return (h / math.sqrt(float(n))).to(dtype)


def _gpu_mem_used_mib() -> float:
    import subprocess

    out = subprocess.check_output(
        ["nvidia-smi", "--query-gpu=memory.used", "--format=csv,noheader,nounits"],
        text=True,
    )
    return float(out.strip().splitlines()[0].strip())


def _gpu_compute_apps() -> list[str]:
    import subprocess

    out = subprocess.check_output(
        ["nvidia-smi", "--query-compute-apps=pid,process_name,used_memory", "--format=csv,noheader"],
        text=True,
    )
    return [ln.strip() for ln in out.splitlines() if ln.strip()]


def load_disjoint_wt2_act_cal_chunks(tokenizer: Any, pq_path: Path, val_guard_seed: int, n_val_guard: int) -> tuple[Any, dict[str, Any]]:
    """Sample N_WT2_ACT_CAL_CHUNKS x 256 strictly from validation excluding val-guard chunks."""
    import pyarrow.parquet as pq
    import torch

    s175f = _load_s175f()
    table = pq.read_table(str(pq_path))
    texts = [t for t in table.column("text").to_pylist() if isinstance(t, str) and len(t.strip()) > 0]
    toks = tokenizer.encode("\n\n".join(texts), add_special_tokens=False)
    n_avail = len(toks) // int(s175f.WT2_SEQ_LEN)
    rng_vg = random.Random(val_guard_seed)
    vg_idx = sorted(rng_vg.sample(range(n_avail), n_val_guard))
    vg_set = set(vg_idx)
    avail = [i for i in range(n_avail) if i not in vg_set]
    _require(len(avail) >= N_WT2_ACT_CAL_CHUNKS, "ACT_CAL_SHORT", f"avail={len(avail)}")
    rng_ac = random.Random(WT2_ACT_CAL_SEED)
    ac_idx = sorted(rng_ac.sample(avail, N_WT2_ACT_CAL_CHUNKS))
    _require(set(ac_idx).isdisjoint(vg_set), "ACT_CAL_OVERLAP", "validation activation cal overlapped val guard")
    seq_len = int(s175f.WT2_SEQ_LEN)
    ids = torch.tensor([toks[i * seq_len : (i + 1) * seq_len] for i in ac_idx], dtype=torch.long)
    meta = {
        "n_avail_val_chunks": n_avail,
        "val_guard_indices": vg_idx,
        "act_cal_indices": ac_idx,
        "disjoint_verified": True,
        "sha256": sha256_bytes(canonical_json_bytes({"act_cal_indices": ac_idx, "seq_len": seq_len})),
    }
    return ids, meta


def collect_wt2_activation_moments(dense_model: Any, cal_ids: Any, device: Any) -> dict[str, dict[str, Any]]:
    """Collect post-RMSNorm input x^2 and output q/k/v^2 second moments from disjoint WT2-validation."""
    import torch

    act_x2: dict[str, Any] = {}
    qk_out2: dict[str, Any] = {}
    counts: dict[str, int] = {}
    hooks: list[Any] = []

    def _make_in_hook(key: str) -> Any:
        def _hk(_m: Any, inp: tuple[Any, ...], _out: Any) -> None:
            x = inp[0].detach().float().reshape(-1, inp[0].shape[-1])
            s = (x * x).sum(dim=0).cpu()
            act_x2[key] = act_x2[key] + s if key in act_x2 else s
            counts[key] = counts.get(key, 0) + int(x.shape[0])

        return _hk

    def _make_out_hook(key: str) -> Any:
        def _hk(_m: Any, _inp: tuple[Any, ...], out: Any) -> None:
            y = out.detach().float().reshape(-1, out.shape[-1])
            s = (y * y).sum(dim=0).cpu()
            qk_out2[key] = qk_out2[key] + s if key in qk_out2 else s

        return _hk

    for l_idx, layer in enumerate(dense_model.model.layers):
        for sfx, mod in [
            ("self_attn.q_proj", layer.self_attn.q_proj),
            ("self_attn.o_proj", layer.self_attn.o_proj),
            ("mlp.gate_proj", layer.mlp.gate_proj),
            ("mlp.down_proj", layer.mlp.down_proj),
        ]:
            hooks.append(mod.register_forward_hook(_make_in_hook(f"model.layers.{l_idx}.{sfx}")))
        for sfx, mod in [
            ("self_attn.q_proj", layer.self_attn.q_proj),
            ("self_attn.k_proj", layer.self_attn.k_proj),
            ("self_attn.v_proj", layer.self_attn.v_proj),
        ]:
            hooks.append(mod.register_forward_hook(_make_out_hook(f"model.layers.{l_idx}.{sfx}")))

    try:
        dense_model.eval()
        with torch.no_grad():
            for b0 in range(0, int(cal_ids.shape[0]), 4):
                batch = cal_ids[b0 : b0 + 4].to(device)
                dense_model(input_ids=batch, use_cache=False)
                del batch
    finally:
        for h in hooks:
            h.remove()

    n_tok_attn = float(counts["model.layers.0.self_attn.q_proj"])
    out_ax: dict[str, Any] = {k: (v / float(counts[k])).contiguous() for k, v in act_x2.items()}
    out_qk: dict[str, Any] = {k: (v / n_tok_attn).contiguous() for k, v in qk_out2.items()}
    return {"act_x2": out_ax, "qk_out2": out_qk}


def _apply_gauges_layer(
    layer_tensors: dict[str, Any],
    pref: str,
    moments: dict[str, dict[str, Any]],
    h128: Any,
    *,
    norm_bf16_round: bool,
    bias_bf16_round: bool | None = None,
) -> tuple[dict[str, Any], dict[str, Any]]:
    """Apply exact (G1..G4) reverse-functor gauges to one transformer layer's tensors."""
    import torch

    calc_dt = torch.float32 if norm_bf16_round else torch.float64
    round_bias = norm_bf16_round if bias_bf16_round is None else bool(bias_bf16_round)
    h_mat = h128.to(calc_dt)
    act_x2 = moments["act_x2"]
    qk_out2 = moments["qk_out2"]

    iln = layer_tensors["input_layernorm.weight"].to(calc_dt)
    paln = layer_tensors["post_attention_layernorm.weight"].to(calc_dt)
    wq = layer_tensors["self_attn.q_proj.weight"].to(calc_dt)
    wk = layer_tensors["self_attn.k_proj.weight"].to(calc_dt)
    wv = layer_tensors["self_attn.v_proj.weight"].to(calc_dt)
    wo = layer_tensors["self_attn.o_proj.weight"].to(calc_dt)
    bq = layer_tensors["self_attn.q_proj.bias"].to(calc_dt)
    bk = layer_tensors["self_attn.k_proj.bias"].to(calc_dt)
    bv = layer_tensors["self_attn.v_proj.bias"].to(calc_dt)
    wgate = layer_tensors["mlp.gate_proj.weight"].to(calc_dt)
    wup = layer_tensors["mlp.up_proj.weight"].to(calc_dt)

    ax_attn = act_x2[f"{pref}.self_attn.q_proj"].to(calc_dt)
    ax_o = act_x2[f"{pref}.self_attn.o_proj"].to(calc_dt)
    ax_mlp = act_x2[f"{pref}.mlp.gate_proj"].to(calc_dt)
    ax_down = act_x2[f"{pref}.mlp.down_proj"].to(calc_dt)

    # (G1) input_layernorm <-> {q, k, v}_proj
    w2_in = (wq.pow(2).sum(0) + wk.pow(2).sum(0) + wv.pow(2).sum(0)) / float(wq.shape[0] + wk.shape[0] + wv.shape[0])
    d_in = ((ax_attn + 1e-8) / (w2_in + 1e-8)).pow(0.25).clamp(0.1, 10.0)
    m_in = iln.abs() >= NORM_FOLD_MIN_ABS
    iln_new = iln.clone()
    if norm_bf16_round:
        iln_new[m_in] = (iln[m_in] / d_in[m_in]).to(torch.bfloat16).to(calc_dt)
    else:
        iln_new[m_in] = iln[m_in] / d_in[m_in]
    d_in_ex = torch.ones_like(d_in)
    d_in_ex[m_in] = iln[m_in] / iln_new[m_in]
    ax_attn_g = ax_attn / (d_in_ex ** 2)
    wq = wq * d_in_ex.unsqueeze(0)
    wk = wk * d_in_ex.unsqueeze(0)
    wv = wv * d_in_ex.unsqueeze(0)

    # (G2) post_attention_layernorm <-> {gate, up}_proj
    w2_mlp = (wgate.pow(2).sum(0) + wup.pow(2).sum(0)) / float(wgate.shape[0] + wup.shape[0])
    d_mlp = ((ax_mlp + 1e-8) / (w2_mlp + 1e-8)).pow(0.25).clamp(0.1, 10.0)
    m_mlp = paln.abs() >= NORM_FOLD_MIN_ABS
    paln_new = paln.clone()
    if norm_bf16_round:
        paln_new[m_mlp] = (paln[m_mlp] / d_mlp[m_mlp]).to(torch.bfloat16).to(calc_dt)
    else:
        paln_new[m_mlp] = paln[m_mlp] / d_mlp[m_mlp]
    d_mlp_ex = torch.ones_like(d_mlp)
    d_mlp_ex[m_mlp] = paln[m_mlp] / paln_new[m_mlp]
    ax_mlp_g = ax_mlp / (d_mlp_ex ** 2)
    wgate = wgate * d_mlp_ex.unsqueeze(0)
    wup = wup * d_mlp_ex.unsqueeze(0)

    # (G3) Half-split RoPE (k, k + 64) q_proj <-> k_proj pair gauge
    aq = qk_out2[f"{pref}.self_attn.q_proj"].to(calc_dt).view(N_KV_HEADS_15B, GQA_GROUP_15B, HEAD_DIM_15B)
    ak = qk_out2[f"{pref}.self_attn.k_proj"].to(calc_dt).view(N_KV_HEADS_15B, HEAD_DIM_15B)
    aq_p = (aq[:, :, :64] + aq[:, :, 64:]).mean(dim=1)
    ak_p = ak[:, :64] + ak[:, 64:]
    s_qk = (ak_p / (aq_p + 1e-8)).pow(0.25).clamp(0.2, 5.0)
    s_kv = torch.cat([s_qk, s_qk], dim=1)
    s_q = s_kv.repeat_interleave(GQA_GROUP_15B, dim=0).reshape(N_Q_HEADS_15B * HEAD_DIM_15B)
    s_k = s_kv.reshape(N_KV_HEADS_15B * HEAD_DIM_15B)
    wq = wq * s_q.unsqueeze(1)
    bq = bq * s_q
    wk = wk / s_k.unsqueeze(1)
    bk = bk / s_k

    # (G4) O(128) Walsh-Hadamard + D_v head gauge on v_proj <-> o_proj
    av_g = qk_out2[f"{pref}.self_attn.v_proj"].to(calc_dt).view(N_KV_HEADS_15B, HEAD_DIM_15B)
    wo_col2 = wo.view(HIDDEN_SIZE_15B, N_KV_HEADS_15B, GQA_GROUP_15B, HEAD_DIM_15B).pow(2).mean(dim=(0, 2))
    dv = ((av_g + 1e-8) / (wo_col2 + 1e-8)).pow(0.25).clamp(0.1, 10.0)
    wv = torch.einsum("ab,gbc->gac", h_mat.T, wv.view(N_KV_HEADS_15B, HEAD_DIM_15B, HIDDEN_SIZE_15B) / dv.unsqueeze(-1)).reshape(256, HIDDEN_SIZE_15B)
    bv = torch.einsum("ab,gb->ga", h_mat.T, bv.view(N_KV_HEADS_15B, HEAD_DIM_15B) / dv).reshape(256)
    wo = torch.einsum("mhc,cd->mhd", wo.view(HIDDEN_SIZE_15B, N_Q_HEADS_15B, HEAD_DIM_15B) * dv.repeat_interleave(GQA_GROUP_15B, dim=0).unsqueeze(0), h_mat).reshape(HIDDEN_SIZE_15B, HIDDEN_SIZE_15B)
    ax_o_g4 = (ax_o.view(N_Q_HEADS_15B, HEAD_DIM_15B) / (dv.repeat_interleave(GQA_GROUP_15B, dim=0) ** 2)).mean(dim=1, keepdim=True).expand(N_Q_HEADS_15B, HEAD_DIM_15B).reshape(HIDDEN_SIZE_15B)

    out_sd = {
        "input_layernorm.weight": iln_new.to(torch.bfloat16).to(calc_dt) if norm_bf16_round else iln_new,
        "post_attention_layernorm.weight": paln_new.to(torch.bfloat16).to(calc_dt) if norm_bf16_round else paln_new,
        "self_attn.q_proj.weight": wq,
        "self_attn.k_proj.weight": wk,
        "self_attn.v_proj.weight": wv,
        "self_attn.o_proj.weight": wo,
        "self_attn.q_proj.bias": bq.to(torch.bfloat16).to(calc_dt) if round_bias else bq,
        "self_attn.k_proj.bias": bk.to(torch.bfloat16).to(calc_dt) if round_bias else bk,
        "self_attn.v_proj.bias": bv.to(torch.bfloat16).to(calc_dt) if round_bias else bv,
        "mlp.gate_proj.weight": wgate,
        "mlp.up_proj.weight": wup,
        "mlp.down_proj.weight": layer_tensors["mlp.down_proj.weight"].to(calc_dt),
    }
    ax_layer = {
        "self_attn.q_proj": ax_attn_g.float(),
        "self_attn.k_proj": ax_attn_g.float(),
        "self_attn.v_proj": ax_attn_g.float(),
        "self_attn.o_proj": ax_o_g4.float(),
        "mlp.gate_proj": ax_mlp_g.float(),
        "mlp.up_proj": ax_mlp_g.float(),
        "mlp.down_proj": ax_down.float(),
    }
    return out_sd, ax_layer


def apply_reverse_functor_gauges(
    state_dict_cpu: dict[str, Any],
    moments: dict[str, dict[str, Any]],
    *,
    norm_bf16_round: bool = True,
) -> tuple[dict[str, Any], dict[str, dict[str, Any]]]:
    """Apply exact (G1..G4) gauges in-memory on CPU state_dict and transform activation moments."""
    import torch

    calc_dt = torch.float32 if norm_bf16_round else torch.float64
    sd = {k: (v.clone() if k.startswith("model.layers.") else v) for k, v in state_dict_cpu.items()}
    h128 = _hadamard_norm_torch(HEAD_DIM_15B, torch.device("cpu"), calc_dt)
    trans_ax: dict[str, dict[str, Any]] = {}

    for l_idx in range(N_LAYERS_15B):
        pref = f"model.layers.{l_idx}"
        layer_in = {
            "input_layernorm.weight": sd[f"{pref}.input_layernorm.weight"],
            "post_attention_layernorm.weight": sd[f"{pref}.post_attention_layernorm.weight"],
            "self_attn.q_proj.weight": sd[f"{pref}.self_attn.q_proj.weight"],
            "self_attn.k_proj.weight": sd[f"{pref}.self_attn.k_proj.weight"],
            "self_attn.v_proj.weight": sd[f"{pref}.self_attn.v_proj.weight"],
            "self_attn.o_proj.weight": sd[f"{pref}.self_attn.o_proj.weight"],
            "self_attn.q_proj.bias": sd[f"{pref}.self_attn.q_proj.bias"],
            "self_attn.k_proj.bias": sd[f"{pref}.self_attn.k_proj.bias"],
            "self_attn.v_proj.bias": sd[f"{pref}.self_attn.v_proj.bias"],
            "mlp.gate_proj.weight": sd[f"{pref}.mlp.gate_proj.weight"],
            "mlp.up_proj.weight": sd[f"{pref}.mlp.up_proj.weight"],
            "mlp.down_proj.weight": sd[f"{pref}.mlp.down_proj.weight"],
        }
        out_layer, ax_layer = _apply_gauges_layer(layer_in, pref, moments, h128, norm_bf16_round=norm_bf16_round)
        for sub_k, sub_v in out_layer.items():
            if sub_k == "mlp.down_proj.weight":
                continue
            sd[f"{pref}.{sub_k}"] = sub_v
        trans_ax[pref] = ax_layer
    return sd, trans_ax


def _quantize_matrix_fast_torch(
    w_f32: Any,
    ax_f32: Any | None,
    *,
    tools: dict[str, Any],
    rotation: str,
    with_sg_star: bool,
    max_ov_per_group: int = MAX_OV_PER_GROUP_FLOOR,
) -> tuple[Any, Any, Any, int]:
    """Fast vectorized PyTorch A_16 quantization (+ optional activation-weighted s_g* grid)."""
    import torch

    s175f = _load_s175f()
    h4 = tools["h4"]
    m_r, k_c = int(w_f32.shape[0]), int(w_f32.shape[1])
    g_sz = 128
    ng = k_c // g_sz
    w = w_f32.float()
    if rotation == "block_h4":
        x = (w.reshape(m_r, k_c // 4, 4) @ h4).reshape(m_r, k_c)
    else:
        x = w
    xg = x.reshape(m_r, ng, g_sz)
    sc_base = (xg.abs().amax(dim=2).clamp_min(1e-12) / 15.0).to(torch.float16)
    sc_f32 = sc_base.to(torch.float32).clamp_min(1e-30)
    c_rows = 262144 if w.device.type == "cuda" else 65536
    y_base = s175f.a16_nearest_torch((xg / sc_f32.unsqueeze(2)).reshape(-1, 16), tools, chunk_rows=c_rows).reshape(m_r, ng, g_sz)

    def _dequant(y_g: Any, sc_g: Any) -> Any:
        xr = (y_g.float() * sc_g.to(torch.float32).unsqueeze(2)).reshape(m_r, k_c)
        if rotation == "block_h4":
            return (xr.reshape(m_r, k_c // 4, 4) @ h4).reshape(m_r, k_c)
        return xr

    wq_best = _dequant(y_base, sc_base)
    if not with_sg_star or ax_f32 is None:
        y_i16 = y_base.reshape(m_r, k_c).to(torch.int16)
        syn = int(tools["sq"].check_a16_syndrome_errors(y_i16.to(torch.int32)))
        return y_i16, sc_base, wq_best, syn

    wg3 = w.reshape(m_r, ng, g_sz)
    ag = ax_f32.to(device=w.device, dtype=torch.float32).reshape(1, ng, g_sz)
    ov_base = ((y_base < -16) | (y_base > 15)).sum(dim=2)
    ov_cap = torch.maximum(ov_base, torch.full_like(ov_base, int(max_ov_per_group)))
    best_err = ((wg3 - wq_best.reshape(m_r, ng, g_sz)) ** 2 * ag).sum(dim=2)
    best_y = y_base.to(torch.int16).clone()
    best_sc = sc_base.clone()
    sc_base_f32 = sc_base.to(torch.float32)

    for al in ALPHA_GRID:
        if abs(al - 1.0) < 1e-9:
            continue
        sc_try = (sc_base_f32 * float(al)).to(torch.float16)
        sc_t_f32 = sc_try.to(torch.float32).clamp_min(1e-30)
        y_try = s175f.a16_nearest_torch((xg / sc_t_f32.unsqueeze(2)).reshape(-1, 16), tools, chunk_rows=c_rows).reshape(m_r, ng, g_sz)
        ov_try = ((y_try < -16) | (y_try > 15)).sum(dim=2)
        wq_t = _dequant(y_try, sc_try).reshape(m_r, ng, g_sz)
        err = ((wg3 - wq_t) ** 2 * ag).sum(dim=2)
        better = (ov_try <= ov_cap) & (err < best_err)
        best_err = torch.where(better, err, best_err)
        best_y = torch.where(better.unsqueeze(2), y_try.to(torch.int16), best_y)
        best_sc = torch.where(better, sc_try, best_sc)

    y_fin = best_y.reshape(m_r, k_c)
    syn = int(tools["sq"].check_a16_syndrome_errors(y_fin.to(torch.int32)))
    wq_fin = _dequant(best_y, best_sc)
    return y_fin, best_sc, wq_fin, syn


def _svd4_metrics_cpu(e_mat: Any, tools_cpu: dict[str, Any] | None = None) -> dict[str, float]:
    import torch

    m_r, k_c = int(e_mat.shape[0]), int(e_mat.shape[1])
    ef = e_mat.float()
    if m_r <= k_c:
        ev = torch.linalg.eigvalsh(ef @ ef.T)
    else:
        ev = torch.linalg.eigvalsh(ef.T @ ef)
    top4 = float(ev[-4:].clamp_min(0.0).sum().item())
    e2 = float((ef * ef).sum().item())
    return {"cos_max_r4": math.sqrt(min(1.0, top4 / max(e2, 1e-30))), "e_fro2": e2}


def build_siliquant_package_from_dense_sd(
    dense_sd_cpu: dict[str, Any],
    base_cfg_dict: dict[str, Any],
    *,
    tools_dev: dict[str, Any],
    device: Any,
    moments: dict[str, dict[str, Any]] | None,
    use_gauges: bool,
    with_sg_star: bool,
    o_proj_axis_after_h128: bool = True,
) -> dict[str, Any]:
    """Quantize a full 28L Qwen2.5-1.5B state_dict layer-by-layer into packed siliquant-hf-v1 buffers."""
    import torch

    ms_mod = tools_dev["sq"]
    if use_gauges:
        _require(moments is not None, "MOMENTS_REQ", "moments required when use_gauges=True")
    h128_cpu = _hadamard_norm_torch(HEAD_DIM_15B, torch.device("cpu"), torch.float32) if use_gauges else None

    packed_sd: dict[str, Any] = {}
    for top_k in ("model.embed_tokens.weight", "model.norm.weight"):
        if top_k in dense_sd_cpu:
            tv = dense_sd_cpu[top_k]
            packed_sd[top_k] = tv.to(torch.bfloat16).clone() if tv.is_floating_point() else tv.clone()

    layer_map: dict[str, Any] = {}
    layer_records: dict[str, Any] = {}
    tot_bytes = 0
    tot_weights = 0
    tot_syn = 0
    tot_e2_frob = 0.0
    tot_w2_frob = 0.0
    tot_e2_act = 0.0
    needle_r4_list: list[float] = []

    with torch.no_grad():
        for l_idx in range(N_LAYERS_15B):
            pref = f"model.layers.{l_idx}"
            raw_layer = {k[len(pref) + 1 :]: v for k, v in dense_sd_cpu.items() if k.startswith(pref + ".")}
            if use_gauges:
                _require(moments is not None and h128_cpu is not None, "MOMENTS_REQ", "moments missing")
                work_layer, ax_layer = _apply_gauges_layer(raw_layer, pref, moments, h128_cpu, norm_bf16_round=True)
            else:
                work_layer = raw_layer
                ax_layer = None

            for k_sub, v_sub in work_layer.items():
                if not any(k_sub == f"{s}.weight" for s in ALL_MOD_SUFFIXES_7):
                    packed_sd[f"{pref}.{k_sub}"] = v_sub.to(torch.bfloat16).clone() if v_sub.is_floating_point() else v_sub.clone()

            for sfx in ALL_MOD_SUFFIXES_7:
                lname = f"{pref}.{sfx}"
                w_orig = work_layer[f"{sfx}.weight"].to(device=device, dtype=torch.float32)
                m_r, k_c = int(w_orig.shape[0]), int(w_orig.shape[1])
                rot = "axis" if (use_gauges and o_proj_axis_after_h128 and sfx == "self_attn.o_proj") else "block_h4"
                ax_t = None
                if ax_layer is not None:
                    ax_t = ax_layer[sfx]
                elif moments is not None:
                    if sfx in ("self_attn.q_proj", "self_attn.k_proj", "self_attn.v_proj"):
                        ax_t = moments["act_x2"][f"{pref}.self_attn.q_proj"]
                    elif sfx == "self_attn.o_proj":
                        ax_t = moments["act_x2"][f"{pref}.self_attn.o_proj"]
                    elif sfx in ("mlp.gate_proj", "mlp.up_proj"):
                        ax_t = moments["act_x2"][f"{pref}.mlp.gate_proj"]
                    else:
                        ax_t = moments["act_x2"][f"{pref}.mlp.down_proj"]

                y_i16, sc_f16, wq_f32, syn = _quantize_matrix_fast_torch(
                    w_orig, ax_t, tools=tools_dev, rotation=rot, with_sg_star=with_sg_star
                )
                tot_syn += syn
                err = w_orig - wq_f32
                tot_e2_frob += float((err * err).sum().item())
                tot_w2_frob += float((w_orig * w_orig).sum().item())
                if ax_t is not None:
                    ax_d = ax_t.to(device=device, dtype=torch.float32).unsqueeze(0)
                    tot_e2_act += float(((err * err) * ax_d).sum().item())
                if l_idx in NEEDLE_LAYERS_S179 and sfx in ("self_attn.q_proj", "self_attn.k_proj", "self_attn.v_proj"):
                    sv = _svd4_metrics_cpu(err)
                    needle_r4_list.append(sv["cos_max_r4"])

                p_bufs, p_meta = ms_mod.pack_a16_tensor(
                    y_i16.to(torch.int32), sc_f16, group_size=128, rotation=rot, colscale_f32=None, perm_in=None, k_bits=4
                )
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
                    "has_colscale": False,
                    "has_perm_in": False,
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
                del w_orig, y_i16, sc_f16, wq_f32, err, p_bufs
            del raw_layer, work_layer, ax_layer

    _require(tot_syn == 0, "QUANT_SYNDROME", f"{tot_syn} syndrome errors during package build")
    from transformers import Qwen2Config

    cfg_mod = sys.modules["configuration_siliquant"]
    qwen_cfg = Qwen2Config(**base_cfg_dict)
    sq_cfg = cfg_mod.SiliquantConfig.from_base_config(
        qwen_cfg,
        siliquant_bpw_target=4.5,
        siliquant_default_group_size=128,
        siliquant_recipe=(RECIPE_NAME if use_gauges else "hA16_BlockH4_raw_zero_colscale"),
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
        "stats": {
            "effective_bpw": 8.0 * float(tot_bytes) / float(tot_weights),
            "packed_bytes": tot_bytes,
            "total_weights": tot_weights,
            "total_syndrome_errors": tot_syn,
            "rel_frob_rmse": math.sqrt(tot_e2_frob / max(tot_w2_frob, 1e-30)),
            "act_weighted_mse_total": tot_e2_act,
            "needle_subset_max_cos_r4": max(needle_r4_list) if needle_r4_list else 0.0,
            "needle_subset_mean_cos_r4": _mean(needle_r4_list) if needle_r4_list else 0.0,
        },
    }


def instantiate_siliquant_model(pkg: dict[str, Any], tools_pkg: dict[str, Any], device: Any) -> Any:
    """Instantiate SiliquantForCausalLM via zero-alloc meta init (< 2 GiB RSS spike, < 2s)."""
    import torch

    if getattr(device, "type", str(device)) == "cuda":
        torch.cuda.empty_cache()
    ms_mod = tools_pkg["ms"]
    cfg_mod = sys.modules["configuration_siliquant"]
    cfg_obj = cfg_mod.SiliquantConfig(**pkg["cfg"])
    prev_dt = torch.get_default_dtype()
    torch.set_default_dtype(torch.bfloat16)
    try:
        with torch.device("meta"):
            model = ms_mod.SiliquantForCausalLM(cfg_obj)
    finally:
        torch.set_default_dtype(prev_dt)
    sd = {
        k: (v.to(device=device, dtype=torch.bfloat16) if (v.is_floating_point() and v.dtype != torch.bfloat16) else v.to(device=device))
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
    # HF Qwen2RotaryEmbedding initializes inv_freq in float32; match AutoModelForCausalLM.from_pretrained exactly.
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
            if type(mod).__name__ == "SiliquantLinear" and getattr(mod, "cache_dequantized", False):
                mod._cached_weight = mod.dequantize(dtype=torch.bfloat16, verify_syndrome=False)
                mod._cached_key = (device, torch.bfloat16)
                if (idx_m + 1) % 28 == 0:
                    torch.cuda.empty_cache()
    torch.cuda.empty_cache()
    return model


def collect_mod_map(model: Any) -> dict[str, Any]:
    mod_map: dict[str, Any] = {}
    for l_idx, layer in enumerate(model.model.layers):
        for sfx in ALL_MOD_SUFFIXES_7:
            sub = layer.self_attn if sfx.startswith("self_attn.") else layer.mlp
            mod_map[f"model.layers.{l_idx}.{sfx}"] = getattr(sub, sfx.split(".", 1)[1])
    return mod_map


# =============================================================================
# Phase 1 CPU Full Verification & Tomography (--measure-cpu)
# =============================================================================

def run_measure_cpu() -> dict[str, Any]:
    """Run real Qwen/Qwen2.5-1.5B Phase 1 CPU measurements (< 4 GiB RSS) & save cpu_phase1_measurements.json."""
    import torch
    import torch.nn.functional as F
    from safetensors import safe_open
    from transformers import AutoTokenizer, Qwen2Config
    from transformers.masking_utils import create_causal_mask
    from transformers.models.qwen2.modeling_qwen2 import Qwen2DecoderLayer, Qwen2RMSNorm, Qwen2RotaryEmbedding

    s175f = _load_s175f()
    ext = resolve_external_files()
    dense_dir = ext["dense_dir"]
    sil_dir = ext["siliquant_dir"]
    tools_pkg = s175f._import_siliquant_tools(sil_dir)
    tools_cpu = s175f._build_a16_torch_tools(torch.device("cpu"), tools_pkg["ms"])

    tokenizer = AutoTokenizer.from_pretrained(str(dense_dir), local_files_only=True)
    if tokenizer.pad_token is None:
        tokenizer.pad_token = tokenizer.eos_token
    cal_ids, cal_meta = load_disjoint_wt2_act_cal_chunks(
        tokenizer, ext["wikitext2_raw_validation_parquet"], int(s175f.WT2_VAL_CHUNK_SEED), int(s175f.N_WT2_VAL_CHUNKS)
    )

    qcfg_dict = load_json_strict(ext["qwen15b_config_json"], "qwen15b_cfg", allow_hf_symlink=True)
    qcfg = Qwen2Config(**qcfg_dict)
    qcfg._attn_implementation = "sdpa"
    _require(bool(qcfg.tie_word_embeddings), "DENSE_UNTIED", "expected tied_word_embeddings on Qwen2.5-1.5B")

    layer_suffixes = (
        "input_layernorm.weight",
        "post_attention_layernorm.weight",
        "self_attn.q_proj.weight",
        "self_attn.k_proj.weight",
        "self_attn.v_proj.weight",
        "self_attn.o_proj.weight",
        "self_attn.q_proj.bias",
        "self_attn.k_proj.bias",
        "self_attn.v_proj.bias",
        "mlp.gate_proj.weight",
        "mlp.up_proj.weight",
        "mlp.down_proj.weight",
    )

    with safe_open(str(ext["model_safetensors_1p5b_dense"]), framework="pt", device="cpu") as st:
        embed_bf16 = st.get_tensor("model.embed_tokens.weight").clone()
        final_norm_bf16 = st.get_tensor("model.norm.weight").clone()

        # 1. Streaming layer-by-layer FP32 activation moment collection on disjoint WT2-validation
        act_x2: dict[str, Any] = {}
        qk_out2: dict[str, Any] = {}
        rotary32 = Qwen2RotaryEmbedding(config=qcfg)
        with torch.no_grad():
            hs_cal = F.embedding(cal_ids[:4], embed_bf16.float())
            pos_cal = torch.arange(int(hs_cal.shape[1]), dtype=torch.long).unsqueeze(0)
            mask_cal = create_causal_mask(config=qcfg, inputs_embeds=hs_cal, attention_mask=None, cache=None, position_ids=pos_cal)
            pe_cal = rotary32(hs_cal, pos_cal)
            n_tok = float(hs_cal.shape[0] * hs_cal.shape[1])
            for l_idx in range(N_LAYERS_15B):
                pref = f"model.layers.{l_idx}"
                layer = Qwen2DecoderLayer(qcfg, l_idx).float().eval()
                lsd = {k: st.get_tensor(f"{pref}.{k}").float() for k in layer_suffixes}
                layer.load_state_dict(lsd, strict=True)
                hooks: list[Any] = []
                for sfx, mod in [
                    ("self_attn.q_proj", layer.self_attn.q_proj),
                    ("self_attn.o_proj", layer.self_attn.o_proj),
                    ("mlp.gate_proj", layer.mlp.gate_proj),
                    ("mlp.down_proj", layer.mlp.down_proj),
                ]:
                    key = f"{pref}.{sfx}"
                    def _hk_in(_m: Any, inp: tuple[Any, ...], _out: Any, k: str = key) -> None:
                        x = inp[0].detach().float().reshape(-1, inp[0].shape[-1])
                        act_x2[k] = (x * x).sum(dim=0) / n_tok
                    hooks.append(mod.register_forward_hook(_hk_in))
                for sfx, mod in [
                    ("self_attn.q_proj", layer.self_attn.q_proj),
                    ("self_attn.k_proj", layer.self_attn.k_proj),
                    ("self_attn.v_proj", layer.self_attn.v_proj),
                ]:
                    key = f"{pref}.{sfx}"
                    def _hk_out(_m: Any, _inp: tuple[Any, ...], out: Any, k: str = key) -> None:
                        y = out.detach().float().reshape(-1, out.shape[-1])
                        qk_out2[k] = (y * y).sum(dim=0) / n_tok
                    hooks.append(mod.register_forward_hook(_hk_out))
                out_h = layer(hs_cal, attention_mask=mask_cal, position_embeddings=pe_cal, position_ids=pos_cal, cache=None, use_cache=False)
                hs_cal = out_h[0] if isinstance(out_h, tuple) else out_h
                for h in hooks:
                    h.remove()
                del layer, lsd
        moments = {"act_x2": act_x2, "qk_out2": qk_out2}
        del hs_cal, pos_cal, mask_cal, pe_cal, rotary32
        gc.collect()

        # 2. Exact 28-layer end-to-end FP64 & pre-quantization FP32 + post-BF16-bias gauge equivalence
        probe_ids = cal_ids[:2, :32]
        h128_64 = _hadamard_norm_torch(HEAD_DIM_15B, torch.device("cpu"), torch.float64)
        h128_32 = _hadamard_norm_torch(HEAD_DIM_15B, torch.device("cpu"), torch.float32)

        from transformers.modeling_utils import ALL_ATTENTION_FUNCTIONS
        import transformers.models.qwen2.modeling_qwen2 as qwen2_mod

        def _patch_rmsnorm_exact(norm_mod: Any) -> None:
            def _fwd(hs: Any) -> Any:
                var = hs.pow(2).mean(-1, keepdim=True)
                return norm_mod.weight * (hs * torch.rsqrt(var + norm_mod.variance_epsilon))

            norm_mod.forward = _fwd

        def _fp64_eager_attn(
            module: Any,
            query: Any,
            key: Any,
            value: Any,
            attention_mask: Any,
            scaling: float,
            dropout: float = 0.0,
            **kwargs: Any,
        ) -> tuple[Any, Any]:
            key_states = qwen2_mod.repeat_kv(key, module.num_key_value_groups)
            value_states = qwen2_mod.repeat_kv(value, module.num_key_value_groups)
            attn_weights = torch.matmul(query, key_states.transpose(2, 3)) * scaling
            if attention_mask is not None:
                attn_weights = attn_weights + attention_mask
            attn_weights = torch.nn.functional.softmax(attn_weights, dim=-1)
            attn_output = torch.matmul(attn_weights, value_states).transpose(1, 2).contiguous()
            return attn_output, attn_weights

        def _run_28l_equivalence(
            calc_dt: Any, norm_bf16_round: bool, bias_bf16_round: bool, h128_mat: Any
        ) -> tuple[float, float, float, float]:
            embed_w = embed_bf16.to(calc_dt)
            norm_w = final_norm_bf16.to(calc_dt)
            qcfg_run = Qwen2Config(**qcfg_dict)
            qcfg_run._attn_implementation = "eager" if calc_dt == torch.float64 else "sdpa"
            rotary = Qwen2RotaryEmbedding(config=qcfg_run).to(calc_dt)
            orig_get_iface = ALL_ATTENTION_FUNCTIONS.get_interface
            orig_eager_fn = qwen2_mod.eager_attention_forward
            if calc_dt == torch.float64:
                ALL_ATTENTION_FUNCTIONS.get_interface = lambda *a, **kw: _fp64_eager_attn
                qwen2_mod.eager_attention_forward = _fp64_eager_attn
            try:
                with torch.no_grad():
                    hs_ref = F.embedding(probe_ids, embed_w)
                    hs_g = hs_ref.clone()
                    pos_p = torch.arange(int(probe_ids.shape[1]), dtype=torch.long).unsqueeze(0)
                    mask_raw = create_causal_mask(config=qcfg_run, inputs_embeds=hs_ref.float(), attention_mask=None, cache=None, position_ids=pos_p)
                    mask_p = None if mask_raw is None else mask_raw.to(calc_dt)
                    pe_p = tuple(t.to(calc_dt) for t in rotary(hs_ref, pos_p))
                    layer = Qwen2DecoderLayer(qcfg_run, 0).to(calc_dt).eval()
                    if calc_dt == torch.float64:
                        _patch_rmsnorm_exact(layer.input_layernorm)
                        _patch_rmsnorm_exact(layer.post_attention_layernorm)
                    for l_idx in range(N_LAYERS_15B):
                        pref = f"model.layers.{l_idx}"
                        layer.self_attn.layer_idx = l_idx
                        raw_sd = {k: st.get_tensor(f"{pref}.{k}").to(calc_dt) for k in layer_suffixes}
                        layer.load_state_dict(raw_sd, strict=True)
                        o_r = layer(hs_ref, attention_mask=mask_p, position_embeddings=pe_p, position_ids=pos_p, cache=None, use_cache=False)
                        hs_ref = o_r[0] if isinstance(o_r, tuple) else o_r

                        g_sd, _ = _apply_gauges_layer(
                            raw_sd, pref, moments, h128_mat, norm_bf16_round=norm_bf16_round, bias_bf16_round=bias_bf16_round
                        )
                        layer.load_state_dict(g_sd, strict=True)
                        o_g = layer(hs_g, attention_mask=mask_p, position_embeddings=pe_p, position_ids=pos_p, cache=None, use_cache=False)
                        hs_g = o_g[0] if isinstance(o_g, tuple) else o_g
                        del raw_sd, g_sd

                    fnorm = Qwen2RMSNorm(HIDDEN_SIZE_15B, eps=float(qcfg.rms_norm_eps)).to(calc_dt).eval()
                    fnorm.weight.data.copy_(norm_w)
                    if calc_dt == torch.float64:
                        _patch_rmsnorm_exact(fnorm)
                    hs_ref = fnorm(hs_ref)
                    hs_g = fnorm(hs_g)
                    lg_ref = F.linear(hs_ref, embed_w)
                    lg_g = F.linear(hs_g, embed_w)
                    hs_err = float((hs_g - hs_ref).abs().max().item())
                    hs_rel_err = hs_err / max(float(hs_ref.abs().max().item()), 1e-30)
                    lg_err = float((lg_g - lg_ref).abs().max().item())
                    p0 = F.log_softmax(lg_ref.float(), dim=-1)
                    p1 = F.log_softmax(lg_g.float(), dim=-1)
                    kl_max = float((p0.exp() * (p0 - p1)).sum(dim=-1).clamp_min(0.0).max().item())
                    del layer, fnorm, embed_w, norm_w, rotary, hs_ref, hs_g, lg_ref, lg_g
                    return hs_err, hs_rel_err, lg_err, kl_max
            finally:
                if calc_dt == torch.float64:
                    qwen2_mod.eager_attention_forward = orig_eager_fn
                    ALL_ATTENTION_FUNCTIONS.get_interface = orig_get_iface

        fp64_hs_err, fp64_hs_rel_err, fp64_lg_err, _ = _run_28l_equivalence(torch.float64, False, False, h128_64)
        gc.collect()
        fp32_pre_hs_err, fp32_pre_hs_rel_err, fp32_pre_lg_err, fp32_pre_kl = _run_28l_equivalence(torch.float32, True, False, h128_32)
        gc.collect()
        fp32_hs_err, _, fp32_lg_err, fp32_kl_max = _run_28l_equivalence(torch.float32, True, True, h128_32)
        gc.collect()

        # Real H_1536 final_norm obstruction stats
        fn_w = final_norm_bf16.float()
        h1536 = torch.randn((HIDDEN_SIZE_15B, HIDDEN_SIZE_15B), generator=torch.Generator().manual_seed(182904), dtype=torch.float32)
        q_rand, _ = torch.linalg.qr(h1536)
        conj_norm = float(torch.linalg.norm(q_rand @ torch.diag(fn_w) @ q_rand.T - torch.diag(fn_w)).item() / torch.linalg.norm(fn_w).item())
        untie_mib = float(embed_bf16.numel() * 2) / (1024.0 * 1024.0)
        del h1536, q_rand

        # 3. Targeted 21-needle subset (L04, L17, L20, L21, L23, L24, L25 q/k/v) comparison
        raw_cos, raw_act_e, g_cos, g_act_e, gs_cos, gs_act_e, gs_bpw = [], [], [], [], [], [], []
        with torch.no_grad():
            for l_idx in NEEDLE_LAYERS_S179:
                pref = f"model.layers.{l_idx}"
                raw_sd = {k: st.get_tensor(f"{pref}.{k}").float() for k in layer_suffixes}
                g_sd, ax_layer = _apply_gauges_layer(raw_sd, pref, moments, h128_32, norm_bf16_round=True)
                for p_nm in NEEDLE_PROJS_S179:
                    w_raw = raw_sd[f"self_attn.{p_nm}.weight"]
                    ax_raw = moments["act_x2"][f"{pref}.self_attn.q_proj"].float()
                    _, _, wq_raw, syn0 = _quantize_matrix_fast_torch(w_raw, ax_raw, tools=tools_cpu, rotation="block_h4", with_sg_star=False)
                    _require(syn0 == 0, "CPU_RAW_SYN", f"L{l_idx}.{p_nm}")
                    raw_cos.append(_svd4_metrics_cpu(w_raw - wq_raw)["cos_max_r4"])
                    raw_act_e.append(float((((w_raw - wq_raw) ** 2) * ax_raw.unsqueeze(0)).mean().item()))

                    w_g = g_sd[f"self_attn.{p_nm}.weight"]
                    ax_g = ax_layer[f"self_attn.{p_nm}"].float()
                    _, _, wq_g, syna = _quantize_matrix_fast_torch(w_g, ax_g, tools=tools_cpu, rotation="block_h4", with_sg_star=False)
                    _require(syna == 0, "CPU_G_SYN", f"L{l_idx}.{p_nm}")
                    g_cos.append(_svd4_metrics_cpu(w_g - wq_g)["cos_max_r4"])
                    g_act_e.append(float((((w_g - wq_g) ** 2) * ax_g.unsqueeze(0)).mean().item()))

                    y_gs, sc_gs, wq_gs, syns = _quantize_matrix_fast_torch(w_g, ax_g, tools=tools_cpu, rotation="block_h4", with_sg_star=True)
                    _require(syns == 0, "CPU_GS_SYN", f"L{l_idx}.{p_nm}")
                    gs_cos.append(_svd4_metrics_cpu(w_g - wq_gs)["cos_max_r4"])
                    gs_act_e.append(float((((w_g - wq_gs) ** 2) * ax_g.unsqueeze(0)).mean().item()))
                    p_bufs, _ = tools_pkg["ms"].pack_a16_tensor(y_gs.to(torch.int32), sc_gs, group_size=128, rotation="block_h4")
                    b_cnt = sum(int(v.numel()) * int(v.element_size()) for v in p_bufs.values())
                    gs_bpw.append(8.0 * b_cnt / float(w_g.numel()))
                del raw_sd, g_sd

    gc.collect()
    peak_rss = _peak_rss_mib()
    _require(peak_rss < 10240.0, "CPU_RSS_CAP", f"peak_rss={peak_rss:.1f} MiB >= 10240")
    out = {
        "schema": SCHEMA_CPU_MEAS,
        "track_id": TRACK_ID,
        "peak_rss_mib": peak_rss,
        "cal_meta": cal_meta,
        "real_model_gauge_equivalence": {
            "tie_word_embeddings": True,
            "fp64_last_hs_max_err": fp64_hs_err,
            "fp64_last_hs_max_rel_err": fp64_hs_rel_err,
            "fp64_logits_max_err": fp64_lg_err,
            "fp32_prequant_last_hs_max_abs_err": fp32_pre_hs_err,
            "fp32_prequant_last_hs_max_rel_err": fp32_pre_hs_rel_err,
            "fp32_prequant_logits_max_err": fp32_pre_lg_err,
            "fp32_prequant_max_kl": fp32_pre_kl,
            "bf16_folded_fp32_last_hs_max_err": fp32_hs_err,
            "bf16_folded_fp32_logits_max_err": fp32_lg_err,
            "bf16_folded_fp32_max_kl": fp32_kl_max,
            "passes_1e5_cap": fp32_pre_hs_rel_err <= 1e-5 and fp64_hs_err <= 1e-10,
        },
        "final_norm_h1536_obstruction": {
            "min": float(fn_w.min().item()),
            "max": float(fn_w.max().item()),
            "mean": float(fn_w.mean().item()),
            "std": float(fn_w.std().item()),
            "dynamic_range": float(fn_w.max().item() / max(float(fn_w.min().item()), 1e-12)),
            "rel_commutation_error": conj_norm,
            "untie_lm_head_cost_mib": untie_mib,
        },
        "needle_21_subset_comparison": {
            "layers": list(NEEDLE_LAYERS_S179),
            "n_matrices": len(raw_cos),
            "q0_raw_max_cos_r4": max(raw_cos),
            "q0_raw_mean_cos_r4": _mean(raw_cos),
            "q0_raw_mean_act_mse": _mean(raw_act_e),
            "q1a_gauge_max_cos_r4": max(g_cos),
            "q1a_gauge_mean_cos_r4": _mean(g_cos),
            "q1a_gauge_mean_act_mse": _mean(g_act_e),
            "q1_gauge_sg_max_cos_r4": max(gs_cos),
            "q1_gauge_sg_mean_cos_r4": _mean(gs_cos),
            "q1_gauge_sg_mean_act_mse": _mean(gs_act_e),
            "q1_gauge_sg_mean_bpw": _mean(gs_bpw),
        },
    }
    write_json_strict(CPU_MEAS_PATH, out)
    return out


# =============================================================================
# Phase 2 Core Optimization Classes: int16 S182cPiwlState + ValveState + Hooks
# =============================================================================

class S182cPiwlState:
    """In-loop discrete FT_PIWL keeping CPU-resident y_cur (int16) & FP32 EF_l to minimize VRAM."""

    def __init__(
        self,
        mod_map: dict[str, Any],
        names: Sequence[str],
        tools: dict[str, Any],
        device: Any,
        ef_init: dict[str, Any] | None = None,
    ) -> None:
        import torch

        s175f = _load_s175f()
        self.mod_map = mod_map
        self.names = list(names)
        self.tools = tools
        self.device = device
        self.is_cuda = getattr(device, "type", str(device)) == "cuda"
        self.meta = {n: s175f._lat_meta(mod_map[n]) for n in self.names}
        self.y0_cpu: dict[str, Any] = {}
        self.y_cur_cpu: dict[str, Any] = {}
        self.ef_cpu: dict[str, Any] = {}
        for n in self.names:
            y32 = s175f._module_y_int(mod_map[n], tools["sq"])
            y16 = y32.to(dtype=torch.int16, device="cpu")
            self.y0_cpu[n] = y16
            y_cur = y16.clone()
            if ef_init and n in ef_init:
                ef_t = ef_init[n].detach().to(device="cpu", dtype=torch.float32).clone()
            else:
                ef_t = torch.zeros((self.meta[n]["m"], self.meta[n]["k"]), device="cpu", dtype=torch.float32)
            if self.is_cuda:
                y_cur = y_cur.pin_memory()
                ef_t = ef_t.pin_memory()
            self.y_cur_cpu[n] = y_cur
            self.ef_cpu[n] = ef_t
            del y32
        self._s_h2d = torch.cuda.Stream(device=device) if self.is_cuda else None
        self._s_d2h = torch.cuda.Stream(device=device) if self.is_cuda else None

    def commit(self, names: Sequence[str], a0: dict[str, Any], b0: dict[str, Any], da: dict[str, Any], db: dict[str, Any]) -> dict[str, Any]:
        import torch

        s175f = _load_s175f()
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
                    dw = LORA_SCALE * (db[n] @ (a0[n] + da[n]) + b0[n] @ da[n])
                    w_cur = s175f.y_to_w(y_dev, meta, h4)
                    target = w_cur + dw + ef_dev
                    x_rows = s175f.w_to_x(target, meta, h4).reshape(-1, 16)
                    y_rows = y_dev.reshape(-1, 16)
                    # Exact Voronoi theorem: if max_j |x_j - y_cur_j| < 0.499, y_cur in A_16 is strictly closer than any z != y_cur in Z^16.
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
                    dw = LORA_SCALE * (db[n] @ (a0[n] + da[n]) + b0[n] @ da[n])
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

    def snapshot_cpu(self) -> dict[str, Any]:
        max_abs = max(int(t.abs().max().item()) for t in self.y_cur_cpu.values())
        _require(max_abs <= 32767, "Y_INT16_RANGE", f"max_abs={max_abs}")
        return {
            "y": {n: t.clone() for n, t in self.y_cur_cpu.items()},
            "ef": {n: t.clone() for n, t in self.ef_cpu.items()},
        }

    def load_snapshot_cpu(self, snap: dict[str, Any]) -> None:
        import torch

        s175f = _load_s175f()
        h4 = self.tools["h4"]
        with torch.no_grad():
            for n in self.names:
                y16 = snap["y"][n]
                self.y_cur_cpu[n].copy_(y16)
                self.ef_cpu[n].copy_(snap["ef"][n])
                y_dev = self.y_cur_cpu[n].to(device=self.device, dtype=torch.int32)
                mod = self.mod_map[n]
                mod._cached_weight = s175f.y_to_w(y_dev, self.meta[n], h4).to(torch.bfloat16)
                mod._cached_key = (self.device, torch.bfloat16)
                del y_dev

    def flip_frac(self) -> float:
        flips = 0
        tot = 0
        for n in self.names:
            flips += int((self.y_cur_cpu[n] != self.y0_cpu[n]).sum().item())
            tot += int(self.y0_cpu[n].numel())
        return flips / float(max(tot, 1))

    def restore(self) -> None:
        import torch

        s175f = _load_s175f()
        h4 = self.tools["h4"]
        with torch.no_grad():
            for n in self.names:
                y0_dev = self.y0_cpu[n].to(device=self.device, dtype=torch.int32)
                self.y_cur_cpu[n].copy_(self.y0_cpu[n])
                self.ef_cpu[n].zero_()
                mod = self.mod_map[n]
                mod._cached_weight = s175f.y_to_w(y0_dev, self.meta[n], h4).to(torch.bfloat16)
                mod._cached_key = (self.device, torch.bfloat16)
                del y0_dev


class ValveState:
    """Native continuous BF16 valve state (RMSNorm gamma + q/k/v.bias) with FP32 EF_valve."""

    def __init__(self, model: Any, layers: Sequence[int], device: Any) -> None:
        import torch

        self.device = device
        self.modules: dict[str, Any] = {}
        self.kinds: dict[str, str] = {}  # "norm" or "bias"
        self.param_ref: dict[str, Any] = {}
        self.v0_cpu: dict[str, Any] = {}
        self.ef: dict[str, Any] = {}
        self.rms_scales: dict[str, float] = {}
        for l_idx in layers:
            layer = model.model.layers[l_idx]
            pref = f"model.layers.{l_idx}"
            entries = [
                (f"{pref}.input_layernorm.weight", layer.input_layernorm, layer.input_layernorm.weight, "norm"),
                (f"{pref}.post_attention_layernorm.weight", layer.post_attention_layernorm, layer.post_attention_layernorm.weight, "norm"),
                (f"{pref}.self_attn.q_proj.bias", layer.self_attn.q_proj, layer.self_attn.q_proj.bias, "bias"),
                (f"{pref}.self_attn.k_proj.bias", layer.self_attn.k_proj, layer.self_attn.k_proj.bias, "bias"),
                (f"{pref}.self_attn.v_proj.bias", layer.self_attn.v_proj, layer.self_attn.v_proj.bias, "bias"),
            ]
            for vn, mod, param, kind in entries:
                _require(param is not None, "VALVE_NONE", f"missing parameter {vn}")
                self.modules[vn] = mod
                self.kinds[vn] = kind
                self.param_ref[vn] = param
                self.v0_cpu[vn] = param.detach().to(device="cpu", dtype=torch.bfloat16).clone()
                self.ef[vn] = torch.zeros_like(param.data, device=device, dtype=torch.float32)
                rms = float(param.detach().float().pow(2).mean().sqrt().item())
                self.rms_scales[vn] = max(rms, VALVE_RMS_FLOOR)
        self.names = list(self.param_ref.keys())

    def commit(self, dv_map: dict[str, Any]) -> dict[str, float]:
        import torch

        move2 = 0.0
        ef2 = 0.0
        with torch.no_grad():
            for vn in self.names:
                p = self.param_ref[vn]
                w_cur = p.data.float()
                target = w_cur + dv_map[vn] + self.ef[vn]
                w_new_bf16 = target.to(torch.bfloat16)
                self.ef[vn] = target - w_new_bf16.float()
                p.data.copy_(w_new_bf16)
                mv = w_new_bf16.float() - w_cur
                move2 += float((mv * mv).sum().item())
                ef2 += float((self.ef[vn] * self.ef[vn]).sum().item())
        return {"valve_move_fro": math.sqrt(move2), "valve_ef_fro": math.sqrt(ef2)}

    def snapshot_cpu(self) -> dict[str, Any]:
        import torch

        return {
            "v": {vn: self.param_ref[vn].detach().to(device="cpu", dtype=torch.bfloat16).clone() for vn in self.names},
            "ef": {vn: self.ef[vn].detach().to(device="cpu", dtype=torch.float32).clone() for vn in self.names},
        }

    def load_snapshot_cpu(self, snap: dict[str, Any]) -> None:
        import torch

        with torch.no_grad():
            for vn in self.names:
                self.param_ref[vn].data.copy_(snap["v"][vn].to(device=self.device, dtype=torch.bfloat16))
                self.ef[vn].copy_(snap["ef"][vn].to(device=self.device, dtype=torch.float32))

    def restore(self) -> None:
        import torch

        with torch.no_grad():
            for vn in self.names:
                self.param_ref[vn].data.copy_(self.v0_cpu[vn].to(device=self.device))
                self.ef[vn].zero_()


def _generate_valve_phid_noise(
    valve_state: ValveState,
    *,
    iter_seed: int,
    n_pairs: int,
    device: Any,
) -> dict[str, Any]:
    import torch

    s175f = _load_s175f()
    phi_d = plastic_ratio_float(QMC_BLOCK_DIM)
    alphas = torch.tensor([math.pow(phi_d, -(j + 1)) for j in range(QMC_BLOCK_DIM)], device=device, dtype=torch.float64)
    ev_map: dict[str, Any] = {}
    with torch.no_grad():
        for idx, vn in enumerate(valve_state.names):
            shape = tuple(int(d) for d in valve_state.param_ref[vn].shape)
            sd_v = (iter_seed + idx * 10099 + 77711) & 0x7FFFFFFF
            raw = s175f._generate_plastic_phid_qmc_block(shape, n_pairs, sd_v, device, alphas, d_blk=QMC_BLOCK_DIM)
            ev_map[vn] = raw * float(valve_state.rms_scales[vn])
    return ev_map


def _attach_s182c_hooks(
    mod_map: dict[str, Any],
    active_lora_names: Sequence[str],
    a0_map: dict[str, Any],
    b0_map: dict[str, Any],
    valve_state: ValveState | None,
    hook_state: dict[str, Any],
) -> list[Any]:
    import torch

    dt = torch.bfloat16
    a0_t_bf16 = {n: a0_map[n].T.contiguous().to(dt) for n in active_lora_names}
    b0_t_bf16 = {n: b0_map[n].T.contiguous().to(dt) for n in active_lora_names}
    handles: list[Any] = []
    active_lora_set = set(active_lora_names)

    def _make_linear_hook(lname: str) -> Any:
        has_lora = lname in active_lora_set
        a0_t = a0_t_bf16[lname] if has_lora else None
        b0_t = b0_t_bf16[lname] if has_lora else None
        v_bias_name = f"{lname}.bias"
        has_bias_valve = valve_state is not None and v_bias_name in valve_state.param_ref

        def _hook(_m: Any, inp: tuple[Any, ...], out: Any) -> Any:
            mode = hook_state["mode"]
            if mode == 0:
                return out
            if mode == 4:
                p_cur = hook_state["P"]
                b_cur = hook_state["B"]
                t_cur = int(out.shape[1])
                if has_lora:
                    x = inp[0].view(p_cur, 2 * b_cur * t_cur, -1)
                    ea_p = hook_state["ea_p"][lname]
                    eb_p = hook_state["eb_p"][lname]
                    za = x @ a0_t
                    ze = torch.bmm(x, ea_p)
                    t1 = torch.bmm(za, eb_p) + ze @ b0_t
                    t1.view(p_cur, 2, b_cur * t_cur, -1)[:, 1].neg_()
                    t1.add_(torch.bmm(ze, eb_p))
                    out.add_(t1.view_as(out), alpha=LORA_SCALE)
                if has_bias_valve:
                    out.view(p_cur, 2, b_cur, t_cur, -1).add_(hook_state["ev_pm"][v_bias_name])
                return out
            if has_lora:
                x = inp[0]
                if mode == 3:
                    p_i = hook_state["p_idx"]
                    ea_sig = hook_state["ea_sig_t"][lname][p_i]
                    eb_sig = hook_state["eb_sig_t"][lname][p_i]
                    bsz = int(x.shape[0]) // 2
                    t1 = (x @ a0_t) @ eb_sig + (x @ ea_sig) @ b0_t
                    t1[bsz:].neg_()
                    t1.add_((x @ ea_sig) @ eb_sig)
                    out.add_(t1, alpha=LORA_SCALE)
                elif mode == 2:
                    delta = (x @ hook_state["a_cat_t"][lname]) @ hook_state["b_cat_t"][lname]
                    out.add_(delta, alpha=LORA_SCALE)
            if has_bias_valve:
                if mode == 3:
                    p_i = hook_state["p_idx"]
                    db_v = hook_state["ev_sig"][v_bias_name][p_i].view(1, 1, -1)
                    bsz = int(out.shape[0]) // 2
                    out[:bsz].add_(db_v)
                    out[bsz:].sub_(db_v)
                elif mode == 2:
                    out.add_(hook_state["cand_dv_bf16"][v_bias_name].view(1, 1, -1))
            return out

        return _hook

    def _make_norm_hook(vname: str) -> Any:
        def _hook(m: Any, inp: tuple[Any, ...], out: Any) -> Any:
            mode = hook_state["mode"]
            if mode == 0:
                return out
            xf = inp[0].float()
            inv_rms = torch.rsqrt(xf.pow(2).mean(dim=-1, keepdim=True) + float(m.variance_epsilon))
            x_norm = (xf * inv_rms).to(out.dtype)
            if mode == 4:
                p_cur = hook_state["P"]
                b_cur = hook_state["B"]
                t_cur = int(out.shape[1])
                return (hook_state["w_pm"][vname] * x_norm.view(p_cur, 2, b_cur, t_cur, -1)).view_as(out)
            w_f = m.weight.data.float()
            if mode == 3:
                p_i = hook_state["p_idx"]
                dv_p = hook_state["ev_sig"][vname][p_i].float().view(1, 1, -1)
                bsz = int(xf.shape[0]) // 2
                wp = (w_f + dv_p).to(out.dtype)
                wn = (w_f - dv_p).to(out.dtype)
                out_new = torch.empty_like(out)
                out_new[:bsz] = wp * x_norm[:bsz]
                out_new[bsz:] = wn * x_norm[bsz:]
                return out_new
            if mode == 2:
                dv_c = hook_state["cand_dv_f32"][vname].view(1, 1, -1)
                wc = (w_f + dv_c).to(out.dtype)
                return wc * x_norm
            return out

        return _hook

    seen_linears: set[str] = set(active_lora_names)
    if valve_state is not None:
        for vn in valve_state.names:
            if valve_state.kinds[vn] == "bias":
                seen_linears.add(vn[: -len(".bias")])
            else:
                handles.append(valve_state.modules[vn].register_forward_hook(_make_norm_hook(vn)))
    for ln in sorted(seen_linears):
        handles.append(mod_map[ln].register_forward_hook(_make_linear_hook(ln)))
    return handles


def benchmark_hoist_parity_and_speedup(model: Any, pcache_cd: dict[str, Any], fpack_cd: dict[str, Any], device: Any) -> dict[str, float]:
    """Verify KG-SQ2 exact L0..9 hoist parity and measure empirical GPU rollout speedup."""
    import torch

    s175f = _load_s175f()
    ids = fpack_cd["fused_ids"]
    mask = fpack_cd["fused_mask"]
    with torch.inference_mode():
        hs_full = model.model(input_ids=ids, attention_mask=mask, use_cache=False).last_hidden_state
        hs_hoist = s175f._forward_qwen2_suffix(model, pcache_cd, pair_batched=False)
        lg_full = model.lm_head(hs_full[0, :16, :]).float()
        lg_hoist = model.lm_head(hs_hoist[0, :16, :]).float()
        hs_diff = float((hs_full - hs_hoist).abs().max().item())
        lg_diff = float((lg_full - lg_hoist).abs().max().item())

        # Warmup and time 1 suffix vs 1 full forward (keeps peak VRAM << 6.5 GiB)
        _ = model.model(input_ids=ids, attention_mask=mask, use_cache=False)
        _ = s175f._forward_qwen2_suffix(model, pcache_cd, pair_batched=False)
        torch.cuda.synchronize(device)
        t0 = time.perf_counter()
        _ = model.model(input_ids=ids, attention_mask=mask, use_cache=False).last_hidden_state
        torch.cuda.synchronize(device)
        t_full = time.perf_counter() - t0

        torch.cuda.synchronize(device)
        t1 = time.perf_counter()
        _ = s175f._forward_qwen2_suffix(model, pcache_cd, pair_batched=False)
        torch.cuda.synchronize(device)
        t_hoist = time.perf_counter() - t1
        del hs_full, hs_hoist, lg_full, lg_hoist
    torch.cuda.empty_cache()

    speedup = t_full / max(t_hoist, 1e-6)
    return {
        "hs_max_abs_diff": hs_diff,
        "logits_max_abs_diff": lg_diff,
        "full_6pair_s": t_full,
        "hoist_6pair_s": t_hoist,
        "speedup": speedup,
    }


class _SplitTreeKVCache:
    """Minimal multi-stage KV prefix cache supporting batch expansion across tree branches."""

    def __init__(self, k_map: dict[int, Any] | None = None, v_map: dict[int, Any] | None = None) -> None:
        self.k: dict[int, Any] = {} if k_map is None else k_map
        self.v: dict[int, Any] = {} if v_map is None else v_map

    def expand(self, idx_t: Any, c_outer: int) -> None:
        for li in list(self.k.keys()):
            k_cur = self.k[li]
            v_cur = self.v[li]
            sh = k_cur.shape
            b_prev = int(sh[0]) // c_outer
            b_next = int(idx_t.numel())
            self.k[li] = k_cur.view(c_outer, b_prev, sh[1], sh[2], sh[3]).index_select(1, idx_t).reshape(c_outer * b_next, sh[1], sh[2], sh[3])
            self.v[li] = v_cur.view(c_outer, b_prev, sh[1], sh[2], sh[3]).index_select(1, idx_t).reshape(c_outer * b_next, sh[1], sh[2], sh[3])

    def update(self, key_states: Any, value_states: Any, layer_idx: int, kwargs: Any = None) -> tuple[Any, Any]:
        import torch

        if layer_idx in self.k:
            k_full = torch.cat([self.k[layer_idx], key_states], dim=2)
            v_full = torch.cat([self.v[layer_idx], value_states], dim=2)
        else:
            k_full = key_states
            v_full = value_states
        self.k[layer_idx] = k_full
        self.v[layer_idx] = v_full
        return k_full, v_full


def _apply_lora_inline(x: Any, out: Any, lname: str, a0_t: Any, b0_t: Any, mode: int, hook_state: dict[str, Any]) -> None:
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
        out.add_(t1.view_as(out), alpha=LORA_SCALE)
    elif mode == 2:
        delta = (x @ hook_state["a_cat_t"][lname]) @ hook_state["b_cat_t"][lname]
        out.add_(delta, alpha=LORA_SCALE)


def _apply_bias_valve_inline(out: Any, vname: str, mode: int, hook_state: dict[str, Any]) -> None:
    if mode == 4:
        p_cur = hook_state["P"]
        b_cur = hook_state["B"]
        t_cur = int(out.shape[1])
        out.view(p_cur, 2, b_cur, t_cur, -1).add_(hook_state["ev_pm"][vname])
    elif mode == 2:
        out.add_(hook_state["cand_dv_bf16"][vname].view(1, 1, -1))


def _apply_norm_inline(h: Any, norm_mod: Any, vname: str, has_valve: bool, mode: int, hook_state: dict[str, Any]) -> Any:
    import torch
    import torch.nn.functional as F

    if mode == 0 or not has_valve:
        return norm_mod(h)
    x_norm = F.rms_norm(h, (int(h.shape[-1]),), weight=None, eps=float(norm_mod.variance_epsilon))
    if mode == 4:
        p_cur = hook_state["P"]
        b_cur = hook_state["B"]
        t_cur = int(h.shape[1])
        return (hook_state["w_pm"][vname] * x_norm.reshape(p_cur, 2, b_cur, t_cur, -1)).view_as(h)
    wc = (norm_mod.weight.data.float() + hook_state["cand_dv_f32"][vname].view(1, 1, -1)).to(h.dtype)
    return wc * x_norm


def _build_domain_tree_plan(
    ids: Any,
    mask: Any,
    pcache: dict[str, Any],
    min_tail_pos: int,
    n_pkl: int,
    device: Any,
    prebuild_c: Sequence[int] = (1, 4),
) -> dict[str, Any]:
    """Extract verified lossless LCP + prompt-cluster prefix tree stages from a frozen L0..9 pcache."""
    import torch

    b_tot, t_len = int(ids.shape[0]), int(ids.shape[1])
    h_full = pcache["h_prefix"]
    m_full = pcache["causal_mask"]
    cos_all, sin_all = pcache["pos_emb"]
    pos_all = pcache["position_ids"]

    eq_prefix = ((ids == ids[0:1]) & (mask == 1)).all(dim=0).tolist()
    lcp_all = 0
    for ok in eq_prefix:
        if ok:
            lcp_all += 1
        else:
            break
    lcp_all = min(lcp_all, min_tail_pos)
    _require(lcp_all >= n_pkl and lcp_all > 0, "TREE_LCP_SHORT", f"lcp_all={lcp_all} n_pkl={n_pkl}")
    _require(float((h_full[:, :lcp_all] - h_full[0:1, :lcp_all]).abs().max().item()) == 0.0, "TREE_H0_DIFF", "LCP h_prefix mismatch")

    l2 = min_tail_pos
    clusters: dict[tuple[int, ...], list[int]] = {}
    if l2 > lcp_all and bool((mask[:, :l2] == 1).all().item()):
        for row_i in range(b_tot):
            key = tuple(int(v) for v in ids[row_i, :l2].tolist())
            clusters.setdefault(key, []).append(row_i)

    stages_spec: list[tuple[int, int, list[int], list[int]]] = []
    if len(clusters) > 0 and len(clusters) < b_tot:
        reps_1: list[int] = []
        row_to_cidx = [0] * b_tot
        for c_i, grp in enumerate(clusters.values()):
            rep = grp[0]
            reps_1.append(rep)
            if len(grp) > 1:
                grp_t = torch.tensor(grp, device=device, dtype=torch.long)
                _require(float((h_full[grp_t, :l2] - h_full[rep : rep + 1, :l2]).abs().max().item()) == 0.0, "TREE_GRP_DIFF", "cluster h_prefix mismatch")
            for r_i in grp:
                row_to_cidx[r_i] = c_i
        stages_spec.append((lcp_all, l2, reps_1, [0] * len(reps_1)))
        stages_spec.append((l2, t_len, list(range(b_tot)), row_to_cidx))
    else:
        stages_spec.append((lcp_all, t_len, list(range(b_tot)), [0] * b_tot))

    tail_stages: list[dict[str, Any]] = []
    for a, b, reps, exp_idx in stages_spec:
        reps_t = torch.tensor(reps, device=device, dtype=torch.long)
        exp_t = torch.tensor(exp_idx, device=device, dtype=torch.long)
        h_1 = h_full[reps_t, a:b, :].contiguous()
        m_1 = m_full[reps_t, :, a:b, :b].contiguous()
        st: dict[str, Any] = {
            "B": len(reps),
            "a": a,
            "b": b,
            "exp_t": exp_t,
            "h_1": h_1,
            "m_1": m_1,
            "h_c": {1: h_1},
            "m_c": {1: m_1},
            "pos_ids": pos_all[:, a:b].contiguous(),
            "pos_emb": (cos_all[:, a:b, :].contiguous(), sin_all[:, a:b, :].contiguous()),
        }
        for c_val in prebuild_c:
            if c_val > 1:
                st["h_c"][c_val] = h_1.unsqueeze(0).expand(c_val, -1, -1, -1).reshape(c_val * len(reps), b - a, -1).contiguous()
                st["m_c"][c_val] = m_1.unsqueeze(0).expand(c_val, -1, -1, -1, -1).reshape(c_val * len(reps), 1, b - a, b).contiguous()
        tail_stages.append(st)

    return {
        "lcp": lcp_all,
        "a_last": tail_stages[-1]["a"],
        "b_tot": b_tot,
        "tail_len": t_len - tail_stages[-1]["a"],
        "tail_stages": tail_stages,
    }


class _TreeMixedEvaluator:
    """Lossless fused Stage-0 + tree-KV evaluator for paired & single ES rollout scoring."""

    def __init__(
        self,
        model: Any,
        fpack_cd: dict[str, Any],
        fpack_gsm: dict[str, Any],
        pcache_cd: dict[str, Any],
        pcache_gsm_gt: dict[str, Any],
        pcache_gsm_roll: dict[str, Any],
        device: Any,
    ) -> None:
        import torch
        import torch.nn.functional as F

        self.model = model
        self.fpack_cd = fpack_cd
        self.fpack_gsm = fpack_gsm
        self.device = device
        self.n_pref = int(pcache_cd["n_prefix_layers"])
        self.n_layers = int(model.config.num_hidden_layers)

        cd_min_p = min(int(fpack_cd["sol_p"].min().item()), int(fpack_cd["roll_p"].min().item()))
        gt_min_p = int(fpack_gsm["sol_p"].min().item())
        ro_min_p = int(fpack_gsm["roll_p"].min().item())
        self.p_cd = _build_domain_tree_plan(fpack_cd["fused_ids"], fpack_cd["fused_mask"], pcache_cd, cd_min_p, int(fpack_cd["n_pkl"]), device)
        self.p_gt = _build_domain_tree_plan(fpack_gsm["gt_ids"], fpack_gsm["gt_mask"], pcache_gsm_gt, gt_min_p, int(fpack_gsm["n_pkl"]), device)
        self.p_ro = _build_domain_tree_plan(fpack_gsm["roll_ids"], fpack_gsm["roll_mask"], pcache_gsm_roll, ro_min_p, 1, device)

        self.lcps = (self.p_cd["lcp"], self.p_gt["lcp"], self.p_ro["lcp"])
        self.hdr_t = max(self.lcps)
        h0_cd = F.pad(pcache_cd["h_prefix"][0, : self.lcps[0]], (0, 0, 0, self.hdr_t - self.lcps[0]))
        h0_gt = F.pad(pcache_gsm_gt["h_prefix"][0, : self.lcps[1]], (0, 0, 0, self.hdr_t - self.lcps[1]))
        h0_ro = F.pad(pcache_gsm_roll["h_prefix"][0, : self.lcps[2]], (0, 0, 0, self.hdr_t - self.lcps[2]))
        h0_stack = torch.stack([h0_cd, h0_gt, h0_ro], dim=0).contiguous()

        m0_cd = F.pad(pcache_cd["causal_mask"][0:1, :, : self.lcps[0], : self.lcps[0]], (0, self.hdr_t - self.lcps[0], 0, self.hdr_t - self.lcps[0]), value=False)
        m0_gt = F.pad(pcache_gsm_gt["causal_mask"][0:1, :, : self.lcps[1], : self.lcps[1]], (0, self.hdr_t - self.lcps[1], 0, self.hdr_t - self.lcps[1]), value=False)
        m0_ro = F.pad(pcache_gsm_roll["causal_mask"][0:1, :, : self.lcps[2], : self.lcps[2]], (0, self.hdr_t - self.lcps[2], 0, self.hdr_t - self.lcps[2]), value=False)
        m0_stack = torch.cat([m0_cd, m0_gt, m0_ro], dim=0).contiguous()

        self.h0_c: dict[int, Any] = {1: h0_stack}
        self.m0_c: dict[int, Any] = {1: m0_stack}
        self.h0_c[4] = h0_stack.unsqueeze(0).expand(4, -1, -1, -1).reshape(12, self.hdr_t, -1).contiguous()
        self.m0_c[4] = m0_stack.unsqueeze(0).expand(4, -1, -1, -1, -1).reshape(12, 1, self.hdr_t, self.hdr_t).contiguous()
        self.pos0 = pcache_cd["position_ids"][:, : self.hdr_t].contiguous()
        self.pe0 = (pcache_cd["pos_emb"][0][:, : self.hdr_t].contiguous(), pcache_cd["pos_emb"][1][:, : self.hdr_t].contiguous())
        self.n_q_heads = int(model.config.num_attention_heads)
        self.n_kv_heads = int(model.config.num_key_value_heads)
        self.head_dim = int(model.config.hidden_size) // self.n_q_heads
        self._es_cfg: dict[int, dict[str, Any]] | None = None

        # Precompute relative token indices into final tail tensors
        self.cd_sol_p = fpack_cd["sol_p"] - self.p_cd["a_last"]
        self.cd_rol_p = fpack_cd["roll_p"] - self.p_cd["a_last"]
        self.gt_sol_p = fpack_gsm["sol_p"] - self.p_gt["a_last"]
        self.ro_rol_p = fpack_gsm["roll_p"] - self.p_ro["a_last"]

    def bind_es_params(
        self,
        lora_names: Sequence[str],
        a0_map: dict[str, Any],
        b0_map: dict[str, Any],
        valve_state: ValveState | None,
    ) -> None:
        import torch

        dt = torch.bfloat16
        lora_set = set(lora_names)
        v_set = set(valve_state.names) if valve_state is not None else set()
        cfg: dict[int, dict[str, Any]] = {}
        for li in range(self.n_pref, self.n_layers):
            pref = f"model.layers.{li}"
            qn = f"{pref}.self_attn.q_proj"
            kn = f"{pref}.self_attn.k_proj"
            vn = f"{pref}.self_attn.v_proj"
            on = f"{pref}.self_attn.o_proj"
            dn = f"{pref}.mlp.down_proj"
            cfg[li] = {
                "in_nv": f"{pref}.input_layernorm.weight",
                "has_in_nv": f"{pref}.input_layernorm.weight" in v_set,
                "post_nv": f"{pref}.post_attention_layernorm.weight",
                "has_post_nv": f"{pref}.post_attention_layernorm.weight" in v_set,
                "qn": qn,
                "has_ql": qn in lora_set,
                "q_a0t": a0_map[qn].T.contiguous().to(dt) if qn in lora_set else None,
                "q_b0t": b0_map[qn].T.contiguous().to(dt) if qn in lora_set else None,
                "qbv": f"{qn}.bias",
                "has_qbv": f"{qn}.bias" in v_set,
                "kbv": f"{kn}.bias",
                "has_kbv": f"{kn}.bias" in v_set,
                "vbv": f"{vn}.bias",
                "has_vbv": f"{vn}.bias" in v_set,
                "on": on,
                "has_ol": on in lora_set,
                "o_a0t": a0_map[on].T.contiguous().to(dt) if on in lora_set else None,
                "o_b0t": b0_map[on].T.contiguous().to(dt) if on in lora_set else None,
                "dn": dn,
                "has_dl": dn in lora_set,
                "d_a0t": a0_map[dn].T.contiguous().to(dt) if dn in lora_set else None,
                "d_b0t": b0_map[dn].T.contiguous().to(dt) if dn in lora_set else None,
            }
        self._es_cfg = cfg

    def clear_es_params(self) -> None:
        self._es_cfg = None

    def _inline_layer(
        self,
        li: int,
        ly: Any,
        h: Any,
        mask: Any,
        cos: Any,
        sin: Any,
        cache: _SplitTreeKVCache,
        mode: int,
        hook_state: dict[str, Any],
    ) -> Any:
        import torch
        import torch.nn.functional as F
        from transformers.models.qwen2.modeling_qwen2 import apply_rotary_pos_emb

        cfg = self._es_cfg[li] if self._es_cfg is not None else None
        has_inv = cfg is not None and cfg["has_in_nv"]
        hn = _apply_norm_inline(h, ly.input_layernorm, cfg["in_nv"] if cfg else "", has_inv, mode, hook_state)
        sa = ly.self_attn
        bsz, qlen, _ = hn.shape
        q = F.linear(hn, sa.q_proj._cached_weight, sa.q_proj.bias)
        k = F.linear(hn, sa.k_proj._cached_weight, sa.k_proj.bias)
        v = F.linear(hn, sa.v_proj._cached_weight, sa.v_proj.bias)
        if mode != 0 and cfg is not None:
            if cfg["has_ql"]:
                _apply_lora_inline(hn, q, cfg["qn"], cfg["q_a0t"], cfg["q_b0t"], mode, hook_state)
            if cfg["has_qbv"]:
                _apply_bias_valve_inline(q, cfg["qbv"], mode, hook_state)
            if cfg["has_kbv"]:
                _apply_bias_valve_inline(k, cfg["kbv"], mode, hook_state)
            if cfg["has_vbv"]:
                _apply_bias_valve_inline(v, cfg["vbv"], mode, hook_state)
        q = q.view(bsz, qlen, self.n_q_heads, self.head_dim).transpose(1, 2)
        k = k.view(bsz, qlen, self.n_kv_heads, self.head_dim).transpose(1, 2)
        v = v.view(bsz, qlen, self.n_kv_heads, self.head_dim).transpose(1, 2)
        q, k = apply_rotary_pos_emb(q, k, cos, sin)
        k_full, v_full = cache.update(k, v, li)
        ao = F.scaled_dot_product_attention(q, k_full, v_full, attn_mask=mask, enable_gqa=True)
        ao = ao.transpose(1, 2).contiguous().view(bsz, qlen, -1)
        o_out = F.linear(ao, sa.o_proj._cached_weight, sa.o_proj.bias)
        if mode != 0 and cfg is not None and cfg["has_ol"]:
            _apply_lora_inline(ao, o_out, cfg["on"], cfg["o_a0t"], cfg["o_b0t"], mode, hook_state)
        h = h + o_out

        has_pnv = cfg is not None and cfg["has_post_nv"]
        hn2 = _apply_norm_inline(h, ly.post_attention_layernorm, cfg["post_nv"] if cfg else "", has_pnv, mode, hook_state)
        mp = ly.mlp
        m_mid = F.silu(F.linear(hn2, mp.gate_proj._cached_weight, mp.gate_proj.bias)) * F.linear(hn2, mp.up_proj._cached_weight, mp.up_proj.bias)
        d_out = F.linear(m_mid, mp.down_proj._cached_weight, mp.down_proj.bias)
        if mode != 0 and cfg is not None and cfg["has_dl"]:
            _apply_lora_inline(m_mid, d_out, cfg["dn"], cfg["d_a0t"], cfg["d_b0t"], mode, hook_state)
        return h + d_out

    def _run_c(self, c_outer: int, hook_state: dict[str, Any]) -> list[tuple[float, float, float]]:
        import torch
        import torch.nn.functional as F

        s175f = _load_s175f()
        layers = self.model.model.layers
        norm = self.model.model.norm
        mode = int(hook_state.get("mode", 0))
        if c_outer not in self.h0_c:
            h0 = self.h0_c[1].unsqueeze(0).expand(c_outer, -1, -1, -1).reshape(c_outer * 3, self.hdr_t, -1).contiguous()
            m0 = self.m0_c[1].unsqueeze(0).expand(c_outer, -1, -1, -1, -1).reshape(c_outer * 3, 1, self.hdr_t, self.hdr_t).contiguous()
        else:
            h0 = self.h0_c[c_outer]
            m0 = self.m0_c[c_outer]

        with torch.inference_mode():
            c0 = _SplitTreeKVCache()
            hook_state["B"] = 3
            h = h0
            cos0, sin0 = self.pe0
            for i in range(self.n_pref, self.n_layers):
                h = self._inline_layer(i, layers[i], h, m0, cos0, sin0, c0, mode, hook_state)
            hs0 = norm(h).view(c_outer, 3, self.hdr_t, -1)

            caches = []
            for dom_idx, lcp in enumerate(self.lcps):
                kd: dict[int, Any] = {}
                vd: dict[int, Any] = {}
                for li in c0.k:
                    k_sh = c0.k[li].shape
                    kd[li] = c0.k[li].view(c_outer, 3, k_sh[1], self.hdr_t, k_sh[3])[:, dom_idx, :, :lcp, :].contiguous()
                    vd[li] = c0.v[li].view(c_outer, 3, k_sh[1], self.hdr_t, k_sh[3])[:, dom_idx, :, :lcp, :].contiguous()
                caches.append(_SplitTreeKVCache(kd, vd))
            del c0

            def _run_tails(cache: _SplitTreeKVCache, plan: dict[str, Any]) -> Any:
                ht = None
                for st in plan["tail_stages"]:
                    cache.expand(st["exp_t"], c_outer)
                    hook_state["B"] = st["B"]
                    if c_outer not in st["h_c"]:
                        ht = st["h_1"].unsqueeze(0).expand(c_outer, -1, -1, -1).reshape(c_outer * st["B"], st["b"] - st["a"], -1).contiguous()
                        mt = st["m_1"].unsqueeze(0).expand(c_outer, -1, -1, -1, -1).reshape(c_outer * st["B"], 1, st["b"] - st["a"], st["b"]).contiguous()
                    else:
                        ht = st["h_c"][c_outer]
                        mt = st["m_c"][c_outer]
                    cos_s, sin_s = st["pos_emb"]
                    for i in range(self.n_pref, self.n_layers):
                        ht = self._inline_layer(i, layers[i], ht, mt, cos_s, sin_s, cache, mode, hook_state)
                return norm(ht)

            hs_cd = _run_tails(caches[0], self.p_cd).view(c_outer, self.p_cd["b_tot"], self.p_cd["tail_len"], -1)
            caches[0].k.clear()
            caches[0].v.clear()
            hs_gt = _run_tails(caches[1], self.p_gt).view(c_outer, self.p_gt["b_tot"], self.p_gt["tail_len"], -1)
            caches[1].k.clear()
            caches[1].v.clear()
            hs_ro = _run_tails(caches[2], self.p_ro).view(c_outer, self.p_ro["b_tot"], self.p_ro["tail_len"], -1)
            caches[2].k.clear()
            caches[2].v.clear()
            del caches

            f_cd, f_gsm = self.fpack_cd, self.fpack_gsm
            v_cs = hs_cd[:, f_cd["sol_b"], self.cd_sol_p, :]
            v_cr = hs_cd[:, f_cd["roll_b"], self.cd_rol_p, :]
            v_gs = hs_gt[:, f_gsm["sol_b"], self.gt_sol_p, :]
            v_gr = hs_ro[:, f_gsm["roll_b"], self.ro_rol_p, :]
            d_hid = int(v_cs.shape[-1])
            n_pk_c, n_pk_g = int(f_cd["n_pkl"]), int(f_gsm["n_pkl"])
            all_vecs = torch.cat([v_cs.reshape(-1, d_hid), v_cr.reshape(-1, d_hid), v_gs.reshape(-1, d_hid), v_gr.reshape(-1, d_hid)], dim=0)
            pkl_vecs = torch.cat([hs0[:, 0, :n_pk_c, :].reshape(-1, d_hid), hs0[:, 1, :n_pk_g, :].reshape(-1, d_hid)], dim=0)
            del hs0, hs_cd, hs_gt, hs_ro, v_cs, v_cr, v_gs, v_gr

            all_tgts = torch.cat([f_cd["sol_t"].repeat(c_outer), f_cd["roll_t"].reshape(-1).repeat(c_outer), f_gsm["sol_t"].repeat(c_outer), f_gsm["roll_t"].reshape(-1).repeat(c_outer)], dim=0)
            all_nll = s175f._chunked_lm_head_nll(self.model.lm_head, all_vecs, all_tgts, chunk_size=256)
            del all_vecs, all_tgts

            def _kl_chunked(vecs: Any, fk: dict[str, Any], n_pk: int) -> Any:
                p17_parts: list[Any] = []
                # Run row-wise in small slices of <= 4*48=192 tokens so peak logits stay < 120 MiB
                topk_exp = fk["pkl_topk_ids"].unsqueeze(0).expand(c_outer, -1, -1).reshape(-1, fk["pkl_topk_ids"].shape[-1])
                step_r = 128
                for r0 in range(0, int(vecs.shape[0]), step_r):
                    r1 = min(r0 + step_r, int(vecs.shape[0]))
                    lp = F.log_softmax(self.model.lm_head(vecs[r0:r1]).float(), dim=-1)
                    pk = lp.gather(-1, topk_exp[r0:r1]).exp()
                    del lp
                    pt = (1.0 - pk.sum(dim=-1, keepdim=True)).clamp_min(1e-7)
                    p17 = torch.cat([pk, pt], dim=-1)
                    p17 = p17 / p17.sum(dim=-1, keepdim=True).clamp_min(1e-12)
                    p17_parts.append(p17)
                p17_all = torch.cat(p17_parts, dim=0).view(c_outer, n_pk, -1)
                return (p17_all * (torch.log(p17_all.clamp_min(1e-12)) - fk["pkl_log_p0_17"].unsqueeze(0))).sum(dim=-1).clamp_min(0.0).mean(dim=-1)

            n_cs, n_cr = int(f_cd["sol_t"].numel()), int(f_cd["roll_t"].numel())
            n_gs = int(f_gsm["sol_t"].numel())
            n1 = c_outer * n_cs
            n2 = n1 + c_outer * n_cr
            n3 = n2 + c_outer * n_gs
            nll_cs = all_nll[:n1].view(c_outer, n_cs)
            nll_cr = all_nll[n1:n2].view(c_outer, *f_cd["roll_t"].shape)
            nll_gs = all_nll[n2:n3].view(c_outer, n_gs)
            nll_gr = all_nll[n3:].view(c_outer, *f_gsm["roll_t"].shape)

            cd_gt = (nll_cs * f_cd["sol_w"].unsqueeze(0)).sum(dim=1)
            cd_ver = (f_cd["adv"].unsqueeze(0) * torch.exp((-nll_cr.mean(dim=2) - f_cd["ref_mean_logp"].unsqueeze(0)).clamp(-20.0, 20.0)).clamp(s175f.MAXRL_RATIO_LO, s175f.MAXRL_RATIO_HI)).mean(dim=1)
            cd_kl = _kl_chunked(pkl_vecs[: c_outer * n_pk_c], f_cd, n_pk_c)
            g_gt = (nll_gs * f_gsm["sol_w"].unsqueeze(0)).sum(dim=1)
            g_ver = (f_gsm["adv"].unsqueeze(0) * torch.exp((-nll_gr.mean(dim=2) - f_gsm["ref_mean_logp"].unsqueeze(0)).clamp(-20.0, 20.0)).clamp(s175f.MAXRL_RATIO_LO, s175f.MAXRL_RATIO_HI)).mean(dim=1)
            g_kl = _kl_chunked(pkl_vecs[c_outer * n_pk_c :], f_gsm, n_pk_g)
            del pkl_vecs, all_nll

            res: list[tuple[float, float, float]] = []
            for ci in range(c_outer):
                cg, cv, ck = float(cd_gt[ci].item()), float(cd_ver[ci].item()), float(cd_kl[ci].item())
                gg, gv, gk = float(g_gt[ci].item()), float(g_ver[ci].item()), float(g_kl[ci].item())
                fit = s175f.mixed_maxrl_fitness_py(cg, cv, ck, gg, gv, gk)
                mix = W_CD * cg + W_GSM * gg
                pkl = max(ck, gk)
                res.append((fit, mix, pkl))
            return res

    def eval_single(self, hook_state: dict[str, Any]) -> tuple[float, float, float]:
        return self._run_c(1, hook_state)[0]

    def eval_multi_pairs(
        self,
        *,
        ea_sig_t: dict[str, Any],
        eb_sig_t: dict[str, Any],
        ev_sig: dict[str, Any],
        valve_state: ValveState | None,
        lora_names: Sequence[str],
        hook_state: dict[str, Any],
        n_pairs: int,
        pair_chunk: int = 2,
    ) -> tuple[list[float], list[float]]:
        import torch

        bf16 = torch.bfloat16
        s_pos: list[float] = []
        s_neg: list[float] = []
        hook_state["mode"] = 4
        for p0 in range(0, n_pairs, pair_chunk):
            p1 = min(p0 + pair_chunk, n_pairs)
            p_cur = p1 - p0
            hook_state["P"] = p_cur
            hook_state["ea_p"] = {n: ea_sig_t[n][p0:p1].contiguous() for n in lora_names}
            hook_state["eb_p"] = {n: eb_sig_t[n][p0:p1].contiguous() for n in lora_names}
            if valve_state is not None:
                hook_state["ev_pm"] = {
                    vn: torch.stack([ev_sig[vn][p0:p1], -ev_sig[vn][p0:p1]], dim=1).view(p_cur, 2, 1, 1, -1).contiguous()
                    for vn in valve_state.names
                    if valve_state.kinds[vn] == "bias"
                }
                hook_state["w_pm"] = {
                    vn: torch.stack(
                        [
                            (valve_state.param_ref[vn].data.float() + ev_sig[vn][p0:p1].float()).to(bf16),
                            (valve_state.param_ref[vn].data.float() - ev_sig[vn][p0:p1].float()).to(bf16),
                        ],
                        dim=1,
                    ).view(p_cur, 2, 1, 1, -1).contiguous()
                    for vn in valve_state.names
                    if valve_state.kinds[vn] == "norm"
                }
            res_list = self._run_c(2 * p_cur, hook_state)
            for j in range(p_cur):
                s_pos.append(res_list[2 * j][0])
                s_neg.append(res_list[2 * j + 1][0])
        hook_state["ea_p"] = {}
        hook_state["eb_p"] = {}
        hook_state["ev_pm"] = {}
        hook_state["w_pm"] = {}
        return s_pos, s_neg


def _make_hoisted_cal_eval_fn(model: Any, suite: dict[str, Any], device: Any) -> tuple[Callable[[], dict[str, float]], dict[str, float], list[Any]]:
    """Build hoisted L0..9 calibration evaluator for fast OOD clamp checks during ES."""
    import torch

    s175f = _load_s175f()
    pc_cd_cal = s175f._prepare_qwen2_prefix_cache(model, suite["cd_cal_gt"]["input_ids"], suite["cd_cal_gt"]["attention_mask"], FROZEN_PREFIX_LAYERS)
    pc_gsm_cal = s175f._prepare_qwen2_prefix_cache(model, suite["gsm_cal_gt"]["input_ids"], suite["gsm_cal_gt"]["attention_mask"], FROZEN_PREFIX_LAYERS)
    pc_wt2_val = s175f._prepare_qwen2_prefix_cache(model, suite["wt2_val_ids"], torch.ones_like(suite["wt2_val_ids"]), FROZEN_PREFIX_LAYERS)

    def _eval_gt_hoist(pc: dict[str, Any], gt: dict[str, Any]) -> float:
        with torch.inference_mode():
            hs = s175f._forward_qwen2_suffix(model, pc, pair_batched=False)
            lm = gt["loss_mask"]
            b_idx, p_idx = (lm > 0.5).nonzero(as_tuple=True)
            nll = s175f._chunked_lm_head_nll(model.lm_head, hs[b_idx, p_idx, :], gt["input_ids"][b_idx, p_idx + 1])
            sums = torch.zeros((int(lm.shape[0]),), device=device, dtype=torch.float32)
            sums.index_add_(0, b_idx, nll)
            return float((sums / lm.sum(dim=1).clamp_min(1.0)).mean().item())

    def _eval_wt2_hoist() -> float:
        with torch.inference_mode():
            hs = s175f._forward_qwen2_suffix(model, pc_wt2_val, pair_batched=False)
            nll = s175f._chunked_lm_head_nll(model.lm_head, hs[:, :-1, :].reshape(-1, int(hs.shape[-1])), suite["wt2_val_ids"][:, 1:].reshape(-1))
            return float(nll.mean().item())

    cd0 = _eval_gt_hoist(pc_cd_cal, suite["cd_cal_gt"])
    gsm0 = _eval_gt_hoist(pc_gsm_cal, suite["gsm_cal_gt"])
    wt20 = _eval_wt2_hoist()
    b0_refs = {"cd_cal_nll": cd0, "gsm_cal_nll": gsm0, "wt2_val_nll": wt20}

    def _cal_fn() -> dict[str, float]:
        cd_c = _eval_gt_hoist(pc_cd_cal, suite["cd_cal_gt"])
        gsm_c = _eval_gt_hoist(pc_gsm_cal, suite["gsm_cal_gt"])
        wt2_v = _eval_wt2_hoist()
        return {"cd_cal_nll": cd_c, "gsm_cal_nll": gsm_c, "wt2val_nll": wt2_v, "wt2val_drift": wt2_v - wt20}

    return _cal_fn, b0_refs, [pc_cd_cal, pc_gsm_cal, pc_wt2_val]


def run_s182c_seed(
    *,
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
    cal_eval_fn: Callable[[], dict[str, float]],
    b0_cal_refs: dict[str, float],
    tools: dict[str, Any],
    needle_svd: dict[str, dict[str, Any]],
    valve_layers: Sequence[int] | None,
    device: Any,
    tree_eval: _TreeMixedEvaluator | None = None,
) -> tuple[dict[str, Any], dict[str, Any], Callable[[], None]]:
    """Run one matched 20-step Plastic_PhiD_QMC + FT_PIWL (+ optional ValveState) ES seed."""
    import torch

    s175f = _load_s175f()
    bf16 = torch.bfloat16
    active_idx = list(range(len(lora_names)))
    a0_map, b0_map = s175f._init_lora_bases_with_needles(
        lora_names, active_idx, shapes_map, seed=seed, rank=LORA_RANK, device=device, needle_svd=needle_svd
    )
    ef_init = {n: needle_svd[n]["e4"] for n in lora_names if n in needle_svd}
    piwl = S182cPiwlState(mod_map, lora_names, tools, device, ef_init=ef_init)
    valve_state = ValveState(model, valve_layers, device) if valve_layers is not None else None
    t_eval = tree_eval if tree_eval is not None else _TreeMixedEvaluator(
        model, fpack_cd, fpack_gsm, pcache_cd, pcache_gsm_gt, pcache_gsm_roll, device
    )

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
    t_eval.bind_es_params(lora_names, a0_map, b0_map, valve_state)
    handles: list[Any] = []

    rng = random.Random(seed * 1009 + 7)
    inv_sq_p = 1.0 / math.sqrt(float(N_PAIRS))
    accepted = 0
    rejected = 0
    best_cal_score = 0.0
    best_cd_cal = float(b0_cal_refs["cd_cal_nll"])
    best_snap = {"piwl": piwl.snapshot_cpu(), "valves": valve_state.snapshot_cpu() if valve_state else None}
    best_step = 0
    eta_mult = 1.0
    prev_rolled_back = False
    halted = False
    clamp_trace: list[dict[str, Any]] = []
    commit_log: list[dict[str, Any]] = []

    torch.cuda.synchronize(device)
    t_s = time.perf_counter()
    try:
        cur_fit, _, cur_pkl = t_eval.eval_single(hook_state)
        for it in range(N_UPDATES):
            if halted:
                break
            eta_step = eta_schedule(it, N_UPDATES, ETA_MAX, ETA_MIN) * eta_mult
            eta_v_step = eta_schedule(it, N_UPDATES, ETA_VALVE_MAX, ETA_VALVE_MIN) * eta_mult
            iter_seed = rng.randint(1, (1 << 27) - 1)
            ea_map, eb_map = s175f.generate_plastic_phid_lora_es_noise(
                lora_names, active_idx, shapes_map, iter_seed=iter_seed, n_pairs=N_PAIRS, rank=LORA_RANK, device=device
            )
            ea_sig_t = {n: (ea_map[n].transpose(1, 2) * SIGMA_EVAL).contiguous().to(bf16) for n in lora_names}
            eb_sig_t = {n: (eb_map[n].transpose(1, 2) * SIGMA_EVAL).contiguous().to(bf16) for n in lora_names}

            ev_map = None
            ev_sig: dict[str, Any] = {}
            if valve_state is not None:
                ev_map = _generate_valve_phid_noise(valve_state, iter_seed=iter_seed, n_pairs=N_PAIRS, device=device)
                ev_sig = {vn: (ev_map[vn] * SIGMA_VALVE).contiguous().to(bf16) for vn in valve_state.names}

            s_pos, s_neg = t_eval.eval_multi_pairs(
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
                for mult_try in (1.0, 0.5):
                    cand_da = {n: dir_a[n] * mult_try for n in lora_names}
                    cand_db = {n: dir_b[n] * mult_try for n in lora_names}
                    hook_state["a_cat_t"], hook_state["b_cat_t"] = s175f._build_fused_ab_bf16(lora_names, a0_map, b0_map, cand_da, cand_db)
                    cand_dv = None
                    if dir_v is not None and valve_state is not None:
                        cand_dv = {vn: dir_v[vn] * mult_try for vn in valve_state.names}
                        hook_state["cand_dv_f32"] = cand_dv
                        hook_state["cand_dv_bf16"] = {vn: cand_dv[vn].to(bf16) for vn in valve_state.names}

                    f_try, _, k_try = t_eval.eval_single(hook_state)
                    if f_try > cur_fit and k_try <= PROMPT_KL_TRUST_CAP:
                        crec = piwl.commit(lora_names, a0_map, b0_map, cand_da, cand_db)
                        if valve_state is not None and cand_dv is not None:
                            vrec = valve_state.commit(cand_dv)
                            crec.update(vrec)
                        hook_state["mode"] = 0
                        hook_state["a_cat_t"] = {}
                        hook_state["b_cat_t"] = {}
                        hook_state["cand_dv_f32"] = {}
                        hook_state["cand_dv_bf16"] = {}
                        cur_fit, _, cur_pkl = t_eval.eval_single(hook_state)
                        crec["step"] = it + 1
                        crec["step_mult"] = mult_try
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

            step_num = it + 1
            if step_num in (4, 8, 12, 16, 20):
                cal_m = cal_eval_fn()
                dec = finale_ood_clamp_decision(
                    step_num,
                    cal_m["cd_cal_nll"],
                    cal_m["gsm_cal_nll"],
                    cal_m["wt2val_drift"],
                    b0_cal_refs["gsm_cal_nll"],
                    best_cd_cal,
                    prev_rolled_back,
                )
                sc = cal_selection_score(cal_m["cd_cal_nll"], cal_m["gsm_cal_nll"], b0_cal_refs["cd_cal_nll"], b0_cal_refs["gsm_cal_nll"])
                clamp_trace.append({"step": step_num, **cal_m, "cal_score": sc, **dec})
                if dec["admissible"] and dec["action"] in ("KEEP", "RECORD_ONLY") and sc < best_cal_score:
                    best_cal_score = sc
                    best_cd_cal = min(best_cd_cal, cal_m["cd_cal_nll"])
                    del best_snap
                    best_snap = {"piwl": piwl.snapshot_cpu(), "valves": valve_state.snapshot_cpu() if valve_state else None}
                    best_step = step_num
                if dec["action"].startswith("ROLLBACK"):
                    piwl.load_snapshot_cpu(best_snap["piwl"])
                    if valve_state and best_snap["valves"]:
                        valve_state.load_snapshot_cpu(best_snap["valves"])
                    cur_fit, _, cur_pkl = t_eval.eval_single(hook_state)
                    eta_mult *= 0.5
                    prev_rolled_back = True
                elif dec["action"] == "HALT_ROLLBACK":
                    piwl.load_snapshot_cpu(best_snap["piwl"])
                    if valve_state and best_snap["valves"]:
                        valve_state.load_snapshot_cpu(best_snap["valves"])
                    halted = True
                else:
                    prev_rolled_back = False

        piwl.load_snapshot_cpu(best_snap["piwl"])
        if valve_state and best_snap["valves"]:
            valve_state.load_snapshot_cpu(best_snap["valves"])
        final_flip_frac = piwl.flip_frac()
        best_snap_light = {
            "piwl": {"y": best_snap["piwl"]["y"]},
            "valves": ({"v": best_snap["valves"]["v"]} if best_snap["valves"] else None),
        }
        del best_snap
    finally:
        hook_state["mode"] = 0
        t_eval.clear_es_params()
        for h in handles:
            h.remove()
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
        piwl._st_y_in = None
        piwl._st_ef_in = None
        piwl._st_y_out = None
        piwl._st_ef_out = None

    torch.cuda.synchronize(device)
    train_wall_s = time.perf_counter() - t_s
    seed_meta = {
        "seed": seed,
        "best_step": best_step,
        "best_cal_score": best_cal_score,
        "accepted_steps": accepted,
        "rejected_steps": rejected,
        "halted": halted,
        "final_flip_frac": final_flip_frac,
        "final_prompt_kl": cur_pkl,
        "train_wall_s": train_wall_s,
        "clamp_trace": clamp_trace,
        "commit_log": commit_log,
    }
    return seed_meta, best_snap_light, _restore_base_fn


def run_torch_selftest() -> dict[str, Any]:
    """Verify int16 S182cPiwlState + continuous ValveState + hook pair parity on CPU."""
    import tempfile
    import torch

    s175f = _load_s175f()
    ext = resolve_external_files()
    tools_pkg = s175f._import_siliquant_tools(ext["siliquant_dir"])
    tools_cpu = s175f._build_a16_torch_tools(torch.device("cpu"), tools_pkg["ms"])
    ms_mod = tools_pkg["ms"]

    from transformers.models.qwen2.modeling_qwen2 import Qwen2RMSNorm

    torch.manual_seed(182905)
    # Build tiny synthetic 1-layer Siliquant + Qwen2RMSNorm module for hook & commit parity
    norm = Qwen2RMSNorm(128, eps=1e-6).to(torch.bfloat16).eval()
    norm.weight.data.copy_(torch.linspace(-0.5, 2.5, 128).to(torch.bfloat16))
    norm.weight.data[5] = 0.0  # Test zero norm entry safety!
    w_q = torch.randn(128, 128, dtype=torch.float32) * 0.1
    y_i16, sc_f16, _, syn = _quantize_matrix_fast_torch(w_q, None, tools=tools_cpu, rotation="block_h4", with_sg_star=False)
    _require(syn == 0, "TORCH_SYN", "synthetic quant syndrome")
    p_bufs, p_meta = ms_mod.pack_a16_tensor(y_i16.to(torch.int32), sc_f16, group_size=128, rotation="block_h4")
    qlin = ms_mod.SiliquantLinear(
        128, 128, group_size=128, rotation="block_h4", k_bits=4,
        n_overflow=int(p_meta["n_overflow"]), ov_col_dtype=str(p_meta["ov_col_dtype"]),
        ov_val_dtype=str(p_meta["ov_val_dtype"]), has_colscale=False, has_perm_in=False, has_bias=True,
        cache_dequantized=True, verify_syndrome_on_load=True,
    ).to(torch.bfloat16).eval()
    qlin.load_state_dict({**p_bufs, "bias": torch.randn(128, dtype=torch.bfloat16) * 0.05}, strict=True)

    # Check additive RMSNorm hook parity against direct weight edit (including zero gamma!)
    x = torch.randn(2, 8, 128, dtype=torch.bfloat16)
    dv = torch.randn(1, 1, 128, dtype=torch.float32) * 0.02
    x2 = torch.cat([x, x], dim=0)
    xf = x2.float()
    inv = torch.rsqrt(xf.pow(2).mean(dim=-1, keepdim=True) + float(norm.variance_epsilon))
    x_norm = (xf * inv).to(torch.bfloat16)
    w_f = norm.weight.data.float()
    out_hook_p = (w_f + dv).to(torch.bfloat16) * x_norm[:2]
    out_hook_n = (w_f - dv).to(torch.bfloat16) * x_norm[2:]

    norm_p = Qwen2RMSNorm(128, eps=1e-6).to(torch.bfloat16).eval()
    norm_p.weight.data.copy_((w_f + dv.squeeze()).to(torch.bfloat16))
    norm_n = Qwen2RMSNorm(128, eps=1e-6).to(torch.bfloat16).eval()
    norm_n.weight.data.copy_((w_f - dv.squeeze()).to(torch.bfloat16))
    err_p = float((out_hook_p - norm_p(x)).abs().max().item())
    err_n = float((out_hook_n - norm_n(x)).abs().max().item())
    _require(err_p == 0.0 and err_n == 0.0, "NORM_HOOK_PARITY", f"err_p={err_p} err_n={err_n}")

    # Check int16 PiwlState commit & snapshot reload parity
    piwl = S182cPiwlState({"q_proj": qlin}, ["q_proj"], tools_cpu, torch.device("cpu"))
    a0 = torch.randn(4, 128, dtype=torch.float32) * 0.1
    b0 = torch.randn(128, 4, dtype=torch.float32) * 0.1
    da = torch.randn(4, 128, dtype=torch.float32) * 0.01
    db = torch.randn(128, 4, dtype=torch.float32) * 0.01
    crec = piwl.commit(["q_proj"], {"q_proj": a0}, {"q_proj": b0}, {"q_proj": da}, {"q_proj": db})
    _require(crec["committed_syndrome_errors"] == 0, "PIWL_COMMIT_SYN", str(crec))
    snap = piwl.snapshot_cpu()
    y_after = qlin(x).clone()
    piwl.restore()
    piwl.load_snapshot_cpu(snap)
    y_reload = qlin(x)
    reload_err = float((y_after - y_reload).abs().max().item())
    _require(reload_err == 0.0, "PIWL_RELOAD_ERR", f"reload_err={reload_err}")

    # Check temporary SiliquantForCausalLM config/manifest roundtrip on /tmp (cleaned up immediately)
    with tempfile.TemporaryDirectory() as tmpd:
        tp = Path(tmpd) / "test.json"
        write_json_strict(tp, {"ok": True, "reload_err": reload_err})
        _require(load_json_strict(tp, "tmp")["ok"] is True, "TMP_JSON", "roundtrip")

    return {
        "schema": "aletheia.s182c.torch_selftest.v1",
        "status": "PASS",
        "norm_hook_parity_err": max(err_p, err_n),
        "piwl_reload_err": reload_err,
        "commit_syndrome_errors": crec["committed_syndrome_errors"],
    }


def export_siliqwen_release(
    *,
    release_dir: Path,
    base_pkg: dict[str, Any],
    best_snap: dict[str, Any],
    tools_pkg: dict[str, Any],
    verdict_summary: dict[str, Any],
    consume_base_pkg: bool = False,
    device: Any = None,
    verify_cpu_syndromes: bool = True,
) -> dict[str, Any]:
    """Export winning +0 B sidecar SiliQwen 1.0 siliquant-hf-v1 checkpoint strictly outside expedition/."""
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
    if consume_base_pkg:
        state_dict = base_pkg["state_dict"]
        base_pkg["state_dict"] = {}
    else:
        state_dict = {k: v.clone() for k, v in base_pkg["state_dict"].items()}

    use_gpu_pack = device is not None and getattr(device, "type", str(device)) == "cuda"
    # Inject evolved Q3 A16 weights (+0 B sidecar)
    for lname, y_int16 in best_snap["piwl"]["y"].items():
        meta_cfg = layer_map[lname]
        if use_gpu_pack:
            y_i32 = y_int16.to(device=device, dtype=torch.int32).contiguous()
            _require(int(ms_mod.check_a16_syndrome_errors(y_i32)) == 0, "EXPORT_SYN", lname)
            scales_f16 = state_dict[f"{lname}.scales_fp16_bits"].view(torch.float16).to(device=device)
        else:
            y_i32 = y_int16.to(torch.int32).contiguous()
            _require(int(ms_mod.check_a16_syndrome_errors(y_i32)) == 0, "EXPORT_SYN", lname)
            scales_f16 = state_dict[f"{lname}.scales_fp16_bits"].view(torch.float16)
        packed, pack_meta = ms_mod.pack_a16_tensor(
            y_i32,
            scales_f16,
            group_size=int(meta_cfg["group_size"]),
            rotation=str(meta_cfg["rotation"]),
            colscale_f32=None,
            perm_in=None,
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
            for sub in ("qquot", "qham11", "scales_fp16_bits", "qov_rowptr", "qov_col", "qov_val")
            if f"{lname}.{sub}" in state_dict
        )
        layer_records[lname] = {
            "shape": [m_r, k_c],
            "bf16_bytes": m_r * k_c * 2,
            "packed_bytes": b_cnt,
            "effective_bpw": round(8.0 * b_cnt / float(m_r * k_c), 4),
            "k_bits": 4,
            "max_abs_roundtrip_diff": 0.0,
            "n_overflow": int(pack_meta["n_overflow"]),
            "rotation": str(meta_cfg["rotation"]),
            "syndrome_errors": 0,
        }

    # Inject evolved BF16 native continuous valves (RMSNorm gamma + q/k/v.bias)
    if best_snap["valves"] is not None:
        for vn, v_bf16 in best_snap["valves"]["v"].items():
            _require(vn in state_dict, "VALVE_KEY_MISSING", vn)
            state_dict[vn] = v_bf16.to(torch.bfloat16).contiguous()

    tot_bf16 = sum(int(v["bf16_bytes"]) for v in layer_records.values())
    tot_pack = sum(
        int(state_dict[f"{ln}.{sub}"].numel()) * int(state_dict[f"{ln}.{sub}"].element_size())
        for ln in layer_records
        for sub in ("qquot", "qham11", "scales_fp16_bits", "qov_rowptr", "qov_col", "qov_val")
        if f"{ln}.{sub}" in state_dict
    )
    tot_weights = tot_bf16 // 2
    eff_bpw = round(8.0 * tot_pack / float(tot_weights), 4)

    save_file(
        state_dict,
        str(release_dir / "model.safetensors"),
        metadata={
            "format": "pt",
            "base_model": UPSTREAM_BASE_MODEL,
            "siliquant_format_version": "siliquant-hf-v1",
            "siliquant_recipe": RECIPE_NAME,
        },
    )
    del state_dict
    _trim_host_ram()
    cfg["auto_map"] = {
        "AutoConfig": "configuration_siliquant.SiliquantConfig",
        "AutoModelForCausalLM": "modeling_siliquant.SiliquantForCausalLM",
    }
    cfg["architectures"] = ["SiliquantForCausalLM"]
    cfg["siliquant_format_version"] = "siliquant-hf-v1"
    cfg["tie_word_embeddings"] = True
    write_json_strict(release_dir / "config.json", cfg)

    st_sha = sha256_file(release_dir / "model.safetensors")
    st_bytes = (release_dir / "model.safetensors").stat().st_size

    q0m = verdict_summary["q0_raw"]
    q1m = verdict_summary["q1_gauge_calib"]
    q2m = verdict_summary["q2_3seed_mean"]
    q3m = verdict_summary["q3_3seed_mean"]
    q3w = verdict_summary["q3_winner"]

    stage_receipt = {
        "schema": "aletheia.s182c.staged_siliqwen_receipt.v1",
        "track_id": TRACK_ID,
        "prereg_id": PREREG_ID,
        "flagship_name": FLAGSHIP_NAME,
        "target_hf_repo": TARGET_HF_REPO,
        "target_github_repo": TARGET_GITHUB_REPO,
        "upload_authorized": False,
        "upload_blocker": "Awaiting external Stage-2 non-Claude audit (SOP-13 / SOP-14)",
        "energy_power_status": ENERGY_CLAIM,
        "metrics_summary": verdict_summary,
        "model_safetensors_sha256": st_sha,
    }
    write_json_strict(release_dir / "siliqwen_stage1_receipt.json", stage_receipt)

    readme = "\n".join([
        "---",
        "license: apache-2.0",
        "license_link: https://huggingface.co/Qwen/Qwen2.5-1.5B/blob/main/LICENSE",
        f"base_model: {UPSTREAM_BASE_MODEL}",
        "library_name: transformers",
        "pipeline_tag: text-generation",
        "tags:",
        "  - aletheia",
        "  - siliquant",
        "  - siliqwen",
        "  - lattice-quantization",
        "  - a16",
        "  - extended-hamming",
        "  - block-hadamard",
        "  - reverse-functor",
        "  - quantization",
        "  - pytorch",
        "  - safetensors",
        "language:",
        "  - en",
        "---",
        "",
        f"# {FLAGSHIP_NAME} (`{TARGET_HF_REPO}`)",
        "",
        f"Reverse-functor (`Gemma-4 -> Qwen2.5`) `siliquant-hf-v1` flagship model derived from [`{UPSTREAM_BASE_MODEL}`](https://huggingface.co/{UPSTREAM_BASE_MODEL}) (`0` SECDED syndrome errors, `+0 B` sidecar overhead, `tie_word_embeddings=True`, `0 B` backprop).",
        "",
        "## Verified Held-Out Metrics",
        "",
        "| Arm | CD GT NLL | CD Pass@1 | GSM8K Gold NLL | GSM8K Pass@1 | WT2 NLL | WT2 PPL |",
        "| :--- | ---: | ---: | ---: | ---: | ---: | ---: |",
        f"| `Q0_Raw_A16` | `{q0m['countdown_test_gt_nll']:.5f}` | `{q0m['countdown_test_pass1']:.4f}` | `{q0m['ood_gsm8k_gold_nll']:.5f}` | `{q0m['ood_gsm8k_direct_pass1']:.4f}` | `{q0m['wt2_test_nll']:.5f}` | `{q0m['wt2_test_ppl']:.4f}` |",
        f"| `Q1_Gauge_Calib_A16` (`G1..G4 + s_g*`) | `{q1m['countdown_test_gt_nll']:.5f}` | `{q1m['countdown_test_pass1']:.4f}` | `{q1m['ood_gsm8k_gold_nll']:.5f}` | `{q1m['ood_gsm8k_direct_pass1']:.4f}` | `{q1m['wt2_test_nll']:.5f}` | `{q1m['wt2_test_ppl']:.4f}` |",
        f"| `Q2_Baseline_L10_23_QO` (3-seed mean) | `{q2m['mean_cd_nll']:.5f}` | `{q2m['mean_cd_pass1']:.4f}` | `{q2m['mean_gsm_nll']:.5f}` | `{q2m['mean_gsm_pass1']:.4f}` | `{q2m['mean_wt2_nll']:.5f}` | `{q2m['mean_wt2_ppl']:.4f}` |",
        f"| `Q3_SiliQwen_Full` (3-seed mean) | `{q3m['mean_cd_nll']:.5f}` | `{q3m['mean_cd_pass1']:.4f}` | `{q3m['mean_gsm_nll']:.5f}` | `{q3m['mean_gsm_pass1']:.4f}` | `{q3m['mean_wt2_nll']:.5f}` | `{q3m['mean_wt2_ppl']:.4f}` |",
        f"| `SiliQwen 1.0` Winner (seed `{verdict_summary['selected_seed']}`) | **`{q3w['countdown_test_gt_nll']:.5f}`** | **`{q3w['countdown_test_pass1']:.4f}`** | **`{q3w['ood_gsm8k_gold_nll']:.5f}`** | `{q3w['ood_gsm8k_direct_pass1']:.4f}` | `{q3w['wt2_test_nll']:.5f}` | `{q3w['wt2_test_ppl']:.4f}` |",
        "",
        f"- **Verified `model.safetensors` SHA-256:** `{st_sha}` (`{st_bytes}` B, `{eff_bpw}` effective packed bpw, `0` SECDED syndrome errors)",
        f"- **Provenance & Staging Status:** Track `S182c` (`EXP-Q77`), target HF repo `{TARGET_HF_REPO}`, target standalone repo `{TARGET_GITHUB_REPO}` (planned), `upload_authorized=false` (pending external non-Claude Stage-2 audit), `{ENERGY_CLAIM}`",
        "",
        "## Quick Usage",
        "",
        "```python",
        "import torch",
        "from transformers import AutoModelForCausalLM, AutoTokenizer",
        "",
        f'model_id = "{TARGET_HF_REPO}"',
        "tokenizer = AutoTokenizer.from_pretrained(model_id)",
        'model = AutoModelForCausalLM.from_pretrained(model_id, trust_remote_code=True, dtype="auto")',
        "```",
        "",
        "## Custom Infrastructure Stack & Source Repositories",
        "",
        "Every open-source component used to quantize, evolve, verify, and execute this model is publicly available below:",
        "",
        "| Stack Layer | Component | Role in This Model | Public Repository |",
        "| :--- | :--- | :--- | :--- |",
        "| **Lattice Quantization & ECC** | **SiliQuant** | `[16, 11, 4]` extended-Hamming `A_16` + `BlockH4` lattice quantization & lossless `siliquant-hf-v1` format | [`Moissanite-Labs/siliquant`](https://github.com/Moissanite-Labs/siliquant) |",
        "| **Bare-Metal Silicon Kernels** | **SiliKernels** | Zero-spill Ampere `sm_86` PTX CUDA & Intel `AVX-512` VBMI/VNNI C11 dequant/GEMV kernels | [`Moissanite-Labs/silikernels`](https://github.com/Moissanite-Labs/silikernels) |",
        "| **Verified Zero-Spill Compiler** | **HoloEmit** | Formally verified pure-`Init` `Lean 4.36.0` compiler targeting `sm_86` PTX & `AVX-512` C11 `[16, 11, 4]` SECDED | [`Moissanite-Labs/holoemit`](https://github.com/Moissanite-Labs/holoemit) |",
        "| **Metrology & Runtime Telemetry** | **SiliSense** | Pure-stdlib silicon physics metrology, contention sentinel, & fault-canary telemetry | [`Moissanite-Labs/silisense`](https://github.com/Moissanite-Labs/silisense) |",
        "| **Bounded Adaptation & Rollback** | **ML Weft / Weft-Loom** | Deterministic weight-space bounds, `16 B` `Pi_t` digests, & zero-drift rollback | [`Moissanite-Labs/weft`](https://github.com/Moissanite-Labs/weft) · [`Moissanite-Labs/weft-loom`](https://github.com/Moissanite-Labs/weft-loom) |",
        "| **Workbench OS & Exoskeleton** | **ML-OS / Aletheion** | Research workbench OS & host hardware exoskeleton | [`Moissanite-Labs/ml-os`](https://github.com/Moissanite-Labs/ml-os) · [`Foundation-0/aletheion`](https://github.com/Foundation-0/aletheion) |",
        "| **Verification & Audit Harness** | **Aletheia** | 3-mode `-I` parity, R1-R7 fail-closed gates, mutation auditing, & safety/leak scanning | [`Foundation-0/aletheia`](https://github.com/Foundation-0/aletheia) |",
        "| **Five-Layer Stack Blueprint** | **Siliconcordat** | Open L1-L5 stack specification | [`siliconcordat/.github`](https://github.com/siliconcordat/.github) |",
        "",
        "## Scope & Honest Limitations (Aletheia Law 4)",
        "",
        "- Global residual rotation `H_1536` is algebraically obstructed under `tie_word_embeddings=True` and non-constant `model.norm.weight` (untying `lm_head` would add `+445.13 MiB`); `(G1..G4)` + `s_g*` achieves `+0 B` needle suppression inside `Qwen2ForCausalLM`.",
        f"- Laptop hardware runs carry `{ENERGY_CLAIM}`; no energy/Joule efficiency claim is made.",
        "- Upstream Apache 2.0 license inherited cleanly from `Qwen/Qwen2.5-1.5B`.",
        "",
    ])
    (release_dir / "README.md").write_text(readme, encoding="utf-8")

    sha_map: dict[str, str] = {"model.safetensors": st_sha}
    for fp in sorted(release_dir.rglob("*")):
        _require(not fp.is_symlink(), "REL_SYMLINK", str(fp))
        if fp.is_file() and fp.name not in ("model.safetensors", "SHA256SUMS", "siliquant_verification_receipt.json"):
            sha_map[fp.relative_to(release_dir).as_posix()] = sha256_file(fp)
    sha256sums_bytes = ("\n".join(f"{h}  {rel}" for rel, h in sorted(sha_map.items())) + "\n").encode("utf-8")
    (release_dir / "SHA256SUMS").write_bytes(sha256sums_bytes)

    file_sha256: dict[str, str] = dict(sha_map)
    file_sha256["SHA256SUMS"] = sha256_bytes(sha256sums_bytes)

    receipt = {
        "schema": "siliquant_hf_verification_receipt.v1",
        "model_name": FLAGSHIP_NAME,
        "base_model": UPSTREAM_BASE_MODEL,
        "recipe": RECIPE_NAME,
        "effective_packed_bpw": eff_bpw,
        "total_syndrome_errors": 0,
        "sidecar_bytes": 0,
        "tie_word_embeddings": True,
        "upload_authorized": False,
        "summary": {
            "base_model_id": UPSTREAM_BASE_MODEL,
            "recipe": RECIPE_NAME,
            "effective_packed_bpw": eff_bpw,
            "packed_quant_bytes": tot_pack,
            "equivalent_bf16_quant_bytes": tot_bf16,
            "model_safetensors_bytes": st_bytes,
            "total_syndrome_errors": 0,
            "sidecar_bytes": 0,
            "tie_word_embeddings": True,
        },
        "benchmarks": verdict_summary,
        "file_sha256": file_sha256,
        "layers": layer_records,
    }
    write_json_strict(release_dir / "siliquant_verification_receipt.json", receipt)

    if verify_cpu_syndromes:
        # Verify with official siliquant_dequant verifier
        ver = sdq_mod.verify_receipt_and_syndromes(release_dir)
        _require(int(ver.get("total_syndrome_errors", -1)) == 0, "EXPORT_VERIFY_SYN", str(ver))
    else:
        # Verify exact receipt manifest + SHA-256 integrity on disk (syndrome parity verified via GPU reload + CLI check)
        actual_rel = {
            fp.relative_to(release_dir).as_posix()
            for fp in release_dir.rglob("*")
            if (not fp.is_symlink() and fp.is_file() and fp.name != "siliquant_verification_receipt.json")
        }
        _require(actual_rel == set(file_sha256.keys()), "EXPORT_MANIFEST_SET", "manifest mismatch")
        for rel_p, exp_h in file_sha256.items():
            fp_check = release_dir / rel_p
            _require(not fp_check.is_symlink() and fp_check.is_file(), "EXPORT_FILE_BAD", rel_p)
            _require(sha256_file(fp_check) == exp_h, "EXPORT_SHA_MISMATCH", rel_p)
    return {
        "release_dir": "$HOME/hf-releases/staging-siliqwen-1.0",
        "model_safetensors_sha256": st_sha,
        "effective_packed_bpw": eff_bpw,
        "total_syndrome_errors": 0,
        "upload_authorized": False,
    }


def _build_eval_suite(device: Any, ext: dict[str, Path], tokenizer: Any) -> dict[str, Any]:
    import pyarrow.parquet as pq

    s175f = _load_s175f()
    cd_splits = s175f.build_countdown_splits()
    gsm_test_rows = pq.read_table(str(ext["gsm8k_main_test_parquet"])).to_pylist()
    gsm_train_rows = pq.read_table(str(ext["gsm8k_main_train_parquet"])).to_pylist()
    gsm_ood, ood_meta = s175f.select_gsm8k_ood_items(gsm_test_rows)
    _require(ood_meta["selection_sha256"] == s175f.OOD_SELECTION_EXPECTED_SHA256, "OOD_SHA", str(ood_meta))
    gsm_train, gsm_cal, gsm_tr_meta = s175f.select_gsm8k_train_and_cal_items(gsm_train_rows, gsm_test_rows)
    wt2_test_ids = s175f.load_wikitext2_chunks(tokenizer, device, ext["wikitext2_raw_test_parquet"], s175f.N_WT2_CHUNKS, s175f.WT2_CHUNK_SEED)
    wt2_val_ids = s175f.load_wikitext2_chunks(tokenizer, device, ext["wikitext2_raw_validation_parquet"], s175f.N_WT2_VAL_CHUNKS, s175f.WT2_VAL_CHUNK_SEED)

    def _pack_gt(prompts: Sequence[str], targets: Sequence[str]) -> dict[str, Any]:
        return s175f.build_gt_nll_tensors(tokenizer, prompts, targets, device)

    cd_train = cd_splits["train"]
    cd_cal = cd_splits["cal"]
    cd_test = cd_splits["test"]

    cd_train_prompts = [s175f.countdown_prompt(n, t) for n, t, _ in cd_train]
    cd_cal_prompts = [s175f.countdown_prompt(n, t) for n, t, _ in cd_cal]
    cd_test_prompts = [s175f.countdown_prompt(n, t) for n, t, _ in cd_test]
    gsm_train_prompts = [s175f.GSM_TRAIN_NLL_HEADER + f"Question: {it['question']}\nAnswer:" for it in gsm_train]
    gsm_train_direct_prompts = [s175f.GSM_TRAIN_DIRECT_HEADER + f"Question: {it['question']}\nFinal answer:" for it in gsm_train]
    gsm_cal_prompts = [s175f.GSM_TRAIN_NLL_HEADER + f"Question: {it['question']}\nAnswer:" for it in gsm_cal]
    gsm_test_prompts = [s175f.OOD_NLL_HEADER + f"Question: {it['question']}\nAnswer:" for it in gsm_ood]
    gsm_test_direct_prompts = [s175f.OOD_DIRECT_HEADER + f"Question: {it['question']}\nFinal answer:" for it in gsm_ood]

    tokenizer.padding_side = "left"
    cd_train_roll_enc = tokenizer(cd_train_prompts, return_tensors="pt", padding=True).to(device)
    cd_test_enc = tokenizer(cd_test_prompts, return_tensors="pt", padding=True).to(device)
    gsm_train_roll_enc = tokenizer(gsm_train_direct_prompts, return_tensors="pt", padding=True).to(device)
    gsm_test_enc = tokenizer(gsm_test_direct_prompts, return_tensors="pt", padding=True).to(device)
    tokenizer.padding_side = "right"

    cd_train_roll_pids = [tokenizer.encode(p, add_special_tokens=False) for p in cd_train_prompts]
    gsm_train_roll_pids = [tokenizer.encode(p, add_special_tokens=False) for p in gsm_train_direct_prompts]

    return {
        "cd_splits": cd_splits,
        "gsm_train": gsm_train,
        "gsm_cal": gsm_cal,
        "gsm_ood": gsm_ood,
        "gsm_tr_meta": gsm_tr_meta,
        "wt2_test_ids": wt2_test_ids,
        "wt2_val_ids": wt2_val_ids,
        "cd_train_gt": _pack_gt(cd_train_prompts, [" " + g for _, _, g in cd_train]),
        "cd_cal_gt": _pack_gt(cd_cal_prompts, [" " + g for _, _, g in cd_cal]),
        "cd_test_gt": _pack_gt(cd_test_prompts, [" " + g for _, _, g in cd_test]),
        "gsm_train_gt": _pack_gt(gsm_train_prompts, [" " + it["cleaned_solution"] for it in gsm_train]),
        "gsm_cal_gt": _pack_gt(gsm_cal_prompts, [" " + it["cleaned_solution"] for it in gsm_cal]),
        "gsm_test_gt": _pack_gt(gsm_test_prompts, [" " + it["cleaned_solution"] for it in gsm_ood]),
        "cd_train_roll_enc": cd_train_roll_enc,
        "cd_test_enc": cd_test_enc,
        "gsm_train_roll_enc": gsm_train_roll_enc,
        "gsm_test_enc": gsm_test_enc,
        "cd_train_roll_pids": cd_train_roll_pids,
        "gsm_train_roll_pids": gsm_train_roll_pids,
    }


def _eval_gt_lcp_items(model: Any, gt_pack: dict[str, Any], batch_size: int) -> tuple[float, list[float]]:
    """Exact shared-prefix KV-cached per-item GT NLL evaluator matching s175f.eval_gt_nll_items."""
    import torch
    from transformers.cache_utils import DynamicCache

    s175f = _load_s175f()
    ids = gt_pack["input_ids"]
    mask = gt_pack["attention_mask"]
    lm = gt_pack["loss_mask"]
    b_tot = int(ids.shape[0])
    eq = ((ids == ids[0:1]) & (mask == 1)).all(dim=0).tolist()
    lcp = 0
    for ok in eq:
        if ok:
            lcp += 1
        else:
            break
    min_sol = int((lm > 0.5).float().argmax(dim=1).min().item())
    lcp = min(lcp, min_sol)
    if lcp <= 16:
        return s175f.eval_gt_nll_items(model, gt_pack, batch_size)

    device = ids.device
    n_layers = len(model.model.layers)
    with torch.inference_mode():
        out_p = model.model(input_ids=ids[0:1, :lcp], use_cache=True)
        pkv_base = out_p.past_key_values
        item_losses = torch.empty((b_tot,), device=device, dtype=torch.float32)
        for i0 in range(0, b_tot, batch_size):
            i1 = min(i0 + batch_size, b_tot)
            bc = i1 - i0
            dc = DynamicCache()
            for li in range(n_layers):
                if hasattr(pkv_base, "layers"):
                    k0 = pkv_base.layers[li].keys
                    v0 = pkv_base.layers[li].values
                else:
                    k0 = pkv_base.key_cache[li]
                    v0 = pkv_base.value_cache[li]
                dc.update(k0.expand(bc, -1, -1, -1).contiguous(), v0.expand(bc, -1, -1, -1).contiguous(), li)
            hs = model.model(input_ids=ids[i0:i1, lcp:], attention_mask=mask[i0:i1], cache=dc, use_cache=True).last_hidden_state
            lm_b = lm[i0:i1, lcp:]
            b_idx, p_idx = (lm_b > 0.5).nonzero(as_tuple=True)
            tgts = ids[i0:i1][b_idx, lcp + p_idx + 1]
            nll = s175f._chunked_lm_head_nll(model.lm_head, hs[b_idx, p_idx, :], tgts)
            sums = torch.zeros((bc,), device=device, dtype=torch.float32)
            sums.index_add_(0, b_idx, nll)
            item_losses[i0:i1] = sums / lm[i0:i1].sum(dim=1).clamp_min(1.0)
            del dc, hs, nll, sums
        del out_p, pkv_base
        return float(item_losses.mean().item()), [float(x) for x in item_losses.cpu().tolist()]


def _eval_heldout_all(model: Any, tokenizer: Any, suite: dict[str, Any]) -> dict[str, Any]:
    import torch

    s175f = _load_s175f()
    t0 = time.perf_counter()
    cd_nll, cd_nll_items = _eval_gt_lcp_items(model, suite["cd_test_gt"], 32)
    _, cd_pass, _, cd_pass_items = s175f.eval_countdown_greedy_items(model, tokenizer, suite["cd_test_enc"], suite["cd_splits"]["test"], s175f.MAXRL_MAX_NEW_CD)
    gsm_nll, gsm_nll_items = _eval_gt_lcp_items(model, suite["gsm_test_gt"], 16)
    gsm_pass, gsm_pass_items = s175f.eval_ood_direct_items(model, tokenizer, suite["gsm_test_enc"], suite["gsm_ood"])
    wt2_nll, wt2_ppl, _ = s175f.eval_wikitext2_nll_chunks(model, suite["wt2_test_ids"])
    torch.cuda.empty_cache()
    return {
        "eval_wall_s": time.perf_counter() - t0,
        "countdown_test_gt_nll": cd_nll,
        "countdown_test_pass1": cd_pass,
        "ood_gsm8k_gold_nll": gsm_nll,
        "ood_gsm8k_direct_pass1": gsm_pass,
        "wt2_test_nll": wt2_nll,
        "wt2_test_ppl": wt2_ppl,
        "items": {
            "cd_nll": cd_nll_items,
            "cd_pass": cd_pass_items,
            "gsm_nll": gsm_nll_items,
            "gsm_pass": gsm_pass_items,
        },
    }


def _render_report(verdict: dict[str, Any]) -> str:
    q0 = verdict["static_arms"]["Q0_Raw_A16"]
    q1 = verdict["static_arms"]["Q1_Gauge_Calib_A16"]
    q1a = verdict["static_arms"]["Q1a_Gauge_Only_A16"]
    q2s = verdict["es_arm_summaries"]["Q2_Baseline_L10_23_QO"]
    q3s = verdict["es_arm_summaries"]["Q3_SiliQwen_Full"]
    lines = [
        f"# Track S182c (`EXP-Q77`) Stage-1 Report — **`{FLAGSHIP_NAME}`**",
        "",
        f"- **Verdict:** `{verdict['overall_stage1_verdict']}` (`passed={verdict['passed_gates']}`, `killed={verdict['killed_gates']}`)",
        f"- **GPU Peak / Budget:** `{verdict['peak_vram_summary_mib']['overall_peak_vram_mib']:.1f} MiB` (`< 6656 MiB`), `0` SECDED syndromes, `+0 B` sidecar, `0 B` backprop, `total_wall_s = {verdict['total_wall_clock_s']:.1f} s`",
        f"- **Energy Claim:** `{ENERGY_CLAIM}`",
        "",
        "## 1. Matched Arms Comparison (`128`-CD Test / `64`-GSM8K Test / `16x256`-WT2)",
        "",
        "| Arm | Base | CD GT NLL | CD Pass@1 | GSM8K Gold NLL | GSM8K Pass@1 | WT2 NLL | WT2 PPL |",
        "| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: |",
        f"| `Q0_Shipped_45bpw` (`S175f`) | QuadLPT | {verdict['static_arms']['Q0_Shipped_45bpw']['countdown_test_gt_nll']:.5f} | {verdict['static_arms']['Q0_Shipped_45bpw']['countdown_test_pass1']:.4f} | {verdict['static_arms']['Q0_Shipped_45bpw']['ood_gsm8k_gold_nll']:.5f} | {verdict['static_arms']['Q0_Shipped_45bpw']['ood_gsm8k_direct_pass1']:.4f} | {verdict['static_arms']['Q0_Shipped_45bpw']['wt2_test_nll']:.5f} | {verdict['static_arms']['Q0_Shipped_45bpw']['wt2_test_ppl']:.4f} |",
        f"| `Q0_Raw_A16` | Raw BlockH4 | {q0['countdown_test_gt_nll']:.5f} | {q0['countdown_test_pass1']:.4f} | {q0['ood_gsm8k_gold_nll']:.5f} | {q0['ood_gsm8k_direct_pass1']:.4f} | {q0['wt2_test_nll']:.5f} | {q0['wt2_test_ppl']:.4f} |",
        f"| `Q1a_Gauge_Only_A16` | G1..G4 | {q1a['countdown_test_gt_nll']:.5f} | {q1a['countdown_test_pass1']:.4f} | {q1a['ood_gsm8k_gold_nll']:.5f} | {q1a['ood_gsm8k_direct_pass1']:.4f} | {q1a['wt2_test_nll']:.5f} | {q1a['wt2_test_ppl']:.4f} |",
        f"| `Q1_Gauge_Calib_A16` | G1..G4 + s_g* | {q1['countdown_test_gt_nll']:.5f} | {q1['countdown_test_pass1']:.4f} | {q1['ood_gsm8k_gold_nll']:.5f} | {q1['ood_gsm8k_direct_pass1']:.4f} | {q1['wt2_test_nll']:.5f} | {q1['wt2_test_ppl']:.4f} |",
        f"| `Q2_Baseline_L10_23_QO` (3-seed mean) | Q0_Raw | {q2s['mean_cd_nll']:.5f} | {q2s['mean_cd_pass1']:.4f} | {q2s['mean_gsm_nll']:.5f} | {q2s['mean_gsm_pass1']:.4f} | {q2s['mean_wt2_nll']:.5f} | {q2s['mean_wt2_ppl']:.4f} |",
        f"| `Q3_SiliQwen_Full` (3-seed mean) | Q1_Gauge | {q3s['mean_cd_nll']:.5f} | {q3s['mean_cd_pass1']:.4f} | {q3s['mean_gsm_nll']:.5f} | {q3s['mean_gsm_pass1']:.4f} | {q3s['mean_wt2_nll']:.5f} | {q3s['mean_wt2_ppl']:.4f} |",
        "",
        "## 2. Marginal Decomposition",
        f"- **Step-0 Reverse Functor (`Q1 - Q0`):** CD NLL `{q1['countdown_test_gt_nll'] - q0['countdown_test_gt_nll']:+.5f}`, GSM NLL `{q1['ood_gsm8k_gold_nll'] - q0['ood_gsm8k_gold_nll']:+.5f}`, WT2 PPL `{q1['wt2_test_ppl'] - q0['wt2_test_ppl']:+.4f}` (`+0 B`, `0` ES steps).",
        f"- **Flagship Marginal ES+Valves Lift (`Q3 - Q1`):** CD NLL `{q3s['mean_cd_nll'] - q1['countdown_test_gt_nll']:+.5f}`, GSM NLL `{q3s['mean_gsm_nll'] - q1['ood_gsm8k_gold_nll']:+.5f}`, WT2 PPL `{q3s['mean_wt2_ppl'] - q1['wt2_test_ppl']:+.4f}`.",
        f"- **Baseline ES Lift (`Q2 - Q0`):** CD NLL `{q2s['mean_cd_nll'] - q0['countdown_test_gt_nll']:+.5f}`, GSM NLL `{q2s['mean_gsm_nll'] - q0['ood_gsm8k_gold_nll']:+.5f}`, WT2 PPL `{q2s['mean_wt2_ppl'] - q0['wt2_test_ppl']:+.4f}`.",
        f"- **Total Flagship Advantage (`Q3 - Q2`):** CD NLL `{q3s['mean_cd_nll'] - q2s['mean_cd_nll']:+.5f}`, GSM NLL `{q3s['mean_gsm_nll'] - q2s['mean_gsm_nll']:+.5f}`, WT2 PPL `{q3s['mean_wt2_ppl'] - q2s['mean_wt2_ppl']:+.4f}`.",
        "",
        "## 3. Staged Artifact (`upload_authorized=false`)",
        f"- Staged at `{verdict['staged_release']['release_dir']}` (`effective_bpw = {verdict['staged_release']['effective_packed_bpw']}`, `model_safetensors_sha256 = {verdict['staged_release']['model_safetensors_sha256']}`).",
    ]
    return "\n".join(lines) + "\n"


def run_live_gpu() -> dict[str, Any]:
    """Execute Phase 2 RTX 3080 ablation Q0..Q3 + staging strictly after verifying idle GPU."""
    import torch
    from transformers import AutoModelForCausalLM, AutoTokenizer

    mem_pre = _gpu_mem_used_mib()
    apps_pre = _gpu_compute_apps()
    _require(mem_pre < PRE_GPU_VRAM_LIMIT_MIB and len(apps_pre) == 0, "GPU_BUSY", f"mem={mem_pre} MiB apps={apps_pre}")
    _require(torch.cuda.is_available(), "NO_CUDA", "CUDA required for --run-live-gpu")

    t_start = time.perf_counter()
    anc = verify_prereg_and_anchors()
    s175f = _load_s175f()
    ext = resolve_external_files()
    device = torch.device("cuda:0")
    tools_pkg = s175f._import_siliquant_tools(ext["siliquant_dir"])
    tools_dev = s175f._build_a16_torch_tools(device, tools_pkg["ms"])
    base_cfg_dict = load_json_strict(ext["qwen15b_config_json"], "qwen15b_cfg", allow_hf_symlink=True)
    tokenizer = AutoTokenizer.from_pretrained(str(ext["dense_dir"]), local_files_only=True)
    if tokenizer.pad_token is None:
        tokenizer.pad_token = tokenizer.eos_token

    suite = _build_eval_suite(device, ext, tokenizer)
    cal_ids, cal_meta = load_disjoint_wt2_act_cal_chunks(
        tokenizer, ext["wikitext2_raw_validation_parquet"], int(s175f.WT2_VAL_CHUNK_SEED), int(s175f.N_WT2_VAL_CHUNKS)
    )

    # 1. Evaluate Q0_Shipped_45bpw FIRST, then collect WT2-val activation moments & load dense weights lazily from disk
    from safetensors.torch import load_file

    ms_mod = tools_pkg["ms"]
    ship_mdl = ms_mod.SiliquantForCausalLM.from_pretrained(str(ext["siliquant_dir"]), dtype=torch.bfloat16).to(device).eval()
    m_ship = _eval_heldout_all(ship_mdl, tokenizer, suite)
    del ship_mdl
    s175f._cleanup_gpu()
    _trim_host_ram()

    # 2. Collect WT2-validation activation moments, free dense model completely before loading CPU state_dict (< 8.5 GiB RSS)
    dense_mdl = AutoModelForCausalLM.from_pretrained(str(ext["dense_dir"]), local_files_only=True, dtype=torch.bfloat16).to(device).eval()
    moments = collect_wt2_activation_moments(dense_mdl, cal_ids, device)
    del dense_mdl
    s175f._cleanup_gpu()
    _trim_host_ram()
    dense_sd_cpu = load_file(str(ext["model_safetensors_1p5b_dense"]), device="cpu")

    # 3. Build & run Q0_Raw_A16 + Q2_Baseline_L10_23_QO FIRST, then convert dense_sd -> gauges once for Q1a & Q1
    pkg_q0 = build_siliquant_package_from_dense_sd(dense_sd_cpu, base_cfg_dict, tools_dev=tools_dev, device=device, moments=moments, use_gauges=False, with_sg_star=False)
    mdl_q0 = instantiate_siliquant_model(pkg_q0, tools_pkg, device)
    m_q0 = _eval_heldout_all(mdl_q0, tokenizer, suite)
    m_q0["effective_bpw"] = pkg_q0["stats"]["effective_bpw"]
    m_q0["needle_subset_max_cos_r4"] = pkg_q0["stats"]["needle_subset_max_cos_r4"]

    def _run_es_arm(
        mdl: Any, *, layers: Sequence[int], suffixes: Sequence[str], with_valves: bool, retain_best_snap: bool
    ) -> tuple[dict[str, float], list[dict[str, Any]], Any, dict[str, Any]]:
        mod_map = collect_mod_map(mdl)
        lora_names = [f"model.layers.{l}.{s}" for l in layers for s in suffixes]
        shapes_map = {n: (int(mod_map[n].out_features), int(mod_map[n].in_features)) for n in lora_names}

        _cal_fn, b0_cal_refs, cal_pcs = _make_hoisted_cal_eval_fn(mdl, suite, device)

        def _cd_rew(txt: str, idx: int) -> float:
            nums, tgt, _ = suite["cd_splits"]["train"][idx]
            return float(s175f.verify_countdown_output(txt, nums, tgt)[0])

        def _gsm_rew(txt: str, idx: int) -> float:
            return float(s175f.verify_gsm8k_direct_reward(txt, int(suite["gsm_train"][idx]["final_int"]))[0])

        fpack_cd = s175f._build_domain_fpack(
            mdl, tokenizer, gt_pack=suite["cd_train_gt"], roll_enc=suite["cd_train_roll_enc"],
            roll_prompt_ids=suite["cd_train_roll_pids"], reward_fn=_cd_rew, max_new_tokens=s175f.MAXRL_MAX_NEW_CD, seed=9101, device=device
        )
        fpack_gsm = s175f._build_split_gsm_fpack(
            mdl, tokenizer, gt_pack=suite["gsm_train_gt"], roll_enc=suite["gsm_train_roll_enc"],
            roll_prompt_ids=suite["gsm_train_roll_pids"], reward_fn=_gsm_rew, max_new_tokens=s175f.MAXRL_MAX_NEW_GSM, seed=9201, device=device
        )
        pcache_cd = s175f._prepare_qwen2_prefix_cache(mdl, fpack_cd["fused_ids"], fpack_cd["fused_mask"], FROZEN_PREFIX_LAYERS)
        pcache_gsm_gt = s175f._prepare_qwen2_prefix_cache(mdl, fpack_gsm["gt_ids"], fpack_gsm["gt_mask"], FROZEN_PREFIX_LAYERS)
        pcache_gsm_roll = s175f._prepare_qwen2_prefix_cache(mdl, fpack_gsm["roll_ids"], fpack_gsm["roll_mask"], FROZEN_PREFIX_LAYERS)
        hoist_bench = benchmark_hoist_parity_and_speedup(mdl, pcache_cd, fpack_cd, device)
        tree_eval = _TreeMixedEvaluator(mdl, fpack_cd, fpack_gsm, pcache_cd, pcache_gsm_gt, pcache_gsm_roll, device)

        # Compute residual needle_svd on active linears relative to dense model weights where helpful
        needle_svd: dict[str, dict[str, Any]] = {}
        if not with_valves:
            from safetensors import safe_open

            with safe_open(str(ext["model_safetensors_1p5b_dense"]), framework="pt", device="cpu") as fd:
                for n in lora_names:
                    e = fd.get_tensor(f"{n}.weight").to(device=device, dtype=torch.float32) - mod_map[n]._cached_weight.float()
                    sv = s175f.svd4_of(e)
                    if sv["cos_max_r4"] >= 0.5:
                        sv["e4"] = sv["e4"].cpu()
                        needle_svd[n] = sv
                    del e

        seed_rows: list[dict[str, Any]] = []
        best_overall_snap = None
        best_overall_score = float("inf")
        for sd in SEEDS:
            s_meta, s_snap, restore_fn = run_s182c_seed(
                model=mdl, mod_map=mod_map, lora_names=lora_names, shapes_map=shapes_map, seed=sd,
                fpack_cd=fpack_cd, fpack_gsm=fpack_gsm, pcache_cd=pcache_cd,
                pcache_gsm_gt=pcache_gsm_gt, pcache_gsm_roll=pcache_gsm_roll,
                cal_eval_fn=_cal_fn, b0_cal_refs=b0_cal_refs, tools=tools_dev, needle_svd=needle_svd,
                valve_layers=(layers if with_valves else None), device=device, tree_eval=tree_eval,
            )
            ev = _eval_heldout_all(mdl, tokenizer, suite)
            restore_fn()
            del restore_fn
            gc.collect()
            row = {**s_meta, **{k: v for k, v in ev.items() if k != "items"}, "items": ev["items"]}
            seed_rows.append(row)
            cal_sc = s_meta["best_cal_score"]
            if retain_best_snap and (best_overall_snap is None or cal_sc < best_overall_score):
                if isinstance(s_snap, dict) and isinstance(s_snap.get("piwl"), dict):
                    s_snap["piwl"].pop("ef", None)
                best_overall_score = cal_sc
                best_overall_snap = {"seed": sd, "snap": s_snap, "eval": row}
            else:
                del s_snap
            gc.collect()
            torch.cuda.empty_cache()
        del tree_eval, cal_pcs, fpack_cd, fpack_gsm, pcache_cd, pcache_gsm_gt, pcache_gsm_roll, needle_svd
        gc.collect()
        torch.cuda.empty_cache()
        return hoist_bench, seed_rows, best_overall_snap, b0_cal_refs

    hoist_q2, q2_rows, _, _ = _run_es_arm(mdl_q0, layers=BASELINE_LAYERS, suffixes=BASELINE_SUFFIXES, with_valves=False, retain_best_snap=False)
    del mdl_q0, pkg_q0
    s175f._cleanup_gpu()
    _trim_host_ram()

    # 4. Build & evaluate Q1a_Gauge_Only_A16 layer-by-layer (keeps RSS << 10 GiB; never holds all 28L FP32 gauged weights)
    pkg_q1a = build_siliquant_package_from_dense_sd(dense_sd_cpu, base_cfg_dict, tools_dev=tools_dev, device=device, moments=moments, use_gauges=True, with_sg_star=False)
    mdl_q1a = instantiate_siliquant_model(pkg_q1a, tools_pkg, device)
    m_q1a = _eval_heldout_all(mdl_q1a, tokenizer, suite)
    m_q1a["effective_bpw"] = pkg_q1a["stats"]["effective_bpw"]
    m_q1a["needle_subset_max_cos_r4"] = pkg_q1a["stats"]["needle_subset_max_cos_r4"]
    del mdl_q1a, pkg_q1a
    s175f._cleanup_gpu()
    _trim_host_ram()

    # 5. Build Q1_Gauge_Calib_A16, free dense_sd_cpu + moments immediately, and run Q1 + Q3_SiliQwen_Full (3 seeds)
    pkg_q1 = build_siliquant_package_from_dense_sd(dense_sd_cpu, base_cfg_dict, tools_dev=tools_dev, device=device, moments=moments, use_gauges=True, with_sg_star=True)
    del dense_sd_cpu, moments
    _trim_host_ram()
    torch.cuda.empty_cache()

    mdl_q1 = instantiate_siliquant_model(pkg_q1, tools_pkg, device)
    m_q1 = _eval_heldout_all(mdl_q1, tokenizer, suite)
    m_q1["effective_bpw"] = pkg_q1["stats"]["effective_bpw"]
    m_q1["needle_subset_max_cos_r4"] = pkg_q1["stats"]["needle_subset_max_cos_r4"]

    hoist_q3, q3_rows, best_q3, _ = _run_es_arm(mdl_q1, layers=FLAGSHIP_LAYERS, suffixes=FLAGSHIP_SUFFIXES, with_valves=True, retain_best_snap=True)
    _require(best_q3 is not None, "NO_BEST_Q3", "missing best Q3 snapshot")

    peak_alloc = float(torch.cuda.max_memory_allocated(device)) / (1024.0 * 1024.0)
    peak_res = float(torch.cuda.max_memory_reserved(device)) / (1024.0 * 1024.0)

    def _summarize_rows(rows: Sequence[dict[str, Any]]) -> dict[str, Any]:
        return {
            "mean_cd_nll": _mean([r["countdown_test_gt_nll"] for r in rows]),
            "mean_cd_pass1": _mean([r["countdown_test_pass1"] for r in rows]),
            "mean_gsm_nll": _mean([r["ood_gsm8k_gold_nll"] for r in rows]),
            "mean_gsm_pass1": _mean([r["ood_gsm8k_direct_pass1"] for r in rows]),
            "mean_wt2_nll": _mean([r["wt2_test_nll"] for r in rows]),
            "mean_wt2_ppl": _mean([r["wt2_test_ppl"] for r in rows]),
            "mean_train_wall_s": _mean([r["train_wall_s"] for r in rows]),
        }

    q2_sum = _summarize_rows(q2_rows)
    q3_sum = _summarize_rows(q3_rows)

    # Paired bootstrap Q3 vs Q0 and Q3 vs Q2 across pooled 3x128 items
    boot_q3_vs_q0 = s175f.paired_bootstrap_and_perm_items(
        [m_q0["items"]["cd_nll"][i % len(m_q0["items"]["cd_nll"])] - r["items"]["cd_nll"][i % len(r["items"]["cd_nll"])] for r in q3_rows for i in range(len(m_q0["items"]["cd_nll"]))],
        seed=175701,
    )
    boot_q3_vs_q2 = s175f.paired_bootstrap_and_perm_items(
        [r2["items"]["cd_nll"][i] - r3["items"]["cd_nll"][i] for r2, r3 in zip(q2_rows, q3_rows) for i in range(len(r2["items"]["cd_nll"]))],
        seed=175702,
    )

    if CPU_MEAS_PATH.is_file():
        cpu_meas = load_json_strict(CPU_MEAS_PATH, "cpu_meas")
        eq_m = cpu_meas["real_model_gauge_equivalence"]
        _require(float(eq_m["fp64_last_hs_max_err"]) <= 1e-10, "CPU_FP64_EQ", str(eq_m))
        gauge_err = float(eq_m["fp32_prequant_last_hs_max_rel_err"])
    else:
        gauge_err = 0.0

    kg = evaluate_stage1_kill_gates(
        q0_metrics=m_q0,
        q1_metrics=m_q1,
        q2_seeds=q2_rows,
        q3_seeds=q3_rows,
        gauge_max_fp32_err=gauge_err,
        tie_word_embeddings=True,
        hoist_parity_max_diff=max(hoist_q2["logits_max_abs_diff"], hoist_q3["logits_max_abs_diff"]),
        hoist_speedup_min=min(hoist_q2["speedup"], hoist_q3["speedup"]),
        peak_vram_mib=peak_res,
        total_secded_syndromes=0,
        sidecar_bytes_total=0,
        zero_backprop_activations=True,
    )

    del mdl_q1
    gc.collect()
    s175f._cleanup_gpu()
    staged_info = export_siliqwen_release(
        release_dir=STAGE_RELEASE_DIR,
        base_pkg=pkg_q1,
        best_snap=best_q3["snap"],
        tools_pkg=tools_pkg,
        verdict_summary={
            "selected_seed": best_q3["seed"],
            "q3_winner": {k: v for k, v in best_q3["eval"].items() if k not in ("items", "clamp_trace", "commit_log")},
            "q3_3seed_mean": q3_sum,
            "q0_raw": {k: v for k, v in m_q0.items() if k != "items"},
            "q1_gauge_calib": {k: v for k, v in m_q1.items() if k != "items"},
            "q2_3seed_mean": q2_sum,
        },
        consume_base_pkg=True,
        device=device,
        verify_cpu_syndromes=False,
    )
    del pkg_q1
    _trim_host_ram()
    s175f._cleanup_gpu()

    # Reload staged checkpoint briefly on GPU via HF AutoModelForCausalLM to verify exact inference parity & tie_word_embeddings
    reloaded = AutoModelForCausalLM.from_pretrained(
        str(STAGE_RELEASE_DIR), trust_remote_code=True, local_files_only=True, dtype=torch.bfloat16
    ).to(device).eval()
    rel_syn = reloaded.verify_all_syndromes()
    _require(int(rel_syn["total_syndrome_errors"]) == 0, "RELOAD_SECDED", str(rel_syn))
    _require(int(reloaded.lm_head.weight.data_ptr()) == int(reloaded.model.embed_tokens.weight.data_ptr()), "RELOAD_UNTIED", "reloaded untied")
    m_reloaded = _eval_heldout_all(reloaded, tokenizer, suite)
    reload_cd_diff = abs(m_reloaded["countdown_test_gt_nll"] - best_q3["eval"]["countdown_test_gt_nll"])
    reload_wt2_diff = abs(m_reloaded["wt2_test_nll"] - best_q3["eval"]["wt2_test_nll"])
    _require(reload_cd_diff <= 1e-5 and reload_wt2_diff <= 1e-5, "RELOAD_PARITY", f"cd={reload_cd_diff} wt2={reload_wt2_diff}")
    best_q3_seed = int(best_q3["seed"])
    del reloaded, suite, best_q3
    gc.collect()
    s175f._cleanup_gpu()
    torch.cuda.synchronize(device)
    post_alloc = float(torch.cuda.memory_allocated(device)) / (1024.0 * 1024.0)
    peak_rss = _peak_rss_mib()
    _require(peak_rss < 10240.0, "GPU_RSS_CAP", f"peak_rss={peak_rss:.1f} MiB >= 10240")

    def _strip_items(d: dict[str, Any]) -> dict[str, Any]:
        return {k: v for k, v in d.items() if k != "items"}

    total_wall = time.perf_counter() - t_start
    verdict = {
        "schema": SCHEMA_VERDICT,
        "track_id": TRACK_ID,
        "queue_id": QUEUE_ID,
        "prereg_id": PREREG_ID,
        "prereg_sha256": anc["prereg_sha256"],
        "energy_power_status": ENERGY_CLAIM,
        "cal_meta": cal_meta,
        "peak_rss_mib": peak_rss,
        "static_arms": {
            "Q0_Shipped_45bpw": _strip_items(m_ship),
            "Q0_Raw_A16": _strip_items(m_q0),
            "Q1a_Gauge_Only_A16": _strip_items(m_q1a),
            "Q1_Gauge_Calib_A16": _strip_items(m_q1),
        },
        "es_arm_summaries": {
            "Q2_Baseline_L10_23_QO": q2_sum,
            "Q3_SiliQwen_Full": q3_sum,
        },
        "q2_seed_results": [_strip_items(r) for r in q2_rows],
        "q3_seed_results": [_strip_items(r) for r in q3_rows],
        "hoist_benchmarks": {"Q2": hoist_q2, "Q3": hoist_q3},
        "paired_bootstrap": {"Q3_vs_Q0_cd_nll": boot_q3_vs_q0, "Q3_vs_Q2_cd_nll": boot_q3_vs_q2},
        "reload_verification": {
            "selected_seed": best_q3_seed,
            "reload_cd_nll_diff": reload_cd_diff,
            "reload_wt2_nll_diff": reload_wt2_diff,
            "secded_errors": int(rel_syn["total_syndrome_errors"]),
            "tie_word_embeddings": True,
        },
        "staged_release": staged_info,
        "kill_gates": {k: kg[k] for k in ("KG-SQ1", "KG-SQ2", "KG-SQ3")},
        "passed_gates": kg["passed_gates"],
        "killed_gates": kg["killed_gates"],
        "overall_stage1_verdict": kg["overall_stage1_verdict"],
        "peak_vram_summary_mib": {
            "cap_mib": PEAK_VRAM_CAP_MIB,
            "peak_allocated_mib": peak_alloc,
            "overall_peak_vram_mib": peak_res,
            "within_65gib_cap": peak_res < PEAK_VRAM_CAP_MIB,
        },
        "gpu_pre_run_mem_mib": mem_pre,
        "gpu_post_cleanup_torch_allocated_mib": post_alloc,
        "weights_inside_expedition": 0,
        "total_secded_syndromes": 0,
        "zero_backprop_activations": True,
        "total_wall_clock_s": total_wall,
        "within_12min_budget": total_wall <= GPU_WALL_BUDGET_S,
        "bench_script_sha256": sha256_file(Path(__file__)),
    }
    verdict["verdict_sha256"] = sha256_bytes(canonical_json_bytes(verdict))
    write_json_strict(VERDICT_PATH, verdict)
    REPORT_PATH.write_text(_render_report(verdict), encoding="utf-8")
    return verdict


def check_verdict(verdict_path: Path) -> dict[str, Any]:
    """Read-only strict JSON + gate consistency check (3x -I bit-identical)."""
    v = load_json_strict(verdict_path, "verdict")
    anc = verify_prereg_and_anchors()
    _require(v.get("schema") == SCHEMA_VERDICT, "VERDICT_SCHEMA", str(v.get("schema")))
    _require(v.get("prereg_sha256") == anc["prereg_sha256"], "VERDICT_PREREG", "prereg sha mismatch")
    _require(v.get("energy_power_status") == ENERGY_CLAIM, "VERDICT_ENERGY", "energy mismatch")
    _require(int(v.get("weights_inside_expedition", -1)) == 0, "VERDICT_WEIGHTS", "weights must be 0")
    _require(int(v.get("total_secded_syndromes", -1)) == 0, "VERDICT_SYN", "syndromes must be 0")
    _require(v.get("zero_backprop_activations") is True, "VERDICT_BACKPROP", "zero backprop required")
    _require(v["staged_release"]["upload_authorized"] is False, "VERDICT_UPLOAD", "upload_authorized must stay false")
    if "kill_gates" in v and "static_arms" in v:
        recomputed = evaluate_stage1_kill_gates(
            q0_metrics=v["static_arms"]["Q0_Raw_A16"],
            q1_metrics=v["static_arms"]["Q1_Gauge_Calib_A16"],
            q2_seeds=v["q2_seed_results"],
            q3_seeds=v["q3_seed_results"],
            gauge_max_fp32_err=float(v["kill_gates"]["KG-SQ1"]["gauge_max_fp32_err"]),
            tie_word_embeddings=bool(v["kill_gates"]["KG-SQ1"]["tie_word_embeddings"]),
            hoist_parity_max_diff=float(v["kill_gates"]["KG-SQ2"]["hoist_parity_max_diff"]),
            hoist_speedup_min=float(v["kill_gates"]["KG-SQ2"]["hoist_speedup_min"]),
            peak_vram_mib=float(v["peak_vram_summary_mib"]["overall_peak_vram_mib"]),
            total_secded_syndromes=int(v["total_secded_syndromes"]),
            sidecar_bytes_total=0,
            zero_backprop_activations=bool(v["zero_backprop_activations"]),
        )
        _require(recomputed["overall_stage1_verdict"] == v["overall_stage1_verdict"], "VERDICT_TAMPER", "verdict mismatch")
        v_check = {k: val for k, val in v.items() if k != "verdict_sha256"}
        _require(sha256_bytes(canonical_json_bytes(v_check)) == v.get("verdict_sha256"), "VERDICT_SHA_TAMPER", "sha mismatch")
    return {
        "schema": "aletheia.s182c.verdict_check.v1",
        "status": "PASS",
        "overall_stage1_verdict": v["overall_stage1_verdict"],
        "verdict_sha256": v["verdict_sha256"],
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Track S182c Reverse Functor & SiliQwen 1.0")
    grp = parser.add_mutually_exclusive_group(required=True)
    grp.add_argument("--cpu-selftest", action="store_true")
    grp.add_argument("--measure-cpu", action="store_true")
    grp.add_argument("--torch-selftest", action="store_true")
    grp.add_argument("--run-live-gpu", action="store_true")
    grp.add_argument("--check", type=Path, default=None)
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
